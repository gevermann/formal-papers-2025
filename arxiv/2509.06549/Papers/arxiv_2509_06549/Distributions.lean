module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Glaser, Alexander May, Julian
   Nowakowski, "Super-Quadratic Quantum Speed-ups and Guessing Many Likely Keys",
   arXiv:2509.06549, https://arxiv.org/abs/2509.06549. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Papers.arxiv_2509_06549.ClassicalGuessing
public import Papers.arxiv_2509_06549.Entropy
public import Papers.arxiv_2509_06549.ExactGrover
public import Papers.arxiv_2509_06549.QuantumGuessing
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Speed-ups for Various Distributions

Formalization of Section 5 of Glaser, May, and Nowakowski, *Super-Quadratic Quantum Speed-ups
and Guessing Many Likely Keys* (`arXiv:2509.06549`), covering all seven compiled probability
distributions and their quantum speed-up analyses:

1. **Bernoulli `Ber(p)`**: uniformity iff `p = 1/2`, super-quadratic speed-up for `p ≠ 1/2`,
   concrete numerical bound `s > 2.27` at `p = 0.1`, and **Lemma 5.1 (Small Noise LPN Quantum
   Speed-Up)**: `2 H_{1/2}(Ber(p)) / H_{2/3}(Ber(p)) ≥ (1/3) p^{-1/6}` for `0 < p ≤ 1/2` and
   `s(Ber(p_n)^n) = Ω(n^{1/12})` for `p_n = Θ(n^{-1/2})`.
2. **Ternary `T(p)`**: uniformity iff `p ∈ {2/3, 1}`, super-quadratic speed-up otherwise, and
   unbounded speed-up as `p → 0⁺`.
3. **Discrete Gaussian `D_{S, σ}`**: super-quadratic speed-up whenever `S` has elements of
   distinct squared norms, convergence to `2` as `σ → ∞`, and unbounded speed-up as `σ → 0⁺`.
4. **Binomial `Bin(m, 1/2)`**: super-quadratic speed-up for all `m ≥ 2`, plus concrete Kyber
   bounds `s > 2.04` (`m = 4`) and `s > 2.05` (`m = 6`).
5. **Zipf `Z(N, t)`**: super-quadratic speed-up for `N ≥ 2` and `t ≠ 0`.
6. **Geometric `Geo(N, p)`**: super-quadratic speed-up for `N ≥ 1`, `0 < p < 1`, and unbounded
   speed-up as `p → 1⁻`.
7. **Poisson `Poi(N, λ)`**: super-quadratic speed-up for `N ≥ 2`, `λ > 0`, and unbounded speed-up
   as `λ → 0⁺`.
8. Joint non-vacuity witnesses exercising the main Sections 2–5 theorems on concrete distributions.
-/

public section

namespace Papers.arxiv_2509_06549

open Finset Filter Real Topology
open scoped ENNReal

/-! ### Generic finite-weight PMF constructor and asymptotic speed-up ratio -/

/-- Asymptotic quantum speed-up exponent `2 H_{1/2}(χ) / H_{2/3}(χ)` appearing in Theorem 4.3
for product distributions `χ^n` (`main.tex:918`). -/
noncomputable def asymptoticQuantumSpeedup {κ : Type*} [Finite κ] (p : PMF κ) : ℝ :=
  2 * (renyiEntropy (1 / 2) p / renyiEntropy (2 / 3) p)

/-- For every non-uniform finite-support distribution `p`, `asymptoticQuantumSpeedup p > 2`. -/
theorem two_lt_asymptoticQuantumSpeedup {κ : Type*} [Finite κ] {p : PMF κ}
    (hnu : ¬ IsUniformOnSupport p) : 2 < asymptoticQuantumSpeedup p := by
  have hcard : 1 < supportCard p := by
    rw [one_lt_supportCard_iff]
    rw [isUniformOnSupport_iff_toReal] at hnu
    push Not at hnu
    obtain ⟨x, hx, y, hy, hne⟩ := hnu
    exact ⟨x, hx, y, hy, fun hxy => hne (by rw [hxy])⟩
  have hpos : 0 < renyiEntropy (2 / 3) p :=
    renyiEntropy_pos_of_one_lt_supportCard hcard (by norm_num)
  have hlt := (shannon_lt_renyi_two_thirds_lt_half_lt_log_card hnu).2.1
  unfold asymptoticQuantumSpeedup
  have h1 : 1 < renyiEntropy (1 / 2) p / renyiEntropy (2 / 3) p := (one_lt_div hpos).mpr hlt
  linarith

/-- Normalized finite probability mass function built from nonnegative real weights `w` with
strictly positive total weight `∑ x, w x > 0`. -/
noncomputable def pmfOfWeights {κ : Type*} [Fintype κ] (w : κ → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hsum : 0 < ∑ x : κ, w x) : PMF κ :=
  PMF.ofFintype (fun x => ENNReal.ofReal (w x / ∑ y : κ, w y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg (hw x) hsum.le),
      ← Finset.sum_div, div_self hsum.ne', ENNReal.ofReal_one])

/-- Real probability mass of `pmfOfWeights`. -/
theorem pmfOfWeights_toReal {κ : Type*} [Fintype κ] (w : κ → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hsum : 0 < ∑ x : κ, w x) (x : κ) :
    (pmfOfWeights w hw hsum x).toReal = w x / ∑ y : κ, w y := by
  simp [pmfOfWeights, ENNReal.toReal_ofReal (div_nonneg (hw x) hsum.le)]

/-- Support membership characterization for `pmfOfWeights`. -/
theorem mem_support_pmfOfWeights_iff {κ : Type*} [Fintype κ] (w : κ → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hsum : 0 < ∑ x : κ, w x) (x : κ) :
    x ∈ (pmfOfWeights w hw hsum).support ↔ 0 < w x := by
  rw [PMF.mem_support_iff]
  simp only [pmfOfWeights, PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact div_pos_iff_of_pos_right hsum

/-- `pmfOfWeights` is non-uniform whenever two strictly positive weights differ. -/
theorem not_isUniformOnSupport_pmfOfWeights {κ : Type*} [Fintype κ] {w : κ → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hsum : 0 < ∑ x : κ, w x) {x y : κ}
    (hx : 0 < w x) (hy : 0 < w y) (hne : w x ≠ w y) :
    ¬ IsUniformOnSupport (pmfOfWeights w hw hsum) := by
  rw [isUniformOnSupport_iff_toReal]
  intro hu
  have heq := hu x ((mem_support_pmfOfWeights_iff w hw hsum x).mpr hx)
    y ((mem_support_pmfOfWeights_iff w hw hsum y).mpr hy)
  rw [pmfOfWeights_toReal, pmfOfWeights_toReal] at heq
  exact hne ((div_left_inj₀ hsum.ne').mp heq)

/-- Helper: `asymptoticQuantumSpeedup p = (4 / 3) * (log (∑ p^{1/2}) / log (∑ p^{2/3}))`. -/
private theorem asymptoticQuantumSpeedup_eq_log_ratio {κ : Type*} [Finite κ] (p : PMF κ) :
    asymptoticQuantumSpeedup p =
      4 * Real.log (∑ x ∈ supportFinset p, (p x).toReal ^ (1 / 2 : ℝ)) /
        (3 * Real.log (∑ x ∈ supportFinset p, (p x).toReal ^ (2 / 3 : ℝ))) := by
  unfold asymptoticQuantumSpeedup
  rw [renyiEntropy_of_ne_one (by norm_num : (1 / 2 : ℝ) ≠ 1),
    renyiEntropy_of_ne_one (by norm_num : (2 / 3 : ℝ) ≠ 1)]
  simp only [Real.logb]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  ring

/-- Unified dominant-mass lower bound on `asymptoticQuantumSpeedup p`:
if a distribution `p` on a finite type `κ` puts mass `1 - q` on a dominant element `x₀`
(`0 < q ≤ c / 4`) and mass at least `c * q` on a distinct element `x₁` (`0 < c ≤ 1`), then
`asymptoticQuantumSpeedup p ≥ (√c / (3 * |κ|)) * q ^ (-1/6)`. -/
private theorem asymptoticQuantumSpeedup_ge_of_dominant_mass {κ : Type*} [Fintype κ]
    (p : PMF κ) {x₀ x₁ : κ} (hne : x₀ ≠ x₁) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hq0 : 0 < 1 - (p x₀).toReal) (hq_le : 1 - (p x₀).toReal ≤ c / 4)
    (hx₁ : c * (1 - (p x₀).toReal) ≤ (p x₁).toReal) :
    (√c / (3 * (Fintype.card κ : ℝ))) * (1 - (p x₀).toReal) ^ (-(1 / 6 : ℝ)) ≤
      asymptoticQuantumSpeedup p := by
  classical
  set q : ℝ := 1 - (p x₀).toReal
  have hp₀ : (p x₀).toReal = 1 - q := by ring
  have hp₀_pos : 0 < (p x₀).toReal := by linarith
  have hp₁_pos : 0 < (p x₁).toReal := lt_of_lt_of_le (mul_pos hc0 hq0) hx₁
  have hx₀_mem : x₀ ∈ supportFinset p := (mem_supportFinset p x₀).mpr
    (by intro h; simp [h] at hp₀_pos)
  have hx₁_mem : x₁ ∈ supportFinset p := (mem_supportFinset p x₁).mpr
    (by intro h; simp [h] at hp₁_pos)
  have hcard_gt : 1 < supportCard p := (one_lt_supportCard_iff p).mpr
    ⟨x₀, (mem_supportFinset p x₀).mp hx₀_mem, x₁, (mem_supportFinset p x₁).mp hx₁_mem, hne⟩
  have hK_pos : (0 : ℝ) < Fintype.card κ := by
    have : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨x₀⟩
    exact_mod_cast this
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Lower bound on `H_{1/2}(p)`.
  have hsq1q : 1 - q ≤ √(1 - q) := by
    have hsq : (1 - q) ^ 2 ≤ 1 - q := by nlinarith
    exact (Real.le_sqrt (by linarith) (by linarith)).mpr hsq
  have hq_le_half_sq : q ≤ (1 / 2) * √(c * q) := by
    have hsq : q ^ 2 ≤ ((1 / 2) * √(c * q)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hsum12_ge : 1 + (1 / 2) * √(c * q) ≤
      ∑ x ∈ supportFinset p, (p x).toReal ^ (1 / 2 : ℝ) := by
    have hpair : (p x₀).toReal ^ (1 / 2 : ℝ) + (p x₁).toReal ^ (1 / 2 : ℝ) ≤
        ∑ x ∈ supportFinset p, (p x).toReal ^ (1 / 2 : ℝ) := by
      rw [← Finset.sum_pair (f := fun x => (p x).toReal ^ (1 / 2 : ℝ)) hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.insert_subset_iff.mpr ⟨hx₀_mem, Finset.singleton_subset_iff.mpr hx₁_mem⟩)
        fun _ _ _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hp₀] at hpair
    have hsq_x₁ : √(c * q) ≤ √((p x₁).toReal) := Real.sqrt_le_sqrt hx₁
    linarith
  have hsq_cq_le : √(c * q) ≤ 1 := by
    have h1 : c * q ≤ 1 := by nlinarith
    exact (Real.sqrt_le_sqrt h1).trans (by simp)
  have hlog12_ge : (1 / 4) * √(c * q) ≤
      Real.log (∑ x ∈ supportFinset p, (p x).toReal ^ (1 / 2 : ℝ)) := by
    set u : ℝ := (1 / 2) * √(c * q)
    have hu_nn : 0 ≤ u := by positivity
    have hu_le : u ≤ 1 := by simp only [u]; linarith
    have hlog1 : u / 2 ≤ Real.log (1 + u) := by
      have hsub := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + u)
      have hfrac : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
      have hdiv : u / 2 ≤ u / (1 + u) :=
        div_le_div_of_nonneg_left hu_nn (by linarith) (by linarith)
      linarith
    have hmono := Real.log_le_log (by linarith) hsum12_ge
    simp only [u] at hlog1 hmono
    linarith
  -- Upper bound on `H_{2/3}(p)`.
  have hsum23_le : ∑ x ∈ supportFinset p, (p x).toReal ^ (2 / 3 : ℝ) ≤
      1 + (Fintype.card κ : ℝ) * q ^ (2 / 3 : ℝ) := by
    rw [← Finset.add_sum_erase _ _ hx₀_mem]
    have hfirst : (p x₀).toReal ^ (2 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one ENNReal.toReal_nonneg (by linarith) (by norm_num)
    have hrest : ∑ x ∈ (supportFinset p).erase x₀, (p x).toReal ^ (2 / 3 : ℝ) ≤
        (Fintype.card κ : ℝ) * q ^ (2 / 3 : ℝ) := by
      have hpt : ∀ x ∈ (supportFinset p).erase x₀, (p x).toReal ^ (2 / 3 : ℝ) ≤
        q ^ (2 / 3 : ℝ) := by
        intro x hx
        have hne' : x ≠ x₀ := (Finset.mem_erase.mp hx).1
        have hsum2 : (p x).toReal + (p x₀).toReal ≤ 1 := by
          rw [← sum_supportFinset_toReal p,
            ← Finset.sum_pair (f := fun z => (p z).toReal) hne']
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.insert_subset_iff.mpr ⟨(Finset.mem_erase.mp hx).2,
              Finset.singleton_subset_iff.mpr hx₀_mem⟩)
            fun _ _ _ => ENNReal.toReal_nonneg
        exact Real.rpow_le_rpow ENNReal.toReal_nonneg (by linarith) (by norm_num)
      calc ∑ x ∈ (supportFinset p).erase x₀, (p x).toReal ^ (2 / 3 : ℝ)
          ≤ ∑ _x ∈ (supportFinset p).erase x₀, q ^ (2 / 3 : ℝ) := Finset.sum_le_sum hpt
        _ = (((supportFinset p).erase x₀).card : ℝ) * q ^ (2 / 3 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card κ : ℝ) * q ^ (2 / 3 : ℝ) := by
            have hle : ((supportFinset p).erase x₀).card ≤ Fintype.card κ :=
              (Finset.card_le_univ _).trans_eq rfl
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
    linarith
  have hlog23_pos : 0 < Real.log (∑ x ∈ supportFinset p, (p x).toReal ^ (2 / 3 : ℝ)) := by
    have hH23 := renyiEntropy_pos_of_one_lt_supportCard hcard_gt (by norm_num : (2 / 3 : ℝ) < 1)
    rw [renyiEntropy_of_ne_one (by norm_num : (2 / 3 : ℝ) ≠ 1), Real.logb] at hH23
    have h1 : 0 < Real.log (∑ x ∈ supportFinset p, (p x).toReal ^ (2 / 3 : ℝ)) / Real.log 2 := by
      have : (0 : ℝ) < 1 - 2 / 3 := by norm_num
      exact (div_pos_iff_of_pos_right this).mp hH23
    exact (div_pos_iff_of_pos_right hlog2_pos).mp h1
  have hsum23_pos : 0 < ∑ x ∈ supportFinset p, (p x).toReal ^ (2 / 3 : ℝ) := by
    by_contra h
    push Not at h
    have : Real.log (∑ x ∈ supportFinset p, (p x).toReal ^ (2 / 3 : ℝ)) ≤ 0 := by
      rcases eq_or_lt_of_le h with h0 | hneg
      · rw [h0, Real.log_zero]
      · have hnn : 0 ≤ ∑ x ∈ supportFinset p, (p x).toReal ^ (2 / 3 : ℝ) :=
          Finset.sum_nonneg fun _ _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
        linarith
    linarith
  have hlog23_le : Real.log (∑ x ∈ supportFinset p, (p x).toReal ^ (2 / 3 : ℝ)) ≤
      (Fintype.card κ : ℝ) * q ^ (2 / 3 : ℝ) := by
    have h1 := Real.log_le_log hsum23_pos hsum23_le
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 +
      (Fintype.card κ : ℝ) * q ^ (2 / 3 : ℝ))
    linarith
  rw [asymptoticQuantumSpeedup_eq_log_ratio]
  have hqpow : √(c * q) / q ^ (2 / 3 : ℝ) = √c * q ^ (-(1 / 6 : ℝ)) := by
    rw [Real.sqrt_mul hc0.le, mul_div_assoc, Real.sqrt_eq_rpow q, ← Real.rpow_sub hq0]
    congr 2; norm_num
  calc (√c / (3 * (Fintype.card κ : ℝ))) * q ^ (-(1 / 6 : ℝ))
      = (4 * ((1 / 4) * √(c * q))) / (3 * ((Fintype.card κ : ℝ) * q ^ (2 / 3 : ℝ))) := by
        have hqne : q ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
        calc (√c / (3 * (Fintype.card κ : ℝ))) * q ^ (-(1 / 6 : ℝ))
            = (√c * q ^ (-(1 / 6 : ℝ))) / (3 * (Fintype.card κ : ℝ)) := by ring
          _ = (√(c * q) / q ^ (2 / 3 : ℝ)) / (3 * (Fintype.card κ : ℝ)) := by rw [← hqpow]
          _ = (4 * ((1 / 4) * √(c * q))) / (3 * ((Fintype.card κ : ℝ) * q ^ (2 / 3 : ℝ))) := by
              field_simp
    _ ≤ (4 * Real.log (∑ x ∈ supportFinset p, (p x).toReal ^ (1 / 2 : ℝ))) /
          (3 * ((Fintype.card κ : ℝ) * q ^ (2 / 3 : ℝ))) := by
        gcongr
    _ ≤ (4 * Real.log (∑ x ∈ supportFinset p, (p x).toReal ^ (1 / 2 : ℝ))) /
          (3 * Real.log (∑ x ∈ supportFinset p, (p x).toReal ^ (2 / 3 : ℝ))) := by
        have hnum_nn : 0 ≤ 4 * Real.log (∑ x ∈ supportFinset p, (p x).toReal ^ (1 / 2 : ℝ)) := by
          have : 0 ≤ √(c * q) := Real.sqrt_nonneg _
          linarith
        refine div_le_div_of_nonneg_left hnum_nn (by positivity) ?_
        linarith

/-! ### 1. Bernoulli distribution and Lemma 5.1 (Small Noise LPN) -/

/-- Bernoulli distribution `Ber(p)` on `Bool` (`Pr[true] = p`, `Pr[false] = 1 - p`,
`main.tex:1016-1019`). -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  pmfOfWeights (fun b : Bool => if b then p else 1 - p)
    (fun b => by cases b <;> simp <;> linarith)
    (by simp)

/-- Closed-form Rényi entropy of `Ber(p)` for `0 < p < 1` and `α ≠ 1`. -/
theorem renyiEntropy_bernoulli {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {α : ℝ} (hα : α ≠ 1) :
    renyiEntropy α (bernoulliPMF p hp0.le hp1.le) =
      Real.logb 2 (p ^ α + (1 - p) ^ α) / (1 - α) := by
  rw [renyiEntropy_of_ne_one hα]
  congr 2
  have hsupp : supportFinset (bernoulliPMF p hp0.le hp1.le) = Finset.univ := by
    ext b
    simp only [mem_supportFinset, bernoulliPMF, mem_support_pmfOfWeights_iff, Finset.mem_univ,
      iff_true]
    cases b <;> simp <;> linarith
  rw [hsupp, Fintype.sum_bool]
  simp [bernoulliPMF, pmfOfWeights_toReal]

/-- `Ber(p)` (`0 < p < 1`) is uniform on its support iff `p = 1 / 2` (`main.tex:1030`). -/
theorem isUniformOnSupport_bernoulli_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsUniformOnSupport (bernoulliPMF p hp0.le hp1.le) ↔ p = 1 / 2 := by
  rw [isUniformOnSupport_iff_toReal]
  constructor
  · intro hu
    have ht : true ∈ (bernoulliPMF p hp0.le hp1.le).support := by
      rw [bernoulliPMF, mem_support_pmfOfWeights_iff]; simp [hp0]
    have hf : false ∈ (bernoulliPMF p hp0.le hp1.le).support := by
      rw [bernoulliPMF, mem_support_pmfOfWeights_iff]; simp; linarith
    have heq := hu true ht false hf
    simp [bernoulliPMF, pmfOfWeights_toReal] at heq
    linarith
  · rintro rfl x _ y _
    cases x <;> cases y <;> simp [bernoulliPMF, pmfOfWeights_toReal] <;> norm_num

/-- Every biased Bernoulli distribution (`p ≠ 1/2`) achieves asymptotic super-quadratic speed-up
(`main.tex:1030`). -/
theorem bernoulli_superquadratic {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hne : p ≠ 1 / 2) :
    2 < asymptoticQuantumSpeedup (bernoulliPMF p hp0.le hp1.le) ∧
      ∃ η > 0, ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
        2 + η ≤ quantumSpeedup (Cslib.Probability.PMF.iid (bernoulliPMF p hp0.le hp1.le) n) := by
  have hnu : ¬ IsUniformOnSupport (bernoulliPMF p hp0.le hp1.le) := by
    rwa [isUniformOnSupport_bernoulli_iff hp0 hp1]
  exact ⟨two_lt_asymptoticQuantumSpeedup hnu, quantum_speedup_superquadratic_eventually hnu⟩

/-- **Lemma 5.1, Entropy Ratio (`main.tex:1033-1053`, Small Noise LPN Quantum Speed-Up)**:
for all `0 < p ≤ 1 / 2`,
`H_{1/2}(Ber(p)) ≥ (1 / 2) log₂(e) p^{1/2}`, `H_{2/3}(Ber(p)) ≤ 3 log₂(e) p^{2/3}`, and
`2 H_{1/2}(Ber(p)) / H_{2/3}(Ber(p)) ≥ (1 / 3) p^{-1/6}`. -/
theorem small_noise_lpn_entropy_ratio {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    (1 / 2) * Real.logb 2 (Real.exp 1) * p ^ (1 / 2 : ℝ) ≤
        renyiEntropy (1 / 2) (bernoulliPMF p hp0.le (by linarith)) ∧
      renyiEntropy (2 / 3) (bernoulliPMF p hp0.le (by linarith)) ≤
        3 * Real.logb 2 (Real.exp 1) * p ^ (2 / 3 : ℝ) ∧
      (1 / 3) * p ^ (-(1 / 6 : ℝ)) ≤
        asymptoticQuantumSpeedup (bernoulliPMF p hp0.le (by linarith)) := by
  have hp_lt : p < 1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloge : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
    simp [Real.logb, Real.log_exp]
  have hH12 : (1 / 2) * Real.logb 2 (Real.exp 1) * p ^ (1 / 2 : ℝ) ≤
      renyiEntropy (1 / 2) (bernoulliPMF p hp0.le (by linarith)) := by
    rw [renyiEntropy_bernoulli hp0 hp_lt (by norm_num)]
    have hsum_ge : 1 + p ^ (1 / 2 : ℝ) / 2 ≤ p ^ (1 / 2 : ℝ) + (1 - p) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have hsqp_le : √p ≤ 4 / 5 := by
        have h1 : p ≤ (4 / 5 : ℝ) ^ 2 := by linarith
        exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by norm_num)])
      have hsub_ge : 1 - √p / 2 ≤ √(1 - p) := by
        have hsq : (1 - √p / 2) ^ 2 ≤ 1 - p := by
          have hsp2 : √p ^ 2 = p := Real.sq_sqrt hp0.le
          nlinarith [Real.sqrt_nonneg p]
        exact (Real.le_sqrt (by linarith) (by linarith)).mpr hsq
      linarith
    have hx_le : p ^ (1 / 2 : ℝ) / 2 ≤ 1 := by
      rw [← Real.sqrt_eq_rpow]
      have h1 : √p ≤ 1 := (Real.sqrt_le_sqrt (by linarith : p ≤ 1)).trans (by simp)
      linarith
    have hlog_ge : (1 / 4) * p ^ (1 / 2 : ℝ) ≤ Real.log (1 + p ^ (1 / 2 : ℝ) / 2) := by
      set x := p ^ (1 / 2 : ℝ) / 2
      have hx_pos : 0 < 1 + x := by positivity
      have hsub := Real.one_sub_inv_le_log_of_pos hx_pos
      have hfrac : 1 - (1 + x)⁻¹ = x / (1 + x) := by
        have hne : 1 + x ≠ 0 := hx_pos.ne'
        field_simp; ring
      have hdiv : x / 2 ≤ x / (1 + x) := div_le_div_of_nonneg_left (by positivity)
        hx_pos (by linarith)
      simp only [x] at hsub hfrac hdiv
      linarith
    have hlog_mono : Real.log (1 + p ^ (1 / 2 : ℝ) / 2) ≤
        Real.log (p ^ (1 / 2 : ℝ) + (1 - p) ^ (1 / 2 : ℝ)) :=
      Real.log_le_log (by positivity) hsum_ge
    rw [hloge, Real.logb]
    have hstep : (1 / 2) * (Real.log 2)⁻¹ * p ^ (1 / 2 : ℝ) =
        ((1 / 4) * p ^ (1 / 2 : ℝ) / Real.log 2) / (1 - 1 / 2) := by field_simp; ring
    rw [hstep]
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hlog2_pos.le) (by norm_num)
    linarith
  have hH23 : renyiEntropy (2 / 3) (bernoulliPMF p hp0.le (by linarith)) ≤
      3 * Real.logb 2 (Real.exp 1) * p ^ (2 / 3 : ℝ) := by
    rw [renyiEntropy_bernoulli hp0 hp_lt (by norm_num), Real.logb, hloge]
    have h1p : (1 - p) ^ (2 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
    have hlog_le : Real.log (p ^ (2 / 3 : ℝ) + (1 - p) ^ (2 / 3 : ℝ)) ≤ p ^ (2 / 3 : ℝ) := by
      have hpos : 0 < p ^ (2 / 3 : ℝ) + (1 - p) ^ (2 / 3 : ℝ) := by positivity
      have h1 := Real.log_le_log hpos (by linarith : p ^ (2 / 3 : ℝ) + (1 - p) ^ (2 / 3 : ℝ) ≤
        1 + p ^ (2 / 3 : ℝ))
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + p ^ (2 / 3 : ℝ))
      linarith
    have hstep : 3 * (Real.log 2)⁻¹ * p ^ (2 / 3 : ℝ) =
        (p ^ (2 / 3 : ℝ) / Real.log 2) / (1 - 2 / 3) := by field_simp; ring
    rw [hstep]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlog_le hlog2_pos.le) (by norm_num)
  refine ⟨hH12, hH23, ?_⟩
  have hcard : 1 < supportCard (bernoulliPMF p hp0.le (by linarith)) := by
    refine (one_lt_supportCard_iff _).mpr ⟨true, ?_, false, ?_, by decide⟩
    · rw [bernoulliPMF, mem_support_pmfOfWeights_iff]; simp [hp0]
    · rw [bernoulliPMF, mem_support_pmfOfWeights_iff]; simp; linarith
  have hH23_pos : 0 < renyiEntropy (2 / 3) (bernoulliPMF p hp0.le (by linarith)) :=
    renyiEntropy_pos_of_one_lt_supportCard hcard (by norm_num)
  have hloge_pos : 0 < Real.logb 2 (Real.exp 1) := by rw [hloge]; exact inv_pos.mpr hlog2_pos
  unfold asymptoticQuantumSpeedup
  have hpow : p ^ (1 / 2 : ℝ) / p ^ (2 / 3 : ℝ) = p ^ (-(1 / 6 : ℝ)) := by
    rw [← Real.rpow_sub hp0]; congr 1; norm_num
  calc (1 / 3) * p ^ (-(1 / 6 : ℝ))
      = 2 * (((1 / 2) * Real.logb 2 (Real.exp 1) * p ^ (1 / 2 : ℝ)) /
          (3 * Real.logb 2 (Real.exp 1) * p ^ (2 / 3 : ℝ))) := by
        have h1 : Real.logb 2 (Real.exp 1) ≠ 0 := hloge_pos.ne'
        have h2 : p ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp0 _).ne'
        rw [← hpow]; field_simp
    _ ≤ 2 * (renyiEntropy (1 / 2) (bernoulliPMF p hp0.le (by linarith)) /
          (3 * Real.logb 2 (Real.exp 1) * p ^ (2 / 3 : ℝ))) := by
        gcongr
    _ ≤ 2 * (renyiEntropy (1 / 2) (bernoulliPMF p hp0.le (by linarith)) /
          renyiEntropy (2 / 3) (bernoulliPMF p hp0.le (by linarith))) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
          (renyiEntropy_nonneg _ _) hH23_pos hH23) (by norm_num)

/-- **Lemma 5.1, Finite-`n` Small-Noise LPN Corollary (`main.tex:1037`)**:
for any noise schedule `p_n ∈ (0, 1/2]` satisfying `c₁ n^{-1/2} ≤ p_n ≤ c₂ n^{-1/2}`
(`0 < c₁ ≤ c₂`), Montanaro's algorithm achieves finite-`n` quantum speed-up
`s(Ber(p_n)^n) = Ω(n^{1/12})` (accounting explicitly for the Arikan `log₂(1 + n)` term). -/
theorem small_noise_lpn_speedup_omega {p : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hp0 : ∀ n : ℕ, 1 ≤ n → 0 < p n) (hp1 : ∀ n : ℕ, 1 ≤ n → p n ≤ 1 / 2)
    (hlow : ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ p n)
    (hhigh : ∀ n : ℕ, 1 ≤ n → p n ≤ c₂ * (n : ℝ) ^ (-(1 / 2 : ℝ))) :
    ∃ C > 0, ∃ N₀ : ℕ, ∃ hN₀ : 1 ≤ N₀, ∀ {n : ℕ} (hn : N₀ ≤ n),
      C * (n : ℝ) ^ (1 / 12 : ℝ) ≤
        quantumSpeedup (Cslib.Probability.PMF.iid
          (bernoulliPMF (p n) (hp0 n (hN₀.trans hn)).le
            (by linarith [hp1 n (hN₀.trans hn)])) n) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloge_pos : 0 < Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp]; positivity
  set B : ℝ := (1 / 4) * Real.logb 2 (Real.exp 1) * c₁ ^ (1 / 2 : ℝ)
  have hB_pos : 0 < B := by positivity
  set M : ℝ := 4 / (Real.log 2 * B)
  set N₀ : ℕ := max 2 (Nat.ceil (M ^ 4))
  refine ⟨(1 / 6) * c₂ ^ (-(1 / 6 : ℝ)), by positivity, N₀, by omega, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set χ := bernoulliPMF (p n) (hp0 n hn1).le (by linarith [hp1 n hn1])
  have hcard_χ : supportCard χ = 2 := by
    have hgt : 1 < supportCard χ := by
      refine (one_lt_supportCard_iff _).mpr ⟨true, ?_, false, ?_, by decide⟩
      · rw [show χ = bernoulliPMF (p n) (hp0 n hn1).le (by linarith [hp1 n hn1]) from rfl,
          bernoulliPMF, mem_support_pmfOfWeights_iff]
        simp [hp0 n hn1]
      · rw [show χ = bernoulliPMF (p n) (hp0 n hn1).le (by linarith [hp1 n hn1]) from rfl,
          bernoulliPMF, mem_support_pmfOfWeights_iff]
        simp; linarith [hp1 n hn1]
    have hle : supportCard χ ≤ 2 := (supportCard_le_card χ).trans_eq Fintype.card_bool
    omega
  have hcard_n : 1 < supportCard (Cslib.Probability.PMF.iid χ n) := by
    rw [supportCard_iid, hcard_χ]
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hlb := quantum_speedup_lower_bound hcard_n
  rw [renyiEntropy_iid, renyiEntropy_iid, supportCard_iid, hcard_χ, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlb
  have hlpn := small_noise_lpn_entropy_ratio (hp0 n hn1) (hp1 n hn1)
  have hH12_lb : (1 / 2) * Real.logb 2 (Real.exp 1) * c₁ ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤
      (n : ℝ) * renyiEntropy (1 / 2) χ := by
    have hp_sq : c₁ ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (p n) ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) (hlow n hn1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow hc₁.le (by positivity), ← Real.rpow_mul hnR.le,
        show -(1 / 2 : ℝ) * (1 / 2) = -(1 / 4) by norm_num] at h1
      exact h1
    have hmul := mul_le_mul_of_nonneg_left hlpn.1 hnR.le
    have h34 : (n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) = (n : ℝ) ^ (3 / 4 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnR]; congr 1; norm_num
    calc (1 / 2) * Real.logb 2 (Real.exp 1) * c₁ ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)
        = (n : ℝ) * ((1 / 2) * Real.logb 2 (Real.exp 1) *
            (c₁ ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)))) := by rw [← h34]; ring
      _ ≤ (n : ℝ) * ((1 / 2) * Real.logb 2 (Real.exp 1) * (p n) ^ (1 / 2 : ℝ)) := by gcongr
      _ ≤ (n : ℝ) * renyiEntropy (1 / 2) χ := hmul
  have hlog_le : Real.logb 2 (1 + (n : ℝ)) ≤ (1 / 2) * ((n : ℝ) * renyiEntropy (1 / 2) χ) := by
    -- `log₂(1 + n) ≤ (2 / log 2) * √(1 + n) ≤ (4 / log 2) * √n ≤ B * n^{3/4}`.
    have h1n_le : 1 + (n : ℝ) ≤ 2 * (n : ℝ) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hsq1n : √(1 + (n : ℝ)) ≤ 2 * √(n : ℝ) := by
      have h1 : 1 + (n : ℝ) ≤ (2 * √(n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnR.le]; linarith
      exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
    have hlog1n : Real.logb 2 (1 + (n : ℝ)) ≤ (4 / Real.log 2) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.logb, ← Real.sqrt_eq_rpow]
      have hln : Real.log (1 + (n : ℝ)) = 2 * Real.log √(1 + (n : ℝ)) := by
        have hsq : 1 + (n : ℝ) = √(1 + (n : ℝ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        conv_lhs => rw [hsq]
        rw [Real.log_pow]; norm_num
      have hln_le : Real.log √(1 + (n : ℝ)) ≤ √(1 + (n : ℝ)) := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 1 + (n : ℝ)))]
      have hdiv := div_le_div_of_nonneg_right (by linarith : Real.log (1 + (n : ℝ)) ≤
        4 * √(n : ℝ)) hlog2_pos.le
      exact hdiv.trans_eq (by ring)
    have hM_le : M ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : M ^ 4 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hn)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hMnn : 0 ≤ M := by positivity
      rw [← Real.rpow_natCast M 4, ← Real.rpow_mul hMnn] at h2
      simpa using h2
    have h4n : (4 / Real.log 2) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ B * (n : ℝ) ^ (3 / 4 : ℝ) := by
      have hmul : 4 / Real.log 2 ≤ B * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have hMdef : 4 / Real.log 2 = B * M := by
          simp only [M]; field_simp
        rw [hMdef]
        exact mul_le_mul_of_nonneg_left hM_le hB_pos.le
      have h34 : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hnR]; congr 1; norm_num
      calc (4 / Real.log 2) * (n : ℝ) ^ (1 / 2 : ℝ)
          ≤ (B * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = B * (n : ℝ) ^ (3 / 4 : ℝ) := by rw [mul_assoc, h34]
    have hB_eq : B * (n : ℝ) ^ (3 / 4 : ℝ) =
        (1 / 2) * ((1 / 2) * Real.logb 2 (Real.exp 1) * c₁ ^ (1 / 2 : ℝ) *
          (n : ℝ) ^ (3 / 4 : ℝ)) := by simp only [B]; ring
    linarith
  have hH23_pos : 0 < renyiEntropy (2 / 3) χ :=
    renyiEntropy_pos_of_one_lt_supportCard (by omega : 1 < supportCard χ) (by norm_num)
  have hhalf_ratio : (1 / 2) * asymptoticQuantumSpeedup χ ≤
      2 * ((n : ℝ) * renyiEntropy (1 / 2) χ - Real.logb 2 (1 + (n : ℝ))) /
        ((n : ℝ) * renyiEntropy (2 / 3) χ) := by
    have hrew : (1 / 2) * asymptoticQuantumSpeedup χ =
        2 * ((1 / 2) * ((n : ℝ) * renyiEntropy (1 / 2) χ)) /
          ((n : ℝ) * renyiEntropy (2 / 3) χ) := by
      unfold asymptoticQuantumSpeedup
      have h1 : (n : ℝ) ≠ 0 := hnR.ne'
      have h2 : renyiEntropy (2 / 3) χ ≠ 0 := hH23_pos.ne'
      field_simp
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hp_inv : c₂ ^ (-(1 / 6 : ℝ)) * (n : ℝ) ^ (1 / 12 : ℝ) ≤ (p n) ^ (-(1 / 6 : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (hp0 n hn1) (hhigh n hn1)
      (by norm_num : -(1 / 6 : ℝ) ≤ 0)
    rw [Real.mul_rpow hc₂.le (by positivity), ← Real.rpow_mul hnR.le,
      show -(1 / 2 : ℝ) * -(1 / 6) = 1 / 12 by norm_num] at h1
    exact h1
  calc (1 / 6) * c₂ ^ (-(1 / 6 : ℝ)) * (n : ℝ) ^ (1 / 12 : ℝ)
      = (1 / 2) * ((1 / 3) * (c₂ ^ (-(1 / 6 : ℝ)) * (n : ℝ) ^ (1 / 12 : ℝ))) := by ring
    _ ≤ (1 / 2) * ((1 / 3) * (p n) ^ (-(1 / 6 : ℝ))) := by gcongr
    _ ≤ (1 / 2) * asymptoticQuantumSpeedup χ := by linarith [hlpn.2.2]
    _ ≤ _ := hhalf_ratio
    _ ≤ quantumSpeedup (Cslib.Probability.PMF.iid χ n) := hlb

/-- Helper for verifying rational lower bounds `q < 4 * log a / (3 * log b)` via integer powers:
if `a ^ (4 * d) > b ^ (3 * n)` with `a > 1`, `b > 1`, `d > 0`,
  then `n / d < 4 log a / (3 log b)`. -/
private theorem rat_lt_four_div_three_log_ratio {a b : ℝ} (_ha : 1 < a) (hb : 1 < b)
    {num den : ℕ} (hden : 0 < den) (hpow : b ^ (3 * num) < a ^ (4 * den)) :
    (num : ℝ) / den < 4 * Real.log a / (3 * Real.log b) := by
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hdenR : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  rw [div_lt_div_iff₀ hdenR (by positivity)]
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Concrete numerical bound (`main.tex:1030`): for `Ber(0.1)`, the asymptotic quantum speed-up
satisfies `s > 2.27`. -/
theorem bernoulli_point_one_speedup_gt :
    (2.27 : ℝ) < asymptoticQuantumSpeedup (bernoulliPMF (1 / 10) (by norm_num) (by norm_num)) := by
  have hsupp : supportFinset (bernoulliPMF (1 / 10) (by norm_num) (by norm_num)) = Finset.univ := by
    ext b
    simp only [mem_supportFinset, bernoulliPMF, mem_support_pmfOfWeights_iff, Finset.mem_univ,
      iff_true]
    cases b <;> norm_num
  rw [asymptoticQuantumSpeedup_eq_log_ratio, hsupp, Fintype.sum_bool]
  simp only [bernoulliPMF, pmfOfWeights_toReal, Fintype.sum_bool, ite_true, Bool.false_eq_true,
    ite_false]
  norm_num only
  set a : ℝ := (1 / 10 : ℝ) ^ (1 / 2 : ℝ) + (9 / 10 : ℝ) ^ (1 / 2 : ℝ)
  set b : ℝ := (1 / 10 : ℝ) ^ (2 / 3 : ℝ) + (9 / 10 : ℝ) ^ (2 / 3 : ℝ)
  have ha_sq : a ^ 2 = 8 / 5 := by
    have h1 : (9 / 10 : ℝ) ^ (1 / 2 : ℝ) = 3 * (1 / 10 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        show (9 / 10 : ℝ) = 3 ^ 2 * (1 / 10) by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have ha_eq : a = 4 * √(1 / 10 : ℝ) := by
      simp only [a, h1, ← Real.sqrt_eq_rpow]; ring
    rw [ha_eq, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ha_gt1 : 1 < a := by
    have hpos : 0 ≤ a := by positivity
    nlinarith
  have hb_gt1 : 1 < b := by
    have h1 : (1 / 10 : ℝ) < (1 / 10 : ℝ) ^ (2 / 3 : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 10)
        (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)
    have h2 : (9 / 10 : ℝ) < (9 / 10 : ℝ) ^ (2 / 3 : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 9 / 10)
        (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)
    linarith
  have hb_le : b ≤ 53268 / 46415 := by
    have h81 : (81 : ℝ) ^ (1 / 3 : ℝ) ≤ 43268 / 10000 := by
      have h := Real.rpow_le_rpow (by norm_num) (by norm_num : (81 : ℝ) ≤ (43268 / 10000) ^ 3)
        (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)] at h
      simpa using h
    have h100 : (46415 / 10000 : ℝ) ≤ (100 : ℝ) ^ (1 / 3 : ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num) (by norm_num : (46415 / 10000 : ℝ) ^ 3 ≤ 100)
        (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)] at h
      simpa using h
    have hb_eq : b = (1 + (81 : ℝ) ^ (1 / 3 : ℝ)) / (100 : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : (1 / 10 : ℝ) ^ (2 / 3 : ℝ) = 1 / (100 : ℝ) ^ (1 / 3 : ℝ) := by
        rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow,
          show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      have h2 : (9 / 10 : ℝ) ^ (2 / 3 : ℝ) = (81 : ℝ) ^ (1 / 3 : ℝ) / (100 : ℝ) ^ (1 / 3 : ℝ) := by
        rw [Real.div_rpow (by norm_num) (by norm_num),
          show (81 : ℝ) = (9 : ℝ) ^ (2 : ℕ) by norm_num,
          show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast _ 2,
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        norm_num
      simp only [b, h1, h2, ← add_div]
    rw [hb_eq]
    calc (1 + (81 : ℝ) ^ (1 / 3 : ℝ)) / (100 : ℝ) ^ (1 / 3 : ℝ)
        ≤ (1 + 43268 / 10000) / (46415 / 10000) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) h100
      _ = 53268 / 46415 := by norm_num
  have hlogb_le : Real.log b ≤ Real.log (53268 / 46415) := Real.log_le_log (by linarith) hb_le
  have hpow : (53268 / 46415 : ℝ) ^ (3 * 25) < a ^ (4 * 11) := by
    have ha44 : a ^ (4 * 11) = (8 / 5 : ℝ) ^ 22 := by
      rw [show 4 * 11 = 2 * 22 by norm_num, pow_mul, ha_sq]
    rw [ha44]
    norm_num
  have h25 := rat_lt_four_div_three_log_ratio ha_gt1 (by norm_num : (1 : ℝ) < 53268 / 46415)
    (by norm_num : 0 < 11) hpow
  have hstep : 4 * Real.log a / (3 * Real.log (53268 / 46415)) ≤
      4 * Real.log a / (3 * Real.log b) :=
    div_le_div_of_nonneg_left (by positivity [Real.log_pos ha_gt1])
      (by positivity [Real.log_pos hb_gt1]) (by linarith)
  have h227 : (227 / 100 : ℝ) < (25 : ℕ) / (11 : ℕ) := by norm_num
  have hgoal : (227 / 100 : ℝ) < 4 * Real.log a / (3 * Real.log b) := by linarith
  exact hgoal

/-! ### 2. Ternary distribution `T(p)` -/

/-- Ternary distribution `T(p)` on `Fin 3` (`0 ↦ 1 - p`, `1, 2 ↦ p / 2`, representing
`{0, 1, -1}`, `main.tex:1055-1059`). -/
noncomputable def ternaryPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 3) :=
  pmfOfWeights (fun i : Fin 3 => if i = 0 then 1 - p else p / 2)
    (fun i => by fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring_nf; norm_num)

/-- `T(p)` (`0 < p ≤ 1`) is uniform on its support iff `p = 2 / 3` or `p = 1`
(`main.tex:1069`). -/
theorem isUniformOnSupport_ternary_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsUniformOnSupport (ternaryPMF p hp0.le hp1) ↔ p = 2 / 3 ∨ p = 1 := by
  rw [isUniformOnSupport_iff_toReal]
  have hsum : ∑ i : Fin 3, (if i = 0 then 1 - p else p / 2) = 1 := by
    simp [Fin.sum_univ_three]; ring
  constructor
  · intro hu
    rcases eq_or_lt_of_le hp1 with rfl | hp_lt
    · exact Or.inr rfl
    · left
      have h0 : (0 : Fin 3) ∈ (ternaryPMF p hp0.le hp1).support := by
        rw [ternaryPMF, mem_support_pmfOfWeights_iff]; simp; linarith
      have h1 : (1 : Fin 3) ∈ (ternaryPMF p hp0.le hp1).support := by
        rw [ternaryPMF, mem_support_pmfOfWeights_iff]; simp; linarith
      have heq := hu 0 h0 1 h1
      simp only [ternaryPMF, pmfOfWeights_toReal, hsum, div_one, ite_true] at heq
      norm_num at heq
      linarith
  · rintro (rfl | rfl) x hx y hy
    · fin_cases x <;> fin_cases y <;>
        simp [ternaryPMF, pmfOfWeights_toReal, Fin.sum_univ_three] <;> norm_num
    · simp only [ternaryPMF, mem_support_pmfOfWeights_iff] at hx hy
      fin_cases x <;> fin_cases y <;> simp at hx hy ⊢ <;>
        simp [ternaryPMF, pmfOfWeights_toReal, Fin.sum_univ_three]

/-- For every `0 < p < 1` with `p ≠ 2 / 3`, `T(p)` achieves super-quadratic quantum speed-up
(`main.tex:1069`). -/
theorem ternary_superquadratic {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hne : p ≠ 2 / 3) :
    2 < asymptoticQuantumSpeedup (ternaryPMF p hp0.le hp1.le) ∧
      ∃ η > 0, ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
        2 + η ≤ quantumSpeedup (Cslib.Probability.PMF.iid (ternaryPMF p hp0.le hp1.le) n) := by
  have hnu : ¬ IsUniformOnSupport (ternaryPMF p hp0.le hp1.le) := by
    rw [isUniformOnSupport_ternary_iff hp0 hp1.le]
    rintro (rfl | rfl)
    · exact hne rfl
    · exact hp1.ne rfl
  exact ⟨two_lt_asymptoticQuantumSpeedup hnu, quantum_speedup_superquadratic_eventually hnu⟩

/-- As `p → 0⁺`, the quantum speed-up of `T(p)` grows without bound (`main.tex:1069`). -/
theorem ternary_speedup_unbounded (M : ℝ) :
    ∃ p : ℝ, ∃ hp0 : 0 < p, ∃ hp1 : p < 1,
      M ≤ asymptoticQuantumSpeedup (ternaryPMF p hp0.le hp1.le) := by
  set B : ℝ := max M 1
  set p : ℝ := min (1 / 8) ((√(1 / 2 : ℝ) / (9 * B)) ^ 6)
  have hp0 : 0 < p := lt_min (by norm_num) (by positivity)
  have hp1 : p < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨p, hp0, hp1, ?_⟩
  have hsum : ∑ i : Fin 3, (if i = 0 then 1 - p else p / 2) = 1 := by
    simp [Fin.sum_univ_three]; ring
  have hq : 1 - (ternaryPMF p hp0.le hp1.le 0).toReal = p := by
    simp [ternaryPMF, pmfOfWeights_toReal, hsum]
  have hp1_val : (ternaryPMF p hp0.le hp1.le 1).toReal = p / 2 := by
    simp [ternaryPMF, pmfOfWeights_toReal, hsum]
  have hdom := asymptoticQuantumSpeedup_ge_of_dominant_mass (ternaryPMF p hp0.le hp1.le)
    (x₀ := 0) (x₁ := 1) (by decide) (c := 1 / 2) (by norm_num) (by norm_num)
    (by linarith) (by rw [hq]; exact (min_le_left _ _).trans (by norm_num))
    (by rw [hq, hp1_val]; linarith)
  rw [hq, Fintype.card_fin] at hdom
  have hbase : (√(1 / 2 : ℝ) / (9 * B)) ^ 6 ≥ p := min_le_right _ _
  have hinv : (9 * B) / √(1 / 2 : ℝ) ≤ p ^ (-(1 / 6 : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hp0 hbase (by norm_num : -(1 / 6 : ℝ) ≤ 0)
    have hpos_b : 0 < √(1 / 2 : ℝ) / (9 * B) := by positivity
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hpos_b.le] at h1
    have hexp : ((6 : ℕ) : ℝ) * -(1 / 6 : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, inv_div] at h1
    exact h1
  have hB_le : B ≤ (√(1 / 2 : ℝ) / (3 * (3 : ℕ))) * p ^ (-(1 / 6 : ℝ)) := by
    calc B = (√(1 / 2 : ℝ) / 9) * ((9 * B) / √(1 / 2 : ℝ)) := by field_simp
      _ ≤ (√(1 / 2 : ℝ) / 9) * p ^ (-(1 / 6 : ℝ)) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (√(1 / 2 : ℝ) / (3 * (3 : ℕ))) * p ^ (-(1 / 6 : ℝ)) := by norm_num
  exact (le_max_left M 1).trans (hB_le.trans hdom)

/-! ### 3. Discrete Gaussian distribution `D_{S, σ}` -/

/-- Discrete Gaussian distribution `D_{S, σ}` on a nonempty finite set `S ⊆ ℤ` with parameter
`σ > 0`: `Pr[X = i] ∝ exp(-i² / (2 σ²))` (`main.tex:1074-1077`). -/
noncomputable def discreteGaussianPMF (S : Finset ℤ) (hS : S.Nonempty) (σ : ℝ) (_hσ : 0 < σ) :
    PMF {i : ℤ // i ∈ S} :=
  pmfOfWeights (fun i : {i : ℤ // i ∈ S} => Real.exp (-((i.1 : ℝ) ^ 2) / (2 * σ ^ 2)))
    (fun _ => (Real.exp_pos _).le)
    (Finset.sum_pos (fun _ _ => Real.exp_pos _)
      (let ⟨i₀, hi₀⟩ := hS; ⟨⟨i₀, hi₀⟩, Finset.mem_univ _⟩))

/-- Whenever `S` contains two elements of distinct squared norms (e.g. `{-100, …, 100}`),
`D_{S, σ}` is non-uniform and achieves super-quadratic quantum speed-up (`main.tex:1091`). -/
theorem discreteGaussian_superquadratic {S : Finset ℤ} (hS : S.Nonempty) {σ : ℝ} (hσ : 0 < σ)
    {i j : ℤ} (hi : i ∈ S) (hj : j ∈ S) (hne : i ^ 2 ≠ j ^ 2) :
    2 < asymptoticQuantumSpeedup (discreteGaussianPMF S hS σ hσ) := by
  apply two_lt_asymptoticQuantumSpeedup
  refine not_isUniformOnSupport_pmfOfWeights _ _ (x := ⟨i, hi⟩) (y := ⟨j, hj⟩)
    (Real.exp_pos _) (Real.exp_pos _) ?_
  intro heq
  have harg := Real.exp_injective heq
  have hden : (2 * σ ^ 2 : ℝ) ≠ 0 := by positivity
  have hsq : (i : ℝ) ^ 2 = (j : ℝ) ^ 2 := by
    have := (div_left_inj₀ hden).mp harg
    linarith
  exact hne (by exact_mod_cast hsq)

private theorem tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- As `σ → ∞`, the discrete Gaussian approaches the uniform distribution on `S` and its
asymptotic quantum speed-up converges to `2` (`main.tex:1091`). -/
theorem discreteGaussian_tendsto_two_atTop {S : Finset ℤ} (hS : S.Nonempty) (hcard : 1 < S.card) :
    Tendsto (fun σ : ℝ => if h : 0 < σ then
        asymptoticQuantumSpeedup (discreteGaussianPMF S hS σ h) else 2)
      atTop (𝓝 2) := by
  have hS_pos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hlog_pos : 0 < Real.log (S.card : ℝ) := Real.log_pos (by exact_mod_cast hcard)
  have hw_lim : ∀ i : {i : ℤ // i ∈ S},
      Tendsto (fun σ : ℝ => Real.exp (-((i.1 : ℝ) ^ 2) / (2 * σ ^ 2))) atTop (𝓝 1) := by
    intro i
    have hdiv : Tendsto (fun σ : ℝ => -((i.1 : ℝ) ^ 2) / (2 * σ ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hdiv
  have hZ_lim : Tendsto (fun σ : ℝ => ∑ i : {i : ℤ // i ∈ S},
      Real.exp (-((i.1 : ℝ) ^ 2) / (2 * σ ^ 2))) atTop (𝓝 (S.card : ℝ)) := by
    have hsum := tendsto_sum_finset (Finset.univ : Finset {i : ℤ // i ∈ S}) fun i _ => hw_lim i
    simpa [Fintype.card_coe] using hsum
  have hsum_rpow_lim : ∀ α : ℝ,
      Tendsto (fun σ : ℝ => ∑ i : {i : ℤ // i ∈ S},
        (Real.exp (-((i.1 : ℝ) ^ 2) / (2 * σ ^ 2)) /
          ∑ j : {j : ℤ // j ∈ S}, Real.exp (-((j.1 : ℝ) ^ 2) / (2 * σ ^ 2))) ^ α)
        atTop (𝓝 ((S.card : ℝ) * ((S.card : ℝ)⁻¹) ^ α)) := by
    intro α
    have hterm : ∀ i : {i : ℤ // i ∈ S},
        Tendsto (fun σ : ℝ => (Real.exp (-((i.1 : ℝ) ^ 2) / (2 * σ ^ 2)) /
          ∑ j : {j : ℤ // j ∈ S}, Real.exp (-((j.1 : ℝ) ^ 2) / (2 * σ ^ 2))) ^ α)
          atTop (𝓝 (((S.card : ℝ)⁻¹) ^ α)) := fun i => by
      have hdiv := (hw_lim i).div hZ_lim hS_pos.ne'
      rw [one_div] at hdiv
      exact (Real.continuousAt_rpow_const _ _ (Or.inl (inv_pos.mpr hS_pos).ne')).tendsto.comp hdiv
    have hsum := tendsto_sum_finset (Finset.univ : Finset {i : ℤ // i ∈ S}) fun i _ => hterm i
    simpa [Fintype.card_coe] using hsum
  have hlog_val : ∀ α : ℝ, Real.log ((S.card : ℝ) * ((S.card : ℝ)⁻¹) ^ α) =
      (1 - α) * Real.log (S.card : ℝ) := fun α => by
    rw [Real.log_mul hS_pos.ne' (Real.rpow_pos_of_pos (inv_pos.mpr hS_pos) α).ne',
      Real.log_rpow (inv_pos.mpr hS_pos), Real.log_inv]
    ring
  have hL12 : Tendsto (fun σ : ℝ => Real.log (∑ i : {i : ℤ // i ∈ S},
      (Real.exp (-((i.1 : ℝ) ^ 2) / (2 * σ ^ 2)) /
        ∑ j : {j : ℤ // j ∈ S}, Real.exp (-((j.1 : ℝ) ^ 2) / (2 * σ ^ 2))) ^ (1 / 2 : ℝ)))
      atTop (𝓝 ((1 / 2 : ℝ) * Real.log (S.card : ℝ))) := by
    have hpos : (S.card : ℝ) * ((S.card : ℝ)⁻¹) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
    have h := (Real.continuousAt_log hpos).tendsto.comp (hsum_rpow_lim (1 / 2))
    rw [hlog_val (1 / 2), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    exact h
  have hL23 : Tendsto (fun σ : ℝ => Real.log (∑ i : {i : ℤ // i ∈ S},
      (Real.exp (-((i.1 : ℝ) ^ 2) / (2 * σ ^ 2)) /
        ∑ j : {j : ℤ // j ∈ S}, Real.exp (-((j.1 : ℝ) ^ 2) / (2 * σ ^ 2))) ^ (2 / 3 : ℝ)))
      atTop (𝓝 ((1 / 3 : ℝ) * Real.log (S.card : ℝ))) := by
    have hpos : (S.card : ℝ) * ((S.card : ℝ)⁻¹) ^ (2 / 3 : ℝ) ≠ 0 := by positivity
    have h := (Real.continuousAt_log hpos).tendsto.comp (hsum_rpow_lim (2 / 3))
    rw [hlog_val (2 / 3), show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] at h
    exact h
  have hratio : Tendsto (fun σ : ℝ =>
      4 * Real.log (∑ i : {i : ℤ // i ∈ S},
        (Real.exp (-((i.1 : ℝ) ^ 2) / (2 * σ ^ 2)) /
          ∑ j : {j : ℤ // j ∈ S}, Real.exp (-((j.1 : ℝ) ^ 2) / (2 * σ ^ 2))) ^ (1 / 2 : ℝ)) /
      (3 * Real.log (∑ i : {i : ℤ // i ∈ S},
        (Real.exp (-((i.1 : ℝ) ^ 2) / (2 * σ ^ 2)) /
          ∑ j : {j : ℤ // j ∈ S}, Real.exp (-((j.1 : ℝ) ^ 2) / (2 * σ ^ 2))) ^ (2 / 3 : ℝ))))
      atTop (𝓝 2) := by
    have h := (hL12.const_mul 4).div (hL23.const_mul 3) (by positivity)
    have hval : 4 * ((1 / 2 : ℝ) * Real.log (S.card : ℝ)) /
        (3 * ((1 / 3 : ℝ) * Real.log (S.card : ℝ))) = 2 := by
      have : Real.log (S.card : ℝ) ≠ 0 := hlog_pos.ne'
      field_simp; ring
    rwa [hval] at h
  refine hratio.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with σ hσ
  simp only [hσ, ↓reduceDIte]
  rw [asymptoticQuantumSpeedup_eq_log_ratio]
  have hsupp : supportFinset (discreteGaussianPMF S hS σ hσ) = Finset.univ := by
    ext i
    simp only [mem_supportFinset, discreteGaussianPMF, mem_support_pmfOfWeights_iff,
      Finset.mem_univ, iff_true]
    exact Real.exp_pos _
  rw [hsupp]
  simp only [discreteGaussianPMF, pmfOfWeights_toReal]

/-- As `σ → 0⁺`, whenever `0 ∈ S` and `S` contains a nonzero integer, the quantum speed-up of
`D_{S, σ}` becomes arbitrarily large (`main.tex:1091`). -/
theorem discreteGaussian_unbounded_at_zero {S : Finset ℤ} (hS0 : (0 : ℤ) ∈ S)
    (hSne : ∃ i ∈ S, i ≠ 0) (M : ℝ) :
    ∃ σ : ℝ, ∃ hσ : 0 < σ,
      M ≤ asymptoticQuantumSpeedup (discreteGaussianPMF S ⟨0, hS0⟩ σ hσ) := by
  classical
  set S' := S.erase 0
  have hS'_ne : S'.Nonempty := by
    obtain ⟨i, hi, hne⟩ := hSne
    exact ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩
  -- Pick `i₁ ∈ S \ {0}` minimizing `i²`.
  obtain ⟨i₁, hi₁_mem, hi₁_min⟩ := Finset.exists_min_image S' (fun i => i ^ 2) hS'_ne
  have hi₁_S : i₁ ∈ S := (Finset.mem_erase.mp hi₁_mem).2
  have hi₁_ne : i₁ ≠ 0 := (Finset.mem_erase.mp hi₁_mem).1
  have hd_pos : (0 : ℝ) < (i₁ : ℝ) ^ 2 := by
    have : (0 : ℤ) < i₁ ^ 2 := sq_pos_of_ne_zero hi₁_ne
    exact_mod_cast this
  have hS_pos : (0 : ℝ) < S.card := by
    have : 0 < S.card := Finset.Nonempty.card_pos ⟨0, hS0⟩
    exact_mod_cast this
  set c : ℝ := (S.card : ℝ)⁻¹
  have hc0 : 0 < c := inv_pos.mpr hS_pos
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Finset.Nonempty.card_pos ⟨0, hS0⟩)
  set B : ℝ := max M 1
  set target : ℝ := min (c / 4) ((√c / (3 * (S.card : ℝ) * B)) ^ 6)
  have htarget_pos : 0 < target := lt_min (by positivity) (by positivity)
  -- Choose `σ > 0` small enough that `(S.card : ℝ) * exp(-i₁² / (2 σ²)) ≤ target`.
  set t : ℝ := max 1 (Real.log ((S.card : ℝ) / target))
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set σ : ℝ := √((i₁ : ℝ) ^ 2 / (2 * t))
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨σ, hσ, ?_⟩
  have hσsq : 2 * σ ^ 2 = (i₁ : ℝ) ^ 2 / t := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  have hexp_eq : Real.exp (-((i₁ : ℝ) ^ 2) / (2 * σ ^ 2)) = Real.exp (-t) := by
    rw [hσsq]; congr 1; field_simp
  have hexp_le : (S.card : ℝ) * Real.exp (-t) ≤ target := by
    have hlog_le : Real.log ((S.card : ℝ) / target) ≤ t := le_max_right _ _
    have h1 := Real.exp_le_exp.mpr (neg_le_neg hlog_le)
    rw [Real.exp_neg (Real.log _), Real.exp_log (div_pos hS_pos htarget_pos), inv_div] at h1
    calc (S.card : ℝ) * Real.exp (-t) ≤ (S.card : ℝ) * (target / (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hS_pos.le
      _ = target := mul_div_cancel₀ target hS_pos.ne'
  set p := discreteGaussianPMF S ⟨0, hS0⟩ σ hσ
  set Z : ℝ := ∑ j : {j : ℤ // j ∈ S}, Real.exp (-((j.1 : ℝ) ^ 2) / (2 * σ ^ 2))
  have hZ_pos : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hS0⟩, Finset.mem_univ _⟩
  let x₀ : {j : ℤ // j ∈ S} := ⟨0, hS0⟩
  let x₁ : {j : ℤ // j ∈ S} := ⟨i₁, hi₁_S⟩
  have hxne : x₀ ≠ x₁ := fun h => hi₁_ne (congrArg Subtype.val h).symm
  have hw₀ : Real.exp (-((x₀.1 : ℝ) ^ 2) / (2 * σ ^ 2)) = 1 := by simp [x₀]
  have hZ_split : Z = 1 + ∑ j ∈ Finset.univ.erase x₀,
      Real.exp (-((j.1 : ℝ) ^ 2) / (2 * σ ^ 2)) := by
    simp only [Z]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hw₀]
  set R : ℝ := ∑ j ∈ Finset.univ.erase x₀, Real.exp (-((j.1 : ℝ) ^ 2) / (2 * σ ^ 2))
  have hR_pos : 0 < R := by
    have hx₁_er : x₁ ∈ Finset.univ.erase x₀ := Finset.mem_erase.mpr ⟨hxne.symm, Finset.mem_univ _⟩
    exact Finset.sum_pos' (fun _ _ => (Real.exp_pos _).le) ⟨x₁, hx₁_er, Real.exp_pos _⟩
  have hR_le : R ≤ (S.card : ℝ) * Real.exp (-t) := by
    have hpt : ∀ j ∈ Finset.univ.erase x₀,
        Real.exp (-((j.1 : ℝ) ^ 2) / (2 * σ ^ 2)) ≤ Real.exp (-t) := fun j hj => by
      have hj_ne : j.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hj).1 (Subtype.ext h0)
      have hj_S' : j.1 ∈ S' := Finset.mem_erase.mpr ⟨hj_ne, j.2⟩
      have hmin : (i₁ : ℝ) ^ 2 ≤ (j.1 : ℝ) ^ 2 := by exact_mod_cast hi₁_min j.1 hj_S'
      rw [← hexp_eq]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))
    calc R ≤ ∑ _j ∈ Finset.univ.erase x₀, Real.exp (-t) := Finset.sum_le_sum hpt
      _ = ((Finset.univ.erase x₀).card : ℝ) * Real.exp (-t) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * Real.exp (-t) := by
          have hle : (Finset.univ.erase x₀).card ≤ S.card :=
            (Finset.card_le_univ _).trans_eq (Fintype.card_coe S)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Real.exp_pos _).le
  have hq_eq : 1 - (p x₀).toReal = R / Z := by
    simp only [p, discreteGaussianPMF]
    rw [pmfOfWeights_toReal, hw₀]
    change 1 - 1 / Z = R / Z
    rw [hZ_split]
    have hZne : (1 + R) ≠ 0 := by linarith
    field_simp; ring
  have hq_pos : 0 < 1 - (p x₀).toReal := by rw [hq_eq]; exact div_pos hR_pos hZ_pos
  have hq_le_target : 1 - (p x₀).toReal ≤ target := by
    rw [hq_eq]
    have hZ1 : 1 ≤ Z := by linarith [hZ_split]
    exact (div_le_self hR_pos.le hZ1).trans (hR_le.trans hexp_le)
  have hx₁_ge : c * (1 - (p x₀).toReal) ≤ (p x₁).toReal := by
    rw [hq_eq]
    simp only [p, discreteGaussianPMF]
    rw [pmfOfWeights_toReal]
    have h1 : c * R ≤ Real.exp (-t) := by
      simp only [c]
      rw [inv_mul_le_iff₀ hS_pos]
      exact hR_le
    rw [← hexp_eq] at h1
    change c * (R / Z) ≤ Real.exp (-((x₁.1 : ℝ) ^ 2) / (2 * σ ^ 2)) / Z
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hZ_pos.le
  have hdom := asymptoticQuantumSpeedup_ge_of_dominant_mass p hxne hc0 hc1 hq_pos
    (hq_le_target.trans (min_le_left _ _)) hx₁_ge
  rw [Fintype.card_coe] at hdom
  have hq_le_pow : 1 - (p x₀).toReal ≤ (√c / (3 * (S.card : ℝ) * B)) ^ 6 :=
    hq_le_target.trans (min_le_right _ _)
  have hinv : (3 * (S.card : ℝ) * B) / √c ≤ (1 - (p x₀).toReal) ^ (-(1 / 6 : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hq_pos hq_le_pow (by norm_num : -(1 / 6 : ℝ) ≤ 0)
    have hpos_b : 0 < √c / (3 * (S.card : ℝ) * B) := by positivity
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hpos_b.le] at h1
    have hexp : ((6 : ℕ) : ℝ) * -(1 / 6 : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, inv_div] at h1
    exact h1
  have hB_le : B ≤ (√c / (3 * (S.card : ℝ))) * (1 - (p x₀).toReal) ^ (-(1 / 6 : ℝ)) := by
    calc B = (√c / (3 * (S.card : ℝ))) * ((3 * (S.card : ℝ) * B) / √c) := by field_simp
      _ ≤ (√c / (3 * (S.card : ℝ))) * (1 - (p x₀).toReal) ^ (-(1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
  exact (le_max_left M 1).trans (hB_le.trans hdom)

/-! ### 4. Binomial distribution `Bin(m, 1/2)` and Kyber bounds -/

/-- Binomial distribution `Bin(m, 1/2)` on `Fin (m + 1)`:
`Pr[X = i] = Nat.choose m i / 2 ^ m` (`main.tex:1093-1096`). -/
noncomputable def binomialHalfPMF (m : ℕ) : PMF (Fin (m + 1)) :=
  pmfOfWeights (fun i : Fin (m + 1) => (Nat.choose m i.val : ℝ) / (2 : ℝ) ^ m)
    (fun i => by positivity)
    (by
      rw [← Finset.sum_div]
      have hsum : ∑ i : Fin (m + 1), (Nat.choose m i.val : ℝ) = (2 : ℝ) ^ m := by
        rw [Fin.sum_univ_eq_sum_range (fun k => (Nat.choose m k : ℝ))]
        exact_mod_cast Nat.sum_range_choose m
      rw [hsum, div_self (by positivity)]
      norm_num)

/-- For every `m ≥ 2`, `Bin(m, 1/2)` is non-uniform and achieves asymptotic super-quadratic
quantum speed-up (`main.tex:1109`). -/
theorem binomialHalf_superquadratic {m : ℕ} (hm : 2 ≤ m) :
    2 < asymptoticQuantumSpeedup (binomialHalfPMF m) ∧
      ∃ η > 0, ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
        2 + η ≤ quantumSpeedup (Cslib.Probability.PMF.iid (binomialHalfPMF m) n) := by
  have hnu : ¬ IsUniformOnSupport (binomialHalfPMF m) := by
    apply not_isUniformOnSupport_pmfOfWeights
      (x := ⟨0, by omega⟩) (y := ⟨1, by omega⟩)
    · simp
    · simp only [Nat.choose_one_right]; positivity
    · simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
      intro h
      have h1 : (1 : ℝ) = m := (div_left_inj₀ (by positivity : (2 : ℝ) ^ m ≠ 0)).mp h
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
  exact ⟨two_lt_asymptoticQuantumSpeedup hnu, quantum_speedup_superquadratic_eventually hnu⟩

/-- Concrete Kyber bound (`main.tex:1106-1107`): `Bin(4, 1/2)` achieves `s > 2.04`. -/
theorem binomial_four_speedup_gt :
    (2.04 : ℝ) < asymptoticQuantumSpeedup (binomialHalfPMF 4) := by
  have hsupp : supportFinset (binomialHalfPMF 4) = Finset.univ := by
    ext i
    simp only [mem_supportFinset, binomialHalfPMF, mem_support_pmfOfWeights_iff, Finset.mem_univ,
      iff_true]
    have hc : 0 < Nat.choose 4 i.val := Nat.choose_pos (by omega)
    positivity
  have hZ : ∑ j : Fin 5, (Nat.choose 4 j.val : ℝ) / (2 : ℝ) ^ 4 = 1 := by
    rw [Fin.sum_univ_five]; norm_num [Nat.choose]
  rw [asymptoticQuantumSpeedup_eq_log_ratio, hsupp]
  simp only [binomialHalfPMF, pmfOfWeights_toReal, hZ, div_one]
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.choose]
  set a : ℝ := 3 / 4 + (3 / 8 : ℝ) ^ (1 / 2 : ℝ) + 1 / 2 + 1 / 4
  set b : ℝ := (1 / 16 : ℝ) ^ (2 / 3 : ℝ) + (1 / 4 : ℝ) ^ (2 / 3 : ℝ) +
    (3 / 8 : ℝ) ^ (2 / 3 : ℝ) + (1 / 4 : ℝ) ^ (2 / 3 : ℝ) + (1 / 16 : ℝ) ^ (2 / 3 : ℝ)
  have ha_ge : (8449 / 4000 : ℝ) ≤ a := by
    have h3 : (2449 / 4000 : ℝ) ≤ (3 / 8 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    simp only [a]
    linarith
  have hb_gt1 : 1 < b := by
    have hlt : ∀ x : ℝ, 0 < x → x < 1 → x < x ^ (2 / 3 : ℝ) := fun x hx0 hx1 => by
      simpa [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_gt hx0 hx1 (by norm_num : (2 / 3 : ℝ) < 1)
    have h1 := hlt (1 / 16) (by norm_num) (by norm_num)
    have h2 := hlt (1 / 4) (by norm_num) (by norm_num)
    have h3 := hlt (3 / 8) (by norm_num) (by norm_num)
    simp only [b]; linarith
  have hb_le : b ≤ 10342 / 6349 := by
    have h1 : (1 / 16 : ℝ) ^ (2 / 3 : ℝ) ≤ 1000 / 6349 := by
      have h := Real.rpow_le_rpow (by norm_num)
        (by norm_num : (1 / 256 : ℝ) ≤ (1000 / 6349 : ℝ) ^ 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num),
        show (1 / 256 : ℝ) = (1 / 16 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by norm_num),
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
        show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 by norm_num] at h
      exact h
    have h2 : (1 / 4 : ℝ) ^ (2 / 3 : ℝ) ≤ 2520 / 6349 := by
      have h := Real.rpow_le_rpow (by norm_num)
        (by norm_num : (1 / 16 : ℝ) ≤ (2520 / 6349 : ℝ) ^ 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num),
        show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by norm_num),
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
        show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 by norm_num] at h
      exact h
    have h3 : (3 / 8 : ℝ) ^ (2 / 3 : ℝ) ≤ 3302 / 6349 := by
      have h := Real.rpow_le_rpow (by norm_num)
        (by norm_num : (9 / 64 : ℝ) ≤ (3302 / 6349 : ℝ) ^ 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num),
        show (9 / 64 : ℝ) = (3 / 8 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by norm_num),
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
        show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 by norm_num] at h
      exact h
    simp only [b]
    linarith
  have hpow : (10342 / 6349 : ℝ) ^ (3 * 51) < (8449 / 4000 : ℝ) ^ (4 * 25) := by norm_num
  have hrat := rat_lt_four_div_three_log_ratio (by norm_num : (1 : ℝ) < 8449 / 4000)
    (by norm_num : (1 : ℝ) < 10342 / 6349) (by norm_num : 0 < 25) hpow
  have hloga : Real.log (8449 / 4000) ≤ Real.log a := Real.log_le_log (by norm_num) ha_ge
  have hlogb : Real.log b ≤ Real.log (10342 / 6349) := Real.log_le_log (by linarith) hb_le
  have hstep : 4 * Real.log (8449 / 4000) / (3 * Real.log (10342 / 6349)) ≤
      4 * Real.log a / (3 * Real.log b) := by
    calc 4 * Real.log (8449 / 4000) / (3 * Real.log (10342 / 6349))
        ≤ 4 * Real.log a / (3 * Real.log (10342 / 6349)) :=
          div_le_div_of_nonneg_right (by linarith)
            (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 10342 / 6349)])
      _ ≤ 4 * Real.log a / (3 * Real.log b) :=
          div_le_div_of_nonneg_left
            (by positivity [Real.log_pos (by linarith : 1 < a)])
            (by positivity [Real.log_pos hb_gt1]) (by linarith)
  have h204 : (51 / 25 : ℝ) = (51 : ℕ) / (25 : ℕ) := by norm_num
  have hgoal : (51 / 25 : ℝ) < 4 * Real.log a / (3 * Real.log b) := by linarith
  exact hgoal

/-- Concrete Kyber bound (`main.tex:1106-1107`): `Bin(6, 1/2)` achieves `s > 2.05`. -/
theorem binomial_six_speedup_gt :
    (2.05 : ℝ) < asymptoticQuantumSpeedup (binomialHalfPMF 6) := by
  have hsupp : supportFinset (binomialHalfPMF 6) = Finset.univ := by
    ext i
    simp only [mem_supportFinset, binomialHalfPMF, mem_support_pmfOfWeights_iff, Finset.mem_univ,
      iff_true]
    have hc : 0 < Nat.choose 6 i.val := Nat.choose_pos (by omega)
    positivity
  have hZ : ∑ j : Fin 7, (Nat.choose 6 j.val : ℝ) / (2 : ℝ) ^ 6 = 1 := by
    rw [Fin.sum_univ_seven]; norm_num [Nat.choose]
  rw [asymptoticQuantumSpeedup_eq_log_ratio, hsupp]
  simp only [binomialHalfPMF, pmfOfWeights_toReal, hZ, div_one]
  rw [Fin.sum_univ_seven, Fin.sum_univ_seven]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.choose]
  set a : ℝ := 1 / 8 + (3 / 32 : ℝ) ^ (1 / 2 : ℝ) +
    (15 / 64 : ℝ) ^ (1 / 2 : ℝ) + (5 / 16 : ℝ) ^ (1 / 2 : ℝ) +
    (15 / 64 : ℝ) ^ (1 / 2 : ℝ) + (3 / 32 : ℝ) ^ (1 / 2 : ℝ) + 1 / 8
  set b : ℝ := 1 / 16 + (3 / 32 : ℝ) ^ (2 / 3 : ℝ) +
    (15 / 64 : ℝ) ^ (2 / 3 : ℝ) + (5 / 16 : ℝ) ^ (2 / 3 : ℝ) +
    (15 / 64 : ℝ) ^ (2 / 3 : ℝ) + (3 / 32 : ℝ) ^ (2 / 3 : ℝ) + 1 / 16
  have ha_ge : (9557 / 4000 : ℝ) ≤ a := by
    have h2 : (2449 / 8000 : ℝ) ≤ (3 / 32 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h3 : (3872 / 8000 : ℝ) ≤ (15 / 64 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h4 : (4472 / 8000 : ℝ) ≤ (5 / 16 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    simp only [a]
    linarith
  have hb_gt1 : 1 < b := by
    have hlt : ∀ x : ℝ, 0 < x → x < 1 → x < x ^ (2 / 3 : ℝ) := fun x hx0 hx1 => by
      simpa [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_gt hx0 hx1 (by norm_num : (2 / 3 : ℝ) < 1)
    have h2 := hlt (3 / 32) (by norm_num) (by norm_num)
    have h3 := hlt (15 / 64) (by norm_num) (by norm_num)
    have h4 := hlt (5 / 16) (by norm_num) (by norm_num)
    simp only [b]; linarith
  have hb_le : b ≤ 28139 / 16000 := by
    have h2 : (3 / 32 : ℝ) ^ (2 / 3 : ℝ) ≤ 3302 / 16000 := by
      have h := Real.rpow_le_rpow (by norm_num)
        (by norm_num : (9 / 1024 : ℝ) ≤ (3302 / 16000 : ℝ) ^ 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num),
        show (9 / 1024 : ℝ) = (3 / 32 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by norm_num),
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
        show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 by norm_num] at h
      exact h
    have h3 : (15 / 64 : ℝ) ^ (2 / 3 : ℝ) ≤ 6083 / 16000 := by
      have h := Real.rpow_le_rpow (by norm_num)
        (by norm_num : (225 / 4096 : ℝ) ≤ (6083 / 16000 : ℝ) ^ 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num),
        show (225 / 4096 : ℝ) = (15 / 64 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by norm_num),
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
        show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 by norm_num] at h
      exact h
    have h4 : (5 / 16 : ℝ) ^ (2 / 3 : ℝ) ≤ 7369 / 16000 := by
      have h := Real.rpow_le_rpow (by norm_num)
        (by norm_num : (25 / 256 : ℝ) ≤ (7369 / 16000 : ℝ) ^ 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num),
        show (25 / 256 : ℝ) = (5 / 16 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by norm_num),
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
        show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 by norm_num] at h
      exact h
    simp only [b]
    linarith
  have hpow : (28139 / 16000 : ℝ) ^ (3 * 37) < (9557 / 4000 : ℝ) ^ (4 * 18) := by norm_num
  have hrat := rat_lt_four_div_three_log_ratio (by norm_num : (1 : ℝ) < 9557 / 4000)
    (by norm_num : (1 : ℝ) < 28139 / 16000) (by norm_num : 0 < 18) hpow
  have hloga : Real.log (9557 / 4000) ≤ Real.log a := Real.log_le_log (by norm_num) ha_ge
  have hlogb : Real.log b ≤ Real.log (28139 / 16000) := Real.log_le_log (by linarith) hb_le
  have hstep : 4 * Real.log (9557 / 4000) / (3 * Real.log (28139 / 16000)) ≤
      4 * Real.log a / (3 * Real.log b) := by
    calc 4 * Real.log (9557 / 4000) / (3 * Real.log (28139 / 16000))
        ≤ 4 * Real.log a / (3 * Real.log (28139 / 16000)) :=
          div_le_div_of_nonneg_right (by linarith)
            (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 28139 / 16000)])
      _ ≤ 4 * Real.log a / (3 * Real.log b) :=
          div_le_div_of_nonneg_left
            (by positivity [Real.log_pos (by linarith : 1 < a)])
            (by positivity [Real.log_pos hb_gt1]) (by linarith)
  have h205 : (41 / 20 : ℝ) < (37 : ℕ) / (18 : ℕ) := by norm_num
  have hgoal : (41 / 20 : ℝ) < 4 * Real.log a / (3 * Real.log b) := by linarith
  exact hgoal

/-! ### 5. Zipf distribution `Z(N, t)` -/

/-- Zipf distribution `Z(N, t)` on `Fin N` (`N ≥ 1`): `Pr[X = i] ∝ (i + 1)^{-t}`
(`main.tex:1112-1117`). -/
noncomputable def zipfPMF (N : ℕ) (hN : 0 < N) (t : ℝ) : PMF (Fin N) :=
  pmfOfWeights (fun i : Fin N => ((i.val + 1 : ℕ) : ℝ) ^ (-t))
    (fun i => Real.rpow_nonneg (by positivity) (-t))
    (Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (by positivity) (-t))
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩)

/-- For every `N ≥ 2` and `t ≠ 0`, `Z(N, t)` is non-uniform and satisfies
`2 H_{1/2}(Z(N, t)) / H_{2/3}(Z(N, t)) > 2` (`main.tex:1127-1129`). -/
theorem zipf_superquadratic {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ≠ 0) :
    2 < asymptoticQuantumSpeedup (zipfPMF N (by omega) t) := by
  apply two_lt_asymptoticQuantumSpeedup
  refine not_isUniformOnSupport_pmfOfWeights _ _
    (x := ⟨0, by omega⟩) (y := ⟨1, by omega⟩)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (-t))
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (-t)) ?_
  dsimp only
  simp only [Nat.cast_add, zero_add, Nat.cast_one, Real.one_rpow]
  intro h
  have hlog := congrArg Real.log h
  rw [Real.log_one, Real.log_rpow (by norm_num : (0 : ℝ) < 1 + 1)] at hlog
  have hlog2 : Real.log (1 + 1 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have : -t = 0 := by
    rcases mul_eq_zero.mp hlog.symm with h1 | h2
    · exact h1
    · exact absurd h2 hlog2
  exact ht (by linarith)

/-! ### 6. Truncated Geometric distribution `Geo(N, p)` -/

private theorem sum_erase_zero_pow_le_two_mul (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    ∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)), r ^ j.val ≤ 2 * r := by
  have hbij : ∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)), r ^ j.val =
      ∑ i ∈ Finset.Icc 1 N, r ^ i := by
    refine Finset.sum_bij (fun j _ => j.val)
      (fun j hj => by
        have hne : j ≠ 0 := (Finset.mem_erase.mp hj).1
        have hj_lt := j.isLt
        have hj_ne : j.val ≠ 0 := fun h => hne (Fin.ext h)
        simp only [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, by simp only [Finset.mem_Icc] at hk; omega⟩,
        by simp only [Finset.mem_erase, Finset.mem_univ, and_true]
           intro h
           have h0 : k = 0 := congrArg Fin.val h
           simp only [Finset.mem_Icc] at hk; omega, rfl⟩)
      (fun _ _ => rfl)
  rw [hbij]
  clear hbij
  have hid : (1 - r) * ∑ i ∈ Finset.Icc 1 N, r ^ i = r - r ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ m ih =>
      have hs : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp), mul_add, ih]
      ring
  have hle1 : (1 - r) * ∑ i ∈ Finset.Icc 1 N, r ^ i ≤ r := by
    rw [hid]; linarith [pow_nonneg hr0.le (N + 1)]
  nlinarith [Finset.sum_nonneg (s := Finset.Icc 1 N) fun i _ => pow_nonneg hr0.le i]

/-- Truncated Geometric distribution `Geo(N, p)` on `Fin (N + 1)` (`0 ≤ p < 1`):
`Pr[X = i] ∝ (1 - p)^i` (`main.tex:1149-1153`). -/
noncomputable def truncGeometricPMF (N : ℕ) (p : ℝ) (_hp0 : 0 ≤ p) (hp1 : p < 1) :
    PMF (Fin (N + 1)) :=
  pmfOfWeights (fun i : Fin (N + 1) => (1 - p) ^ i.val)
    (fun i => pow_nonneg (by linarith) i.val)
    (Finset.sum_pos (fun i _ => pow_pos (by linarith) i.val) ⟨0, Finset.mem_univ _⟩)

/-- For `N ≥ 1` and `0 < p < 1`, `Geo(N, p)` achieves super-quadratic quantum speed-up
(`main.tex:1156`). -/
theorem truncGeometric_superquadratic {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    2 < asymptoticQuantumSpeedup (truncGeometricPMF N p hp0.le hp1) := by
  apply two_lt_asymptoticQuantumSpeedup
  refine not_isUniformOnSupport_pmfOfWeights _ _
    (x := ⟨0, by omega⟩) (y := ⟨1, by omega⟩)
    (by dsimp only; simp) (by dsimp only; simp; linarith) ?_
  dsimp only
  simp only [pow_zero, pow_one]
  linarith

/-- As `p → 1⁻`, the quantum speed-up of `Geo(N, p)` (`N ≥ 1`) becomes unbounded
(`main.tex:1156-1157`). -/
theorem truncGeometric_speedup_unbounded {N : ℕ} (hN : 1 ≤ N) (M : ℝ) :
    ∃ p : ℝ, ∃ hp0 : 0 < p, ∃ hp1 : p < 1,
      M ≤ asymptoticQuantumSpeedup (truncGeometricPMF N p hp0.le hp1) := by
  set B : ℝ := max M 1
  set r : ℝ := min (1 / 16) ((√(1 / 2 : ℝ) / (6 * ((N + 1 : ℕ) : ℝ) * B)) ^ 6)
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_le : r ≤ 1 / 16 := min_le_left _ _
  have hr1 : r < 1 / 2 := by linarith
  set p : ℝ := 1 - r
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  refine ⟨p, hp0, hp1, ?_⟩
  have h1p : 1 - p = r := by ring
  set Z : ℝ := ∑ j : Fin (N + 1), (1 - p) ^ j.val
  have hZ_pos : 0 < Z := Finset.sum_pos (fun j _ => pow_pos (by linarith) j.val)
    ⟨0, Finset.mem_univ _⟩
  have hZ_split : Z = 1 + ∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)), r ^ j.val := by
    simp only [Z]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 1)))]
    simp [h1p]
  set R : ℝ := ∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)), r ^ j.val
  have hR_ge : r ≤ R := by
    have h1mem : (⟨1, by omega⟩ : Fin (N + 1)) ∈ Finset.univ.erase 0 := by simp [Fin.ext_iff]
    have hterm := Finset.single_le_sum (f := fun j : Fin (N + 1) => r ^ j.val)
      (fun j _ => pow_nonneg hr0.le j.val) h1mem
    simpa only [pow_one] using hterm
  have hR_le : R ≤ 2 * r := sum_erase_zero_pow_le_two_mul N hr0 hr1
  have hq_eq : 1 - (truncGeometricPMF N p hp0.le hp1 0).toReal = R / Z := by
    rw [truncGeometricPMF, pmfOfWeights_toReal]
    change 1 - (1 - p) ^ 0 / Z = R / Z
    rw [pow_zero, hZ_split]
    have hZne : (1 + R) ≠ 0 := by linarith
    field_simp; ring
  have hq_pos : 0 < 1 - (truncGeometricPMF N p hp0.le hp1 0).toReal := by
    rw [hq_eq]; exact div_pos (by linarith) hZ_pos
  have hq_le_2r : 1 - (truncGeometricPMF N p hp0.le hp1 0).toReal ≤ 2 * r := by
    rw [hq_eq]
    have hZ1 : 1 ≤ Z := by linarith [hZ_split]
    exact (div_le_self (by linarith) hZ1).trans hR_le
  have hx₁ : (1 / 2) * (1 - (truncGeometricPMF N p hp0.le hp1 0).toReal) ≤
      (truncGeometricPMF N p hp0.le hp1 ⟨1, by omega⟩).toReal := by
    rw [hq_eq, truncGeometricPMF, pmfOfWeights_toReal]
    change (1 / 2) * (R / Z) ≤ (1 - p) ^ 1 / Z
    rw [pow_one, h1p, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hZ_pos.le
  have hdom := asymptoticQuantumSpeedup_ge_of_dominant_mass
    (truncGeometricPMF N p hp0.le hp1) (x₀ := 0) (x₁ := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff]) (c := 1 / 2) (by norm_num) (by norm_num) hq_pos
    (hq_le_2r.trans (by linarith)) hx₁
  rw [Fintype.card_fin] at hdom
  have h2r_le : 2 * r ≤ (√(1 / 2 : ℝ) / (3 * ((N + 1 : ℕ) : ℝ) * B)) ^ 6 := by
    have hrr : r ≤ (√(1 / 2 : ℝ) / (6 * ((N + 1 : ℕ) : ℝ) * B)) ^ 6 := min_le_right _ _
    have hrew : (√(1 / 2 : ℝ) / (3 * ((N + 1 : ℕ) : ℝ) * B)) ^ 6 =
        2 ^ 6 * (√(1 / 2 : ℝ) / (6 * ((N + 1 : ℕ) : ℝ) * B)) ^ 6 := by
      rw [← mul_pow]; congr 1; ring
    rw [hrew]
    nlinarith [pow_nonneg (by positivity : 0 ≤ √(1 / 2 : ℝ) / (6 * ((N + 1 : ℕ) : ℝ) * B)) 6]
  have hinv : (3 * ((N + 1 : ℕ) : ℝ) * B) / √(1 / 2 : ℝ) ≤
      (1 - (truncGeometricPMF N p hp0.le hp1 0).toReal) ^ (-(1 / 6 : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hq_pos (hq_le_2r.trans h2r_le)
      (by norm_num : -(1 / 6 : ℝ) ≤ 0)
    have hpos_b : 0 < √(1 / 2 : ℝ) / (3 * ((N + 1 : ℕ) : ℝ) * B) := by positivity
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hpos_b.le] at h1
    have hexp : ((6 : ℕ) : ℝ) * -(1 / 6 : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, inv_div] at h1
    exact h1
  have hB_le : B ≤ (√(1 / 2 : ℝ) / (3 * ((N + 1 : ℕ) : ℝ))) *
      (1 - (truncGeometricPMF N p hp0.le hp1 0).toReal) ^ (-(1 / 6 : ℝ)) := by
    calc B = (√(1 / 2 : ℝ) / (3 * ((N + 1 : ℕ) : ℝ))) *
          ((3 * ((N + 1 : ℕ) : ℝ) * B) / √(1 / 2 : ℝ)) := by field_simp
      _ ≤ (√(1 / 2 : ℝ) / (3 * ((N + 1 : ℕ) : ℝ))) *
          (1 - (truncGeometricPMF N p hp0.le hp1 0).toReal) ^ (-(1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
  exact (le_max_left M 1).trans (hB_le.trans hdom)

/-! ### 7. Truncated Poisson distribution `Poi(N, λ)` -/

/-- Truncated Poisson distribution `Poi(N, λ)` on `Fin (N + 1)` (`λ > 0`):
`Pr[X = i] ∝ λ^i / i!` (`main.tex:1159-1164`). -/
noncomputable def truncPoissonPMF (N : ℕ) (lam : ℝ) (hlam : 0 < lam) : PMF (Fin (N + 1)) :=
  pmfOfWeights (fun i : Fin (N + 1) => lam ^ i.val / (Nat.factorial i.val : ℝ))
    (fun i => div_nonneg (pow_nonneg hlam.le i.val) (Nat.cast_nonneg _))
    (Finset.sum_pos (fun i _ => div_pos (pow_pos hlam i.val)
      (Nat.cast_pos.mpr (Nat.factorial_pos i.val))) ⟨0, Finset.mem_univ _⟩)

/-- For every `N ≥ 2` and `λ > 0`, `Poi(N, λ)` is non-uniform and achieves super-quadratic
quantum speed-up (`main.tex:1164`). -/
theorem truncPoisson_superquadratic {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam) :
    2 < asymptoticQuantumSpeedup (truncPoissonPMF N lam hlam) := by
  apply two_lt_asymptoticQuantumSpeedup
  by_cases h1 : lam = 1
  · subst h1
    refine not_isUniformOnSupport_pmfOfWeights _ _
      (x := ⟨0, by omega⟩) (y := ⟨2, by omega⟩)
      (by dsimp only; norm_num [Nat.factorial]) (by dsimp only; norm_num [Nat.factorial]) ?_
    dsimp only
    norm_num [Nat.factorial]
  · refine not_isUniformOnSupport_pmfOfWeights _ _
      (x := ⟨0, by omega⟩) (y := ⟨1, by omega⟩)
      (by dsimp only; norm_num [Nat.factorial])
      (by dsimp only; simp [Nat.factorial, hlam]) ?_
    dsimp only
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
    exact Ne.symm h1

/-- As `λ → 0⁺`, the quantum speed-up of `Poi(N, λ)` (`N ≥ 1`) becomes unbounded
(`main.tex:1164`). -/
theorem truncPoisson_speedup_unbounded {N : ℕ} (hN : 1 ≤ N) (M : ℝ) :
    ∃ lam : ℝ, ∃ hlam : 0 < lam,
      M ≤ asymptoticQuantumSpeedup (truncPoissonPMF N lam hlam) := by
  set B : ℝ := max M 1
  set lam : ℝ := min (1 / 16) ((√(1 / 2 : ℝ) / (6 * ((N + 1 : ℕ) : ℝ) * B)) ^ 6)
  have hlam : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam_le : lam ≤ 1 / 16 := min_le_left _ _
  have hlam_half : lam < 1 / 2 := by linarith
  refine ⟨lam, hlam, ?_⟩
  set Z : ℝ := ∑ j : Fin (N + 1), lam ^ j.val / (Nat.factorial j.val : ℝ)
  have hZ_pos : 0 < Z := Finset.sum_pos (fun j _ => div_pos (pow_pos hlam j.val)
    (Nat.cast_pos.mpr (Nat.factorial_pos j.val))) ⟨0, Finset.mem_univ _⟩
  have hZ_split : Z = 1 + ∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)),
      lam ^ j.val / (Nat.factorial j.val : ℝ) := by
    simp only [Z]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 1)))]
    simp
  set R : ℝ := ∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)), lam ^ j.val / (Nat.factorial j.val : ℝ)
  have hR_ge : lam ≤ R := by
    have h1mem : (⟨1, by omega⟩ : Fin (N + 1)) ∈ Finset.univ.erase 0 := by simp [Fin.ext_iff]
    have hterm := Finset.single_le_sum (s := Finset.univ.erase (0 : Fin (N + 1)))
      (f := fun j : Fin (N + 1) => lam ^ j.val / (Nat.factorial j.val : ℝ))
      (fun j _ => div_nonneg (pow_nonneg hlam.le j.val) (Nat.cast_nonneg _)) h1mem
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] using hterm
  have hR_le : R ≤ 2 * lam := by
    have hle_geom : R ≤ ∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)), lam ^ j.val :=
      Finset.sum_le_sum fun j _ => div_le_self (pow_nonneg hlam.le j.val)
        (by exact_mod_cast Nat.factorial_pos j.val)
    exact hle_geom.trans (sum_erase_zero_pow_le_two_mul N hlam hlam_half)
  have hq_eq : 1 - (truncPoissonPMF N lam hlam 0).toReal = R / Z := by
    rw [truncPoissonPMF, pmfOfWeights_toReal]
    change 1 - (lam ^ 0 / (Nat.factorial 0 : ℝ)) / Z = R / Z
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [hZ_split]
    have hZne : (1 + R) ≠ 0 := by linarith
    field_simp; ring
  have hq_pos : 0 < 1 - (truncPoissonPMF N lam hlam 0).toReal := by
    rw [hq_eq]; exact div_pos (by linarith) hZ_pos
  have hq_le_2l : 1 - (truncPoissonPMF N lam hlam 0).toReal ≤ 2 * lam := by
    rw [hq_eq]
    have hZ1 : 1 ≤ Z := by linarith [hZ_split]
    exact (div_le_self (by linarith) hZ1).trans hR_le
  have hx₁ : (1 / 2) * (1 - (truncPoissonPMF N lam hlam 0).toReal) ≤
      (truncPoissonPMF N lam hlam ⟨1, by omega⟩).toReal := by
    rw [hq_eq, truncPoissonPMF, pmfOfWeights_toReal]
    change (1 / 2) * (R / Z) ≤ (lam ^ 1 / (Nat.factorial 1 : ℝ)) / Z
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hZ_pos.le
  have hdom := asymptoticQuantumSpeedup_ge_of_dominant_mass
    (truncPoissonPMF N lam hlam) (x₀ := 0) (x₁ := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff]) (c := 1 / 2) (by norm_num) (by norm_num) hq_pos
    (hq_le_2l.trans (by linarith)) hx₁
  rw [Fintype.card_fin] at hdom
  have h2l_le : 2 * lam ≤ (√(1 / 2 : ℝ) / (3 * ((N + 1 : ℕ) : ℝ) * B)) ^ 6 := by
    have hll : lam ≤ (√(1 / 2 : ℝ) / (6 * ((N + 1 : ℕ) : ℝ) * B)) ^ 6 := min_le_right _ _
    have hrew : (√(1 / 2 : ℝ) / (3 * ((N + 1 : ℕ) : ℝ) * B)) ^ 6 =
        2 ^ 6 * (√(1 / 2 : ℝ) / (6 * ((N + 1 : ℕ) : ℝ) * B)) ^ 6 := by
      rw [← mul_pow]; congr 1; ring
    rw [hrew]
    nlinarith [pow_nonneg (by positivity : 0 ≤ √(1 / 2 : ℝ) / (6 * ((N + 1 : ℕ) : ℝ) * B)) 6]
  have hinv : (3 * ((N + 1 : ℕ) : ℝ) * B) / √(1 / 2 : ℝ) ≤
      (1 - (truncPoissonPMF N lam hlam 0).toReal) ^ (-(1 / 6 : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hq_pos (hq_le_2l.trans h2l_le)
      (by norm_num : -(1 / 6 : ℝ) ≤ 0)
    have hpos_b : 0 < √(1 / 2 : ℝ) / (3 * ((N + 1 : ℕ) : ℝ) * B) := by positivity
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hpos_b.le] at h1
    have hexp : ((6 : ℕ) : ℝ) * -(1 / 6 : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, inv_div] at h1
    exact h1
  have hB_le : B ≤ (√(1 / 2 : ℝ) / (3 * ((N + 1 : ℕ) : ℝ))) *
      (1 - (truncPoissonPMF N lam hlam 0).toReal) ^ (-(1 / 6 : ℝ)) := by
    calc B = (√(1 / 2 : ℝ) / (3 * ((N + 1 : ℕ) : ℝ))) *
          ((3 * ((N + 1 : ℕ) : ℝ) * B) / √(1 / 2 : ℝ)) := by field_simp
      _ ≤ (√(1 / 2 : ℝ) / (3 * ((N + 1 : ℕ) : ℝ))) *
          (1 - (truncPoissonPMF N lam hlam 0).toReal) ^ (-(1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
  exact (le_max_left M 1).trans (hB_le.trans hdom)

/-! ### 8. Non-degenerate joint witnesses for headline theorems -/

/-- Joint non-vacuity witness instantiating Theorems 3.2, 3.4, 4.1, 4.2, 4.3, and 4.4 on the
concrete non-uniform distribution `Ber(0.1)`. -/
theorem bernoulli_point_one_joint_witness :
    let χ := bernoulliPMF (1 / 10) (by norm_num) (by norm_num)
    1 < supportCard χ ∧ ¬ IsUniformOnSupport χ ∧
      2.27 < asymptoticQuantumSpeedup χ ∧
      (∃ η > 0, ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
        2 + η ≤ quantumSpeedup (Cslib.Probability.PMF.iid χ n)) ∧
      (∃ β > 0, ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n → ∀ {m : ℕ}, 0 < m →
        ∀ (e : KeyEnum (Cslib.Probability.PMF.iid χ n)),
          1 - Real.exp (-β * m) ≤
            ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid χ n) m).toOuterMeasure
              {ks | IsMultiKeySolution ks (1 / 4)
                  (quantumMultiKeyGuess e (fun j => keyOracle (ks j)) (1 / 4)) ∧
                quantumMultiKeyGuessAmortizedCost e (fun j => keyOracle (ks j)) (1 / 4) ≤
                  24 * (2 : ℝ) ^ (shannonEntropy χ * n / 2)}).toReal) := by
  dsimp only
  set χ := bernoulliPMF (1 / 10) (by norm_num) (by norm_num)
  have hcard : 1 < supportCard χ := by
    refine (one_lt_supportCard_iff _).mpr ⟨true, ?_, false, ?_, by decide⟩
    · rw [show χ = bernoulliPMF (1 / 10) (by norm_num) (by norm_num) from rfl,
        bernoulliPMF, mem_support_pmfOfWeights_iff]; norm_num
    · rw [show χ = bernoulliPMF (1 / 10) (by norm_num) (by norm_num) from rfl,
        bernoulliPMF, mem_support_pmfOfWeights_iff]; norm_num
  have hnu : ¬ IsUniformOnSupport χ := by
    rw [isUniformOnSupport_bernoulli_iff (by norm_num) (by norm_num)]; norm_num
  exact ⟨hcard, hnu, bernoulli_point_one_speedup_gt,
    quantum_speedup_superquadratic_eventually hnu,
    quantumMultiKeyGuess_small_c χ (by norm_num : (1 / 4 : ℝ) < 1 / 2)⟩

end Papers.arxiv_2509_06549
