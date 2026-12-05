module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Edelman, "Worst-case Nonparametric
   Bounds for the Student T-statistic", arXiv:2508.13226, https://arxiv.org/abs/2508.13226.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13226.Definitions
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Tail Bounds, Equal-Weight Characterization, Law Transfer, and Mid-Quantile APIs

Extended tail identities, permutation invariance, equal-weight characterizations, general
probability-space law transfer, Hoeffding's sub-Gaussian bound, mid-quantile characterizations,
and compiled-source discrepancy witnesses for David Edelman's *Worst-case Nonparametric Bounds
for the Student T-statistic* (`arXiv:2508.13226v4`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2508.13226».midTail_pad`,
  `Papers.«arxiv-2508.13226».midTail_equalWeightVec`,
  `Papers.«arxiv-2508.13226».midTail_comp_equiv`,
  `Papers.«arxiv-2508.13226».geTail_comp_equiv`,
  `Papers.«arxiv-2508.13226».midQuantile_comp_equiv`.
- `Papers.«arxiv-2508.13226».isEqualWeightVec_iff`,
  `Papers.«arxiv-2508.13226».exists_perm_eq_equalWeightVec_of_isEqualWeight`,
  `Papers.«arxiv-2508.13226».midTail_eq_equalWeightMidTail_of_isEqualWeight`,
  `Papers.«arxiv-2508.13226».geTail_eq_equalWeight_of_isEqualWeight`,
  `Papers.«arxiv-2508.13226».midQuantile_eq_equalWeight_of_isEqualWeight`.
- `Papers.«arxiv-2508.13226».equalWeightMidTail_eq_binomial`,
  `Papers.«arxiv-2508.13226».midTail_lt_one_of_nonneg`,
  `Papers.«arxiv-2508.13226».midTail_lt_one`.
- `Papers.«arxiv-2508.13226».midTail_cube_eq_general`,
  `Papers.«arxiv-2508.13226».hoeffding_bound`,
  `Papers.«arxiv-2508.13226».hoeffding_bound_general`.
- `Papers.«arxiv-2508.13226».midQuantile_le_of_forall_gt_lt`,
  `Papers.«arxiv-2508.13226».midQuantile_le_of_midTail_lt`,
  `Papers.«arxiv-2508.13226».le_midQuantile_of_le_midTail`,
  `Papers.«arxiv-2508.13226».midQuantile_le_of_midTail_le`,
  `Papers.«arxiv-2508.13226».midQuantile_eq_of_lt_of_left_ge`,
  `Papers.«arxiv-2508.13226».midQuantile_le_max_equalWeight_of_tail_dom`,
  `Papers.«arxiv-2508.13226».midTail_fin1_unit`.
- `Papers.«arxiv-2508.13226».rademacher_sum2_literal_not_attained_of_mem_Ioc`,
  `Papers.«arxiv-2508.13226».rademacher_sum2_literal_not_attained_three_eighths`,
  `Papers.«arxiv-2508.13226».rademacher_sum2_literal_not_attained`,
  `Papers.«arxiv-2508.13226».main_problem_midTail_vs_midQuantile_distinct`.

## Source correspondence

- `arXiv-2508.13226v4_WITH_FIGS.tex` (`arXiv:2508.13226v4`):
  - `\label{eq:hoeffding}`: `hoeffding_bound`, `hoeffding_bound_general`.
  - Section 2.1 (`M_k^{\ast}(t)`): `equalWeightMidTail_eq_binomial`, `midTail_equalWeightVec`,
    `midTail_eq_equalWeightMidTail_of_isEqualWeight`.
  - `\label{eq:rademacher_sum2}`: `rademacher_sum2_literal_not_attained_of_mem_Ioc`,
    `rademacher_sum2_literal_not_attained_three_eighths`,
    `rademacher_sum2_literal_not_attained`.
  - `\label{eq:main_problem}`: `main_problem_midTail_vs_midQuantile_distinct`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2508_13226

/-! ### Padding, Permutation Invariance, and Equal-Weight Characterization -/

section PaddingAndSymmetry

/-- Adding trailing zero coordinates preserves `midTail`. -/
theorem midTail_pad {k n : ℕ} (hkn : k ≤ n) (u : EuclideanSpace ℝ (Fin k))
    (w : EuclideanSpace ℝ (Fin n))
    (hw1 : ∀ i : Fin k, w (Fin.castLE hkn i) = u i)
    (hw2 : ∀ i : Fin n, k ≤ (i : ℕ) → w i = 0) (t : ℝ) :
    midTail w t = midTail u t := by
  classical
  let proj : (Fin n → Bool) → (Fin k → Bool) := fun b i ↦ b (Fin.castLE hkn i)
  have hsum : ∀ b : Fin n → Bool, cubeSum w b = cubeSum u (proj b) := by
    intro b
    rw [cubeSum_def, cubeSum_def]
    have hsplit : ∑ i : Fin n, w i * rademacherSign (b i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
          w i * rademacherSign (b i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < k)]
      have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < k),
          w i * rademacherSign (b i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hge : k ≤ (i : ℕ) := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
        simp [hw2 i hge]
      linarith
    rw [hsplit]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro j _
      refine ⟨Fin.castLE hkn j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, ?_⟩
      ext; rfl
    · intro i hi
      have hlt : (i : ℕ) < k := (Finset.mem_filter.mp hi).2
      have hi_eq : Fin.castLE hkn ⟨i.1, hlt⟩ = i := Fin.ext rfl
      have hw' := hw1 ⟨i.1, hlt⟩
      rw [hi_eq] at hw'
      rw [hw']
      rfl
  have hfiber : ∀ p : Set (Fin k → Bool),
      (Finset.univ.filter (fun b : Fin n → Bool ↦ proj b ∈ p)).card =
        (Finset.univ.filter (fun a : Fin k → Bool ↦ a ∈ p)).card * 2 ^ (n - k) := by
    intro p
    let e : (Fin n → Bool) ≃ (Fin k → Bool) × ({i : Fin n // k ≤ (i : ℕ)} → Bool) :=
      { toFun := fun b ↦ (proj b, fun i ↦ b i.1)
        invFun := fun q i ↦
          if h : (i : ℕ) < k then q.1 ⟨i.1, h⟩ else q.2 ⟨i, Nat.le_of_not_lt h⟩
        left_inv := fun b ↦ by
          ext i
          dsimp
          split_ifs with h
          · exact congrArg b (Fin.ext rfl)
          · rfl
        right_inv := fun ⟨a, c⟩ ↦ by
          ext i
          · simp [proj, i.isLt]
          · have : ¬ (i.1.1 < k) := Nat.not_lt.mpr i.2
            simp [this] }
    have hcard_tail : Fintype.card ({i : Fin n // k ≤ (i : ℕ)} → Bool) = 2 ^ (n - k) := by
      rw [Fintype.card_fun, Fintype.card_bool]
      congr 1
      have hcomp : Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)) =
          Finset.image (fun m : Fin (n - k) ↦ ⟨k + m.1, by omega⟩) Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi
          refine ⟨⟨i.1 - k, by omega⟩, Fin.ext ?_⟩
          dsimp
          omega
        · rintro ⟨m, rfl⟩
          simp
      calc Fintype.card {i : Fin n // k ≤ (i : ℕ)}
          = (Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ))).card := Fintype.card_subtype _
        _ = (Finset.image (fun m : Fin (n - k) ↦
              (⟨k + m.1, by omega⟩ : Fin n)) Finset.univ).card := by
            rw [hcomp]
        _ = (Finset.univ : Finset (Fin (n - k))).card :=
            Finset.card_image_of_injective _ (fun a b h ↦
              Fin.ext (Nat.add_left_cancel (Fin.mk.inj h)))
        _ = n - k := Finset.card_fin _
    have hcard_bij :
        (Finset.univ.filter (fun b : Fin n → Bool ↦ proj b ∈ p)).card =
        ((Finset.univ.filter (fun a : Fin k → Bool ↦ a ∈ p)) ×ˢ
          (Finset.univ : Finset ({i : Fin n // k ≤ (i : ℕ)} → Bool))).card := by
      refine Finset.card_bij (fun b _ ↦ e b) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩,
          Finset.mem_univ _⟩
      · intro b₁ _ b₂ _ h; exact e.injective h
      · rintro ⟨a, c⟩ hac
        rw [Finset.mem_product, Finset.mem_filter] at hac
        refine ⟨e.symm (a, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.right_inv (a, c)⟩
        have hproj : proj (e.symm (a, c)) = a := congrArg Prod.fst (e.right_inv (a, c))
        rw [hproj]
        exact hac.1.2
    rw [hcard_bij, Finset.card_product, Finset.card_univ, hcard_tail]
  rw [midTail_eq_sum_cube, midTail_eq_sum_cube]
  have hf_gt := hfiber {a | t < cubeSum u a}
  have hf_eq := hfiber {a | cubeSum u a = t}
  have hfilt1 : Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b) =
      Finset.univ.filter (fun b : Fin n → Bool ↦ proj b ∈ {a | t < cubeSum u a}) := by
    ext b; simp [hsum b]
  have hfilt2 : Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t) =
      Finset.univ.filter (fun b : Fin n → Bool ↦ proj b ∈ {a | cubeSum u a = t}) := by
    ext b; simp [hsum b]
  rw [hfilt1, hfilt2, hf_gt, hf_eq]
  have hsimp1 : Finset.univ.filter (fun a : Fin k → Bool ↦ a ∈ {a | t < cubeSum u a}) =
      Finset.univ.filter (fun a : Fin k → Bool ↦ t < cubeSum u a) := by
    ext a; simp
  have hsimp2 : Finset.univ.filter (fun a : Fin k → Bool ↦ a ∈ {a | cubeSum u a = t}) =
      Finset.univ.filter (fun a : Fin k → Bool ↦ cubeSum u a = t) := by
    ext a; simp
  rw [hsimp1, hsimp2]
  have hpow : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (n - k) := by
    rw [← pow_add]
    congr 1
    omega
  push_cast
  rw [hpow]
  have hne : (2 : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp [hne]

/-- Padding `equalWeightVec k k` to `equalWeightVec n k` preserves `midTail`. -/
theorem midTail_equalWeightVec {k n : ℕ} (hkn : k ≤ n) (t : ℝ) :
    midTail (equalWeightVec n k) t = equalWeightMidTail k t := by
  rw [equalWeightMidTail_def]
  refine midTail_pad hkn (equalWeightVec k k) (equalWeightVec n k) ?_ ?_ t
  · intro i
    simp [equalWeightVec_apply, i.isLt]
  · intro i hi
    simp [equalWeightVec_apply, Nat.not_lt.mpr hi]

private lemma card_cubeSum_comp_equiv {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (σ : Equiv.Perm (Fin n)) (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun b : Fin n → Bool ↦
        P (cubeSum ((WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ w (σ i))) b))).card =
      (Finset.univ.filter (fun b : Fin n → Bool ↦ P (cubeSum w b))).card := by
  let w' : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ w (σ i))
  have hsum : ∀ b : Fin n → Bool, cubeSum w' b = cubeSum w (fun i ↦ b (σ.symm i)) := by
    intro b
    simp only [cubeSum_def, w', WithLp.equiv_symm_apply]
    exact Fintype.sum_equiv σ _ (fun j ↦ w j * rademacherSign (b (σ.symm j))) fun i ↦ by
      simp
  refine Finset.card_bij (fun b _ ↦ fun i ↦ b (σ.symm i))
    (fun b hb ↦ ?_)
    (fun a _ b _ h ↦ by
      ext i
      simpa using congrFun h (σ i))
    (fun b hb ↦ ⟨fun i ↦ b (σ i), ?_, by ext i; simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rwa [← hsum b]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    change P (cubeSum w' (fun i ↦ b (σ i)))
    rw [hsum]
    simpa using hb

/-- Permuting the coordinates of `w` preserves `midTail`. -/
theorem midTail_comp_equiv {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (σ : Equiv.Perm (Fin n))
    (t : ℝ) :
    midTail ((WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ w (σ i))) t = midTail w t := by
  classical
  rw [midTail_eq_sum_cube, midTail_eq_sum_cube,
    card_cubeSum_comp_equiv w σ (fun x ↦ t < x),
    card_cubeSum_comp_equiv w σ (fun x ↦ x = t)]

/-- Permuting the coordinates of `w` preserves `geTail`. -/
theorem geTail_comp_equiv {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (σ : Equiv.Perm (Fin n))
    (t : ℝ) :
    geTail ((WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ w (σ i))) t = geTail w t := by
  classical
  let w' : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ w (σ i))
  rw [geTail_def, geTail_def, uniformBoolCubeMeasure_real_apply, uniformBoolCubeMeasure_real_apply]
  have h1 : {b : Fin n → Bool | t ≤ cubeSum w' b}.ncard =
      (Finset.univ.filter (fun b : Fin n → Bool ↦ t ≤ cubeSum w' b)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext b
    simp
  have h2 : {b : Fin n → Bool | t ≤ cubeSum w b}.ncard =
      (Finset.univ.filter (fun b : Fin n → Bool ↦ t ≤ cubeSum w b)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext b
    simp
  rw [h1, h2, card_cubeSum_comp_equiv w σ (fun x ↦ t ≤ x)]

/-- Permuting the coordinates of `w` preserves `midQuantile`. -/
theorem midQuantile_comp_equiv {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (σ : Equiv.Perm (Fin n))
    (α : ℝ) :
    midQuantile ((WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ w (σ i))) α = midQuantile w α := by
  simp only [midQuantile_def, midTail_comp_equiv]

/-- Coordinatewise characterization of `IsEqualWeightVec`: `w` is an equal-weight unit
nonnegative vector if and only if its support size `k` lies in `[1, n]` and every coordinate of
`w` equals either `0` or `1 / √k`. -/
theorem isEqualWeightVec_iff {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    IsEqualWeightVec w ↔
      ∃ k ∈ Finset.Icc 1 n, supportCount w = k ∧
        ∀ i : Fin n, w i = 0 ∨ w i = 1 / Real.sqrt k := by
  classical
  constructor
  · intro hw
    have hpos : 0 < supportCount w := supportCount_pos_of_unit hw.1
    have hkn : supportCount w ≤ n := by
      rw [supportCount_def]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    refine ⟨supportCount w, Finset.mem_Icc.mpr ⟨hpos, hkn⟩, rfl, ?_⟩
    let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ 0 < w i)
    have hscard : s.card = supportCount w := by
      rw [supportCount_def]
    have hsne : s.Nonempty := Finset.card_pos.mp (hscard ▸ hpos)
    obtain ⟨i₀, hi₀⟩ := hsne
    have hi₀_pos : 0 < w i₀ := (Finset.mem_filter.mp hi₀).2
    have hval_pos : ∀ i : Fin n, 0 < w i → w i = w i₀ :=
      fun i hi ↦ hw.2 i i₀ hi hi₀_pos
    have hsum_sq : ∑ i : Fin n, w i ^ 2 = (supportCount w : ℝ) * w i₀ ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ 0 < w i)]
      have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ 0 < w i), w i ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hle := not_lt.mp (Finset.mem_filter.mp hi).2
        have h0 : w i = 0 := le_antisymm hle (hw.1.1 i)
        simp [h0]
      rw [hz, add_zero]
      have hconst : ∑ i ∈ s, w i ^ 2 = ∑ _i ∈ s, w i₀ ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hval_pos i (Finset.mem_filter.mp hi).2]
      rw [show Finset.univ.filter (fun i : Fin n ↦ 0 < w i) = s from rfl, hconst,
        Finset.sum_const, hscard, nsmul_eq_mul]
    have hunit := (isUnitNonnegWeight_iff w).mp hw.1
    have hk_ne : (supportCount w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)
    have hsq_eq : w i₀ ^ 2 = 1 / (supportCount w : ℝ) := by
      rw [eq_div_iff hk_ne]
      linarith [hunit.2, hsum_sq]
    have hc_eq : w i₀ = 1 / Real.sqrt (supportCount w) := by
      have hsqrt_sq := congrArg Real.sqrt hsq_eq
      rw [Real.sqrt_sq hi₀_pos.le, Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt_sq
      exact hsqrt_sq
    intro i
    by_cases hi : 0 < w i
    · exact Or.inr ((hval_pos i hi).trans hc_eq)
    · exact Or.inl (le_antisymm (not_lt.mp hi) (hw.1.1 i))
  · rintro ⟨k, hk_mem, hsupp, hcoord⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
    have hnn : ∀ i : Fin n, 0 ≤ w i := fun i ↦ by
      rcases hcoord i with h0 | hval
      · rw [h0]
      · rw [hval]; positivity
    have hsum_sq : ∑ i : Fin n, w i ^ 2 = 1 := by
      let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ 0 < w i)
      have hscard : s.card = k := by
        rw [← hsupp, supportCount_def]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ 0 < w i)]
      have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ 0 < w i), w i ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have h0 : w i = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) (hnn i)
        simp [h0]
      rw [hz, add_zero]
      have hconst : ∑ i ∈ s, w i ^ 2 = ∑ _i ∈ s, (k : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hpos_i : 0 < w i := (Finset.mem_filter.mp hi).2
        rcases hcoord i with h0 | hval
        · linarith
        · rw [hval, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      rw [show Finset.univ.filter (fun i : Fin n ↦ 0 < w i) = s from rfl, hconst,
        Finset.sum_const, hscard, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
    refine ⟨(isUnitNonnegWeight_iff w).mpr ⟨hnn, hsum_sq⟩, fun i j hi hj ↦ ?_⟩
    rcases hcoord i with hi0 | hival
    · linarith
    · rcases hcoord j with hj0 | hjval
      · linarith
      · rw [hival, hjval]

/-- Every equal-weight unit nonnegative vector is a coordinate permutation of
`equalWeightVec n (supportCount w)`. -/
theorem exists_perm_eq_equalWeightVec_of_isEqualWeight {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : IsEqualWeightVec w) :
    ∃ σ : Equiv.Perm (Fin n),
      w = (WithLp.equiv 2 (Fin n → ℝ)).symm
        (fun i ↦ equalWeightVec n (supportCount w) (σ i)) := by
  classical
  obtain ⟨k, hk_mem, hsupp, hcoord⟩ := (isEqualWeightVec_iff w).mp hw
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk_mem).2
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ 0 < w i)
  let t : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)
  have hscard : s.card = k := by
    rw [← hsupp, supportCount_def]
  have htcard : t.card = k := by
    have hkpos : (0 : ℝ) < 1 / Real.sqrt k := by positivity
    have hfilt : t = Finset.univ.filter (fun i : Fin n ↦ 0 < equalWeightVec n k i) := by
      ext i
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [equalWeightVec_apply]
      split_ifs with h
      · exact iff_of_true h hkpos
      · exact iff_of_false h (lt_irrefl 0)
    have hsc := supportCount_equalWeightVec hk1 hkn
    rw [supportCount_def] at hsc
    rw [hfilt]
    convert hsc
  have hcard_in : Fintype.card {i : Fin n // i ∈ s} = Fintype.card {i : Fin n // i ∈ t} := by
    simp [Fintype.card_coe, hscard, htcard]
  have hcard_out : Fintype.card {i : Fin n // i ∉ s} = Fintype.card {i : Fin n // i ∉ t} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard_in]
  let e₁ : {i : Fin n // i ∈ s} ≃ {i : Fin n // i ∈ t} := Fintype.equivOfCardEq hcard_in
  let e₂ : {i : Fin n // i ∉ s} ≃ {i : Fin n // i ∉ t} := Fintype.equivOfCardEq hcard_out
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ s)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ t)))
  refine ⟨σ, ?_⟩
  ext i
  rw [WithLp.equiv_symm_apply, hsupp, equalWeightVec_apply]
  by_cases hi : i ∈ s
  · have hσi_mem : σ i ∈ t := by
      have h1 : (Equiv.sumCompl (· ∈ s)).symm i = Sum.inl ⟨i, hi⟩ :=
        Equiv.sumCompl_symm_apply_of_pos hi
      have h2 : σ i = (e₁ ⟨i, hi⟩).1 := by
        simp [σ, h1]
      rw [h2]
      exact (e₁ ⟨i, hi⟩).2
    have hlt : (σ i : ℕ) < k := (Finset.mem_filter.mp hσi_mem).2
    simp only [hlt, ↓reduceIte]
    have hpos_i : 0 < w i := (Finset.mem_filter.mp hi).2
    rcases hcoord i with h0 | hval
    · linarith
    · exact hval
  · have hσi_nmem : σ i ∉ t := by
      have h1 : (Equiv.sumCompl (· ∈ s)).symm i = Sum.inr ⟨i, hi⟩ :=
        Equiv.sumCompl_symm_apply_of_neg hi
      have h2 : σ i = (e₂ ⟨i, hi⟩).1 := by
        simp [σ, h1]
      rw [h2]
      exact (e₂ ⟨i, hi⟩).2
    have hnlt : ¬ (σ i : ℕ) < k := by
      intro hlt
      exact hσi_nmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    simp only [hnlt, ↓reduceIte]
    have hnot_pos : ¬ 0 < w i := by
      intro hpos_i
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos_i⟩)
    exact le_antisymm (not_lt.mp hnot_pos) (hw.1.1 i)

/-- Every equal-weight unit nonnegative vector has the same `midTail` as the canonical
equal-weight vector of the same support size. -/
theorem midTail_eq_equalWeightMidTail_of_isEqualWeight {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : IsEqualWeightVec w) (t : ℝ) :
    midTail w t = equalWeightMidTail (supportCount w) t := by
  obtain ⟨σ, hσ⟩ := exists_perm_eq_equalWeightVec_of_isEqualWeight hw
  have hkn : supportCount w ≤ n := by
    rw [supportCount_def]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  conv_lhs => rw [hσ]
  rw [midTail_comp_equiv, midTail_equalWeightVec hkn]

/-- Every equal-weight unit nonnegative vector has the same `geTail` as `equalWeightVec n k`
where `k = supportCount w`. -/
theorem geTail_eq_equalWeight_of_isEqualWeight {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : IsEqualWeightVec w) (t : ℝ) :
    geTail w t = geTail (equalWeightVec n (supportCount w)) t := by
  obtain ⟨σ, hσ⟩ := exists_perm_eq_equalWeightVec_of_isEqualWeight hw
  conv_lhs => rw [hσ]
  rw [geTail_comp_equiv]

/-- Every equal-weight unit nonnegative vector has the same `midQuantile` as `equalWeightVec n k`
where `k = supportCount w`. -/
theorem midQuantile_eq_equalWeight_of_isEqualWeight {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : IsEqualWeightVec w) (α : ℝ) :
    midQuantile w α = midQuantile (equalWeightVec n (supportCount w)) α := by
  obtain ⟨σ, hσ⟩ := exists_perm_eq_equalWeightVec_of_isEqualWeight hw
  conv_lhs => rw [hσ]
  rw [midQuantile_comp_equiv]

/-- Binomial formula for `equalWeightMidTail k t` when `1 ≤ k`:
`M_k*(t) = 2^(-k) ∑_{m : 2m - k > t√k} C(k, m) + (1/2) 2^(-k) ∑_{m : 2m - k = t√k} C(k, m)`. -/
theorem equalWeightMidTail_eq_binomial {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    equalWeightMidTail k t =
      (2 : ℝ)⁻¹ ^ k *
          (∑ m ∈ (Finset.Iic k).filter (fun m : ℕ ↦ 2 * (m : ℝ) - k > t * Real.sqrt k),
            (k.choose m : ℝ)) +
        (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ k *
          (∑ m ∈ (Finset.Iic k).filter (fun m : ℕ ↦ 2 * (m : ℝ) - k = t * Real.sqrt k),
            (k.choose m : ℝ)) := by
  classical
  have hsqk_pos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have hsum_eq : ∀ b : Fin k → Bool,
      cubeSum (equalWeightVec k k) b =
        (2 * ((Finset.univ.filter (fun i : Fin k ↦ b i = true)).card : ℝ) - k) / Real.sqrt k := by
    intro b
    rw [cubeSum_def]
    have hterm : ∀ i : Fin k,
        equalWeightVec k k i * rademacherSign (b i) =
          (if b i then (1 : ℝ) else (-1 : ℝ)) / Real.sqrt k := by
      intro i
      rw [equalWeightVec_apply, rademacherSign_def]
      simp only [i.isLt, ↓reduceIte]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div]
    congr 1
    have hsplit : ∑ i : Fin k, (if b i then (1 : ℝ) else (-1 : ℝ)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ b i = true), (1 : ℝ) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ b i = true), (-1 : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ b i = true)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [(Finset.mem_filter.mp hi).2]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hb : b i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
        simp [hb]
    rw [hsplit]
    have hcomp_card :
        (Finset.univ.filter (fun i : Fin k ↦ ¬ b i = true)).card =
          k - (Finset.univ.filter (fun i : Fin k ↦ b i = true)).card := by
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin k ↦ b i = true))
          (Finset.univ.filter (fun i : Fin k ↦ ¬ b i = true)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have huniv : Finset.univ.filter (fun i : Fin k ↦ b i = true) ∪
          Finset.univ.filter (fun i : Fin k ↦ ¬ b i = true) = Finset.univ := by
        ext i; simp
      have hadd := Finset.card_union_of_disjoint hdisj
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hadd
      omega
    have hle_k : (Finset.univ.filter (fun i : Fin k ↦ b i = true)).card ≤ k := by
      calc (Finset.univ.filter (fun i : Fin k ↦ b i = true)).card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := Fintype.card_fin k
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
    rw [hcomp_card, Nat.cast_sub hle_k]
    ring
  have hfiber_card : ∀ m : ℕ, m ≤ k →
      (Finset.univ.filter (fun b : Fin k → Bool ↦
        (Finset.univ.filter (fun i : Fin k ↦ b i = true)).card = m)).card = k.choose m := by
    intro m hm
    let toSet : (Fin k → Bool) → Finset (Fin k) :=
      fun b ↦ Finset.univ.filter (fun i : Fin k ↦ b i = true)
    have hbij :
        (Finset.univ.filter (fun b : Fin k → Bool ↦ (toSet b).card = m)).card =
        (Finset.univ.powersetCard m : Finset (Finset (Fin k))).card := by
      refine Finset.card_bij (fun b _ ↦ toSet b) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hb⟩
      · intro b₁ _ b₂ _ h
        ext i
        have := Finset.ext_iff.mp h i
        simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
        cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp_all
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        refine ⟨fun i ↦ decide (i ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have : toSet (fun i ↦ decide (i ∈ s)) = s := by
            ext i; simp [toSet]
          rw [this]; exact hs.2
        · ext i; simp [toSet]
    rw [show (Finset.univ.filter (fun b : Fin k → Bool ↦
        (Finset.univ.filter (fun i : Fin k ↦ b i = true)).card = m)) =
        Finset.univ.filter (fun b : Fin k → Bool ↦ (toSet b).card = m) from rfl,
      hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcount_prop : ∀ P : ℝ → Prop, [DecidablePred P] →
      ((Finset.univ.filter (fun b : Fin k → Bool ↦ P (cubeSum (equalWeightVec k k) b))).card : ℝ) =
        ∑ m ∈ (Finset.Iic k).filter (fun m : ℕ ↦ P ((2 * (m : ℝ) - k) / Real.sqrt k)),
          (k.choose m : ℝ) := by
    intro P _
    have hpart : Finset.univ.filter (fun b : Fin k → Bool ↦ P (cubeSum (equalWeightVec k k) b)) =
        ((Finset.Iic k).filter (fun m : ℕ ↦ P ((2 * (m : ℝ) - k) / Real.sqrt k))).biUnion
          (fun m ↦ Finset.univ.filter (fun b : Fin k → Bool ↦
            (Finset.univ.filter (fun i : Fin k ↦ b i = true)).card = m)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Iic]
      constructor
      · intro hb
        let m := (Finset.univ.filter (fun i : Fin k ↦ b i = true)).card
        have hm : m ≤ k := by
          calc m ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
            _ = k := Fintype.card_fin k
        refine ⟨m, ⟨hm, ?_⟩, rfl⟩
        rwa [← hsum_eq b]
      · rintro ⟨m, ⟨_, hmP⟩, rfl⟩
        rwa [hsum_eq b]
    rw [hpart, Finset.card_biUnion]
    · push_cast
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hfiber_card m (Finset.mem_Iic.mp (Finset.mem_filter.mp hm).1)]
    · intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro b _ h1 h2
      exact hne (h1.symm.trans h2)
  rw [equalWeightMidTail_def, midTail_eq_sum_cube]
  have hgt := hcount_prop (fun x ↦ t < x)
  have heq := hcount_prop (fun x ↦ x = t)
  rw [hgt, heq]
  have hf1 : (Finset.Iic k).filter (fun m : ℕ ↦ t < (2 * (m : ℝ) - k) / Real.sqrt k) =
      (Finset.Iic k).filter (fun m : ℕ ↦ 2 * (m : ℝ) - k > t * Real.sqrt k) := by
    ext m
    simp [lt_div_iff₀ hsqk_pos]
  have hf2 : (Finset.Iic k).filter (fun m : ℕ ↦ (2 * (m : ℝ) - k) / Real.sqrt k = t) =
      (Finset.Iic k).filter (fun m : ℕ ↦ 2 * (m : ℝ) - k = t * Real.sqrt k) := by
    ext m
    simp [div_eq_iff hsqk_pos.ne']
  rw [hf1, hf2, pow_succ]
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  rw [inv_pow]
  field_simp [h2k]

/-- For `t ≥ 0`, `midTail w t < 1` strictly (since `midTail w t ≤ 1/2 < 1`). -/
theorem midTail_lt_one_of_nonneg {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    midTail w t < 1 :=
  (midTail_le_half w ht).trans_lt (by norm_num)

/-- For any weight vector `w` and any threshold `t ≥ -∑ i, w i`, `midTail w t < 1`. -/
theorem midTail_lt_one {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : -∑ i : Fin n, w i ≤ t) :
    midTail w t < 1 := by
  classical
  let allFalse : Fin n → Bool := fun _ ↦ false
  have hmin : cubeSum w allFalse = -∑ i : Fin n, w i := by
    simp [cubeSum_def, allFalse]
  have hle_t : cubeSum w allFalse ≤ t := hmin.symm ▸ ht
  have hnot_gt : allFalse ∉ Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact hle_t
  rw [midTail_eq_sum_cube, pow_succ]
  have hcard1 :
      (Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b)).card ≤ 2 ^ n - 1 := by
    have hss : Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b) ⊆
        Finset.univ.erase allFalse := by
      intro b hb
      exact Finset.mem_erase.mpr ⟨fun hbe ↦ hnot_gt (hbe ▸ hb), Finset.mem_univ b⟩
    calc (Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b)).card
        ≤ (Finset.univ.erase allFalse : Finset (Fin n → Bool)).card := Finset.card_le_card hss
      _ = (Finset.univ : Finset (Fin n → Bool)).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_univ _)
      _ = 2 ^ n - 1 := by simp [Fintype.card_bool, Fintype.card_fin]
  have hdisj : Disjoint (Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b))
      (Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
  have hcard2 : (Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b)).card +
      (Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t)).card ≤ 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    calc (Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b) ∪
            Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t)).card
        ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ n := by simp [Fintype.card_bool, Fintype.card_fin]
  have h2npos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  have hsum_nat : 2 * (Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b)).card +
      (Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t)).card ≤ 2 * 2 ^ n - 1 := by
    omega
  have hsum_real : 2 * ((Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b)).card : ℝ) +
      ((Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t)).card : ℝ) <
        (2 : ℝ) ^ n * 2 := by
    have hlt_nat : 2 * (Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b)).card +
        (Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t)).card < 2 ^ n * 2 := by
      omega
    exact_mod_cast hlt_nat
  have hden : (0 : ℝ) < (2 : ℝ) ^ n * 2 := by positivity
  exact (div_lt_one hden).mpr hsum_real

end PaddingAndSymmetry

/-! ### General Rademacher Probability Space Law Transfer & Hoeffding Bound -/

section LawTransfer

private lemma measurable_rademacherSign : Measurable rademacherSign := .of_discrete

private lemma map_uniformBoolCubeMeasure_rademacherSign (n : ℕ) :
    (uniformBoolCubeMeasure (Fin n)).map
        (fun (b : Fin n → Bool) (i : Fin n) ↦ rademacherSign (b i)) =
      Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) := by
  classical
  have hcoord : ∀ i : Fin n,
      HasLaw (fun b : Fin n → Bool ↦ rademacherSign (b i)) TauCeti.Probability.rademacherMeasure
        (uniformBoolCubeMeasure (Fin n)) := by
    intro i
    refine ⟨(measurable_rademacherSign.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    have hm_eval : AEMeasurable (fun b : Fin n → Bool ↦ b i) (uniformBoolCubeMeasure (Fin n)) :=
      (measurable_pi_apply i).aemeasurable
    have hcomp_eq : (fun b : Fin n → Bool ↦ rademacherSign (b i)) =
        rademacherSign ∘ (fun b : Fin n → Bool ↦ b i) := rfl
    rw [hcomp_eq,
      ← AEMeasurable.map_map_of_aemeasurable measurable_rademacherSign.aemeasurable hm_eval,
      (measurePreserving_eval_uniformBoolCubeMeasure i).map_eq]
    ext s hs
    rw [Measure.map_apply measurable_rademacherSign hs, Measure.uniformOfFinset_apply,
      TauCeti.Probability.rademacherMeasure_eq]
    simp only [Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat, _root_.add_apply,
      _root_.smul_apply, hs, Measure.dirac_apply']
    have hfilt : (Finset.univ.filter (· ∈ rademacherSign ⁻¹' s) : Finset Bool) =
        (if (1 : ℝ) ∈ s then ({true} : Finset Bool) else ∅) ∪
          (if (-1 : ℝ) ∈ s then ({false} : Finset Bool) else ∅) := by
      ext b
      cases b <;> split_ifs <;> simp_all [rademacherSign_true, rademacherSign_false]
    have hdisj : Disjoint (if (1 : ℝ) ∈ s then ({true} : Finset Bool) else ∅)
        (if (-1 : ℝ) ∈ s then ({false} : Finset Bool) else ∅) := by
      split_ifs <;> simp
    rw [hfilt, Finset.card_union_of_disjoint hdisj]
    simp only [Set.indicator_apply, Pi.one_apply, ENNReal.smul_def, smul_eq_mul]
    split_ifs with h1 hm1
    · simp only [Finset.card_singleton, Nat.cast_add, Nat.cast_one, mul_one]
      have htwo : ((1 : ℝ≥0∞) + 1) / 2 = 1 := by
        rw [one_add_one_eq_two, ENNReal.div_self two_ne_zero (by simp)]
      rw [htwo, ← ENNReal.coe_add]
      norm_num
    · simp
    · simp
    · simp
  have hind : iIndepFun (fun i (b : Fin n → Bool) ↦ rademacherSign (b i))
      (uniformBoolCubeMeasure (Fin n)) :=
    (iIndepFun_eval_uniformBoolCubeMeasure (Fin n)).comp (fun _ ↦ rademacherSign)
      (fun _ ↦ measurable_rademacherSign)
  exact (hind.hasLaw_pi hcoord).map_eq

/-- Law invariance for weighted Rademacher sums: on any probability space `(Ω, P)` supporting
independent random variables `ε : Fin n → Ω → ℝ` each distributed as `rademacherMeasure`, the
strict exceedance, equality, non-strict exceedance, and mid-tail probabilities of
`weightedRademacherSum w (fun i ↦ ε i ω)` agree with those of `cubeSum w` on
`uniformBoolCubeMeasure (Fin n)`. -/
theorem midTail_cube_eq_general {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    {ε : Fin n → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) (t : ℝ) :
    P.real {ω | t < weightedRademacherSum w (fun i ↦ ε i ω)} = strictTail w t ∧
      P.real {ω | weightedRademacherSum w (fun i ↦ ε i ω) = t} =
        (uniformBoolCubeMeasure (Fin n)).real {b | cubeSum w b = t} ∧
      P.real {ω | t ≤ weightedRademacherSum w (fun i ↦ ε i ω)} = geTail w t ∧
      P.real {ω | t < weightedRademacherSum w (fun i ↦ ε i ω)} +
          (1 / 2 : ℝ) * P.real {ω | weightedRademacherSum w (fun i ↦ ε i ω) = t} =
        midTail w t := by
  have hpi_P : HasLaw (fun ω i ↦ ε i ω)
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) P :=
    hind.hasLaw_pi hlaw
  have hpi_cube : HasLaw (fun (b : Fin n → Bool) (i : Fin n) ↦ rademacherSign (b i))
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
      (uniformBoolCubeMeasure (Fin n)) :=
    { aemeasurable := (Measurable.of_eval fun i ↦
        measurable_rademacherSign.comp (measurable_pi_apply i)).aemeasurable
      map_eq := map_uniformBoolCubeMeasure_rademacherSign n }
  have hcont : Continuous (fun x : Fin n → ℝ ↦ weightedRademacherSum w x) := by
    simp_rw [funext (weightedRademacherSum_def w)]
    fun_prop
  have hmeas_sum : Measurable (fun x : Fin n → ℝ ↦ weightedRademacherSum w x) :=
    hcont.measurable
  have hmap_real : ∀ s : Set (Fin n → ℝ), MeasurableSet s →
      P.real ((fun ω i ↦ ε i ω) ⁻¹' s) =
        (uniformBoolCubeMeasure (Fin n)).real
          ((fun (b : Fin n → Bool) (i : Fin n) ↦ rademacherSign (b i)) ⁻¹' s) := by
    intro s hs
    have h1 := hpi_P.measureReal_eq hs
    have h2 := hpi_cube.measureReal_eq hs
    simpa [Set.preimage] using h1.trans h2.symm
  have h1 : P.real {ω | t < weightedRademacherSum w (fun i ↦ ε i ω)} = strictTail w t := by
    rw [strictTail_def]
    exact hmap_real ((fun x : Fin n → ℝ ↦ weightedRademacherSum w x) ⁻¹' Set.Ioi t)
      (hmeas_sum measurableSet_Ioi)
  have h2 : P.real {ω | weightedRademacherSum w (fun i ↦ ε i ω) = t} =
      (uniformBoolCubeMeasure (Fin n)).real {b | cubeSum w b = t} :=
    hmap_real ((fun x : Fin n → ℝ ↦ weightedRademacherSum w x) ⁻¹' {t})
      (hmeas_sum (measurableSet_singleton t))
  have h3 : P.real {ω | t ≤ weightedRademacherSum w (fun i ↦ ε i ω)} = geTail w t := by
    rw [geTail_def]
    exact hmap_real ((fun x : Fin n → ℝ ↦ weightedRademacherSum w x) ⁻¹' Set.Ici t)
      (hmeas_sum measurableSet_Ici)
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1, h2, strictTail_def, midTail_def]

/-- Hoeffding's sub-Gaussian bound: for any unit-norm weight vector `w : EuclideanSpace ℝ (Fin n)`
(`‖w‖ = 1`) and any `t ≥ 0`, both `geTail w t` and `midTail w t` are at most `exp (-t^2 / 2)`. -/
theorem hoeffding_bound {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    geTail w t ≤ Real.exp (-t ^ 2 / 2) ∧ midTail w t ≤ Real.exp (-t ^ 2 / 2) := by
  let X : Fin n → (Fin n → Bool) → ℝ := fun i b ↦ rademacherSign (b i)
  have hind : iIndepFun X (uniformBoolCubeMeasure (Fin n)) :=
    (iIndepFun_eval_uniformBoolCubeMeasure (Fin n)).comp (fun _ ↦ rademacherSign)
      (fun _ ↦ measurable_rademacherSign)
  have hind_mul : iIndepFun (fun i b ↦ w i * X i b) (uniformBoolCubeMeasure (Fin n)) :=
    hind.comp (fun i x ↦ w i * x) (fun i ↦ measurable_const_mul (w i))
  have hsubG_mul : ∀ i : Fin n,
      HasSubgaussianMGF (fun b ↦ w i * X i b) (‖w i‖₊ ^ 2) (uniformBoolCubeMeasure (Fin n)) := by
    intro i
    have hm : AEMeasurable (fun b ↦ w i * X i b) (uniformBoolCubeMeasure (Fin n)) :=
      ((measurable_const_mul (w i)).comp
        (measurable_rademacherSign.comp (measurable_pi_apply i))).aemeasurable
    have hbd : ∀ᵐ b ∂uniformBoolCubeMeasure (Fin n),
        w i * X i b ∈ Set.Icc (-|w i|) |w i| :=
      ae_of_all _ fun b ↦ by
        cases hbi : b i <;> simp [X, hbi, neg_abs_le, le_abs_self, neg_le_abs]
    have hint0 : (uniformBoolCubeMeasure (Fin n))[fun b ↦ w i * X i b] = 0 := by
      have hi_ite : (fun b ↦ w i * X i b) =
          fun b ↦ if b i then w i else (-w i) := by
        ext b
        cases hbi : b i <;> simp [X, hbi]
      rw [hi_ite, integral_ite_eval_uniformBoolCubeMeasure]
      ring
    have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm hbd hint0
    have hc : (‖|w i| - (-|w i|)‖₊ / 2) ^ 2 = ‖w i‖₊ ^ 2 := by
      ext
      simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
        NNReal.coe_ofNat, sub_neg_eq_add]
      rw [← two_mul, abs_mul, abs_of_pos two_pos, abs_abs, mul_div_cancel_left₀ _ two_ne_zero]
    rwa [hc] at hsg
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_mul
    (s := (Finset.univ : Finset (Fin n))) (fun i _ ↦ hsubG_mul i) ht
  have hsum_eq : (∑ i ∈ (Finset.univ : Finset (Fin n)), (‖w i‖₊ ^ 2 : ℝ≥0)) = 1 := by
    rw [← NNReal.coe_inj, NNReal.coe_sum]
    have hnn : 0 ≤ ∑ i : Fin n, ‖w i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq := congrArg (· ^ 2) hw
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt hnn, one_pow] at hsq
    simpa using hsq
  simp only [hsum_eq, NNReal.coe_one, mul_one] at hhoeff
  have hge : geTail w t ≤ Real.exp (-t ^ 2 / 2) := by
    rw [geTail_def]
    simpa [cubeSum_def, weightedRademacherSum_def, X] using hhoeff
  exact ⟨hge, (midTail_le_geTail w t).trans hge⟩

/-- Hoeffding's sub-Gaussian upper bound transferred to an arbitrary probability space `(Ω, P)`
carrying independent Rademacher random variables. -/
theorem hoeffding_bound_general {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ = 1)
    {ε : Fin n → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ weightedRademacherSum w (fun i ↦ ε i ω)} ≤ Real.exp (-t ^ 2 / 2) ∧
      P.real {ω | t < weightedRademacherSum w (fun i ↦ ε i ω)} +
        (1 / 2 : ℝ) * P.real {ω | weightedRademacherSum w (fun i ↦ ε i ω) = t} ≤
          Real.exp (-t ^ 2 / 2) := by
  have hlaw_eq := midTail_cube_eq_general w hind hlaw t
  have hbd := hoeffding_bound hw ht
  exact ⟨hlaw_eq.2.2.1.symm ▸ hbd.1, hlaw_eq.2.2.2.symm ▸ hbd.2⟩

end LawTransfer

/-! ### Mid-Quantile and Equal-Weight Envelope APIs -/

section MidQuantileAndEnvelope

/-- If `0 < α`, then `{t : ℝ | α ≤ midTail w t}` is bounded above. -/
theorem bddAbove_setOf_le_midTail {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α) :
    BddAbove {t : ℝ | α ≤ midTail w t} := by
  refine ⟨∑ i : Fin n, |w i|, fun t ht ↦ ?_⟩
  by_contra hlt
  have hgt : ∑ i : Fin n, |w i| < t := not_le.mp hlt
  have h1 : Finset.univ.filter (fun b : Fin n → Bool ↦ t < cubeSum w b) = ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_lt]
    exact (cubeSum_le_sum_abs w b).trans hgt.le
  have h2 : Finset.univ.filter (fun b : Fin n → Bool ↦ cubeSum w b = t) = ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact ((cubeSum_le_sum_abs w b).trans_lt hgt).ne
  have hm0 : midTail w t = 0 := by
    rw [midTail_eq_sum_cube, h1, h2]
    simp
  have hle : α ≤ 0 := hm0 ▸ ht
  linarith

/-- For `α < 1`, the level set `{t : ℝ | α ≤ midTail w t}` is nonempty. -/
theorem nonempty_setOf_le_midTail {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α < 1) :
    {t : ℝ | α ≤ midTail w t}.Nonempty := by
  refine ⟨-(∑ i : Fin n, |w i|) - 1, ?_⟩
  have hm1 : midTail w (-(∑ i : Fin n, |w i|) - 1) = 1 := by
    have hgt : ∑ i : Fin n, |w i| < ∑ i : Fin n, |w i| + 1 := by linarith
    have h1 : Finset.univ.filter (fun b : Fin n → Bool ↦
        (∑ i : Fin n, |w i| + 1) < cubeSum w b) = ∅ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt]
      exact (cubeSum_le_sum_abs w b).trans hgt.le
    have h2 : Finset.univ.filter (fun b : Fin n → Bool ↦
        cubeSum w b = ∑ i : Fin n, |w i| + 1) = ∅ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact ((cubeSum_le_sum_abs w b).trans_lt hgt).ne
    have hneg : midTail w (∑ i : Fin n, |w i| + 1) = 0 := by
      rw [midTail_eq_sum_cube, h1, h2]
      simp
    have hsym := midTail_add_midTail_neg w (∑ i : Fin n, |w i| + 1)
    have heq : -(∑ i : Fin n, |w i| + 1) = -(∑ i : Fin n, |w i|) - 1 := by ring
    rw [heq] at hsym
    linarith
  change α ≤ midTail w (-(∑ i : Fin n, |w i|) - 1)
  linarith

/-- `midQuantile w α ≤ x` whenever every threshold `t > x` satisfies `midTail w t < α`. -/
theorem midQuantile_le_of_forall_gt_lt {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) {α x : ℝ}
    (hα1 : α < 1) (hx : ∀ t > x, midTail w t < α) :
    midQuantile w α ≤ x := by
  rw [midQuantile_def]
  refine csSup_le (nonempty_setOf_le_midTail w hα1) fun t ht ↦ ?_
  by_contra hxt
  exact (not_le_of_gt (hx t (not_le.mp hxt))) ht

/-- Upper-bound characterization: if `midTail w x < α`, then `midQuantile w α ≤ x`. -/
theorem midQuantile_le_of_midTail_lt {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) {α x : ℝ}
    (hα1 : α < 1) (hx : midTail w x < α) :
    midQuantile w α ≤ x :=
  midQuantile_le_of_forall_gt_lt w hα1 fun _ ht ↦ (antitone_midTail w ht.le).trans_lt hx

/-- Lower-bound characterization: if `α ≤ midTail w x` with `0 < α`, then
`x ≤ midQuantile w α`. -/
theorem le_midQuantile_of_le_midTail {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) {α x : ℝ}
    (hα0 : 0 < α) (hx : α ≤ midTail w x) :
    x ≤ midQuantile w α := by
  rw [midQuantile_def]
  exact le_csSup (bddAbove_setOf_le_midTail w hα0) hx

/-- Pointwise comparison of `midTail` functions transfers directly to `midQuantile`. -/
theorem midQuantile_le_of_midTail_le {n m : ℕ} (w₁ : EuclideanSpace ℝ (Fin n))
    (w₂ : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hle : ∀ t : ℝ, midTail w₁ t ≤ midTail w₂ t) :
    midQuantile w₁ α ≤ midQuantile w₂ α := by
  rw [midQuantile_def, midQuantile_def]
  exact csSup_le_csSup (bddAbove_setOf_le_midTail w₂ hα0) (nonempty_setOf_le_midTail w₁ hα1)
    fun t ht ↦ ht.trans (hle t)

/-- If `midTail w x < α` while `∀ y < x, α ≤ midTail w y` (for `0 < α < 1`), then
`midQuantile w α = x`. -/
theorem midQuantile_eq_of_lt_of_left_ge {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx_ub : midTail w x < α)
    (hx_lb : ∀ y < x, α ≤ midTail w y) :
    midQuantile w α = x := by
  refine le_antisymm (midQuantile_le_of_midTail_lt w hα1 hx_ub) ?_
  refine le_of_forall_lt fun y hy ↦ ?_
  have hy_mid : y < (y + x) / 2 := by linarith
  have hmid_lt : (y + x) / 2 < x := by linarith
  exact hy_mid.trans_le (le_midQuantile_of_le_midTail w hα0 (hx_lb ((y + x) / 2) hmid_lt))

/-- Tail dominance `midTail w t ≤ maxEqualWeightMidTail n t` for all `t > 0` implies
mid-quantile dominance `midQuantile w α ≤ sup_{1 ≤ k ≤ n} midQuantile (equalWeightVec n k) α`
for every `α ∈ (0, 1/2)`. -/
theorem midQuantile_le_max_equalWeight_of_tail_dom {n : ℕ} (hn : 1 ≤ n)
    (w : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    (htail : ∀ t > 0, midTail w t ≤ maxEqualWeightMidTail n t) :
    ∃ k ∈ Finset.Icc 1 n, midQuantile w α ≤ midQuantile (equalWeightVec n k) α := by
  let q := fun k : ℕ ↦ midQuantile (equalWeightVec n k) α
  let S := Finset.Icc 1 n
  have hSne : S.Nonempty := Finset.nonempty_Icc.mpr hn
  obtain ⟨k₀, hk₀S, hk₀_max⟩ := Finset.exists_max_image S q hSne
  refine ⟨k₀, hk₀S, ?_⟩
  have hq0_nn : 0 ≤ q k₀ := by
    refine le_midQuantile_of_le_midTail (equalWeightVec n k₀) hα0 ?_
    rw [midTail_zero]
    exact hαhalf.le
  refine midQuantile_le_of_forall_gt_lt w (hαhalf.trans (by norm_num)) fun t ht ↦ ?_
  have ht_pos : 0 < t := lt_of_le_of_lt hq0_nn ht
  have hmax_lt : maxEqualWeightMidTail n t < α := by
    rw [maxEqualWeightMidTail_def]
    split_ifs
    rw [Finset.sup'_lt_iff (Finset.nonempty_Icc.mpr hn)]
    intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    have hqt : q k < t := (hk₀_max k hk).trans_lt ht
    by_contra hge
    have hα_le : α ≤ midTail (equalWeightVec n k) t := by
      rw [midTail_equalWeightVec hk_mem.2]
      exact not_lt.mp hge
    have hle_q := le_midQuantile_of_le_midTail (equalWeightVec n k) hα0 hα_le
    exact (not_le_of_gt hqt) hle_q
  exact (htail t ht_pos).trans_lt hmax_lt

/-- Explicit piecewise formula for `midTail (equalWeightVec 1 1) t`. -/
theorem midTail_fin1_unit (t : ℝ) :
    let w : EuclideanSpace ℝ (Fin 1) := equalWeightVec 1 1
    midTail w t =
      if t < -1 then 1
      else if t = -1 then 3 / 4
      else if t < 1 then 1 / 2
      else if t = 1 then 1 / 4
      else 0 := by
  intro w
  have hw0 : w 0 = 1 := by simp [w, equalWeightVec_apply]
  have hsum : ∀ b : Fin 1 → Bool, cubeSum w b = if b 0 then 1 else -1 := fun b ↦ by
    cases hb : b 0 <;> simp [cubeSum_def, hw0, hb]
  rw [midTail_eq_sum_cube]
  have hcard : ∀ P : ℝ → Prop, [DecidablePred P] →
      ((Finset.univ.filter (fun b : Fin 1 → Bool ↦ P (cubeSum w b))).card : ℝ) =
        (if P 1 then (1 : ℝ) else 0) + (if P (-1) then 1 else 0) := by
    intro P _
    have hlt_filter : Finset.univ.filter (fun b : Fin 1 → Bool ↦ P (cubeSum w b)) =
        (if P 1 then {fun _ ↦ true} else ∅) ∪ (if P (-1) then {fun _ ↦ false} else ∅) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rw [hsum b]
      cases hb : b 0
      · have hbeq : b = fun _ ↦ false := by ext i; fin_cases i; exact hb
        have hne : b ≠ fun _ ↦ true := by intro h; rw [congrFun h 0] at hb; cases hb
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hne_c : (fun _ : Fin 1 ↦ false) ≠ (fun _ ↦ true) := fun h ↦ hne (hbeq.trans h)
        by_cases hp1 : P 1 <;> by_cases hpm1 : P (-1) <;> simp [hp1, hpm1, hbeq, hne_c]
      · have hbeq : b = fun _ ↦ true := by ext i; fin_cases i; exact hb
        have hne : b ≠ fun _ ↦ false := by intro h; rw [congrFun h 0] at hb; cases hb
        simp only [↓reduceIte]
        have hne_c : (fun _ : Fin 1 ↦ true) ≠ (fun _ ↦ false) :=
          fun h ↦ hne (hbeq.trans h)
        by_cases hp1 : P 1 <;> by_cases hpm1 : P (-1) <;>
          simp [hp1, hpm1, hbeq, hne_c]
    have hdisj :
        Disjoint (if P 1 then ({fun _ : Fin 1 ↦ true} : Finset (Fin 1 → Bool)) else ∅)
          (if P (-1) then {fun _ ↦ false} else ∅) := by
      split_ifs with hp1 hpm1 <;>
        simp only [Finset.disjoint_empty_left, Finset.disjoint_empty_right,
          Finset.disjoint_singleton_left, Finset.mem_singleton]
      intro h; have := congrFun h 0; cases this
    rw [hlt_filter, Finset.card_union_of_disjoint hdisj]
    push_cast
    split_ifs <;> simp
  classical
  rw [hcard (fun x ↦ t < x), hcard (fun x ↦ x = t)]
  by_cases h1 : t < -1
  · have h1' : t < 1 := h1.trans (by norm_num)
    have hn1 : (-1 : ℝ) ≠ t := h1.ne'
    have hp1 : (1 : ℝ) ≠ t := h1'.ne'
    simp [h1, h1', hn1, hp1]
    norm_num
  · by_cases h2 : t = -1
    · subst h2; norm_num
    · have hgt1 : -1 < t := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      by_cases h3 : t < 1
      · have h1_not : ¬ (t < -1) := h1
        have hp1 : (1 : ℝ) ≠ t := h3.ne'
        have hn1 : (-1 : ℝ) ≠ t := hgt1.ne
        simp [h1_not, h2, h3, hp1, hn1]
        norm_num
      · by_cases h4 : t = 1
        · subst h4; norm_num
        · have hgt2 : 1 < t := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
          have h1_not : ¬ (t < 1) := h3
          have hm1_not : ¬ (t < -1) := h1
          have hp1 : (1 : ℝ) ≠ t := hgt2.ne
          have hn1 : (-1 : ℝ) ≠ t := by linarith
          simp [h1_not, h2, h4, hm1_not, hp1, hn1]

end MidQuantileAndEnvelope

/-! ### Compiled-Source Statement Discrepancy Witnesses -/

section SourceErrataWitnesses

/-- For any `α ∈ (1/4, 1/2]` and the unit weight vector `w = equalWeightVec 1 1`, the upper
level set `{t : ℝ | α ≤ midTail w t}` equals `Set.Iio 1` (`(-∞, 1)`), which has supremum `1`
(`midQuantile w α = 1`) but no maximum element. -/
theorem rademacher_sum2_literal_not_attained_of_mem_Ioc
    {α : ℝ} (hα : α ∈ Set.Ioc (1 / 4 : ℝ) (1 / 2)) :
    let w : EuclideanSpace ℝ (Fin 1) := equalWeightVec 1 1
    IsUnitNonnegWeight w ∧
      {t : ℝ | α ≤ midTail w t} = Set.Iio 1 ∧
      ¬ (∃ m ∈ {t : ℝ | α ≤ midTail w t},
          ∀ t ∈ {t : ℝ | α ≤ midTail w t}, t ≤ m) ∧
      midQuantile w α = 1 := by
  intro w
  rcases hα with ⟨hα_gt, hα_le⟩
  have hset : {t : ℝ | α ≤ midTail w t} = Set.Iio 1 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    rw [midTail_fin1_unit]
    split_ifs with h1 h2 h3 h4 <;> constructor <;> intro h <;> linarith
  refine ⟨isUnitNonnegWeight_equalWeightVec le_rfl le_rfl, hset, ?_, ?_⟩
  · rintro ⟨m, hm1, hm2⟩
    rw [hset] at hm1 hm2
    have hm_lt : m < 1 := hm1
    have hm_le : (m + 1) / 2 ≤ m := hm2 ((m + 1) / 2) (by change (m + 1) / 2 < 1; linarith)
    linarith
  · rw [midQuantile_def, hset, csSup_Iio]

/-- Concrete witness at `α = 3/8 ∈ (0, 1/2)` showing that `{t : ℝ | 3/8 ≤ midTail w t}` for
`w = equalWeightVec 1 1` equals `Set.Iio 1`, has supremum `1`, and has no maximum element. -/
theorem rademacher_sum2_literal_not_attained_three_eighths :
    let w : EuclideanSpace ℝ (Fin 1) := equalWeightVec 1 1
    (0 : ℝ) < 3 / 8 ∧ (3 / 8 : ℝ) < 1 / 2 ∧
      IsUnitNonnegWeight w ∧
      {t : ℝ | (3 / 8 : ℝ) ≤ midTail w t} = Set.Iio 1 ∧
      ¬ (∃ m ∈ {t : ℝ | (3 / 8 : ℝ) ≤ midTail w t},
          ∀ t ∈ {t : ℝ | (3 / 8 : ℝ) ≤ midTail w t}, t ≤ m) ∧
      midQuantile w (3 / 8) = 1 := by
  have h := rademacher_sum2_literal_not_attained_of_mem_Ioc (α := (3 / 8 : ℝ))
    ⟨by norm_num, by norm_num⟩
  exact ⟨by norm_num, by norm_num, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Concrete witness under the standing hypothesis `α ∈ (0, 1/2)` (`α = 3/8`) showing that the
supremum defining `midQuantile` is not attained as a maximum. -/
theorem rademacher_sum2_literal_not_attained :
    let w : EuclideanSpace ℝ (Fin 1) := equalWeightVec 1 1
    (0 : ℝ) < 3 / 8 ∧ (3 / 8 : ℝ) < 1 / 2 ∧
      IsUnitNonnegWeight w ∧
      {t : ℝ | (3 / 8 : ℝ) ≤ midTail w t} = Set.Iio 1 ∧
      ¬ (∃ m ∈ {t : ℝ | (3 / 8 : ℝ) ≤ midTail w t},
          ∀ t ∈ {t : ℝ | (3 / 8 : ℝ) ≤ midTail w t}, t ≤ m) ∧
      midQuantile w (3 / 8) = 1 :=
  rademacher_sum2_literal_not_attained_three_eighths

/-- Concrete witness distinguishing the tail-probability envelope `maxEqualWeightMidTail 1 1 = 1/4`
from the mid-quantile `midQuantile (equalWeightVec 1 1) (1/4) = 1`. -/
theorem main_problem_midTail_vs_midQuantile_distinct :
    let w : EuclideanSpace ℝ (Fin 1) := equalWeightVec 1 1
    IsUnitNonnegWeight w ∧
      maxEqualWeightMidTail 1 1 = 1 / 4 ∧
      midQuantile w (1 / 4) = 1 ∧
      maxEqualWeightMidTail 1 1 ≠ midQuantile w (1 / 4) := by
  intro w
  have hmax : maxEqualWeightMidTail 1 1 = 1 / 4 := by
    rw [maxEqualWeightMidTail_def]
    split_ifs with h
    · simp only [Finset.Icc_self, Finset.sup'_singleton, equalWeightMidTail_def]
      rw [midTail_fin1_unit]
      norm_num
    · omega
  have hq : midQuantile w (1 / 4) = 1 := by
    refine le_antisymm ?_ ?_
    · refine midQuantile_le_of_forall_gt_lt w (by norm_num) fun t ht ↦ ?_
      change midTail (equalWeightVec 1 1) t < 1 / 4
      rw [midTail_fin1_unit]
      split_ifs <;> linarith
    · refine le_midQuantile_of_le_midTail w (by norm_num) ?_
      change 1 / 4 ≤ midTail (equalWeightVec 1 1) 1
      rw [midTail_fin1_unit]
      norm_num
  exact ⟨isUnitNonnegWeight_equalWeightVec le_rfl le_rfl, hmax, hq, by rw [hmax, hq]; norm_num⟩

end SourceErrataWitnesses

end Papers.arxiv_2508_13226
