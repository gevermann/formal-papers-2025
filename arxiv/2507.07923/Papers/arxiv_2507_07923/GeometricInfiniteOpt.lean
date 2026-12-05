module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabhat Tamrakar, Bismark Bimpong, S. K.
   Katiyar, Sayandip Pandit, Mrinal Kanti Roychowdhury, "Optimal Sets and Quantization Errors
   under Geometric Constraints for Discrete Distributions", arXiv:2507.07923v2,
   https://arxiv.org/abs/2507.07923v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Papers.arxiv_2507_07923.RealQuantization
public import Papers.arxiv_2507_07923.GeometricInfinite

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Constrained Quantization on Straight Lines for the Geometric Distribution (`arXiv:2507.07923v2`)

Part 2 of Section 6 of Prabhat Tamrakar, Bismark Bimpong, S. K. Katiyar,
Sayandip Pandit, and Mrinal Kanti Roychowdhury, *"Optimal Sets and Quantization Errors under
Geometric Constraints for Discrete Distributions"* (`arXiv:2507.07923v2`), continuing
`Papers/arxiv_2507_07923/GeometricInfinite.lean`:

- Shifted candidate sets `optCandA`, `optCandB` and complete uniqueness/attainment across all
  `n ≥ 1`,
- Classification of unconstrained `n`-mean sets and constrained `n`-point sets on
  `geomLine m c` for `n = 2`, `n = 3`, and `n ≥ 4` (`Theorem \label{Theo2}(2)–(4)`),
- Limiting constrained quantization error `Q_∞(μ; L) = (c^2 + 4 c m + 6 m^2) / (1 + m^2)` and
  constrained quantization dimension `D(μ; L) = 0` (`Theorem \label{Theo3}`),
- Horizontal-axis equivalence `L : y = 0` and unconstrained quantization dimension `D(μ) = 0`
  (`Remark \label{remark467}`).

## Source correspondence

- `Pbt.tex` (Section 6):
  - `Theorem \label{Theo2}(2)–(4)`:
    `unconstrainedQuantizationError_geomMeasureℝ_two`,
    `unconstrainedQuantizationError_geomMeasureℝ_three`,
    `unconstrainedQuantizationError_geomMeasureℝ_ge_four`,
    `isUnconstrainedOptimalSet_geomMeasureℝ_two_iff`,
    `isUnconstrainedOptimalSet_geomMeasureℝ_three_iff`,
    `isUnconstrainedOptimalSet_geomMeasureℝ_ge_four_iff`,
    `constrainedQuantizationError_geomLine_two`, `constrainedQuantizationError_geomLine_three`,
    `constrainedQuantizationError_geomLine_ge_four`,
    `isConstrainedOptimalSet_geomLine_two_iff`, `isConstrainedOptimalSet_geomLine_three_iff`,
    `isConstrainedOptimalSet_geomLine_ge_four_iff`.
  - `Theorem \label{Theo3}`:
    `constrainedQuantizationLimit_geomLine`, `hasConstrainedQuantizationDim_geomLine_zero`.
  - `Remark \label{remark467}`:
    `geomLine_zero_zero_eq_range_toPlane`,
    `constrainedQuantizationError_univ_eq_unconstrainedQuantizationError`,
    `constrainedQuantizationLimit_univ_eq_zero`, `hasConstrainedQuantizationDim_univ_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2507_07923

/-! ### 1. Shifted candidate sets and general classification (`Theorem \label{Theo2}`) -/

/-- Uniqueness of the `2`-point equality-attaining set for `geomTailDist`. -/
theorem geomTailDist_two_eq (k : ℕ) (γ : Finset ℝ) (hγ : γ.Nonempty)
    (hcard : γ.card ≤ 2) (hq : geomTailDist k γ hγ = (1 / 2 : ℝ) ^ k * (2 / 3)) :
    γ = {(k : ℝ) + 4 / 3, (k : ℝ) + 4} := by
  have hk_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  rcases geomTailDist_split k hγ with
    ⟨t₁, _, _, heq⟩ | ⟨t₁, _, γ', hγ', m, hm, hcard', hins, heq⟩
  · nlinarith [sq_nonneg ((k : ℝ) + 2 - t₁)]
  · have ih_ge := geomTailDist_ge 1 le_rfl (k + m) γ' hγ' (by omega)
    rw [show (1 / 2 : ℝ) ^ (k + m) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ m by ring] at ih_ge
    have hm_eq : m = 2 := by
      by_contra hne
      rcases lt_trichotomy m 2 with hm1 | h2 | hm2
      · have hm1' : m = 1 := by omega
        rw [hm1', unitBlockEr_one] at heq
        have hbw : 0 ≤ unitBlockWeight 1 * ((k : ℝ) + unitBlockAv 1 - t₁) ^ 2 :=
          mul_nonneg (unitBlockWeight_pos (by omega)).le (sq_nonneg _)
        rw [hm1', optTailErr_one] at ih_ge; nlinarith
      · exact hne h2
      · rcases eq_or_lt_of_le (by omega : 3 ≤ m) with rfl | hm3
        · rw [unitBlockEr_three] at heq
          rw [optTailErr_one] at ih_ge
          have hbw : 0 ≤ unitBlockWeight 3 * ((k : ℝ) + unitBlockAv 3 - t₁) ^ 2 :=
            mul_nonneg (unitBlockWeight_pos (by omega)).le (sq_nonneg _)
          nlinarith
        · have h97 := unitBlockEr_four ▸ unitBlockEr_le_of_le (by omega) hm3
          have hbw : 0 ≤ unitBlockWeight m * ((k : ℝ) + unitBlockAv m - t₁) ^ 2 :=
            mul_nonneg (unitBlockWeight_pos hm).le (sq_nonneg _)
          have htail0 : 0 ≤ geomTailDist (k + m) γ' hγ' := tsum_nonneg fun n ↦
            mul_nonneg (by positivity) (Finset.le_inf' hγ' _ fun _ _ ↦ sq_nonneg _)
          nlinarith
    subst hm_eq
    rw [unitBlockEr_two, unitBlockAv_two] at heq
    rw [optTailErr_one] at ih_ge
    obtain ⟨hd, htail'⟩ := tail_split_eq_extract hk_pos (unitBlockWeight_pos (by omega))
      ih_ge (heq.symm.trans hq) (by field_simp [hk_pos.ne']; ring_nf; exact le_rfl)
    have ht₁ : t₁ = (k : ℝ) + 4 / 3 := by linarith
    have htail'' : geomTailDist (k + 2) γ' hγ' = (1 / 2 : ℝ) ^ (k + 2) * 2 := by rw [htail']; ring
    have ih_eq := geomTailDist_one_eq (k + 2) γ' hγ' (by omega) htail''
    have hcard_eq : γ'.card = γ.card - 1 := by have := hγ'.card_pos; omega
    rw [(hins hcard_eq).1, ht₁, ih_eq]
    simp only [Nat.cast_add, Nat.cast_ofNat]; ring_nf

/-- Exact unconstrained `2`nd quantization error `Q_2^{(u)}(μ) = 2 / 3` for `geomMeasureℝ`. -/
theorem unconstrainedQuantizationError_geomMeasureℝ_two :
    unconstrainedQuantizationError geomMeasureℝ 2 = 2 / 3 := by
  refine le_antisymm ?_ ?_
  · have hcard : ({4 / 3, 4} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
    have hle := unconstrainedQuantizationError_le (μℝ := geomMeasureℝ) (by omega) hcard.le
    have hq : realDistortionError geomMeasureℝ (({4 / 3, 4} : Finset ℝ) : Set ℝ) = 2 / 3 := by
      have himg : ({4 / 3, 4} : Finset ℝ) =
          ({4 / 3, 4} : Finset ℝ).image (fun x ↦ ((0 : ℕ) : ℝ) + x) := by simp
      rw [himg, ← geomTailDist_zero _ (by simp), geomTailDist_optCandA_two 0, optTailErr_two]
      ring
    linarith
  · refine le_unconstrainedQuantizationError (by omega) fun γ h1 hcard ↦ ?_
    have hγ : γ.Nonempty := Finset.card_pos.1 (by omega)
    rw [← geomTailDist_zero γ hγ]
    have hge := geomTailDist_ge 2 (by omega) 0 γ hγ hcard
    rw [pow_zero, one_mul, optTailErr_two] at hge; exact hge

/-- Characterization of unconstrained optimal `2`-mean sets for `geomMeasureℝ`. -/
theorem isUnconstrainedOptimalSet_geomMeasureℝ_two_iff (γ : Finset ℝ) :
    IsUnconstrainedOptimalSet geomMeasureℝ 2 γ ↔ γ = {4 / 3, 4} := by
  rw [isUnconstrainedOptimalSet_iff, unconstrainedQuantizationError_geomMeasureℝ_two]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hcard, hq, _⟩
    have hγ : γ.Nonempty := Finset.card_pos.1 (by omega)
    rw [← geomTailDist_zero γ hγ] at hq
    simpa using geomTailDist_two_eq 0 γ hγ hcard.le (by simpa using hq)
  · rintro rfl
    refine ⟨by omega, Finset.card_pair (by norm_num), ?_, fun t ht ↦ ?_⟩
    · have himg : ({4 / 3, 4} : Finset ℝ) =
        ({4 / 3, 4} : Finset ℝ).image (fun x ↦ ((0 : ℕ) : ℝ) + x) := by simp
      rw [himg, ← geomTailDist_zero _ (by simp), geomTailDist_optCandA_two 0, optTailErr_two]
      ring
    · have hms := (Metric.isOpen_openVoronoiCell_of_finite
        ({4 / 3, 4} : Finset ℝ).finite_toSet t).measurableSet
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · refine geomMeasureℝ_pos_of_nat_mem hms 0
          (mem_openVoronoiCell_real_iff_sq.2 fun s hs hne ↦ ?_)
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff] at hs
        rcases hs with rfl | rfl
        · exact absurd rfl hne
        · norm_num
      · refine geomMeasureℝ_pos_of_nat_mem hms 2
          (mem_openVoronoiCell_real_iff_sq.2 fun s hs hne ↦ ?_)
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff] at hs
        rcases hs with rfl | rfl
        · norm_num
        · exact absurd rfl hne

/-- Exact `2`nd constrained quantization error `Q_2^{(c)}` on `geomLine m c`. -/
theorem constrainedQuantizationError_geomLine_two (m c : ℝ) :
    constrainedQuantizationError geomMeasure (geomLine m c) 2 =
      (3 * c ^ 2 + 12 * c * m + 18 * m ^ 2 + 2) / (3 * m ^ 2 + 3) := by
  rw [constrainedQuantizationError_geomLine m c (by omega),
    unconstrainedQuantizationError_geomMeasureℝ_two]
  have hden : m ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Characterization of constrained optimal `2`-point sets on `geomLine m c`. -/
theorem isConstrainedOptimalSet_geomLine_two_iff (m c : ℝ)
    (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet geomMeasure (geomLine m c) 2 β ↔
      β = {mkPlane ((4 - 3 * c * m) / (3 * m ^ 2 + 3)) ((c + 4 * m / 3) / (m ^ 2 + 1)),
        mkPlane ((4 - c * m) / (m ^ 2 + 1)) ((c + 4 * m) / (m ^ 2 + 1))} := by
  rw [isConstrainedOptimalSet_geomLine_iff]
  simp_rw [isUnconstrainedOptimalSet_geomMeasureℝ_two_iff, exists_eq_left, Finset.image_insert,
    Finset.image_singleton]
  have hd1 : m ^ 2 + 1 ≠ 0 := by positivity
  have hd2 : 3 * m ^ 2 + 3 ≠ 0 := by positivity
  rw [geomProjU_eq_mkPlane_of (u := (4 - 3 * c * m) / (3 * m ^ 2 + 3))
      (v := (c + 4 * m / 3) / (m ^ 2 + 1))
      (by field_simp [hd1, hd2]; ring) (by field_simp [hd1, hd2]; ring),
    geomProjU_eq_mkPlane_of (u := (4 - c * m) / (m ^ 2 + 1)) (v := (c + 4 * m) / (m ^ 2 + 1))
      (by field_simp [hd1, hd2]; ring) (by field_simp [hd1, hd2]; ring)]

private def shiftCand (b : ℕ) (S₀ : Finset ℝ) : ℕ → ℕ → Finset ℝ
  | k, 0 => S₀.image (fun x ↦ (k : ℝ) + x)
  | k, r + 1 =>
    if r + 1 ≤ b then S₀.image (fun x ↦ (k : ℝ) + x)
    else insert ((k : ℝ) + 1) (shiftCand b S₀ (k + 1) r)

private theorem shiftCand_base (b : ℕ) (S₀ : Finset ℝ) (k : ℕ) :
    shiftCand b S₀ k b = S₀.image (fun x ↦ (k : ℝ) + x) := by
  rcases b with _ | b <;> simp [shiftCand]

private theorem shiftCand_step {b r : ℕ} (hr : b ≤ r) (S₀ : Finset ℝ) (k : ℕ) :
    shiftCand b S₀ k (r + 1) = insert ((k : ℝ) + 1) (shiftCand b S₀ (k + 1) r) := by
  simp [shiftCand, show ¬ (r + 1 ≤ b) by omega]

private theorem shiftCand_nonempty {b r : ℕ} (hr : b ≤ r) {S₀ : Finset ℝ} (hS : S₀.Nonempty)
    (k : ℕ) : (shiftCand b S₀ k r).Nonempty := by
  induction r generalizing k with
  | zero => dsimp [shiftCand]; exact hS.image _
  | succ r ih =>
    rcases eq_or_lt_of_le hr with rfl | hlt
    · rw [shiftCand_base]; exact hS.image _
    · rw [shiftCand_step (by omega)]; exact Finset.insert_nonempty _ _

private theorem shiftCand_gt {b : ℕ} {S₀ : Finset ℝ} (hS : ∀ x ∈ S₀, 1 < x)
    (r : ℕ) (hr : b ≤ r) (k : ℕ) (t : ℝ) (ht : t ∈ shiftCand b S₀ k r) : (k : ℝ) < t := by
  induction r generalizing k t with
  | zero =>
    simp only [shiftCand, Finset.mem_image] at ht
    rcases ht with ⟨x, hx, rfl⟩; linarith [hS x hx]
  | succ r ih =>
    rcases eq_or_lt_of_le hr with rfl | hlt
    · rw [shiftCand_base, Finset.mem_image] at ht
      rcases ht with ⟨x, hx, rfl⟩; linarith [hS x hx]
    · rw [shiftCand_step (by omega), Finset.mem_insert] at ht
      rcases ht with rfl | ht'
      · linarith
      · have h1 : ((k + 1 : ℕ) : ℝ) < t := ih (by omega) (k + 1) t ht'
        push_cast at h1; linarith

private theorem shiftCand_card {b : ℕ} {S₀ : Finset ℝ} (hS_gt : ∀ x ∈ S₀, 1 < x)
    (hS_card : S₀.card = b) (r : ℕ) (hr : b ≤ r) (k : ℕ) :
    (shiftCand b S₀ k r).card = r := by
  induction r generalizing k with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    dsimp [shiftCand]
    rw [Finset.card_image_of_injective S₀ (fun _ _ h ↦ add_left_cancel h), hS_card]
  | succ r ih =>
    rcases eq_or_lt_of_le hr with rfl | hlt
    · rw [shiftCand_base,
        Finset.card_image_of_injective S₀ (fun _ _ h ↦ add_left_cancel h), hS_card]
    · have hnot : (k : ℝ) + 1 ∉ shiftCand b S₀ (k + 1) r := fun h ↦ by
        have h1 : ((k + 1 : ℕ) : ℝ) < (k : ℝ) + 1 :=
          shiftCand_gt hS_gt r (by omega) (k + 1) _ h
        push_cast at h1; linarith
      rw [shiftCand_step (by omega), Finset.card_insert_of_notMem hnot, ih (by omega) (k + 1)]

private theorem shiftCand_eq_Icc (b : ℕ) (S₀ : Finset ℝ) (r : ℕ) (hr : b ≤ r) (k : ℕ) :
    shiftCand b S₀ k r =
      (Finset.Icc 1 (r - b)).image (fun j : ℕ ↦ (k : ℝ) + (j : ℝ)) ∪
        S₀.image (fun x ↦ (k : ℝ) + (r - b : ℕ) + x) := by
  induction r generalizing k with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    dsimp [shiftCand]
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.image_empty,
      Finset.empty_union, Nat.cast_zero, add_zero]
  | succ r ih =>
    rcases eq_or_lt_of_le hr with rfl | hlt
    · rw [shiftCand_base]
      simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.image_empty,
        Finset.empty_union, Nat.cast_zero, add_zero]
    · rw [shiftCand_step (by omega), ih (by omega) (k + 1)]
      ext y
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
        Nat.cast_add, Nat.cast_one]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨x, hx, rfl⟩
        · exact Or.inl ⟨1, ⟨le_rfl, by omega⟩, by simp⟩
        · exact Or.inl ⟨j + 1, ⟨by omega, by omega⟩, by push_cast; ring⟩
        · refine Or.inr ⟨x, hx, ?_⟩
          rw [show ((r + 1 - b : ℕ) : ℝ) = ((r - b : ℕ) : ℝ) + 1 by
            exact_mod_cast (by omega : r + 1 - b = r - b + 1)]
          ring
      · rcases h with ⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨x, hx, rfl⟩
        · rcases eq_or_lt_of_le hj1 with rfl | hj1'
          · exact Or.inl (by simp)
          · refine Or.inr (Or.inl ⟨j - 1, ⟨by omega, by omega⟩, ?_⟩)
            rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
        · refine Or.inr (Or.inr ⟨x, hx, ?_⟩)
          rw [show ((r + 1 - b : ℕ) : ℝ) = ((r - b : ℕ) : ℝ) + 1 by
            exact_mod_cast (by omega : r + 1 - b = r - b + 1)]
          ring

private def optCandA (k : ℕ) : ℕ → Finset ℝ
  | 0 => {(k : ℝ) + 2}
  | 1 => {(k : ℝ) + 2}
  | r + 2 => shiftCand 2 ({4 / 3, 4} : Finset ℝ) k (r + 2)

private def optCandB (k : ℕ) (r : ℕ) : Finset ℝ :=
  shiftCand 3 ({4 / 3, 10 / 3, 6} : Finset ℝ) k r

private theorem optCandA_step {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    optCandA k (r + 1) = insert ((k : ℝ) + 1) (optCandA (k + 1) r) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact shiftCand_step (by omega) _ k

private theorem optCandB_step {r : ℕ} (hr : 3 ≤ r) (k : ℕ) :
    optCandB k (r + 1) = insert ((k : ℝ) + 1) (optCandB (k + 1) r) :=
  shiftCand_step hr _ k

private theorem geomTailDist_congr {k : ℕ} {γ₁ γ₂ : Finset ℝ}
    (h₁ : γ₁.Nonempty) (h₂ : γ₂.Nonempty) (heq : γ₁ = γ₂) :
    geomTailDist k γ₁ h₁ = geomTailDist k γ₂ h₂ := by
  subst heq; rfl

private theorem geomTailDist_eq_mp (r : ℕ) (hr : 1 ≤ r) (k : ℕ) (γ : Finset ℝ) (hγ : γ.Nonempty)
    (hcard : γ.card ≤ r) (heq_val : geomTailDist k γ hγ = (1 / 2 : ℝ) ^ k * optTailErr r) :
    if r ≤ 2 then γ = optCandA k r else γ = optCandA k r ∨ γ = optCandB k r := by
  induction r generalizing k γ with
  | zero => omega
  | succ s ih_s =>
    rcases s with _ | _ | r
    · simp only [Nat.reduceLeDiff, ↓reduceIte, optCandA]
      rw [optTailErr_one] at heq_val
      exact geomTailDist_one_eq k γ hγ hcard heq_val
    · simp only [le_refl, ↓reduceIte, optCandA, shiftCand_base]
      rw [optTailErr_two] at heq_val
      simpa [Nat.cast_add] using geomTailDist_two_eq k γ hγ hcard heq_val
    · have hnot2 : ¬ (r + 3 ≤ 2) := by omega
      simp only [hnot2, ↓reduceIte]
      have hk_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      rcases geomTailDist_split k hγ with
        ⟨t₁, _, _, heq⟩ | ⟨t₁, _, γ', hγ', m, hm, hcard', hins, heq⟩
      · rw [heq] at heq_val
        have hlt : optTailErr (r + 3) < 2 := by
          rw [show r + 3 = (r + 1) + 2 by omega, optTailErr_add_two]
          have hp : (1 / 2 : ℝ) ^ (r + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          linarith
        nlinarith [sq_nonneg ((k : ℝ) + 2 - t₁)]
      · have hcard'_eq : γ'.card = r + 2 := by
          by_contra hne
          have hge1 := geomTailDist_ge (r + 1) (by omega) (k + m) γ' hγ' (by omega)
          have hlt_err := optTailErr_strictAnti (r := r + 1) (by omega)
          have hkm_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + m) := by positivity
          have hstrict := mul_lt_mul_of_pos_left hlt_err hkm_pos
          have hbw : 0 ≤ unitBlockWeight m * ((k : ℝ) + unitBlockAv m - t₁) ^ 2 :=
            mul_nonneg (unitBlockWeight_pos hm).le (sq_nonneg _)
          have hstep := unitBlockEr_add_half_pow_optTailErr_ge (r := r + 2) (by omega) hm
          have hpow_eq : (1 / 2 : ℝ) ^ (k + m) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ m := by ring
          rw [hpow_eq] at hge1 hstrict
          nlinarith
        have hγ_ins : γ = insert t₁ γ' := (hins (by omega)).1
        have ih_ge := geomTailDist_ge (r + 2) (by omega) (k + m) γ' hγ' (by omega)
        rw [show (1 / 2 : ℝ) ^ (k + m) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ m by ring] at ih_ge
        have hm_le : m ≤ 2 := by
          by_contra hm_gt
          have h13 := unitBlockEr_three ▸ unitBlockEr_le_of_le (by omega) (by omega : 3 ≤ m)
          have hbw : 0 ≤ unitBlockWeight m * ((k : ℝ) + unitBlockAv m - t₁) ^ 2 :=
            mul_nonneg (unitBlockWeight_pos hm).le (sq_nonneg _)
          have htail0 : 0 ≤ geomTailDist (k + m) γ' hγ' := tsum_nonneg fun n ↦
            mul_nonneg (by positivity) (Finset.le_inf' hγ' _ fun _ _ ↦ sq_nonneg _)
          have herr_le : optTailErr (r + 3) ≤ 1 / 3 := by
            rw [show r + 3 = (r + 1) + 2 by omega, optTailErr_add_two]
            have hp : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
            rw [pow_succ']; linarith
          nlinarith
        rcases eq_or_lt_of_le hm_le with rfl | hm1
        · rcases r with _ | r
          · rw [unitBlockEr_two, unitBlockAv_two] at heq
            rw [show (0 + 3 : ℕ) = 1 + 2 by rfl, optTailErr_add_two] at heq_val
            rw [optTailErr_two] at ih_ge
            obtain ⟨hd, htail'⟩ := tail_split_eq_extract hk_pos (unitBlockWeight_pos (by omega))
              ih_ge (heq.symm.trans heq_val) (by field_simp [hk_pos.ne']; ring_nf; exact le_rfl)
            have ht₁ : t₁ = (k : ℝ) + 4 / 3 := by linarith
            have htail'' : geomTailDist (k + 2) γ' hγ' = (1 / 2 : ℝ) ^ (k + 2) * (2 / 3) := by
              rw [htail']; ring
            have ih_eq := geomTailDist_two_eq (k + 2) γ' hγ' (by omega) htail''
            right
            rw [hγ_ins, ht₁, ih_eq, optCandB, shiftCand_base]
            simp [Nat.cast_add]; ring_nf
          · rw [unitBlockEr_two] at heq
            have hbw : 0 ≤ unitBlockWeight 2 * ((k : ℝ) + unitBlockAv 2 - t₁) ^ 2 :=
              mul_nonneg (unitBlockWeight_pos (by omega)).le (sq_nonneg _)
            set p : ℝ := (1 / 2 : ℝ) ^ (r + 1)
            have hp : p ≤ 1 / 2 := by
              rw [show p = (1 / 2 : ℝ) ^ r * (1 / 2 : ℝ) by ring]
              linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2)
                (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := r)]
            have hstrict : optTailErr (r + 4) < 1 / 6 + (1 / 2 : ℝ) ^ 2 * optTailErr (r + 3) := by
              rw [show r + 4 = (r + 2) + 2 by omega, show r + 3 = (r + 1) + 2 by omega,
                optTailErr_add_two, optTailErr_add_two,
                show (1 / 2 : ℝ) ^ (r + 2) = p * (1 / 2 : ℝ) by dsimp [p]; ring]
              change 2 / 3 * (p * (1 / 2)) < 1 / 6 + (1 / 2) ^ 2 * (2 / 3 * p)
              linarith
            nlinarith
        · have hm_eq : m = 1 := by omega
          subst hm_eq
          rw [unitBlockEr_one, unitBlockAv_one] at heq
          have htarg : optTailErr (r + 3) ≤
              0 + ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 1 * optTailErr (r + 2)) / (1 / 2 : ℝ) ^ k := by
            rw [show r + 3 = (r + 1) + 2 by omega, show r + 2 = r + 2 by rfl,
              optTailErr_add_two, optTailErr_add_two]
            field_simp [hk_pos.ne']; ring_nf; exact le_rfl
          obtain ⟨hd, htail'⟩ := tail_split_eq_extract hk_pos (unitBlockWeight_pos (by omega))
            ih_ge (heq.symm.trans heq_val) htarg
          have ht₁ : t₁ = (k : ℝ) + 1 := by linarith
          have htail'' : geomTailDist (k + 1) γ' hγ' =
              (1 / 2 : ℝ) ^ (k + 1) * optTailErr (r + 2) := by
            rw [htail']; ring
          have ih_eq := ih_s (by omega) (k + 1) γ' hγ' (by omega) htail''
          rcases r with _ | r
          · simp only [le_refl, ↓reduceIte] at ih_eq
            left
            rw [hγ_ins, ht₁, ih_eq, ← optCandA_step (by omega) k]
          · have hnot2' : ¬ (r + 3 ≤ 2) := by omega
            simp only [hnot2', ↓reduceIte] at ih_eq
            rcases ih_eq with ih_a | ih_b
            · left; rw [hγ_ins, ht₁, ih_a, ← optCandA_step (by omega) k]
            · right; rw [hγ_ins, ht₁, ih_b, ← optCandB_step (by omega) k]

private theorem geomTailDist_insert_succ (k : ℕ) {γ : Finset ℝ} (hγ : γ.Nonempty)
    (hmin : ∃ t₀ ∈ γ, (k : ℝ) + 1 ≤ t₀ ∧ t₀ ≤ (k : ℝ) + 7 / 3) :
    geomTailDist k (insert ((k : ℝ) + 1) γ) (Finset.insert_nonempty _ _) =
      geomTailDist (k + 1) γ hγ := by
  have hs := summable_geomTailDist k (Finset.insert_nonempty ((k : ℝ) + 1) γ)
  have hle0 : (insert ((k : ℝ) + 1) γ).inf' (Finset.insert_nonempty _ _)
      (fun t ↦ (((0 : ℕ) + k : ℝ) + 1 - t) ^ 2) ≤
      (((0 : ℕ) + k : ℝ) + 1 - ((k : ℝ) + 1)) ^ 2 :=
    Finset.inf'_le (fun t : ℝ ↦ (((0 : ℕ) + k : ℝ) + 1 - t) ^ 2)
      (Finset.mem_insert_self ((k : ℝ) + 1) γ)
  have hzero : (insert ((k : ℝ) + 1) γ).inf' (Finset.insert_nonempty _ _)
      (fun t ↦ (((0 : ℕ) + k : ℝ) + 1 - t) ^ 2) = 0 :=
    le_antisymm (by linarith [show (((0 : ℕ) + k : ℝ) + 1 - ((k : ℝ) + 1)) ^ 2 = 0 by ring])
      (Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _)
  have htail : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1 + k + 1) *
      (insert ((k : ℝ) + 1) γ).inf' (Finset.insert_nonempty _ _)
        (fun t ↦ (((n + 1 : ℕ) : ℝ) + (k : ℝ) + 1 - t) ^ 2)) =
      geomTailDist (k + 1) γ hγ := by
    rw [geomTailDist_def]
    refine tsum_congr fun n ↦ ?_
    rw [show n + 1 + k + 1 = n + (k + 1) + 1 by omega]
    congr 1
    have hfun : (fun t : ℝ ↦ (((n + 1 : ℕ) : ℝ) + (k : ℝ) + 1 - t) ^ 2) =
        fun t : ℝ ↦ ((n + (k + 1 : ℕ) : ℝ) + 1 - t) ^ 2 := by
      ext t; push_cast; ring
    rw [hfun]
    rcases hmin with ⟨t₀, ht₀, hlo, hhi⟩
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun t ht ↦ ?_)
    · obtain ⟨t', ht', hmin'⟩ := γ.exists_min_image
        (fun t ↦ ((n + (k + 1 : ℕ) : ℝ) + 1 - t) ^ 2) hγ
      have hmin'' : (γ.inf' hγ fun t ↦ ((n + (k + 1 : ℕ) : ℝ) + 1 - t) ^ 2) =
          ((n + (k + 1 : ℕ) : ℝ) + 1 - t') ^ 2 :=
        le_antisymm (Finset.inf'_le (fun t ↦ ((n + (k + 1 : ℕ) : ℝ) + 1 - t) ^ 2) ht')
          (Finset.le_inf' hγ (fun t ↦ ((n + (k + 1 : ℕ) : ℝ) + 1 - t) ^ 2) hmin')
      rw [hmin'']
      exact Finset.inf'_le (fun t ↦ ((n + (k + 1 : ℕ) : ℝ) + 1 - t) ^ 2)
        (Finset.mem_insert_of_mem ht')
    · rcases Finset.mem_insert.1 ht with rfl | ht'
      · refine (Finset.inf'_le _ ht₀).trans ?_
        set y : ℝ := (n + (k + 1 : ℕ) : ℝ) + 1
        have hy : (k : ℝ) + 2 ≤ y := by dsimp [y]; push_cast; linarith
        have hdiff : (y - t₀) ^ 2 - (y - ((k : ℝ) + 1)) ^ 2 =
            (t₀ - ((k : ℝ) + 1)) * (t₀ + ((k : ℝ) + 1) - 2 * y) := by ring
        nlinarith
      · exact Finset.inf'_le _ ht'
  rw [geomTailDist_def, hs.tsum_eq_zero_add, hzero, mul_zero, zero_add, htail]

private theorem shiftCand_geomTailDist {b : ℕ} (hb : 2 ≤ b) {S₀ : Finset ℝ} (hS : S₀.Nonempty)
    (hnear : ∃ x₀ ∈ S₀, 1 ≤ x₀ ∧ x₀ ≤ 4 / 3)
    (hbase : ∀ k : ℕ, geomTailDist k (S₀.image (fun x ↦ (k : ℝ) + x)) (hS.image _) =
      (1 / 2 : ℝ) ^ k * optTailErr b) :
    ∀ (r : ℕ) (hr : b ≤ r) (k : ℕ),
      geomTailDist k (shiftCand b S₀ k r) (shiftCand_nonempty hr hS k) =
        (1 / 2 : ℝ) ^ k * optTailErr r
  | r, hr, k => by
    induction r generalizing k with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le hr with rfl | hlt
      · exact (geomTailDist_congr (shiftCand_nonempty hr hS k) (hS.image _)
          (shiftCand_base _ S₀ k)).trans (hbase k)
      · have hr_le : b ≤ r := by omega
        have hmin : ∃ t₀ ∈ shiftCand b S₀ (k + 1) r, (k : ℝ) + 1 ≤ t₀ ∧ t₀ ≤ (k : ℝ) + 7 / 3 := by
          rcases eq_or_lt_of_le hr_le with rfl | hlt'
          · rcases hnear with ⟨x₀, hx₀, hx1, hx2⟩
            rw [shiftCand_base]
            exact ⟨(k + 1 : ℕ) + x₀, Finset.mem_image_of_mem _ hx₀, by push_cast; linarith,
              by push_cast; linarith⟩
          · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
            rw [shiftCand_step (by omega)]
            exact ⟨((k + 1 : ℕ) : ℝ) + 1, Finset.mem_insert_self _ _, by push_cast; linarith,
              by push_cast; linarith⟩
        have heq_s : shiftCand b S₀ k (r + 1) =
            insert ((k : ℝ) + 1) (shiftCand b S₀ (k + 1) r) := shiftCand_step hr_le S₀ k
        rw [geomTailDist_congr (shiftCand_nonempty hr hS k)
            (Finset.insert_nonempty _ _) heq_s,
          geomTailDist_insert_succ k (shiftCand_nonempty hr_le hS (k + 1)) hmin,
          ih hr_le (k + 1)]
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hb
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hr_le
        rw [show (2 + s) + u = (s + u) + 2 by omega,
          show (s + u) + 2 + 1 = (s + u + 1) + 2 by omega,
          optTailErr_add_two, optTailErr_add_two]
        ring

private theorem geomTailDist_optCandB_three (k : ℕ) :
    geomTailDist k (({4 / 3, 10 / 3, 6} : Finset ℝ).image (fun x ↦ (k : ℝ) + x))
      (by simp) = (1 / 2 : ℝ) ^ k * optTailErr 3 := by
  have hs := summable_geomTailDist k
    (by simp : (({4 / 3, 10 / 3, 6} : Finset ℝ).image (fun x ↦ (k : ℝ) + x)).Nonempty)
  have h0 : (({4 / 3, 10 / 3, 6} : Finset ℝ).image (fun x ↦ (k : ℝ) + x)).inf' (by simp)
      (fun t ↦ (((0 : ℕ) + k : ℝ) + 1 - t) ^ 2) = 1 / 9 := by
    refine le_antisymm
      ((Finset.inf'_le _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))).trans_eq
        (by ring))
      (Finset.le_inf' _ _ fun t ht ↦ ?_)
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with ⟨y, rfl | rfl | rfl, rfl⟩ <;> nlinarith
  have h1 : (({4 / 3, 10 / 3, 6} : Finset ℝ).image (fun x ↦ (k : ℝ) + x)).inf' (by simp)
      (fun t ↦ (((1 : ℕ) + k : ℝ) + 1 - t) ^ 2) = 4 / 9 := by
    refine le_antisymm
      ((Finset.inf'_le _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))).trans_eq
        (by ring))
      (Finset.le_inf' _ _ fun t ht ↦ ?_)
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with ⟨y, rfl | rfl | rfl, rfl⟩ <;> nlinarith
  have hpt : ∀ n : ℕ,
      (1 / 2 : ℝ) ^ (n + 2 + k + 1) *
        (({4 / 3, 10 / 3, 6} : Finset ℝ).image (fun x ↦ (k : ℝ) + x)).inf' (by simp)
          (fun t ↦ (((n + 2 : ℕ) : ℝ) + (k : ℝ) + 1 - t) ^ 2) =
      (1 / 2 : ℝ) ^ (n + (k + 2) + 1) *
        (({4 / 3, 4} : Finset ℝ).image (fun x ↦ ((k + 2 : ℕ) : ℝ) + x)).inf' (by simp)
          (fun t ↦ ((n + (k + 2 : ℕ) : ℝ) + 1 - t) ^ 2) := by
    intro n
    rw [show n + 2 + k + 1 = n + (k + 2) + 1 by omega]
    congr 1
    refine le_antisymm (Finset.le_inf' _ _ fun t ht ↦ ?_) (Finset.le_inf' _ _ fun t ht ↦ ?_)
    · simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ⟨y, rfl | rfl, rfl⟩
      · exact (Finset.inf'_le _ (Finset.mem_image_of_mem _
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))).trans_eq
          (by push_cast; ring)
      · exact (Finset.inf'_le _ (Finset.mem_image_of_mem _
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_singleton_self _))))).trans_eq (by push_cast; ring)
    · simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ⟨y, rfl | rfl | rfl, rfl⟩
      · refine (Finset.inf'_le _ (Finset.mem_image_of_mem _
          (Finset.mem_insert_self _ _))).trans ?_
        push_cast
        have hdiff : ((n : ℝ) + 2 + (k : ℝ) + 1 - ((k : ℝ) + 4 / 3)) ^ 2 -
            ((n : ℝ) + ((k : ℝ) + 2) + 1 - (((k : ℝ) + 2) + 4 / 3)) ^ 2 =
            (4 : ℝ) * ((n : ℝ) + 2 / 3) := by ring
        nlinarith
      · exact (Finset.inf'_le _ (Finset.mem_image_of_mem _
          (Finset.mem_insert_self _ _))).trans_eq (by push_cast; ring)
      · exact (Finset.inf'_le _ (Finset.mem_image_of_mem _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).trans_eq
          (by push_cast; ring)
  have htail : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2 + k + 1) *
      (({4 / 3, 10 / 3, 6} : Finset ℝ).image (fun x ↦ (k : ℝ) + x)).inf' (by simp)
        (fun t ↦ (((n + 2 : ℕ) : ℝ) + (k : ℝ) + 1 - t) ^ 2)) =
      geomTailDist (k + 2) (({4 / 3, 4} : Finset ℝ).image (fun x ↦ ((k + 2 : ℕ) : ℝ) + x))
        (by simp) := by
    rw [geomTailDist_def]; exact tsum_congr hpt
  have h3 : optTailErr 3 = 1 / 3 := by
    change optTailErr (1 + 2) = 1 / 3
    rw [optTailErr_add_two 1]
    norm_num
  rw [geomTailDist_def, ← hs.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
    h0, h1, htail, geomTailDist_optCandA_two (k + 2), optTailErr_two, h3]
  ring

private theorem optCandA_nonempty (k r : ℕ) : (optCandA k r).Nonempty := by
  rcases r with _ | _ | r <;> simp [optCandA, shiftCand_nonempty]

private theorem optCandA_card {r : ℕ} (hr : 1 ≤ r) (k : ℕ) : (optCandA k r).card = r := by
  rcases r with _ | _ | r
  · omega
  · simp [optCandA]
  · exact shiftCand_card (by simp; norm_num) (Finset.card_pair (by norm_num)) (r + 2) (by omega) k

private theorem geomTailDist_optCandA {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    geomTailDist k (optCandA k r) (optCandA_nonempty k r) = (1 / 2 : ℝ) ^ k * optTailErr r := by
  rcases r with _ | _ | r
  · omega
  · rw [geomTailDist_def, optTailErr_one]
    rw [show (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + k + 1) *
        (optCandA k 1).inf' (optCandA_nonempty k 1) (fun t ↦ ((n + k : ℝ) + 1 - t) ^ 2)) =
        fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + k + 1) * ((n + k : ℝ) + 1 - ((k : ℝ) + 2)) ^ 2 from
      funext fun n ↦ by simp [optCandA], tsum_half_pow_add_sq_sub]
    ring
  · exact shiftCand_geomTailDist (by omega) (by simp) ⟨4 / 3, by simp, by norm_num, le_rfl⟩
      geomTailDist_optCandA_two (r + 2) (by omega) k

private theorem geomTailDist_optCandB {r : ℕ} (hr : 3 ≤ r) (k : ℕ) :
    geomTailDist k (optCandB k r) (shiftCand_nonempty hr (by simp) k) =
      (1 / 2 : ℝ) ^ k * optTailErr r :=
  shiftCand_geomTailDist (by omega) (by simp) ⟨4 / 3, by simp, by norm_num, le_rfl⟩
    geomTailDist_optCandB_three r hr k

private theorem unconstrainedQuantizationError_geomMeasureℝ_eq_optTailErr {n : ℕ} (hn : 1 ≤ n) :
    unconstrainedQuantizationError geomMeasureℝ n = optTailErr n := by
  refine le_antisymm ?_ ?_
  · have hle := unconstrainedQuantizationError_le (μℝ := geomMeasureℝ)
      (show 1 ≤ (optCandA 0 n).card by rw [optCandA_card hn 0]; exact hn)
      (show (optCandA 0 n).card ≤ n by rw [optCandA_card hn 0])
    rwa [← geomTailDist_zero _ (optCandA_nonempty 0 n),
      geomTailDist_optCandA hn 0, pow_zero, one_mul] at hle
  · refine le_unconstrainedQuantizationError hn fun γ h1 hcard ↦ ?_
    have hγ : γ.Nonempty := Finset.card_pos.1 (by omega)
    rw [← geomTailDist_zero γ hγ]
    simpa using geomTailDist_ge n hn 0 γ hγ hcard

private theorem optCandA_zero_eq {n : ℕ} (hn : 2 ≤ n) :
    optCandA 0 n =
      (Finset.Icc 1 (n - 2)).image (fun j : ℕ ↦ (j : ℝ)) ∪ {(n : ℝ) - 2 / 3, (n : ℝ) + 2} := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [optCandA, shiftCand_eq_Icc 2 {4 / 3, 4} (r + 2) (by omega) 0]
  have hn2 : ((r + 2 - 2 : ℕ) : ℝ) = ((r + 2 : ℕ) : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton, Nat.cast_zero, zero_add]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨j, hj, rfl⟩ | ⟨y, (rfl | rfl), rfl⟩
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rcases h with ⟨j, hj, rfl⟩ | rfl | rfl
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨4 / 3, by simp, by linarith⟩
    · exact Or.inr ⟨4, by simp, by linarith⟩

private theorem optCandB_zero_eq {n : ℕ} (hn : 3 ≤ n) :
    optCandB 0 n =
      (Finset.Icc 1 (n - 3)).image (fun j : ℕ ↦ (j : ℝ)) ∪
        {(n : ℝ) - 5 / 3, (n : ℝ) + 1 / 3, (n : ℝ) + 3} := by
  rw [optCandB, shiftCand_eq_Icc 3 {4 / 3, 10 / 3, 6} n hn 0]
  have hn3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub hn]; norm_num
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton, Nat.cast_zero, zero_add]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨j, hj, rfl⟩ | ⟨y, (rfl | rfl | rfl), rfl⟩
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · rcases h with ⟨j, hj, rfl⟩ | rfl | rfl | rfl
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨4 / 3, by simp, by linarith⟩
    · exact Or.inr ⟨10 / 3, by simp, by linarith⟩
    · exact Or.inr ⟨6, by simp, by linarith⟩

private theorem nat_cast_le_sub_cast {j n c : ℕ} (hcn : c ≤ n) (hj : j ≤ n - c) :
    (j : ℝ) ≤ (n : ℝ) - (c : ℝ) := by
  rw [← Nat.cast_sub hcn]; exact Nat.cast_le.2 hj

private theorem optCandA_voronoi_pos {n : ℕ} (hn : 1 ≤ n) :
    ∀ t ∈ optCandA 0 n, 0 < geomMeasureℝ (Metric.openVoronoiCell (optCandA 0 n : Set ℝ) t) := by
  intro t ht
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [optCandA, Finset.mem_singleton, Nat.cast_zero, zero_add] at ht; subst ht
    simp only [optCandA, Finset.coe_singleton, Nat.cast_zero, zero_add,
      Metric.openVoronoiCell_singleton_self, measure_univ]
    exact zero_lt_one
  · rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
    · simp only [optCandA, shiftCand_base, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton, Nat.cast_zero, zero_add] at ht
      have hms := (Metric.isOpen_openVoronoiCell_of_finite
        (optCandA 0 2).finite_toSet t).measurableSet
      rcases ht with ⟨y, rfl | rfl, rfl⟩
      · refine geomMeasureℝ_pos_of_nat_mem hms 0
          (mem_openVoronoiCell_real_iff_sq.2 fun s hs hne ↦ ?_)
        simp only [optCandA, shiftCand_base, Finset.coe_image, Finset.coe_insert,
          Finset.coe_singleton, Nat.cast_zero, zero_add, mem_image, mem_insert_iff,
          mem_singleton_iff] at hs
        rcases hs with ⟨z, rfl | rfl, rfl⟩
        · exact absurd rfl hne
        · norm_num
      · refine geomMeasureℝ_pos_of_nat_mem hms 2
          (mem_openVoronoiCell_real_iff_sq.2 fun s hs hne ↦ ?_)
        simp only [optCandA, shiftCand_base, Finset.coe_image, Finset.coe_insert,
          Finset.coe_singleton, Nat.cast_zero, zero_add, mem_image, mem_insert_iff,
          mem_singleton_iff] at hs
        rcases hs with ⟨z, rfl | rfl, rfl⟩
        · norm_num
        · exact absurd rfl hne
    · rw [optCandA_zero_eq (by omega)] at ht ⊢
      have hms := (Metric.isOpen_openVoronoiCell_of_finite
        ((Finset.Icc 1 (n - 2)).image (fun j : ℕ ↦ (j : ℝ)) ∪
          {(n : ℝ) - 2 / 3, (n : ℝ) + 2}).finite_toSet t).measurableSet
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton] at ht
      rcases ht with ⟨j, ⟨hj1, _⟩, rfl⟩ | rfl | rfl
      · refine geomMeasureℝ_pos_of_nat_mem hms (j - 1)
          (mem_openVoronoiCell_real_iff_sq.2 fun s _ hne ↦ ?_)
        rw [show ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) by exact_mod_cast (by omega : j - 1 + 1 = j),
          sub_self, zero_pow two_ne_zero, sq_pos_iff, sub_ne_zero]
        exact hne.symm
      · refine geomMeasureℝ_pos_of_nat_mem hms (n - 2)
          (mem_openVoronoiCell_real_iff_sq.2 fun s hs hne ↦ ?_)
        rw [show ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 by
          rw [Nat.cast_sub (by omega), Nat.cast_two]; ring]
        simp only [Finset.coe_union, Finset.coe_image, Finset.coe_Icc, Finset.coe_insert,
          Finset.coe_singleton, mem_union, mem_image, mem_Icc, mem_insert_iff,
          mem_singleton_iff] at hs
        rcases hs with ⟨j, ⟨_, hj2⟩, rfl⟩ | rfl | rfl
        · have := nat_cast_le_sub_cast (by omega) hj2; norm_num at this; nlinarith
        · exact absurd rfl hne
        · ring_nf; norm_num
      · refine geomMeasureℝ_pos_of_nat_mem hms n
          (mem_openVoronoiCell_real_iff_sq.2 fun s hs hne ↦ ?_)
        simp only [Finset.coe_union, Finset.coe_image, Finset.coe_Icc, Finset.coe_insert,
          Finset.coe_singleton, mem_union, mem_image, mem_Icc, mem_insert_iff,
          mem_singleton_iff] at hs
        rcases hs with ⟨j, ⟨_, hj2⟩, rfl⟩ | rfl | rfl
        · have := nat_cast_le_sub_cast (by omega) hj2; norm_num at this; nlinarith
        · ring_nf; norm_num
        · exact absurd rfl hne

private theorem optCandB_voronoi_pos {n : ℕ} (hn : 3 ≤ n) :
    ∀ t ∈ optCandB 0 n, 0 < geomMeasureℝ (Metric.openVoronoiCell (optCandB 0 n : Set ℝ) t) := by
  intro t ht
  rw [optCandB_zero_eq hn] at ht ⊢
  have hms := (Metric.isOpen_openVoronoiCell_of_finite
    ((Finset.Icc 1 (n - 3)).image (fun j : ℕ ↦ (j : ℝ)) ∪
      {(n : ℝ) - 5 / 3, (n : ℝ) + 1 / 3, (n : ℝ) + 3}).finite_toSet t).measurableSet
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton] at ht
  rcases ht with ⟨j, ⟨hj1, _⟩, rfl⟩ | rfl | rfl | rfl
  · refine geomMeasureℝ_pos_of_nat_mem hms (j - 1)
      (mem_openVoronoiCell_real_iff_sq.2 fun s _ hne ↦ ?_)
    rw [show ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) by exact_mod_cast (by omega : j - 1 + 1 = j),
      sub_self, zero_pow two_ne_zero, sq_pos_iff, sub_ne_zero]
    exact hne.symm
  · refine geomMeasureℝ_pos_of_nat_mem hms (n - 3)
      (mem_openVoronoiCell_real_iff_sq.2 fun s hs hne ↦ ?_)
    rw [show ((n - 3 : ℕ) : ℝ) + 1 = (n : ℝ) - 2 by rw [Nat.cast_sub hn]; norm_num; ring]
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_Icc, Finset.coe_insert,
      Finset.coe_singleton, mem_union, mem_image, mem_Icc, mem_insert_iff,
      mem_singleton_iff] at hs
    rcases hs with ⟨j, ⟨_, hj2⟩, rfl⟩ | rfl | rfl | rfl
    · have := nat_cast_le_sub_cast hn hj2; norm_num at this; nlinarith
    · exact absurd rfl hne
    · ring_nf; norm_num
    · ring_nf; norm_num
  · refine geomMeasureℝ_pos_of_nat_mem hms (n - 1)
      (mem_openVoronoiCell_real_iff_sq.2 fun s hs hne ↦ ?_)
    rw [show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast (by omega : n - 1 + 1 = n)]
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_Icc, Finset.coe_insert,
      Finset.coe_singleton, mem_union, mem_image, mem_Icc, mem_insert_iff,
      mem_singleton_iff] at hs
    rcases hs with ⟨j, ⟨_, hj2⟩, rfl⟩ | rfl | rfl | rfl
    · have := nat_cast_le_sub_cast hn hj2; norm_num at this; nlinarith
    · ring_nf; norm_num
    · exact absurd rfl hne
    · ring_nf; norm_num
  · refine geomMeasureℝ_pos_of_nat_mem hms (n + 1)
      (mem_openVoronoiCell_real_iff_sq.2 fun s hs hne ↦ ?_)
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_Icc, Finset.coe_insert,
      Finset.coe_singleton, mem_union, mem_image, mem_Icc, mem_insert_iff,
      mem_singleton_iff] at hs
    rcases hs with ⟨j, ⟨_, hj2⟩, rfl⟩ | rfl | rfl | rfl
    · have := nat_cast_le_sub_cast hn hj2; norm_num at this; push_cast; nlinarith
    · push_cast; ring_nf; norm_num
    · push_cast; ring_nf; norm_num
    · exact absurd rfl hne

private theorem isUnconstrainedOptimalSet_geomMeasureℝ_eq_optCand {n : ℕ} (hn : 1 ≤ n)
    (γ : Finset ℝ) :
    IsUnconstrainedOptimalSet geomMeasureℝ n γ ↔
      if n ≤ 2 then γ = optCandA 0 n else γ = optCandA 0 n ∨ γ = optCandB 0 n := by
  rw [isUnconstrainedOptimalSet_iff, unconstrainedQuantizationError_geomMeasureℝ_eq_optTailErr hn]
  constructor
  · rintro ⟨_, hcard, hq, _⟩
    have hγ : γ.Nonempty := Finset.card_pos.1 (by omega)
    rw [← geomTailDist_zero γ hγ] at hq
    exact geomTailDist_eq_mp n hn 0 γ hγ hcard.le (by simpa using hq)
  · intro h
    rcases le_or_gt n 2 with hn2 | hn3
    · simp only [hn2, ↓reduceIte] at h
      rcases h with rfl
      refine ⟨hn, optCandA_card hn 0, ?_, optCandA_voronoi_pos hn⟩
      rw [← geomTailDist_zero _ (optCandA_nonempty 0 n),
        geomTailDist_optCandA hn 0, pow_zero, one_mul]
    · have hnot2 : ¬ (n ≤ 2) := by omega
      simp only [hnot2, ↓reduceIte] at h
      have hB_card : ({4 / 3, 10 / 3, 6} : Finset ℝ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
      rcases h with rfl | rfl
      · refine ⟨hn, optCandA_card hn 0, ?_, optCandA_voronoi_pos hn⟩
        rw [← geomTailDist_zero _ (optCandA_nonempty 0 n),
          geomTailDist_optCandA hn 0, pow_zero, one_mul]
      · refine ⟨hn, shiftCand_card (by simp; norm_num) hB_card n hn3 0, ?_,
          optCandB_voronoi_pos hn3⟩
        dsimp [optCandB]
        rw [← geomTailDist_zero _ (shiftCand_nonempty hn3 (by simp) 0)]
        exact (geomTailDist_optCandB hn3 0).trans (by rw [pow_zero, one_mul])

/-! ### 2. Classification for `n = 3` and `n ≥ 4` (`Theorem \label{Theo2}(3)–(4)`) -/

/-- Exact unconstrained `3`rd quantization error `Q_3^{(u)}(μ) = 1 / 3` for `geomMeasureℝ`. -/
theorem unconstrainedQuantizationError_geomMeasureℝ_three :
    unconstrainedQuantizationError geomMeasureℝ 3 = 1 / 3 := by
  rw [unconstrainedQuantizationError_geomMeasureℝ_eq_optTailErr (by omega),
    show (3 : ℕ) = 1 + 2 by rfl, optTailErr_add_two]
  norm_num

/-- Exact unconstrained `n`th quantization error `Q_n^{(u)}(μ) = 2^{3 - n} / 3` for `n ≥ 4`
for `geomMeasureℝ`. -/
theorem unconstrainedQuantizationError_geomMeasureℝ_ge_four {n : ℕ} (hn : 4 ≤ n) :
    unconstrainedQuantizationError geomMeasureℝ n = (2 : ℝ) ^ (3 - (n : ℤ)) / 3 := by
  rw [unconstrainedQuantizationError_geomMeasureℝ_eq_optTailErr (by omega),
    show n = (n - 2) + 2 by omega, optTailErr_add_two,
    show (3 : ℤ) - ((n - 2 + 2 : ℕ) : ℤ) = 1 + (-((n - 2 : ℕ) : ℤ)) by omega,
    zpow_add₀ (by norm_num), zpow_one, zpow_neg, zpow_natCast, ← inv_pow, one_div]
  ring

/-- Characterization of unconstrained optimal `3`-mean sets for `geomMeasureℝ`. -/
theorem isUnconstrainedOptimalSet_geomMeasureℝ_three_iff (γ : Finset ℝ) :
    IsUnconstrainedOptimalSet geomMeasureℝ 3 γ ↔
      γ = {1, 7 / 3, 5} ∨ γ = {4 / 3, 10 / 3, 6} := by
  rw [isUnconstrainedOptimalSet_geomMeasureℝ_eq_optCand (by omega)]
  have hnot2 : ¬ (3 ≤ 2) := by omega
  simp only [hnot2, ↓reduceIte]
  rw [optCandA_zero_eq (by omega), optCandB_zero_eq (by omega)]
  simp only [show 3 - 2 = 1 by rfl, show 3 - 3 = 0 by rfl, Finset.Icc_self,
    Finset.image_singleton, Nat.cast_one, Nat.cast_ofNat]
  norm_num
  rw [Finset.insert_comm (7 / 3 : ℝ) 1 {5}]

/-- Characterization of unconstrained optimal `n`-mean sets for `geomMeasureℝ` when `n ≥ 4`. -/
theorem isUnconstrainedOptimalSet_geomMeasureℝ_ge_four_iff {n : ℕ} (hn : 4 ≤ n) (γ : Finset ℝ) :
    IsUnconstrainedOptimalSet geomMeasureℝ n γ ↔
      γ = (Finset.Icc 1 (n - 2)).image (fun j : ℕ ↦ (j : ℝ)) ∪ {(n : ℝ) - 2 / 3, (n : ℝ) + 2} ∨
      γ = (Finset.Icc 1 (n - 3)).image (fun j : ℕ ↦ (j : ℝ)) ∪
        {(n : ℝ) - 5 / 3, (n : ℝ) + 1 / 3, (n : ℝ) + 3} := by
  rw [isUnconstrainedOptimalSet_geomMeasureℝ_eq_optCand (by omega)]
  have hnot2 : ¬ (n ≤ 2) := by omega
  simp only [hnot2, ↓reduceIte]
  rw [optCandA_zero_eq (by omega), optCandB_zero_eq (by omega)]

/-- Exact `3`rd constrained quantization error `Q_3^{(c)}` on `geomLine m c`. -/
theorem constrainedQuantizationError_geomLine_three (m c : ℝ) :
    constrainedQuantizationError geomMeasure (geomLine m c) 3 =
      (3 * c ^ 2 + 12 * c * m + 18 * m ^ 2 + 1) / (3 * m ^ 2 + 3) := by
  rw [constrainedQuantizationError_geomLine m c (by omega),
    unconstrainedQuantizationError_geomMeasureℝ_three]
  have hden : m ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Exact `n`th constrained quantization error `Q_n^{(c)}` on `geomLine m c` for `n ≥ 4`. -/
theorem constrainedQuantizationError_geomLine_ge_four (m c : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    constrainedQuantizationError geomMeasure (geomLine m c) n =
      (3 * c ^ 2 + 12 * c * m + 18 * m ^ 2 + (2 : ℝ) ^ (3 - (n : ℤ))) / (3 * m ^ 2 + 3) := by
  rw [constrainedQuantizationError_geomLine m c (by omega),
    unconstrainedQuantizationError_geomMeasureℝ_ge_four hn]
  have hden : m ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Characterization of constrained optimal `3`-point sets on `geomLine m c`. -/
theorem isConstrainedOptimalSet_geomLine_three_iff (m c : ℝ)
    (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet geomMeasure (geomLine m c) 3 β ↔
      β = {mkPlane ((1 - c * m) / (m ^ 2 + 1)) ((c + m) / (m ^ 2 + 1)),
        mkPlane ((7 - 3 * c * m) / (3 * m ^ 2 + 3)) ((c + 7 * m / 3) / (m ^ 2 + 1)),
        mkPlane ((5 - c * m) / (m ^ 2 + 1)) ((c + 5 * m) / (m ^ 2 + 1))} ∨
      β = {mkPlane ((4 - 3 * c * m) / (3 * m ^ 2 + 3)) ((c + 4 * m / 3) / (m ^ 2 + 1)),
        mkPlane ((10 - 3 * c * m) / (3 * m ^ 2 + 3)) ((c + 10 * m / 3) / (m ^ 2 + 1)),
        mkPlane ((6 - c * m) / (m ^ 2 + 1)) ((c + 6 * m) / (m ^ 2 + 1))} := by
  rw [isConstrainedOptimalSet_geomLine_iff]
  simp_rw [isUnconstrainedOptimalSet_geomMeasureℝ_three_iff, or_and_right, exists_or,
    exists_eq_left, Finset.image_insert, Finset.image_singleton]
  have hd1 : m ^ 2 + 1 ≠ 0 := by positivity
  have hd2 : 3 * m ^ 2 + 3 ≠ 0 := by positivity
  rw [geomProjU_eq_mkPlane_of (u := (1 - c * m) / (m ^ 2 + 1)) (v := (c + m) / (m ^ 2 + 1))
      (by field_simp [hd1, hd2]; ring) (by field_simp [hd1, hd2]; ring),
    geomProjU_eq_mkPlane_of (u := (7 - 3 * c * m) / (3 * m ^ 2 + 3))
      (v := (c + 7 * m / 3) / (m ^ 2 + 1))
      (by field_simp [hd1, hd2]; ring) (by field_simp [hd1, hd2]; ring),
    geomProjU_eq_mkPlane_of (u := (5 - c * m) / (m ^ 2 + 1)) (v := (c + 5 * m) / (m ^ 2 + 1))
      (by field_simp [hd1, hd2]; ring) (by field_simp [hd1, hd2]; ring),
    geomProjU_eq_mkPlane_of (u := (4 - 3 * c * m) / (3 * m ^ 2 + 3))
      (v := (c + 4 * m / 3) / (m ^ 2 + 1))
      (by field_simp [hd1, hd2]; ring) (by field_simp [hd1, hd2]; ring),
    geomProjU_eq_mkPlane_of (u := (10 - 3 * c * m) / (3 * m ^ 2 + 3))
      (v := (c + 10 * m / 3) / (m ^ 2 + 1))
      (by field_simp [hd1, hd2]; ring) (by field_simp [hd1, hd2]; ring),
    geomProjU_eq_mkPlane_of (u := (6 - c * m) / (m ^ 2 + 1)) (v := (c + 6 * m) / (m ^ 2 + 1))
      (by field_simp [hd1, hd2]; ring) (by field_simp [hd1, hd2]; ring)]

/-- Characterization of constrained optimal `n`-point sets on `geomLine m c` for all `n ≥ 4`. -/
theorem isConstrainedOptimalSet_geomLine_ge_four_iff (m c : ℝ) {n : ℕ} (hn : 4 ≤ n)
    (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet geomMeasure (geomLine m c) n β ↔
      β = ((Finset.Icc 1 (n - 2)).image (fun j : ℕ ↦
          mkPlane (((j : ℝ) - c * m) / (m ^ 2 + 1)) ((c + (j : ℝ) * m) / (m ^ 2 + 1)))) ∪
        {mkPlane (-(3 * c * m - 3 * (n : ℝ) + 2) / (3 * m ^ 2 + 3))
          ((3 * c + 3 * m * (n : ℝ) - 2 * m) / (3 * m ^ 2 + 3)),
         mkPlane ((-c * m + (n : ℝ) + 2) / (m ^ 2 + 1))
          ((c + m * ((n : ℝ) + 2)) / (m ^ 2 + 1))} ∨
      β = ((Finset.Icc 1 (n - 3)).image (fun j : ℕ ↦
          mkPlane (((j : ℝ) - c * m) / (m ^ 2 + 1)) ((c + (j : ℝ) * m) / (m ^ 2 + 1)))) ∪
        {mkPlane (-(3 * c * m - 3 * (n : ℝ) + 5) / (3 * m ^ 2 + 3))
          ((3 * c + 3 * m * (n : ℝ) - 5 * m) / (3 * m ^ 2 + 3)),
         mkPlane ((-3 * c * m + 3 * (n : ℝ) + 1) / (3 * m ^ 2 + 3))
          ((3 * c + 3 * m * (n : ℝ) + m) / (3 * m ^ 2 + 3)),
         mkPlane ((-c * m + (n : ℝ) + 3) / (m ^ 2 + 1))
          ((c + m * ((n : ℝ) + 3)) / (m ^ 2 + 1))} := by
  rw [isConstrainedOptimalSet_geomLine_iff]
  simp_rw [isUnconstrainedOptimalSet_geomMeasureℝ_ge_four_iff hn, or_and_right, exists_or,
    exists_eq_left, Finset.image_union, Finset.image_insert, Finset.image_singleton]
  have hd1 : m ^ 2 + 1 ≠ 0 := by positivity
  have hd2 : 3 * m ^ 2 + 3 ≠ 0 := by positivity
  have hj_eq : ∀ j : ℕ, geomProjU m c (j : ℝ) =
      mkPlane (((j : ℝ) - c * m) / (m ^ 2 + 1)) ((c + (j : ℝ) * m) / (m ^ 2 + 1)) := fun j ↦
    geomProjU_eq_mkPlane_of (by field_simp [hd1, hd2]; ring) (by field_simp [hd1, hd2]; ring)
  have himg1 : ((Finset.Icc 1 (n - 2)).image (fun j : ℕ ↦ (j : ℝ))).image (geomProjU m c) =
      (Finset.Icc 1 (n - 2)).image (fun j : ℕ ↦
        mkPlane (((j : ℝ) - c * m) / (m ^ 2 + 1)) ((c + (j : ℝ) * m) / (m ^ 2 + 1))) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun j _ ↦ hj_eq j
  have himg2 : ((Finset.Icc 1 (n - 3)).image (fun j : ℕ ↦ (j : ℝ))).image (geomProjU m c) =
      (Finset.Icc 1 (n - 3)).image (fun j : ℕ ↦
        mkPlane (((j : ℝ) - c * m) / (m ^ 2 + 1)) ((c + (j : ℝ) * m) / (m ^ 2 + 1))) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun j _ ↦ hj_eq j
  rw [himg1, himg2,
    geomProjU_eq_mkPlane_of (u := -(3 * c * m - 3 * (n : ℝ) + 2) / (3 * m ^ 2 + 3))
      (v := (3 * c + 3 * m * (n : ℝ) - 2 * m) / (3 * m ^ 2 + 3))
      (by field_simp [hd1, hd2]; ring) (by field_simp [hd1, hd2]; ring),
    geomProjU_eq_mkPlane_of (u := (-c * m + (n : ℝ) + 2) / (m ^ 2 + 1))
      (v := (c + m * ((n : ℝ) + 2)) / (m ^ 2 + 1))
      (by field_simp [hd1, hd2]; ring) (by field_simp [hd1, hd2]; ring),
    geomProjU_eq_mkPlane_of (u := -(3 * c * m - 3 * (n : ℝ) + 5) / (3 * m ^ 2 + 3))
      (v := (3 * c + 3 * m * (n : ℝ) - 5 * m) / (3 * m ^ 2 + 3))
      (by field_simp [hd1, hd2]; ring) (by field_simp [hd1, hd2]; ring),
    geomProjU_eq_mkPlane_of (u := (-3 * c * m + 3 * (n : ℝ) + 1) / (3 * m ^ 2 + 3))
      (v := (3 * c + 3 * m * (n : ℝ) + m) / (3 * m ^ 2 + 3))
      (by field_simp [hd1, hd2]; ring) (by field_simp [hd1, hd2]; ring),
    geomProjU_eq_mkPlane_of (u := (-c * m + (n : ℝ) + 3) / (m ^ 2 + 1))
      (v := (c + m * ((n : ℝ) + 3)) / (m ^ 2 + 1))
      (by field_simp [hd1, hd2]; ring) (by field_simp [hd1, hd2]; ring)]

/-! ### 3. Constrained quantization dimension `D(μ; L) = 0` (`Theorem \label{Theo3}`) -/

/-- Limiting constrained quantization error `Q_∞(μ; L) = (c^2 + 4 c m + 6 m^2) / (1 + m^2)`. -/
theorem constrainedQuantizationLimit_geomLine (m c : ℝ) :
    constrainedQuantizationLimit geomMeasure (geomLine m c) =
      (c ^ 2 + 4 * c * m + 6 * m ^ 2) / (1 + m ^ 2) := by
  rw [constrainedQuantizationLimit_def]
  have hev : ∀ᶠ n : ℕ in atTop,
      constrainedQuantizationError geomMeasure (geomLine m c) n =
        (c ^ 2 + 4 * c * m + 6 * m ^ 2 + (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (n - 2)) / (1 + m ^ 2) := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [constrainedQuantizationError_geomLine m c (by omega),
      unconstrainedQuantizationError_geomMeasureℝ_eq_optTailErr (by omega),
      show n = (n - 2) + 2 by omega, optTailErr_add_two, show n - 2 + 2 - 2 = n - 2 by omega]
    ring
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n - 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_sub_atTop_nat 2)
  have hlim : Tendsto (fun n : ℕ ↦ constrainedQuantizationError geomMeasure (geomLine m c) n)
      atTop (𝓝 ((c ^ 2 + 4 * c * m + 6 * m ^ 2) / (1 + m ^ 2))) := by
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    have hnum : Tendsto
        (fun n : ℕ ↦ (c ^ 2 + 4 * c * m + 6 * m ^ 2) + (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (n - 2))
        atTop (𝓝 (c ^ 2 + 4 * c * m + 6 * m ^ 2)) := by
      simpa using (tendsto_const_nhds (x := c ^ 2 + 4 * c * m + 6 * m ^ 2)).add
        (hpow.const_mul (2 / 3 : ℝ))
    simpa using hnum.div_const (1 + m ^ 2)
  exact hlim.liminf_eq

private theorem strictAntiOn_geomLine (m c : ℝ) :
    StrictAntiOn (constrainedQuantizationError geomMeasure (geomLine m c)) (Set.Ici 1) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      constrainedQuantizationError geomMeasure (geomLine m c) (k + 1) <
        constrainedQuantizationError geomMeasure (geomLine m c) k := fun k hk ↦ by
    rw [constrainedQuantizationError_geomLine m c (by omega),
      constrainedQuantizationError_geomLine m c hk,
      unconstrainedQuantizationError_geomMeasureℝ_eq_optTailErr (by omega),
      unconstrainedQuantizationError_geomMeasureℝ_eq_optTailErr hk]
    exact div_lt_div_of_pos_right (by linarith [optTailErr_strictAnti hk]) (by positivity)
  intro a ha b hb hab
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hab
  subst hk
  have hmono : ∀ d : ℕ, constrainedQuantizationError geomMeasure (geomLine m c) (a + 1 + d) ≤
      constrainedQuantizationError geomMeasure (geomLine m c) (a + 1) := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact (hstep (a + 1 + d) (by omega)).le.trans ih
  rw [show a + k + 1 = a + 1 + k by omega]
  exact (hmono k).trans_lt (hstep a ha)

/-- The constrained quantization dimension of `geomMeasure` with respect to `geomLine m c` is
`0`. -/
theorem hasConstrainedQuantizationDim_geomLine_zero (m c : ℝ) :
    HasConstrainedQuantizationDim geomMeasure (geomLine m c) 0 := by
  rw [hasConstrainedQuantizationDim_iff]
  refine ⟨⟨geomProjU m c 0, geomProjU_mem_geomLine m c 0⟩, strictAntiOn_geomLine m c, ?_⟩
  set C : ℝ := 8 / (3 * (1 + m ^ 2))
  have hC : 0 < C := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev : ∀ᶠ n : ℕ in atTop,
      2 * Real.log (n : ℝ) /
        (-Real.log (constrainedQuantizationError geomMeasure (geomLine m c) n -
          constrainedQuantizationLimit geomMeasure (geomLine m c))) =
      (2 * (Real.log (n : ℝ) / (n : ℝ))) / (Real.log 2 - Real.log C / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hdiff : constrainedQuantizationError geomMeasure (geomLine m c) n -
        constrainedQuantizationLimit geomMeasure (geomLine m c) = C * (1 / 2 : ℝ) ^ n := by
      rw [constrainedQuantizationError_geomLine_ge_four m c hn,
        constrainedQuantizationLimit_geomLine]
      have hz : (2 : ℝ) ^ (3 - (n : ℤ)) = 8 * (1 / 2 : ℝ) ^ n := by
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, ← inv_pow, one_div]
        norm_num
      rw [hz]
      have hden : 1 + m ^ 2 ≠ 0 := by positivity
      dsimp [C]
      field_simp [hden]; ring
    rw [hdiff, Real.log_mul hC.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]
    by_cases hden : (n : ℝ) * Real.log 2 - Real.log C = 0
    · have h1 : -((Real.log C + (n : ℝ) * -Real.log 2)) = 0 := by linarith
      have h2 : Real.log 2 - Real.log C / (n : ℝ) = 0 := by
        field_simp [hn_pos.ne']; linarith
      simp only [h1, h2, div_zero]
    · have h1 : -((Real.log C + (n : ℝ) * -Real.log 2)) = (n : ℝ) * Real.log 2 - Real.log C := by
        ring
      have h2 : Real.log 2 - Real.log C / (n : ℝ) ≠ 0 := fun hz ↦ by
        field_simp [hn_pos.ne'] at hz
        rw [mul_zero] at hz
        exact hden (by linarith)
      rw [h1]
      field_simp [hn_pos.ne', hden, h2]
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    (Asymptotics.IsLittleO.tendsto_div_nhds_zero Real.isLittleO_log_id_atTop).comp
      tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun n : ℕ ↦ 2 * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using hlog_div.const_mul 2
  have hden : Tendsto (fun n : ℕ ↦ Real.log 2 - Real.log C / (n : ℝ)) atTop (𝓝 (Real.log 2)) := by
    simpa using (tendsto_const_nhds (x := Real.log 2)).sub
      ((tendsto_const_nhds (x := Real.log C)).div_atTop tendsto_natCast_atTop_atTop)
  have hdiv : Tendsto (fun n : ℕ ↦ (2 * (Real.log (n : ℝ) / (n : ℝ))) /
      (Real.log 2 - Real.log C / (n : ℝ))) atTop (𝓝 (0 / Real.log 2)) :=
    hnum.div hden hlog2_pos.ne'
  simpa using hdiv

/-- For `m = 0, c = 0`, `geomLine 0 0` coincides with the horizontal axis `Set.range toPlane`. -/
theorem geomLine_zero_zero_eq_range_toPlane :
    geomLine 0 0 = Set.range toPlane := by
  ext p
  refine ⟨fun hp ↦ ⟨p.ofLp 0, ?_⟩, ?_⟩
  · rw [mem_geomLine_iff, zero_mul, add_zero] at hp
    rw [← mkPlane_ofLp p, hp]; rfl
  · rintro ⟨x, rfl⟩; simp

/-- Unconstrained `n`th quantization error `constrainedQuantizationError geomMeasure Set.univ n`
equals `unconstrainedQuantizationError geomMeasureℝ n` for all `n ≥ 1`. -/
theorem constrainedQuantizationError_univ_eq_unconstrainedQuantizationError
    {n : ℕ} (hn : 1 ≤ n) :
    constrainedQuantizationError geomMeasure Set.univ n =
      unconstrainedQuantizationError geomMeasureℝ n := by
  refine le_antisymm ?_ ?_
  · have hsub : constrainedQuantizationError geomMeasure Set.univ n ≤
        constrainedQuantizationError geomMeasure (geomLine 0 0) n :=
      le_constrainedQuantizationError ⟨geomProjU 0 0 0, geomProjU_mem_geomLine 0 0 0⟩ hn
        fun β _ h1 hle ↦ constrainedQuantizationError_le (subset_univ _) h1 hle
    have h00 : constrainedQuantizationError geomMeasure (geomLine 0 0) n =
        unconstrainedQuantizationError geomMeasureℝ n := by
      rw [constrainedQuantizationError_geomLine 0 0 hn]; ring
    exact hsub.trans_eq h00
  · have hμ2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) geomMeasure := by
      rw [geomMeasure_def]
      refine (integrable_map_measure (continuous_norm.pow 2).measurable.aestronglyMeasurable
        measurable_toPlane.aemeasurable).2 ?_
      have hcongr : (((fun a : EuclideanSpace ℝ (Fin 2) ↦ ‖a‖) ^ 2) ∘ toPlane) =
          fun x : ℝ ↦ x ^ 2 := funext fun x ↦ by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rw [hcongr]
      refine integrable_geomMeasureℝ (continuous_pow 2).measurable (fun _ ↦ sq_nonneg _) ?_
      simpa using summable_half_pow_succ_mul_pow 2
    refine le_constrainedQuantizationError ⟨0, mem_univ _⟩ hn fun β _ h1 hle ↦ ?_
    set γ : Finset ℝ := β.image (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 0)
    have hγ1 : 1 ≤ γ.card := Finset.card_pos.2 ((Finset.card_pos.1 (by omega)).image _)
    have hγ_ne : γ.Nonempty := Finset.card_pos.1 (by omega)
    have hβ_ne : β.Nonempty := Finset.card_pos.1 (by omega)
    have h00 : distortionError geomMeasure
        ((γ.image (geomProjU 0 0) : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
        realDistortionError geomMeasureℝ (γ : Set ℝ) := by
      rw [distortionError_geomMeasure_image 0 0 hγ_ne]; ring
    refine (unconstrainedQuantizationError_le hγ1 (Finset.card_image_le.trans hle)).trans ?_
    rw [← h00, distortionError_def, distortionError_def]
    refine integral_mono_ae (integrable_pointSqDistToSet_finset hμ2 (hγ_ne.image _))
      (integrable_pointSqDistToSet_finset hμ2 hβ_ne) ?_
    have hae : ∀ᵐ p ∂geomMeasure, p ∈ Set.range toPlane :=
      ae_iff.2 (by convert geomMeasure_compl_toPlane_eq_zero using 2)
    filter_upwards [hae] with p hp
    rcases hp with ⟨x, rfl⟩
    rw [pointSqDistToSet_finset_eq_inf' _ (hγ_ne.image _),
      pointSqDistToSet_finset_eq_inf' _ hβ_ne, Finset.inf'_image, Finset.inf'_image]
    refine Finset.le_inf' hβ_ne _ fun b hb ↦ (Finset.inf'_le _ hb).trans ?_
    dsimp only [Function.comp_def]
    rw [← sqDistReal_def, ← sqDistReal_def, sqDistReal_geomProjU, sqDistReal_eq]
    have hb1 : 0 ≤ (b.ofLp 1) ^ 2 := sq_nonneg _
    nlinarith

/-- Limiting unconstrained quantization error
`constrainedQuantizationLimit geomMeasure Set.univ = 0`. -/
theorem constrainedQuantizationLimit_univ_eq_zero :
    constrainedQuantizationLimit geomMeasure Set.univ = 0 := by
  have hev : ∀ᶠ n : ℕ in atTop,
      constrainedQuantizationError geomMeasure Set.univ n =
        constrainedQuantizationError geomMeasure (geomLine 0 0) n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [constrainedQuantizationError_univ_eq_unconstrainedQuantizationError hn,
      constrainedQuantizationError_geomLine 0 0 hn]
    ring
  have hlim : constrainedQuantizationLimit geomMeasure Set.univ =
      constrainedQuantizationLimit geomMeasure (geomLine 0 0) := by
    rw [constrainedQuantizationLimit_def, constrainedQuantizationLimit_def]
    exact liminf_congr hev
  rw [hlim, constrainedQuantizationLimit_geomLine]
  ring

/-- Unconstrained quantization dimension of `geomMeasure` is `0`. -/
theorem hasConstrainedQuantizationDim_univ_zero :
    HasConstrainedQuantizationDim geomMeasure Set.univ 0 := by
  have h00 := hasConstrainedQuantizationDim_geomLine_zero 0 0
  rw [hasConstrainedQuantizationDim_iff] at h00 ⊢
  have hanti : StrictAntiOn (constrainedQuantizationError geomMeasure Set.univ) (Set.Ici 1) := by
    intro a ha b hb hab
    have ha_eq : constrainedQuantizationError geomMeasure Set.univ a =
        constrainedQuantizationError geomMeasure (geomLine 0 0) a := by
      rw [constrainedQuantizationError_univ_eq_unconstrainedQuantizationError ha,
        constrainedQuantizationError_geomLine 0 0 ha]; ring
    have hb_eq : constrainedQuantizationError geomMeasure Set.univ b =
        constrainedQuantizationError geomMeasure (geomLine 0 0) b := by
      rw [constrainedQuantizationError_univ_eq_unconstrainedQuantizationError hb,
        constrainedQuantizationError_geomLine 0 0 hb]; ring
    rw [ha_eq, hb_eq]
    exact h00.2.1 ha hb hab
  refine ⟨⟨0, mem_univ _⟩, hanti, Tendsto.congr' ?_ h00.2.2⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [constrainedQuantizationError_univ_eq_unconstrainedQuantizationError hn,
    constrainedQuantizationError_geomLine 0 0 hn,
    constrainedQuantizationLimit_univ_eq_zero, constrainedQuantizationLimit_geomLine]
  ring_nf

end Papers.arxiv_2507_07923
