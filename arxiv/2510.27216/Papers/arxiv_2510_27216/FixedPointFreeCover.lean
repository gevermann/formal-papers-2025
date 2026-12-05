module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Zhao, Xiao Wen, "Topological and
   Metric Pressure for Singular Flows", arXiv:2510.27216, https://arxiv.org/abs/2510.27216.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27216.FixedPointFreeBV

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.Compact

/-!
# Thomas Covering Lemma and Equivalence of Reparametrized Metric Pressure (Lemma A.3)

This module formalizes Thomas's `3^{t/τ + 1}` covering of reparametrized Bowen balls by
classical Bowen balls and Lemma A.3 of Meijie Zhao and Xiao Wen, *Topological and Metric
Pressure for Singular Flows* (`arXiv:2510.27216`), proving that classical and reparametrized
upper and lower metric pressures coincide for fixed-point-free continuous flows on compact
metric spaces.

## Main declarations

- `Papers.arxiv_2510_27216.thomas_covering_reparamBowenBall`: Thomas's `3^{t/τ + 1}` covering
  of reparametrized Bowen balls by classical Bowen balls.
- `Papers.arxiv_2510_27216.lemma_A_3_metric_pressure_eq`: Lemma A.3, equality of classical and
  reparametrized upper and lower metric pressures.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.27216`), Appendix A
(lines 1705–1730): Thomas's covering estimate (line 1719) and Lemma A.3.

## Formalization Notes

None in Appendix A.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2510_27216

section FixedPointFreeCover

variable {M : Type*} [MetricSpace M] [CompactSpace M]

/-- **Thomas covering lemma (Thomas 1987, used in Lemma A.3)**: For a fixed-point-free flow `ϕ`
on compact `M` and any `a > 0`, `τ > 0`, there exists `ε₀ > 0` such that for any `ε ∈ (0, ε₀]`,
`t ≥ τ`, and `x ∈ M`, there is a finite subset `F ⊆ B̃(x, t, ε)` with `#F < 3^{t/τ + 1}` and
`B̃(x, t, ε) ⊆ ⋃_{y ∈ F} B(y, t, a)`. -/
theorem thomas_covering_reparamBowenBall (ϕ : Flow ℝ M) (hno : ∀ x : M, ∃ t : ℝ, ϕ t x ≠ x)
    {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ t ≥ τ, ∀ x : M, ∃ F : Finset M,
      (F : Set M) ⊆ reparamBowenBall ϕ x t ε ∧
      (F.card : ℝ) < (3 : ℝ) ^ (t / τ + 1) ∧
      reparamBowenBall ϕ x t ε ⊆ ⋃ y ∈ F, classicalBowenBall ϕ y t a := by
  classical
  have hϕ_uc : UniformContinuousOn (fun p : ℝ × M ↦ ϕ p.1 p.2) (Icc (-1 : ℝ) 1 ×ˢ Set.univ) :=
    (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous
      (ϕ.continuous continuous_fst continuous_snd).continuousOn
  rw [Metric.uniformContinuousOn_iff] at hϕ_uc
  obtain ⟨δϕ, hδϕpos, hδϕ⟩ := hϕ_uc (a / 3) (by positivity)
  set γ : ℝ := min 1 (δϕ / 2)
  have hγpos : 0 < γ := lt_min one_pos (half_pos hδϕpos)
  have hγ4pos : 0 < γ / 4 := div_pos hγpos (by norm_num)
  have hshort : ∀ z : M, ∀ u₁ u₂ : ℝ, |u₁ - u₂| < γ → dist (ϕ u₁ z) (ϕ u₂ z) < a / 3 := by
    intro z u₁ u₂ hu
    have hshift : dist (ϕ u₁ z) (ϕ u₂ z) = dist (ϕ (u₁ - u₂) (ϕ u₂ z)) (ϕ 0 (ϕ u₂ z)) := by
      rw [← ϕ.map_add, sub_add_cancel, ϕ.map_zero_apply]
    rw [hshift]
    have hmem1 : (u₁ - u₂, ϕ u₂ z) ∈ Icc (-1 : ℝ) 1 ×ˢ Set.univ :=
      ⟨abs_le.1 (hu.le.trans (min_le_left _ _)), trivial⟩
    have hmem2 : ((0 : ℝ), ϕ u₂ z) ∈ Icc (-1 : ℝ) 1 ×ˢ Set.univ :=
      ⟨⟨by norm_num, by norm_num⟩, trivial⟩
    have hdist : dist ((u₁ - u₂, ϕ u₂ z) : ℝ × M) (0, ϕ u₂ z) < δϕ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero]
      exact hu.trans_le ((min_le_right _ _).trans (by linarith))
    exact hδϕ _ hmem1 _ hmem2 hdist
  set η : ℝ := γ / (4 * τ)
  have hηpos : 0 < η := div_pos hγpos (by positivity)
  obtain ⟨ε₁, hε₁pos, hctrl⟩ := lemma_A_2_thomas_time_control_all ϕ hno hηpos hτ
  set ε₀ : ℝ := min ε₁ (a / 3)
  have hε₀pos : 0 < ε₀ := lt_min hε₁pos (by positivity)
  refine ⟨ε₀, hε₀pos, fun ε hε t htτ x ↦ ?_⟩
  have hε_le1 : ε ≤ ε₁ := hε.2.trans (min_le_left _ _)
  have hε_lea : ε ≤ a / 3 := hε.2.trans (min_le_right _ _)
  have ht0 : 0 ≤ t := hτ.le.trans htτ
  set n : ℕ := Nat.floor (t / τ)
  have hn_le : (n : ℝ) * τ ≤ t := (le_div_iff₀ hτ).1 (Nat.floor_le (div_nonneg ht0 hτ.le))
  have ht_sub_n : t - (n : ℝ) * τ < τ := by
    have := Nat.lt_floor_add_one (t / τ)
    have h' := (div_lt_iff₀ hτ).1 this
    linarith
  obtain ⟨Tseq, hTcard, hTmem⟩ := card_stepOneSeq_le n
  let codeOf : (ℝ → ℝ) → (Fin (n + 1) → ℤ) := fun α i ↦
    ⌊(α ((i : ℕ) * τ) - (i : ℕ) * τ) / (γ / 4)⌋
  let Good : Finset (Fin (n + 1) → ℤ) :=
    Tseq.filter fun S ↦ ∃ y ∈ reparamBowenBall ϕ x t ε,
      ∃ α : ℝ → ℝ, IsRep (Icc 0 t) α ∧
        (∀ s ∈ Icc 0 t, dist (ϕ (α s) x) (ϕ s y) < ε) ∧ codeOf α = S
  have hchoose : ∀ S : Fin (n + 1) → ℤ, S ∈ Good →
      ∃ y : M, y ∈ reparamBowenBall ϕ x t ε ∧
        ∃ α : ℝ → ℝ, IsRep (Icc 0 t) α ∧
          (∀ s ∈ Icc 0 t, dist (ϕ (α s) x) (ϕ s y) < ε) ∧ codeOf α = S := by
    intro S hS
    exact (Finset.mem_filter.1 hS).2
  let pickY : (S : Fin (n + 1) → ℤ) → S ∈ Good → M := fun S hS ↦ (hchoose S hS).choose
  let F : Finset M := Good.attach.image (fun p ↦ pickY p.1 p.2)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.1 hy with ⟨⟨S, hS⟩, -, rfl⟩
    exact (hchoose S hS).choose_spec.1
  · have hFcard : F.card ≤ 3 ^ n := by
      calc F.card ≤ Good.attach.card := Finset.card_image_le
        _ = Good.card := Finset.card_attach
        _ ≤ Tseq.card := Finset.card_filter_le _ _
        _ ≤ 3 ^ n := hTcard
    have hpow : ((3 ^ n : ℕ) : ℝ) < (3 : ℝ) ^ (t / τ + 1) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
      have := Nat.floor_le (div_nonneg ht0 hτ.le)
      linarith
    exact (Nat.cast_le.2 hFcard).trans_lt hpow
  · intro z hz
    rcases mem_reparamBowenBall_iff.1 hz with ⟨β, hβ, hβd⟩
    have hβ0 : β 0 = 0 := (isRep_iff.1 hβ).2.2
    have hβ_inc : ∀ i : Fin n,
        |β ((((i : ℕ) + 1 : ℕ) : ℝ) * τ) - β ((i : ℕ) * τ) - τ| < γ / 4 := by
      intro i
      have hi1 : (((i : ℕ) + 1 : ℕ) : ℝ) * τ ≤ t := by
        have h1 : (((i : ℕ) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.isLt
        nlinarith
      have hi0_le : ((i : ℕ) : ℝ) * τ ≤ t := by
        have h1 : ((i : ℕ) : ℝ) ≤ (((i : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      have hia : ((i : ℕ) : ℝ) * τ ∈ Icc 0 t :=
        ⟨mul_nonneg (Nat.cast_nonneg _) hτ.le, hi0_le⟩
      have hβi := hβ.shift hia
      have hd_i : ∀ v ∈ Icc 0 (t - (i : ℕ) * τ),
          dist (ϕ (β (v + (i : ℕ) * τ) - β ((i : ℕ) * τ)) (ϕ (β ((i : ℕ) * τ)) x))
            (ϕ v (ϕ ((i : ℕ) * τ) z)) < ε₁ := by
        intro v hv
        rw [← ϕ.map_add, sub_add_cancel, ← ϕ.map_add]
        exact (hβd (v + (i : ℕ) * τ) ⟨by linarith [hv.1, hia.1], by linarith [hv.2]⟩).trans_le
          hε_le1
      have hτmem : τ ∈ Icc 0 (t - (i : ℕ) * τ) := by
        refine ⟨hτ.le, ?_⟩
        push_cast at hi1
        linarith
      have hres := (hctrl (ϕ (β ((i : ℕ) * τ)) x) (ϕ ((i : ℕ) * τ) z) (t - (i : ℕ) * τ)
        (by linarith [hia.2]) _ hβi hd_i τ hτmem).2 le_rfl
      have heq : τ + (i : ℕ) * τ = (((i : ℕ) + 1 : ℕ) : ℝ) * τ := by push_cast; ring
      rw [heq] at hres
      have hητ : η * τ = γ / 4 := by simp only [η]; field_simp [hτ.ne']
      rwa [hητ] at hres
    have hS_mem : codeOf β ∈ Tseq := by
      refine hTmem (codeOf β) ?_ ?_
      · simp [codeOf, hβ0]
      · intro i
        have hstep := hβ_inc i
        set r1 : ℝ := (β ((i : ℕ) * τ) - (i : ℕ) * τ) / (γ / 4)
        set r2 : ℝ :=
          (β ((((i : ℕ) + 1 : ℕ) : ℝ) * τ) - (((i : ℕ) + 1 : ℕ) : ℝ) * τ) / (γ / 4)
        have hdiff : |r2 - r1| < 1 := by
          have hr12 : r2 - r1 =
              (β ((((i : ℕ) + 1 : ℕ) : ℝ) * τ) - β ((i : ℕ) * τ) - τ) / (γ / 4) := by
            simp only [r1, r2, Nat.cast_add, Nat.cast_one]; ring
          rw [hr12, abs_div, abs_of_pos hγ4pos]
          exact (div_lt_one hγ4pos).2 hstep
        have hfl1 := Int.floor_le r1
        have hfl1' := Int.lt_floor_add_one r1
        have hfl2 := Int.floor_le r2
        have hfl2' := Int.lt_floor_add_one r2
        have habs := abs_lt.1 hdiff
        have h1 : (⌊r2⌋ : ℝ) - (⌊r1⌋ : ℝ) < 2 := by linarith
        have h2 : (-2 : ℝ) < (⌊r2⌋ : ℝ) - (⌊r1⌋ : ℝ) := by linarith
        have h1' : ⌊r2⌋ - ⌊r1⌋ < 2 := by exact_mod_cast h1
        have h2' : -2 < ⌊r2⌋ - ⌊r1⌋ := by exact_mod_cast h2
        change ⌊r2⌋ - ⌊r1⌋ ∈ ({-1, 0, 1} : Set ℤ)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
    have hS_good : codeOf β ∈ Good :=
      Finset.mem_filter.2 ⟨hS_mem, ⟨z, hz, β, hβ, hβd, rfl⟩⟩
    set y : M := pickY (codeOf β) hS_good
    have hyF : y ∈ F :=
      Finset.mem_image.2 ⟨⟨codeOf β, hS_good⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨_, α, hα, hαd, hαcode⟩ := (hchoose (codeOf β) hS_good).choose_spec
    refine mem_biUnion hyF ?_
    rw [mem_classicalBowenBall_iff]
    intro s hs
    set k : ℕ := min (Nat.floor (s / τ)) n
    have hk_le_n : k ≤ n := min_le_right _ _
    have hks_le : (k : ℝ) * τ ≤ s := by
      have h1 : (k : ℝ) ≤ (Nat.floor (s / τ) : ℝ) := by exact_mod_cast min_le_left _ _
      have h2 : (Nat.floor (s / τ) : ℝ) * τ ≤ s :=
        (le_div_iff₀ hτ).1 (Nat.floor_le (div_nonneg hs.1 hτ.le))
      nlinarith
    have hs_sub_k : s - (k : ℝ) * τ ≤ τ := by
      by_cases hkn : Nat.floor (s / τ) ≤ n
      · have hkeq : k = Nat.floor (s / τ) := min_eq_left hkn
        rw [hkeq]
        have := Nat.lt_floor_add_one (s / τ)
        have h' := (div_lt_iff₀ hτ).1 this
        linarith
      · have hkeq : k = n := min_eq_right (le_of_not_ge hkn)
        rw [hkeq]
        linarith [hs.2, ht_sub_n]
    let ki : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk_le_n⟩
    have hcode_eq : codeOf α ki = codeOf β ki := congrFun hαcode ki
    have hαβ_k : |α ((k : ℝ) * τ) - β ((k : ℝ) * τ)| < γ / 4 := by
      set u1 : ℝ := (α ((k : ℝ) * τ) - (k : ℝ) * τ) / (γ / 4)
      set u2 : ℝ := (β ((k : ℝ) * τ) - (k : ℝ) * τ) / (γ / 4)
      have hfl : ⌊u1⌋ = ⌊u2⌋ := hcode_eq
      have hdiff : |u1 - u2| < 1 := by
        rw [abs_lt]
        have := Int.floor_le u1; have := Int.lt_floor_add_one u1
        have := Int.floor_le u2; have := Int.lt_floor_add_one u2
        rw [hfl] at *
        constructor <;> linarith
      have hu12 : u1 - u2 = (α ((k : ℝ) * τ) - β ((k : ℝ) * τ)) / (γ / 4) := by
        simp only [u1, u2]; ring
      rw [hu12, abs_div, abs_of_pos hγ4pos] at hdiff
      exact (div_lt_one hγ4pos).1 hdiff
    have hka : (k : ℝ) * τ ∈ Icc 0 t :=
      ⟨mul_nonneg (Nat.cast_nonneg k) hτ.le, hks_le.trans hs.2⟩
    have hα_rem : |α s - α ((k : ℝ) * τ) - (s - (k : ℝ) * τ)| < γ / 4 := by
      have hαk := hα.shift hka
      have hd_k : ∀ v ∈ Icc 0 (t - (k : ℝ) * τ),
          dist (ϕ (α (v + (k : ℝ) * τ) - α ((k : ℝ) * τ)) (ϕ (α ((k : ℝ) * τ)) x))
            (ϕ v (ϕ ((k : ℝ) * τ) y)) < ε₁ := by
        intro v hv
        rw [← ϕ.map_add, sub_add_cancel, ← ϕ.map_add]
        exact (hαd (v + (k : ℝ) * τ) ⟨by linarith [hv.1, hka.1], by linarith [hv.2]⟩).trans_le
          hε_le1
      have hres := (hctrl (ϕ (α ((k : ℝ) * τ)) x) (ϕ ((k : ℝ) * τ) y) (t - (k : ℝ) * τ)
        (by linarith [hka.2]) _ hαk hd_k (s - (k : ℝ) * τ)
        ⟨by linarith, by linarith [hs.2]⟩).2 hs_sub_k
      have hητ : η * τ = γ / 4 := by simp only [η]; field_simp [hτ.ne']
      simpa [sub_add_cancel, hητ] using hres
    have hβ_rem : |β s - β ((k : ℝ) * τ) - (s - (k : ℝ) * τ)| < γ / 4 := by
      have hβk := hβ.shift hka
      have hd_k : ∀ v ∈ Icc 0 (t - (k : ℝ) * τ),
          dist (ϕ (β (v + (k : ℝ) * τ) - β ((k : ℝ) * τ)) (ϕ (β ((k : ℝ) * τ)) x))
            (ϕ v (ϕ ((k : ℝ) * τ) z)) < ε₁ := by
        intro v hv
        rw [← ϕ.map_add, sub_add_cancel, ← ϕ.map_add]
        exact (hβd (v + (k : ℝ) * τ) ⟨by linarith [hv.1, hka.1], by linarith [hv.2]⟩).trans_le
          hε_le1
      have hres := (hctrl (ϕ (β ((k : ℝ) * τ)) x) (ϕ ((k : ℝ) * τ) z) (t - (k : ℝ) * τ)
        (by linarith [hka.2]) _ hβk hd_k (s - (k : ℝ) * τ)
        ⟨by linarith, by linarith [hs.2]⟩).2 hs_sub_k
      have hητ : η * τ = γ / 4 := by simp only [η]; field_simp [hτ.ne']
      simpa [sub_add_cancel, hητ] using hres
    have hαβ_s : |α s - β s| < γ := by
      have hsplit : α s - β s =
          (α ((k : ℝ) * τ) - β ((k : ℝ) * τ)) +
          (α s - α ((k : ℝ) * τ) - (s - (k : ℝ) * τ)) -
          (β s - β ((k : ℝ) * τ) - (s - (k : ℝ) * τ)) := by ring
      have htri : |α s - β s| ≤
          |α ((k : ℝ) * τ) - β ((k : ℝ) * τ)| +
          |α s - α ((k : ℝ) * τ) - (s - (k : ℝ) * τ)| +
          |β s - β ((k : ℝ) * τ) - (s - (k : ℝ) * τ)| := by
        rw [hsplit]
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have hmid : dist (ϕ (α s) x) (ϕ (β s) x) < a / 3 := hshort x (α s) (β s) hαβ_s
    have h1 : dist (ϕ s y) (ϕ (α s) x) < a / 3 := by
      rw [dist_comm]; exact (hαd s hs).trans_le hε_lea
    have h2 : dist (ϕ (β s) x) (ϕ s z) < a / 3 := (hβd s hs).trans_le hε_lea
    have htri : dist (ϕ s y) (ϕ s z) ≤
        dist (ϕ s y) (ϕ (α s) x) +
        (dist (ϕ (α s) x) (ϕ (β s) x) + dist (ϕ (β s) x) (ϕ s z)) :=
      (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    linarith

/-- **Lemma A.3**: For a fixed-point-free continuous flow `ϕ` on a compact metric space `M`,
Borel probability measure `μ`, `f : C(M, ℝ)`, and `δ > 0`, the classical and reparametrized
upper and lower metric pressures coincide. -/
theorem lemma_A_3_metric_pressure_eq [MeasurableSpace M] (ϕ : Flow ℝ M)
    (hno : ∀ x : M, ∃ t : ℝ, ϕ t x ≠ x)
    (μ : Measure M) [IsProbabilityMeasure μ] (f : C(M, ℝ))
    {δ : ℝ} (hδ0 : 0 < δ) :
    upperPressureLim (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f) =
      upperPressureLim (fun t ε ↦ reparamMetricSumInf ϕ μ δ t ε f) ∧
    lowerPressureLim (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f) =
      lowerPressureLim (fun t ε ↦ reparamMetricSumInf ϕ μ δ t ε f) := by
  classical
  have hge_up : upperPressureLim (fun t ε ↦ reparamMetricSumInf ϕ μ δ t ε f) ≤
      upperPressureLim (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f) := by
    rw [upperPressureLim_def, upperPressureLim_def]
    refine iSup₂_mono fun ε hε ↦ ?_
    rw [upperPressureAt_def, upperPressureAt_def]
    refine Filter.limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos : 0 < reparamMetricSumInf ϕ μ δ t ε f :=
      (Real.exp_pos _).trans_le (exp_neg_norm_le_reparamMetricSumInf ϕ μ hδ0 ht.le hε f)
    have hle := reparamMetricSumInf_le_classicalMetricSumInf ϕ μ (t := t) hδ0 hε f
    exact_mod_cast mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) (by positivity)
  have hge_lo : lowerPressureLim (fun t ε ↦ reparamMetricSumInf ϕ μ δ t ε f) ≤
      lowerPressureLim (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f) := by
    rw [lowerPressureLim_def, lowerPressureLim_def]
    refine iSup₂_mono fun ε hε ↦ ?_
    rw [lowerPressureAt_def, lowerPressureAt_def]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos : 0 < reparamMetricSumInf ϕ μ δ t ε f :=
      (Real.exp_pos _).trans_le (exp_neg_norm_le_reparamMetricSumInf ϕ μ hδ0 ht.le hε f)
    have hle := reparamMetricSumInf_le_classicalMetricSumInf ϕ μ (t := t) hδ0 hε f
    exact_mod_cast mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) (by positivity)
  have hstep_bound : ∀ σ > 0, ∀ τ > 0,
      upperPressureLim (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f) ≤
        upperPressureLim (fun t ε ↦ reparamMetricSumInf ϕ μ δ t ε f) +
          ((Real.log 3 / τ + σ : ℝ) : EReal) ∧
      lowerPressureLim (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f) ≤
        lowerPressureLim (fun t ε ↦ reparamMetricSumInf ϕ μ δ t ε f) +
          ((Real.log 3 / τ + σ : ℝ) : EReal) := by
    intro σ hσ τ hτ
    obtain ⟨εbv, hεbv_pos, Tbv, _, hbv⟩ := prop_A_1_uniform_bound ϕ hno f hσ
    have h_for_a : ∀ a > 0,
        upperPressureAt (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f) a ≤
          upperPressureLim (fun t ε ↦ reparamMetricSumInf ϕ μ δ t ε f) +
            ((Real.log 3 / τ + σ : ℝ) : EReal) ∧
        lowerPressureAt (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f) a ≤
          lowerPressureLim (fun t ε ↦ reparamMetricSumInf ϕ μ δ t ε f) +
            ((Real.log 3 / τ + σ : ℝ) : EReal) := by
      intro a ha
      obtain ⟨εc, hεc_pos, hcov⟩ := thomas_covering_reparamBowenBall ϕ hno ha hτ
      set ε : ℝ := min εc εbv
      have hεpos : 0 < ε := lt_min hεc_pos hεbv_pos
      have hN_ineq : ∀ t > max Tbv τ,
          classicalMetricSumInf ϕ μ δ t a f ≤
            (3 : ℝ) ^ (t / τ + 1) * Real.exp (σ * t) * reparamMetricSumInf ϕ μ δ t ε f := by
        intro t ht
        have htT : Tbv < t := (le_max_left _ _).trans_lt ht
        have htτ : τ ≤ t := ((le_max_right _ _).trans_lt ht).le
        have ht0 : 0 < t := hτ.trans_le htτ
        have hcoeff_pos : 0 < (3 : ℝ) ^ (t / τ + 1) * Real.exp (σ * t) :=
          mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.exp_pos _)
        have hreparam_ne : (metricCoverFamily (reparamBowenBall ϕ) μ δ t ε).Nonempty := by
          obtain ⟨F, hF⟩ := classicalMetricCoverFamily_nonempty ϕ μ hδ0 t hεpos
          refine ⟨F, mem_metricCoverFamily_iff.2 ?_⟩
          exact (mem_metricCoverFamily_iff.1 hF).trans_le (measure_mono (iUnion₂_mono fun x _ ↦
            classicalBowenBall_subset_reparamBowenBall ϕ x t ε))
        rw [← div_le_iff₀' hcoeff_pos, reparamMetricSumInf_def]
        refine le_csInf (hreparam_ne.image _) ?_
        rintro _ ⟨F, hF, rfl⟩
        rw [div_le_iff₀' hcoeff_pos]
        have hFx : ∀ x : M, ∃ Fx : Finset M,
            (Fx : Set M) ⊆ reparamBowenBall ϕ x t ε ∧
            (Fx.card : ℝ) < (3 : ℝ) ^ (t / τ + 1) ∧
            reparamBowenBall ϕ x t ε ⊆ ⋃ y ∈ Fx, classicalBowenBall ϕ y t a :=
          fun x ↦ hcov ε ⟨hεpos, min_le_left _ _⟩ t htτ x
        choose Fx hFx_sub hFx_card hFx_cov using hFx
        let G : Finset M := F.biUnion Fx
        have hG_mem : G ∈ metricCoverFamily (classicalBowenBall ϕ) μ δ t a := by
          rw [mem_metricCoverFamily_iff] at hF ⊢
          refine hF.trans_le (measure_mono ?_)
          intro w hw
          rcases mem_iUnion₂.1 hw with ⟨x, hxF, hwx⟩
          rcases mem_iUnion₂.1 (hFx_cov x hwx) with ⟨y, hyFx, hwy⟩
          exact mem_biUnion (Finset.mem_biUnion.2 ⟨x, hxF, hyFx⟩) hwy
        have hcs : classicalMetricSumInf ϕ μ δ t a f ≤
            ∑ y ∈ G, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s y)) := by
          rw [classicalMetricSumInf_def]
          refine csInf_le ⟨0, ?_⟩ ⟨G, hG_mem, rfl⟩
          rintro _ ⟨H, _, rfl⟩
          exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
        have hsum_le : ∑ y ∈ G, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s y)) ≤
            (3 : ℝ) ^ (t / τ + 1) * Real.exp (σ * t) *
              ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) := by
          calc ∑ y ∈ G, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s y))
              ≤ ∑ x ∈ F, ∑ y ∈ Fx x, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s y)) :=
                sum_biUnion_le_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
            _ ≤ ∑ x ∈ F, ∑ _y ∈ Fx x,
                  Real.exp (σ * t) * Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) := by
                refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y hy ↦ ?_
                have hyB : y ∈ reparamBowenBall ϕ x t ε := hFx_sub x hy
                have hxB : x ∈ reparamBowenBall ϕ x t ε := self_mem_reparamBowenBall ϕ x t hεpos
                have hdiff := hbv ε ⟨hεpos, min_le_right _ _⟩ t htT x y hyB x hxB
                have hdiff' : |∫ s in (0 : ℝ)..t, (f (ϕ s y) - f (ϕ s x))| < σ * t :=
                  (div_lt_iff₀ ht0).1 hdiff
                rw [intervalIntegral.integral_sub (intervalIntegrable_comp_flow ϕ f y 0 t)
                  (intervalIntegrable_comp_flow ϕ f x 0 t)] at hdiff'
                have hle : ∫ s in (0 : ℝ)..t, f (ϕ s y) ≤
                    σ * t + ∫ s in (0 : ℝ)..t, f (ϕ s x) := by
                  linarith [(abs_lt.1 hdiff').2]
                rw [← Real.exp_add]
                exact Real.exp_le_exp.2 hle
            _ = ∑ x ∈ F, ((Fx x).card : ℝ) *
                  (Real.exp (σ * t) * Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x))) := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ x ∈ F, (3 : ℝ) ^ (t / τ + 1) *
                  (Real.exp (σ * t) * Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x))) := by
                refine Finset.sum_le_sum fun x _ ↦ ?_
                exact mul_le_mul_of_nonneg_right (hFx_card x).le (by positivity)
            _ = (3 : ℝ) ^ (t / τ + 1) * Real.exp (σ * t) *
                  ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ ↦ by ring
        exact hcs.trans hsum_le
      have hlog_ev : ∀ᶠ t : ℝ in atTop,
          (1 / t) * Real.log (classicalMetricSumInf ϕ μ δ t a f) ≤
            (1 / t) * Real.log (reparamMetricSumInf ϕ μ δ t ε f) +
              (Real.log 3 / τ + σ + Real.log 3 / t) := by
        filter_upwards [eventually_gt_atTop (max Tbv τ)] with t ht
        have ht0 : 0 < t := lt_trans hτ ((le_max_right _ _).trans_lt ht)
        have hpos_cl : 0 < classicalMetricSumInf ϕ μ δ t a f :=
          (Real.exp_pos _).trans_le (exp_neg_norm_le_classicalMetricSumInf ϕ μ hδ0 ht0.le ha f)
        have hpos_re : 0 < reparamMetricSumInf ϕ μ δ t ε f :=
          (Real.exp_pos _).trans_le (exp_neg_norm_le_reparamMetricSumInf ϕ μ hδ0 ht0.le hεpos f)
        have h1 := Real.log_le_log hpos_cl (hN_ineq t ht)
        rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.exp_pos _)).ne'
              hpos_re.ne',
            Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.exp_pos _).ne',
            Real.log_rpow (by norm_num : (0 : ℝ) < 3), Real.log_exp] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / t)
        have hτne : τ ≠ 0 := ne_of_gt hτ
        have halg : (1 / t) * ((t / τ + 1) * Real.log 3 + σ * t +
              Real.log (reparamMetricSumInf ϕ μ δ t ε f)) =
            (1 / t) * Real.log (reparamMetricSumInf ϕ μ δ t ε f) +
              (Real.log 3 / τ + σ + Real.log 3 / t) := by
          field_simp [ht0.ne', hτne]
          ring
        linarith
      have hv_lim : Tendsto (fun t : ℝ ↦ Real.log 3 / τ + σ + Real.log 3 / t)
          atTop (𝓝 (Real.log 3 / τ + σ)) := by
        have h0 : Tendsto (fun t : ℝ ↦ Real.log 3 / t) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        simpa using tendsto_const_nhds.add h0
      constructor
      · rw [upperPressureAt_def, upperPressureLim_def]
        calc limsup (fun t : ℝ ↦
                (((1 / t) * Real.log (classicalMetricSumInf ϕ μ δ t a f) : ℝ) : EReal)) atTop
            ≤ limsup (fun t : ℝ ↦
                (((1 / t) * Real.log (reparamMetricSumInf ϕ μ δ t ε f) +
                  (Real.log 3 / τ + σ + Real.log 3 / t) : ℝ) : EReal)) atTop :=
              Filter.limsup_le_limsup (hlog_ev.mono fun t ht ↦ by exact_mod_cast ht)
          _ ≤ limsup (fun t : ℝ ↦
                (((1 / t) * Real.log (reparamMetricSumInf ϕ μ δ t ε f) : ℝ) : EReal)) atTop +
                ((Real.log 3 / τ + σ : ℝ) : EReal) :=
              ereal_limsup_add_tendsto hv_lim
          _ = upperPressureAt (fun t ε' ↦ reparamMetricSumInf ϕ μ δ t ε' f) ε +
                ((Real.log 3 / τ + σ : ℝ) : EReal) := by rw [upperPressureAt_def]
          _ ≤ (⨆ ε' ∈ Ioi (0 : ℝ),
                upperPressureAt (fun t ε'' ↦ reparamMetricSumInf ϕ μ δ t ε'' f) ε') +
                ((Real.log 3 / τ + σ : ℝ) : EReal) := by
              gcongr
              exact le_biSup
                (fun ε' ↦ upperPressureAt (fun t ε'' ↦ reparamMetricSumInf ϕ μ δ t ε'' f) ε')
                (show ε ∈ Ioi (0 : ℝ) from hεpos)
      · rw [lowerPressureAt_def, lowerPressureLim_def]
        calc liminf (fun t : ℝ ↦
                (((1 / t) * Real.log (classicalMetricSumInf ϕ μ δ t a f) : ℝ) : EReal)) atTop
            ≤ liminf (fun t : ℝ ↦
                (((1 / t) * Real.log (reparamMetricSumInf ϕ μ δ t ε f) +
                  (Real.log 3 / τ + σ + Real.log 3 / t) : ℝ) : EReal)) atTop :=
              Filter.liminf_le_liminf (hlog_ev.mono fun t ht ↦ by exact_mod_cast ht)
          _ ≤ liminf (fun t : ℝ ↦
                (((1 / t) * Real.log (reparamMetricSumInf ϕ μ δ t ε f) : ℝ) : EReal)) atTop +
                ((Real.log 3 / τ + σ : ℝ) : EReal) :=
              ereal_liminf_add_tendsto hv_lim
          _ = lowerPressureAt (fun t ε' ↦ reparamMetricSumInf ϕ μ δ t ε' f) ε +
                ((Real.log 3 / τ + σ : ℝ) : EReal) := by rw [lowerPressureAt_def]
          _ ≤ (⨆ ε' ∈ Ioi (0 : ℝ),
                lowerPressureAt (fun t ε'' ↦ reparamMetricSumInf ϕ μ δ t ε'' f) ε') +
                ((Real.log 3 / τ + σ : ℝ) : EReal) := by
              gcongr
              exact le_biSup
                (fun ε' ↦ lowerPressureAt (fun t ε'' ↦ reparamMetricSumInf ϕ μ δ t ε'' f) ε')
                (show ε ∈ Ioi (0 : ℝ) from hεpos)
    rw [upperPressureLim_def, lowerPressureLim_def]
    exact ⟨iSup₂_le fun a ha ↦ (h_for_a a ha).1, iSup₂_le fun a ha ↦ (h_for_a a ha).2⟩
  have hle_up : upperPressureLim (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f) ≤
      upperPressureLim (fun t ε ↦ reparamMetricSumInf ϕ μ δ t ε f) := by
    refine ereal_le_of_forall_pos_add fun c hc ↦ ?_
    set τ : ℝ := max 1 (2 * Real.log 3 / c)
    have hτ : 0 < τ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hsum : Real.log 3 / τ + c / 2 ≤ c := by
      have h1 : Real.log 3 / τ ≤ c / 2 := by
        rw [div_le_iff₀ hτ]
        have h2 : 2 * Real.log 3 / c ≤ τ := le_max_right _ _
        have h3 : 2 * Real.log 3 ≤ τ * c := (div_le_iff₀ hc).1 h2
        linarith
      linarith
    exact (hstep_bound (c / 2) (half_pos hc) τ hτ).1.trans (by gcongr)
  have hle_lo : lowerPressureLim (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f) ≤
      lowerPressureLim (fun t ε ↦ reparamMetricSumInf ϕ μ δ t ε f) := by
    refine ereal_le_of_forall_pos_add fun c hc ↦ ?_
    set τ : ℝ := max 1 (2 * Real.log 3 / c)
    have hτ : 0 < τ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hsum : Real.log 3 / τ + c / 2 ≤ c := by
      have h1 : Real.log 3 / τ ≤ c / 2 := by
        rw [div_le_iff₀ hτ]
        have h2 : 2 * Real.log 3 / c ≤ τ := le_max_right _ _
        have h3 : 2 * Real.log 3 ≤ τ * c := (div_le_iff₀ hc).1 h2
        linarith
      linarith
    exact (hstep_bound (c / 2) (half_pos hc) τ hτ).2.trans (by gcongr)
  exact ⟨le_antisymm hle_up hge_up, le_antisymm hle_lo hge_lo⟩

end FixedPointFreeCover

end Papers.arxiv_2510_27216
