module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Wang, Gennady Samorodnitsky,
   "Clustering of large deviations events in heavy-tailed moving average processes: The
   catastrophe principle in the short-memory case", arXiv:2506.10256,
   https://arxiv.org/abs/2506.10256, DOI: https://doi.org/10.1016/j.spa.2025.104850. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10256.MaximalErgodic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cluster Exit-Time Characterizations, Measurability, and Eventual Finiteness

Exact rare-event interval characterizations, almost-everywhere Borel measurability, and eventual
almost-sure finiteness for the forward and backward cluster exit times $(J_n^{\Psi, +},
J_n^{\Psi, -})$ and rescaled exit vector `rescaledClusterExit` (`arXiv:2506.10256v1`), proved under
standard Lean axioms.

## Main declarations

* Pointwise cluster exit-time equivalences (`\label{thm:cluster_size}`):
  `natCeil_le_firstExitPos_iff`, `le_firstExitPos_iff`, `lastExitNeg_le_iff`,
  `rescaledClusterExit_ge_iff_of_ne_top`.
* Measurability and eventual almost-sure finiteness: `aemeasurable_firstExitPos`,
  `aemeasurable_lastExitNeg`, `aemeasurable_rescaledClusterExit`, `eventually_ae_exitTimes_finite`.

## Source correspondence

Corresponds to `ClusteringLDPheavy0609.tex` (`arXiv:2506.10256v1`):
* `\label{thm:cluster_size}`, Section 6: `natCeil_le_firstExitPos_iff`, `le_firstExitPos_iff`,
  `lastExitNeg_le_iff`, `rescaledClusterExit_ge_iff_of_ne_top`, `aemeasurable_firstExitPos`,
  `aemeasurable_lastExitNeg`, `aemeasurable_rescaledClusterExit`, `eventually_ae_exitTimes_finite`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2506_10256

/-! ### 1. Pointwise Cluster Exit-Time Equivalences -/

section PointwiseExitEquiv

variable {Ω : Type*} {d : ℕ}

/-- Exact `ℕ∞` characterization of the forward cluster exit time $J_n^{\Psi, +}$:
$\lceil n \theta_1 \rceil_+ \le J_n^{\Psi, +}(\omega) \iff
\forall j \in [0, \lceil n \theta_1 \rceil - 1],\, \omega \in B_j(n, \Psi)$. -/
theorem natCeil_le_firstExitPos_iff
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) (θ₁ : ℝ) (ω : Ω) :
    (⌈(n : ℝ) * θ₁⌉₊ : ℕ∞) ≤ firstExitPos A Z Ψ n ω ↔
      ∀ j ∈ Finset.Icc (0 : ℤ) (⌈(n : ℝ) * θ₁⌉ - 1), ω ∈ rareEvent A Z n Ψ j := by
  rw [firstExitPos_def, le_sInf_iff]
  simp only [Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Nat.cast_le, Finset.mem_Icc, mem_rareEvent_iff]
  have hceil_lt : ∀ m : ℕ, m < ⌈(n : ℝ) * θ₁⌉₊ ↔ (m : ℤ) ≤ ⌈(n : ℝ) * θ₁⌉ - 1 := fun m ↦ by
    have h1 : m < ⌈(n : ℝ) * θ₁⌉₊ ↔ (m : ℝ) < (n : ℝ) * θ₁ := Nat.lt_ceil
    have h2 : (m : ℤ) < ⌈(n : ℝ) * θ₁⌉ ↔ ((m : ℤ) : ℝ) < (n : ℝ) * θ₁ := Int.lt_ceil
    rw [Int.cast_natCast] at h2
    have h3 : (m : ℤ) < ⌈(n : ℝ) * θ₁⌉ ↔ (m : ℤ) ≤ ⌈(n : ℝ) * θ₁⌉ - 1 := by omega
    exact h1.trans (h2.symm.trans h3)
  refine ⟨fun h j hj0 hj1 ↦ ?_, fun h m hm ↦ ?_⟩
  · by_contra hnot
    have hj_eq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
    have hm := h j.toNat (by rwa [hj_eq])
    have hlt := (hceil_lt j.toNat).mpr (by omega)
    omega
  · by_contra hlt; push Not at hlt
    exact hm (h (m : ℤ) (Int.natCast_nonneg m) ((hceil_lt m).mp hlt))

/-- Exact `EReal` characterization of the forward cluster exit time $J_n^{\Psi, +}$:
$(n \theta_1 : \overline{\mathbb{R}}) \le (J_n^{\Psi, +}(\omega) : \overline{\mathbb{R}}) \iff
\forall j \in [0, \lceil n \theta_1 \rceil - 1],\, \omega \in B_j(n, \Psi)$. -/
theorem le_firstExitPos_iff
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) (θ₁ : ℝ) (ω : Ω) :
    (((n : ℝ) * θ₁ : ℝ) : EReal) ≤ (firstExitPos A Z Ψ n ω : EReal) ↔
      ∀ j ∈ Finset.Icc (0 : ℤ) (⌈(n : ℝ) * θ₁⌉ - 1), ω ∈ rareEvent A Z n Ψ j := by
  rw [← natCeil_le_firstExitPos_iff]
  cases h : firstExitPos A Z Ψ n ω with
  | top => simp
  | coe k =>
      simp only [Nat.cast_le]
      change (((n : ℝ) * θ₁ : ℝ) : EReal) ≤ ((k : ℝ) : EReal) ↔ ⌈(n : ℝ) * θ₁⌉₊ ≤ k
      rw [EReal.coe_le_coe_iff, Nat.ceil_le]

/-- Exact `EReal` characterization of the backward cluster exit time $J_n^{\Psi, -}$:
$J_n^{\Psi, -}(\omega) \le (-n \theta_2 : \overline{\mathbb{R}}) \iff
\forall j \in [-\lceil n \theta_2 \rceil + 1, -1],\, \omega \in B_j(n, \Psi)$. -/
theorem lastExitNeg_le_iff
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) (θ₂ : ℝ) (ω : Ω) :
    lastExitNeg A Z Ψ n ω ≤ ((-((n : ℝ) * θ₂) : ℝ) : EReal) ↔
      ∀ j ∈ Finset.Icc (-⌈(n : ℝ) * θ₂⌉ + 1) (-1 : ℤ), ω ∈ rareEvent A Z n Ψ j := by
  rw [lastExitNeg_def, sSup_le_iff, Set.forall_mem_image]
  simp only [Set.mem_ofPred_eq, and_imp, EReal.coe_le_coe_iff, Finset.mem_Icc,
    mem_rareEvent_iff]
  refine ⟨fun h j hj0 hj1 ↦ ?_, fun h j hj0 hj_not ↦ ?_⟩
  · by_contra hnot
    have hle : (j : ℝ) ≤ -((n : ℝ) * θ₂) := h (by omega) hnot
    have hceil : ⌈(n : ℝ) * θ₂⌉ ≤ -j := Int.ceil_le.mpr (by push_cast; linarith)
    omega
  · by_contra hgt; push Not at hgt
    have hceil : -j < ⌈(n : ℝ) * θ₂⌉ := Int.lt_ceil.mpr (by push_cast; linarith)
    exact hj_not (h j (by omega) (by omega))

/-- Joint rectangle characterization of the rescaled cluster exit vector
$(J_n^{\Psi, +}/n,\; -J_n^{\Psi, -}/n)$ when both exit times are finite and $n \ge 1$. -/
theorem rescaledClusterExit_ge_iff_of_ne_top
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ} (hn : 1 ≤ n)
    (θ₁ θ₂ : ℝ) {ω : Ω}
    (hpos_fin : firstExitPos A Z Ψ n ω ≠ ⊤)
    (hneg_fin : lastExitNeg A Z Ψ n ω ≠ ⊥) :
    (θ₁ ≤ (rescaledClusterExit A Z Ψ n ω).1 ∧ θ₂ ≤ (rescaledClusterExit A Z Ψ n ω).2) ↔
      (∀ j ∈ Finset.Icc (0 : ℤ) (⌈(n : ℝ) * θ₁⌉ - 1), ω ∈ rareEvent A Z n Ψ j) ∧
        (∀ j ∈ Finset.Icc (-⌈(n : ℝ) * θ₂⌉ + 1) (-1 : ℤ), ω ∈ rareEvent A Z n Ψ j) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hneg_ne_top : lastExitNeg A Z Ψ n ω ≠ ⊤ := by
    have hle0 : lastExitNeg A Z Ψ n ω ≤ (0 : EReal) := by
      rw [lastExitNeg_def, sSup_le_iff]
      rintro _ ⟨j, ⟨hj0, _⟩, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (Int.cast_nonpos.mpr hj0.le)
    exact fun htop ↦ by simp [htop] at hle0
  have h1 : θ₁ ≤ (rescaledClusterExit A Z Ψ n ω).1 ↔
      (((n : ℝ) * θ₁ : ℝ) : EReal) ≤ (firstExitPos A Z Ψ n ω : EReal) := by
    rw [rescaledClusterExit_def, le_div_iff₀ hn_pos, mul_comm]
    cases h : firstExitPos A Z Ψ n ω with
    | top => exact (hpos_fin h).elim
    | coe k =>
        change (n : ℝ) * θ₁ ≤ (k : ℝ) ↔ (((n : ℝ) * θ₁ : ℝ) : EReal) ≤ ((k : ℝ) : EReal)
        exact EReal.coe_le_coe_iff.symm
  have h2 : θ₂ ≤ (rescaledClusterExit A Z Ψ n ω).2 ↔
      lastExitNeg A Z Ψ n ω ≤ ((-((n : ℝ) * θ₂) : ℝ) : EReal) := by
    rw [rescaledClusterExit_def, le_div_iff₀ hn_pos, mul_comm, le_neg,
      ← EReal.coe_le_coe_iff, EReal.coe_toReal hneg_ne_top hneg_fin]
  rw [h1, h2, le_firstExitPos_iff, lastExitNeg_le_iff]

end PointwiseExitEquiv

/-! ### 2. Measurability and Eventual Almost-Sure Finiteness -/

section ExitTimesProb

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}

private lemma hasSum_ite_finset {α G : Type*} [DecidableEq α] [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] (S : Finset α) (f : α → G) :
    HasSum (fun a : α ↦ if a ∈ S then f a else 0) (∑ a ∈ S, f a) := by
  convert hasSum_sum fun a (_ : a ∈ S) ↦
    hasSum_single a (f := fun b ↦ if b = a then f a else 0)
      fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ (hb h).elim using 1
  · ext b
    by_cases hb : b ∈ S <;> simp [hb]
  · simp

private lemma isVaguelyRegularlyVarying_of_identDistrib
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hid : IdentDistrib Y (Z 0) P P)
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) :
    IsVaguelyRegularlyVarying Y P ν α := by
  have hgt : ∀ u : ℝ, P.real {ω | u < ‖Y ω‖} = P.real {ω | u < ‖Z 0 ω‖} := fun u ↦ by
    rw [measureReal_def, measureReal_def]
    congr 1; exact hid.measure_mem_eq (measurableSet_lt measurable_const measurable_norm)
  have hres : rescaledTailMeasure Y P = rescaledTailMeasure (Z 0) P := by
    ext u : 1
    apply LocallyFiniteMeasure.toMeasure_injective
    rw [rescaledTailMeasure_def, rescaledTailMeasure_def]
    split_ifs with h1 h2
    · simp only [hid.map_eq, hgt]
    · exfalso; apply h2; rwa [← hgt u, ← hid.map_eq]
    · exfalso; apply h1; rwa [hgt u, hid.map_eq]
    · rfl
  exact ⟨hRV.1, by simpa only [hgt] using hRV.2.1, hres ▸ hRV.2.2⟩

private def truncWindowSum
    (A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (n R : ℕ) (j : ℤ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i ∈ Finset.Icc (j - (R : ℤ)) (j + (n : ℤ) + (R : ℤ)), windowWeight A n (i - j) (Z i ω)

private lemma aemeasurable_truncWindowSum
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (n R : ℕ) (j : ℤ) :
    AEMeasurable (truncWindowSum A Z n R j) P :=
  Finset.aemeasurable_fun_sum _ fun i _ ↦
    (windowWeight A n (i - j)).continuous.measurable.comp_aemeasurable
      (h_ident i).aemeasurable_fst

omit [MeasurableSpace Ω] in
private lemma truncWindowSum_eq_shift_zero
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (n R : ℕ) (j : ℤ) (ω : Ω) :
    truncWindowSum A Z n R j ω =
      ∑ i ∈ Finset.Icc (-(R : ℤ)) ((n : ℤ) + (R : ℤ)), windowWeight A n i (Z (i + j) ω) := by
  dsimp only [truncWindowSum]
  have himg : Finset.Icc (j - (R : ℤ)) (j + (n : ℤ) + (R : ℤ)) =
      (Finset.Icc (-(R : ℤ)) ((n : ℤ) + (R : ℤ))).image (fun i : ℤ ↦ i + j) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - j, by omega, by omega⟩, fun ⟨i, hi, hr⟩ ↦ by omega⟩
  rw [himg, Finset.sum_image fun a _ b _ hab ↦ by omega]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [add_sub_cancel_right]

private lemma identDistrib_truncWindowSum_zero [IsProbabilityMeasure P]
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun Z P) (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    (n R : ℕ) (j : ℤ) :
    IdentDistrib (truncWindowSum A Z n R j) (truncWindowSum A Z n R 0) P P :=
  identDistrib_comp_reindexed_seq h_indep h_ident (Equiv.addRight j)
    (fun z ↦ ∑ i ∈ Finset.Icc (-(R : ℤ)) ((n : ℤ) + (R : ℤ)), windowWeight A n i (z i))
    (Finset.measurable_sum _ fun i _ ↦
      (windowWeight A n i).continuous.measurable.comp (measurable_pi_apply i)).aemeasurable
    (aemeasurable_truncWindowSum h_ident n R j)
    (aemeasurable_truncWindowSum h_ident n R 0)
    (fun ω ↦ truncWindowSum_eq_shift_zero n R j ω)
    (fun ω ↦ by simpa using truncWindowSum_eq_shift_zero n R 0 ω)

private lemma tendsto_prob_partialSum_sub_truncWindowSum [IsProbabilityMeasure P]
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hA_sum : Summable fun i : ℤ ↦ ‖A i‖)
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
    (n : ℕ) {η : ℝ} (hη : 0 < η) :
    Tendsto
      (fun R : ℕ ↦ P.real {ω | η < ‖partialSum A Z n 0 ω - truncWindowSum A Z n R 0 ω‖})
      atTop (𝓝 0) := by
  have hae_all := (ae_summable_and_integrable_tsum_op (summable_norm_windowWeight hA_sum n)
    h_ident (integrable_innovation h_ident hRV hα 0)).2.1
  have hae_ps := partialSum_ae_eq_tsum_windowWeight hA_sum h_ident hRV hα n 0
  have hg_meas : ∀ R : ℕ,
      AEMeasurable (fun ω ↦ ‖partialSum A Z n 0 ω - truncWindowSum A Z n R 0 ω‖) P := fun R ↦
    ((aemeasurable_partialSum hA_sum h_ident hRV hα n 0).sub
      (aemeasurable_truncWindowSum h_ident n R 0)).norm
  refine tendsto_measureReal_gt_zero_of_ae_tendsto_zero hg_meas ?_ hη
  filter_upwards [hae_all, hae_ps] with ω hsum_ω hps_ω
  have hsum_norm : Summable fun i : ℤ ↦ ‖windowWeight A n i (Z i ω)‖ := hsum_ω.norm
  have hlim0 : Tendsto
      (fun R : ℕ ↦ ∑' i : ℤ, if i ∈ Finset.Icc (-(R : ℤ)) ((n : ℤ) + (R : ℤ)) then
        (0 : EuclideanSpace ℝ (Fin d)) else windowWeight A n i (Z i ω))
      atTop (𝓝 (∑' _ : ℤ, (0 : EuclideanSpace ℝ (Fin d)))) := by
    refine tendsto_tsum_of_dominated_convergence hsum_norm (fun i ↦ ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop i.natAbs] with R hR
      have hmem : i ∈ Finset.Icc (-(R : ℤ)) ((n : ℤ) + (R : ℤ)) := by
        rw [Finset.mem_Icc]
        have h1 : (i.natAbs : ℤ) ≤ (R : ℤ) := Nat.cast_le.mpr hR
        have h2 : i ≤ (i.natAbs : ℤ) := Int.le_natAbs
        have h3 : -((i.natAbs : ℤ)) ≤ i := by cases abs_cases i <;> omega
        omega
      simp [hmem]
    · exact Filter.Eventually.of_forall fun _ _ ↦ by split_ifs <;> simp
  rw [tsum_zero] at hlim0
  have hnorm0 := hlim0.norm
  rw [norm_zero] at hnorm0
  refine hnorm0.congr fun R ↦ ?_
  let S_R : Finset ℤ := Finset.Icc (-(R : ℤ)) ((n : ℤ) + (R : ℤ))
  have hf_sum : HasSum (fun i : ℤ ↦ if i ∈ S_R then windowWeight A n i (Z i ω) else 0)
      (truncWindowSum A Z n R 0 ω) := by
    have htr : truncWindowSum A Z n R 0 ω = ∑ i ∈ S_R, windowWeight A n i (Z i ω) := by
      simp [S_R, truncWindowSum]
    rw [htr]; exact hasSum_ite_finset S_R fun i ↦ windowWeight A n i (Z i ω)
  have hg_sum : Summable (fun i : ℤ ↦ if i ∈ S_R then 0 else windowWeight A n i (Z i ω)) :=
    (hsum_norm.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      fun _ ↦ by split_ifs <;> simp).of_norm
  have htot : partialSum A Z n 0 ω = truncWindowSum A Z n R 0 ω +
      ∑' i : ℤ, if i ∈ S_R then 0 else windowWeight A n i (Z i ω) := by
    rw [hps_ω, ← (hf_sum.add hg_sum.hasSum).tsum_eq]
    refine tsum_congr fun i ↦ ?_
    simp only [sub_zero]; split_ifs <;> simp
  rw [htot, add_sub_cancel_left]

private lemma continuous_finset_fun_sum {X G ι : Type*} [TopologicalSpace X]
    [AddCommMonoid G] [TopologicalSpace G] [ContinuousAdd G]
    (s : Finset ι) {f : ι → X → G} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma prob_iInter_disjoint_truncWindowSum_le [IsProbabilityMeasure P]
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun Z P) (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    (n : ℕ) (R : ℕ → ℕ) (j : ℕ → ℤ)
    (hdisj : ∀ k₁ k₂ : ℕ, k₁ < k₂ → j k₁ + (n : ℤ) + (R k₁ : ℤ) < j k₂ - (R k₂ : ℤ))
    (c : ℝ) (hp : ∀ k : ℕ, P {ω | c < ‖truncWindowSum A Z n (R k) (j k) ω‖} ≤ (1 / 2 : ℝ≥0∞))
    (m : ℕ) :
    P (⋂ k ∈ Finset.range m, {ω | c < ‖truncWindowSum A Z n (R k) (j k) ω‖}) ≤
      (1 / 2 : ℝ≥0∞) ^ m := by
  have hmZ : ∀ i : ℤ, AEMeasurable (Z i) P := fun i ↦ (h_ident i).aemeasurable_fst
  let blk : ℕ → Finset ℤ := fun k ↦ Finset.Icc (j k - (R k : ℤ)) (j k + (n : ℤ) + (R k : ℤ))
  induction m with
  | zero => simp
  | succ m ih =>
      let S : Finset ℤ := (Finset.range m).biUnion blk
      let T : Finset ℤ := blk m
      have hST : Disjoint S T := by
        rw [Finset.disjoint_left]; intro i hiS hiT
        rcases Finset.mem_biUnion.mp hiS with ⟨k, hk, hik⟩
        have hkm : k < m := Finset.mem_range.mp hk
        simp only [T, blk, Finset.mem_Icc] at hik hiT
        have := hdisj k m hkm; omega
      have hind_ST := h_indep.indepFun_finset₀ S T hST hmZ
      let G_S : Set (S → EuclideanSpace ℝ (Fin d)) :=
        ⋂ k : Finset.range m,
          {y | c < ‖∑ i ∈ (blk k.1).attach,
            windowWeight A n (i.1 - j k.1)
              (y ⟨i.1, Finset.mem_biUnion.mpr ⟨k.1, k.2, i.2⟩⟩)‖}
      let G_T : Set (T → EuclideanSpace ℝ (Fin d)) :=
        {y | c < ‖∑ i ∈ T.attach, windowWeight A n (i.1 - j m) (y i)‖}
      have hm_GS : MeasurableSet G_S :=
        MeasurableSet.iInter fun k ↦
          (isOpen_lt continuous_const
            (continuous_finset_fun_sum (blk k.1).attach fun i _ ↦
              (windowWeight A n (i.1 - j k.1)).continuous.comp
                (continuous_apply
                  (⟨i.1, Finset.mem_biUnion.mpr ⟨k.1, k.2, i.2⟩⟩ : S))).norm).measurableSet
      have hm_GT : MeasurableSet G_T :=
        (isOpen_lt continuous_const
          (continuous_finset_fun_sum T.attach fun i _ ↦
            (windowWeight A n (i.1 - j m)).continuous.comp
              (continuous_apply i)).norm).measurableSet
      have hpre_S : (fun ω (i : S) ↦ Z i.1 ω) ⁻¹' G_S =
          ⋂ k ∈ Finset.range m, {ω | c < ‖truncWindowSum A Z n (R k) (j k) ω‖} := by
        ext ω
        simp only [G_S, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall,
          Finset.mem_range, truncWindowSum]
        refine forall₂_congr fun k _ ↦ ?_
        rw [Finset.sum_attach (blk k) (fun x ↦ windowWeight A n (x - j k) (Z x ω))]
      have hpre_T : (fun ω (i : T) ↦ Z i.1 ω) ⁻¹' G_T =
          {ω | c < ‖truncWindowSum A Z n (R m) (j m) ω‖} := by
        ext ω
        simp only [G_T, Set.mem_preimage, Set.mem_ofPred_eq, truncWindowSum]
        rw [Finset.sum_attach T (fun x ↦ windowWeight A n (x - j m) (Z x ω))]
      have hinter_eq :
          (⋂ k ∈ Finset.range (m + 1), {ω | c < ‖truncWindowSum A Z n (R k) (j k) ω‖}) =
            ((fun ω (i : S) ↦ Z i.1 ω) ⁻¹' G_S) ∩ ((fun ω (i : T) ↦ Z i.1 ω) ⁻¹' G_T) := by
        rw [hpre_S, hpre_T]; ext ω
        simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_range, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h m (Nat.lt_succ_self m)⟩,
          fun ⟨hlt, hm⟩ k hk ↦ (lt_or_eq_of_le (Nat.lt_succ_iff.mp hk)).elim
            (hlt k) fun hkm ↦ hkm ▸ hm⟩
      rw [hinter_eq, hind_ST.measure_inter_preimage_eq_mul _ _ hm_GS hm_GT, hpre_S, hpre_T,
        pow_succ]
      exact mul_le_mul' ih (hp m)

section ExitTimeMeasurableAndFinite

variable [IsProbabilityMeasure P]
  {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
  (hA_sum : Summable fun i : ℤ ↦ ‖A i‖)
  {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
  (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
  {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
  (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
include hA_sum h_ident hRV hα

/-- Almost-everywhere measurability of `firstExitPos A Z Ψ n` when $\Psi$ is Borel measurable. -/
theorem aemeasurable_firstExitPos
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ : MeasurableSet Ψ) (n : ℕ) :
    AEMeasurable (firstExitPos A Z Ψ n) P := by
  classical
  let S_mk : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun j ↦
    (aemeasurable_partialSum hA_sum h_ident hRV hα n (j : ℤ)).mk (partialSum A Z n (j : ℤ))
  let E : ℕ → Set Ω := fun j ↦ {ω | S_mk j ω ∉ (n : ℝ) • Ψ}
  have hE_meas : ∀ j : ℕ, MeasurableSet (E j) := fun j ↦
    ((aemeasurable_partialSum hA_sum h_ident hRV hα n (j : ℤ)).measurable_mk
      (measurableSet_nat_smul n hΨ)).compl
  let f : Ω → ℕ∞ := fun ω ↦ ⨅ j : ℕ, if ω ∈ E j then (j : ℕ∞) else ⊤
  have hf_meas : Measurable f := by
    refine measurable_to_countable' fun c ↦ ?_
    cases c with
    | top =>
        have heq : f ⁻¹' {⊤} = ⋂ j : ℕ, (E j)ᶜ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, f, iInf_eq_top,
            Set.mem_iInter, Set.mem_compl_iff]
          exact ⟨fun h j ↦ fun hj ↦ by simpa [hj] using h j, fun h j ↦ by simp [h j]⟩
        rw [heq]; exact MeasurableSet.iInter fun j ↦ (hE_meas j).compl
    | coe k =>
        have heq : f ⁻¹' {(k : ℕ∞)} = (⋂ j ∈ Finset.range k, (E j)ᶜ) ∩ E k := by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
            Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff]
          refine ⟨fun h ↦ ⟨fun j hj hk ↦ ?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
          · have hle : f ω ≤ (j : ℕ∞) := (iInf_le _ j).trans (by simp [hk])
            rw [h] at hle; exact absurd (Nat.cast_le.mp hle) (by omega)
          · by_contra hnk
            have hle : ((k + 1 : ℕ) : ℕ∞) ≤ f ω := le_iInf fun j ↦ by
              by_cases hj : ω ∈ E j
              · simp only [hj, ↓reduceIte, Nat.cast_le]
                have hne : j ≠ k := fun hjk ↦ hnk (hjk ▸ hj)
                by_contra hlt; push Not at hlt
                have hle' : f ω ≤ (j : ℕ∞) := (iInf_le _ j).trans (by simp [hj])
                rw [h] at hle'; have := Nat.cast_le.mp hle'; omega
              · simp [hj]
            rw [h] at hle; have := Nat.cast_le.mp hle; omega
          · refine le_antisymm ((iInf_le _ k).trans (by simp [h2])) (le_iInf fun j ↦ ?_)
            by_cases hj : ω ∈ E j
            · simp only [hj, ↓reduceIte, Nat.cast_le]
              by_contra hlt; exact h1 j (by omega) hj
            · simp [hj]
        rw [heq]
        exact ((Finset.range k).measurableSet_biInter fun j _ ↦
          (hE_meas j).compl).inter (hE_meas k)
  refine hf_meas.aemeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr fun j : ℕ ↦
    (aemeasurable_partialSum hA_sum h_ident hRV hα n (j : ℤ)).ae_eq_mk] with ω hω
  rw [firstExitPos_def, sInf_image]
  refine iInf_congr fun j ↦ ?_
  simp only [Set.mem_ofPred_eq]
  have heq_p : (ω ∈ E j) ↔ partialSum A Z n (j : ℤ) ω ∉ (n : ℝ) • Ψ := by
    simp only [E, Set.mem_ofPred_eq, S_mk, ← hω j]
  by_cases hj : partialSum A Z n (j : ℤ) ω ∉ (n : ℝ) • Ψ
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (heq_p.mpr hj)).elim, iInf_pos hj]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hj (heq_p.mp h)).elim, iInf_neg hj]

/-- Almost-everywhere measurability of `lastExitNeg A Z Ψ n` when $\Psi$ is Borel measurable. -/
theorem aemeasurable_lastExitNeg
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ : MeasurableSet Ψ) (n : ℕ) :
    AEMeasurable (lastExitNeg A Z Ψ n) P := by
  let A_rev : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := fun i ↦ A (-i)
  let Z_shift : ℤ → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ Z (-i + (n : ℤ) - 2) ω
  let φ : ℕ∞ → EReal := fun x ↦ if x = ⊤ then ⊥ else ((-((x.toNat : ℤ) + 1) : ℝ) : EReal)
  have hrev_eq : ∀ (m : ℕ) (ω : Ω),
      partialSum A_rev Z_shift n (m : ℤ) ω = partialSum A Z n (-((m : ℤ) + 1)) ω := fun m ω ↦ by
    simp only [partialSum_apply]
    have hma : ∀ k : ℤ, movingAvg A_rev Z_shift k ω = movingAvg A Z (-k + (n : ℤ) - 2) ω :=
      fun k ↦ by
        simp only [movingAvg_apply, A_rev, Z_shift]
        rw [← (Equiv.neg ℤ).tsum_eq]
        refine tsum_congr fun i ↦ ?_
        have hi : -Equiv.neg ℤ i = i := neg_neg i
        have hz : -(k - Equiv.neg ℤ i) + (n : ℤ) - 2 = -k + (n : ℤ) - 2 - i := by
          rw [Equiv.neg_apply]; omega
        rw [hi, hz]
    simp_rw [hma]
    have himg : (Finset.Ico (m : ℤ) ((m : ℤ) + (n : ℤ))).image (fun k : ℤ ↦ -k + (n : ℤ) - 2) =
        Finset.Ico (-((m : ℤ) + 1)) (-((m : ℤ) + 1) + (n : ℤ)) := by
      ext r; simp only [Finset.mem_image, Finset.mem_Ico]
      exact ⟨fun ⟨k, hk, hr⟩ ↦ by omega, fun ⟨h1, h2⟩ ↦ ⟨-r + (n : ℤ) - 2, by omega, by omega⟩⟩
    rw [← himg, Finset.sum_image fun a _ b _ hab ↦ by omega]
  have hlast_eq : lastExitNeg A Z Ψ n = φ ∘ firstExitPos A_rev Z_shift Ψ n := by
    ext ω
    dsimp only [Function.comp_apply]
    cases h : firstExitPos A_rev Z_shift Ψ n ω with
    | top =>
        simp only [φ, ↓reduceIte]
        rw [firstExitPos_def, sInf_eq_top] at h
        rw [lastExitNeg_def, sSup_eq_bot]
        rintro _ ⟨j, ⟨hj0, hj_not⟩, rfl⟩
        exfalso; apply hj_not
        let m : ℕ := (-j - 1).toNat
        have hm_eq : -((m : ℤ) + 1) = j := by
          have : (m : ℤ) = -j - 1 := Int.toNat_of_nonneg (by omega)
          omega
        rw [← hm_eq, ← hrev_eq m ω]
        by_contra hnot_m
        exact ENat.natCast_ne_top m (h (m : ℕ∞) ⟨m, hnot_m, rfl⟩)
    | coe k =>
        simp only [φ, ENat.natCast_ne_top, ↓reduceIte, ENat.toNat_natCast]
        have hne : ((Nat.cast : ℕ → ℕ∞) ''
            {m : ℕ | partialSum A_rev Z_shift n (m : ℤ) ω ∉ (n : ℝ) • Ψ}).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [firstExitPos_def, hemp, sInf_empty] at h
          exact ENat.natCast_ne_top k h.symm
        have hk_mem : (k : ℕ∞) ∈ (Nat.cast : ℕ → ℕ∞) ''
            {m : ℕ | partialSum A_rev Z_shift n (m : ℤ) ω ∉ (n : ℝ) • Ψ} := by
          rw [← h, firstExitPos_def]
          exact csInf_mem hne
        rcases hk_mem with ⟨m, hm_not, hmk⟩
        obtain rfl : m = k := Nat.cast_injective hmk
        rw [Set.mem_ofPred_eq, hrev_eq m ω] at hm_not
        rw [lastExitNeg_def]
        let q : ℤ := -((m : ℤ) + 1)
        have hq_cast : ((-((m : ℤ) + 1) : ℝ) : EReal) = ((q : ℝ) : EReal) := by
          dsimp only [q]; push_cast; rfl
        rw [hq_cast]
        refine le_antisymm (sSup_le ?_) (le_sSup ⟨q, ⟨by dsimp only [q]; omega, hm_not⟩, rfl⟩)
        rintro _ ⟨j, ⟨hj0, hj_not⟩, rfl⟩
        rw [EReal.coe_le_coe_iff, Int.cast_le]
        let r : ℕ := (-j - 1).toNat
        have hr_eq : -((r : ℤ) + 1) = j := by
          have : (r : ℤ) = -j - 1 := Int.toNat_of_nonneg (by omega)
          omega
        have hr_not : partialSum A_rev Z_shift n (r : ℤ) ω ∉ (n : ℝ) • Ψ := by
          rw [hrev_eq r ω, hr_eq]; exact hj_not
        have hle_r : (m : ℕ∞) ≤ (r : ℕ∞) := by
          rw [← h, firstExitPos_def]; exact sInf_le ⟨r, hr_not, rfl⟩
        have hmr : m ≤ r := Nat.cast_le.mp hle_r
        dsimp only [q]; omega
  rw [hlast_eq]
  exact (measurable_of_countable φ).comp_aemeasurable
    (aemeasurable_firstExitPos ((Equiv.neg ℤ).summable_iff.mpr hA_sum)
      (fun i ↦ (h_ident (-i + (n : ℤ) - 2)).trans (h_ident (-0 + (n : ℤ) - 2)).symm)
      (isVaguelyRegularlyVarying_of_identDistrib
        (h_ident (-0 + (n : ℤ) - 2)) hRV) hα hΨ n)

/-- Almost-everywhere measurability of the rescaled cluster exit vector `rescaledClusterExit`
when $\Psi$ is Borel measurable. -/
theorem aemeasurable_rescaledClusterExit
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ : MeasurableSet Ψ) (n : ℕ) :
    AEMeasurable (rescaledClusterExit A Z Ψ n) P := by
  have hm_toReal : Measurable EReal.toReal := by
    refine measurable_of_Ioi fun a ↦ ?_
    have heq : EReal.toReal ⁻¹' Set.Ioi a =
        if 0 ≤ a then Set.Ioo (a : EReal) ⊤ else Set.Ioo (a : EReal) ⊤ ∪ ({⊥} ∪ {⊤}) := by
      ext x; induction x with
      | bot =>
          simp only [Set.mem_preimage, EReal.toReal_bot, Set.mem_Ioi]
          split_ifs with ha
          · simp [not_lt.mpr ha]
          · simp [not_le.mp ha]
      | top =>
          simp only [Set.mem_preimage, EReal.toReal_top, Set.mem_Ioi]
          split_ifs with ha
          · simp [not_lt.mpr ha]
          · simp [not_le.mp ha]
      | coe r =>
          simp only [Set.mem_preimage, EReal.toReal_coe, Set.mem_Ioi]
          split_ifs with ha <;> simp [EReal.coe_lt_coe_iff, EReal.coe_lt_top]
    rw [heq]
    split_ifs
    · exact isOpen_Ioo.measurableSet
    · exact isOpen_Ioo.measurableSet.union
        ((measurableSet_singleton ⊥).union (measurableSet_singleton ⊤))
  have hdef : rescaledClusterExit A Z Ψ n = fun ω ↦
      (((firstExitPos A Z Ψ n ω).toNat : ℝ) / (n : ℝ),
        -(lastExitNeg A Z Ψ n ω).toReal / (n : ℝ)) :=
    funext fun ω ↦ rescaledClusterExit_def A Z Ψ n ω
  rw [hdef]
  have hm_cast : Measurable (fun k : ℕ∞ ↦ (k.toNat : ℝ)) := measurable_of_countable _
  have hm1 : AEMeasurable (fun ω ↦ ((firstExitPos A Z Ψ n ω).toNat : ℝ) / (n : ℝ)) P :=
    (hm_cast.comp_aemeasurable (aemeasurable_firstExitPos hA_sum h_ident hRV hα hΨ n)).div_const _
  have hm2 : AEMeasurable (fun ω ↦ -(lastExitNeg A Z Ψ n ω).toReal / (n : ℝ)) P :=
    (hm_toReal.comp_aemeasurable
      (aemeasurable_lastExitNeg hA_sum h_ident hRV hα hΨ n)).neg.div_const _
  exact hm1.prodMk hm2

private lemma eventually_ae_firstExitPos_ne_top (h_indep : iIndepFun Z P)
    (hmean0 : ∫ ω, Z 0 ω ∂P = 0)
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P, firstExitPos A Z Ψ n ω ≠ ⊤ := by
  obtain ⟨δ₀, hδ₀, hΨ_sub⟩ := hΨ_bdd
  have hS0_lim : Tendsto
      (fun n : ℕ ↦ P.real {ω | (n : ℝ) * (δ₀ / 4) < ‖partialSum A Z n 0 ω‖}) atTop (𝓝 0) := by
    refine (tendsto_exists_partialSum_norm_gt_zero hA_sum h_indep h_ident hmean0 hRV hα
      (le_refl 0) (by positivity : 0 < δ₀ / 4)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    congr 1; ext ω; simp [Finset.Icc_self]
  filter_upwards [eventually_ge_atTop 1,
    hS0_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn1 hS0_small
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
  have hR_exists : ∀ k : ℕ, ∃ R : ℕ,
      P.real {ω | (n : ℝ) * (δ₀ / 4) < ‖partialSum A Z n 0 ω - truncWindowSum A Z n R 0 ω‖} ≤
        (1 / 4 : ℝ) ^ (k + 1) := fun k ↦
    ((tendsto_prob_partialSum_sub_truncWindowSum hA_sum h_ident hRV hα n
      (by positivity : 0 < (n : ℝ) * (δ₀ / 4))).eventually
      (gt_mem_nhds (pow_pos (by norm_num : (0 : ℝ) < 1 / 4) (k + 1)))).exists.imp
      fun _ hR ↦ hR.le
  choose R hR using hR_exists
  let j : ℕ → ℤ := Nat.rec 0 fun k jk ↦ jk + (n : ℤ) + (R k : ℤ) + (R (k + 1) : ℤ) + 1
  have hj_step : ∀ k : ℕ, j k + (n : ℤ) + (R k : ℤ) < j (k + 1) - (R (k + 1) : ℤ) := fun k ↦ by
    change j k + (n : ℤ) + (R k : ℤ) <
      j k + (n : ℤ) + (R k : ℤ) + (R (k + 1) : ℤ) + 1 - (R (k + 1) : ℤ)
    omega
  have hj_nonneg : ∀ k : ℕ, 0 ≤ j k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => have := hj_step k; omega
  have hj_disj : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
      j k₁ + (n : ℤ) + (R k₁ : ℤ) < j k₂ - (R k₂ : ℤ) := by
    intro k₁ k₂ hlt
    induction k₂ with
    | zero => omega
    | succ k₂ ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
        · have := ih hlt'; have := hj_step k₂; omega
        · exact hj_step k₁
  let c : ℝ := (n : ℝ) * (δ₀ / 2)
  let B : ℕ → Set Ω := fun k ↦ {ω | c < ‖truncWindowSum A Z n (R k) (j k) ω‖}
  let F : ℕ → Set Ω := fun k ↦
    {ω | (n : ℝ) * (δ₀ / 4) < ‖partialSum A Z n (j k) ω - truncWindowSum A Z n (R k) (j k) ω‖}
  have hF_prob : ∀ k : ℕ, P.real (F k) ≤ (1 / 4 : ℝ) ^ (k + 1) := fun k ↦ by
    have hdiff_id : IdentDistrib
        (fun ω ↦ partialSum A Z n (j k) ω - truncWindowSum A Z n (R k) (j k) ω)
        (fun ω ↦ partialSum A Z n 0 ω - truncWindowSum A Z n (R k) 0 ω) P P :=
      identDistrib_comp_reindexed_seq h_indep h_ident (Equiv.addRight (j k))
        (fun z ↦ seqPartialSum A n 0 z -
          ∑ i ∈ Finset.Icc (-(R k : ℤ)) ((n : ℤ) + (R k : ℤ)), windowWeight A n i (z i))
        ((aemeasurable_seqPartialSum hA_sum h_indep h_ident hRV hα n 0).sub
          (Finset.measurable_sum _ fun i _ ↦
            (windowWeight A n i).continuous.measurable.comp (measurable_pi_apply i)).aemeasurable)
        ((aemeasurable_partialSum hA_sum h_ident hRV hα n (j k)).sub
          (aemeasurable_truncWindowSum h_ident n (R k) (j k)))
        ((aemeasurable_partialSum hA_sum h_ident hRV hα n 0).sub
          (aemeasurable_truncWindowSum h_ident n (R k) 0))
        (fun ω ↦ by
          dsimp only
          rw [← zero_add (j k), partialSum_add_shift, partialSum_eq_seqPartialSum,
            truncWindowSum_eq_shift_zero n (R k) (0 + j k) ω]
          simp [shiftedNoise_apply, zero_add])
        (fun ω ↦ by
          dsimp only
          rw [partialSum_eq_seqPartialSum, truncWindowSum_eq_shift_zero n (R k) 0 ω]
          simp)
    have hm_gt : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | (n : ℝ) * (δ₀ / 4) < ‖x‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    have hreal : P.real (F k) =
        P.real {ω | (n : ℝ) * (δ₀ / 4) <
          ‖partialSum A Z n 0 ω - truncWindowSum A Z n (R k) 0 ω‖} := by
      change P.real ((fun ω ↦ partialSum A Z n (j k) ω - truncWindowSum A Z n (R k) (j k) ω) ⁻¹'
        {x : EuclideanSpace ℝ (Fin d) | (n : ℝ) * (δ₀ / 4) < ‖x‖}) =
        P.real ((fun ω ↦ partialSum A Z n 0 ω - truncWindowSum A Z n (R k) 0 ω) ⁻¹'
          {x : EuclideanSpace ℝ (Fin d) | (n : ℝ) * (δ₀ / 4) < ‖x‖})
      rw [measureReal_def, measureReal_def, hdiff_id.measure_mem_eq hm_gt]
    rw [hreal]; exact hR k
  have hhalf_enn : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hB_prob : ∀ k : ℕ, P (B k) ≤ (1 / 2 : ℝ≥0∞) := fun k ↦ by
    have hid_k := identDistrib_truncWindowSum_zero (A := A) h_indep h_ident n (R k) (j k)
    have hm_c : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | c < ‖x‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    have heq_k : P (B k) = P {ω | c < ‖truncWindowSum A Z n (R k) 0 ω‖} := by
      change P (truncWindowSum A Z n (R k) (j k) ⁻¹' {x | c < ‖x‖}) =
        P (truncWindowSum A Z n (R k) 0 ⁻¹' {x | c < ‖x‖})
      exact hid_k.measure_mem_eq hm_c
    rw [heq_k]
    have hsub : {ω | c < ‖truncWindowSum A Z n (R k) 0 ω‖} ⊆
        {ω | (n : ℝ) * (δ₀ / 4) < ‖partialSum A Z n 0 ω‖} ∪
          {ω | (n : ℝ) * (δ₀ / 4) <
            ‖partialSum A Z n 0 ω - truncWindowSum A Z n (R k) 0 ω‖} := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, c] at hω hnot
      have htri : ‖truncWindowSum A Z n (R k) 0 ω‖ ≤
          ‖partialSum A Z n 0 ω‖ + ‖partialSum A Z n 0 ω - truncWindowSum A Z n (R k) 0 ω‖ := by
        simpa using norm_sub_le (partialSum A Z n 0 ω)
          (partialSum A Z n 0 ω - truncWindowSum A Z n (R k) 0 ω)
      linarith
    have h1_enn :
        P {ω | (n : ℝ) * (δ₀ / 4) < ‖partialSum A Z n 0 ω‖} ≤ ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal hS0_small.le
    have h2_enn : P {ω | (n : ℝ) * (δ₀ / 4) <
        ‖partialSum A Z n 0 ω - truncWindowSum A Z n (R k) 0 ω‖} ≤ ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal ((hR k).trans
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ k + 1)).trans
          (by norm_num)))
    calc P {ω | c < ‖truncWindowSum A Z n (R k) 0 ω‖}
        ≤ P {ω | (n : ℝ) * (δ₀ / 4) < ‖partialSum A Z n 0 ω‖} +
            P {ω | (n : ℝ) * (δ₀ / 4) <
              ‖partialSum A Z n 0 ω - truncWindowSum A Z n (R k) 0 ω‖} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := add_le_add h1_enn h2_enn
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      _ = (1 / 2 : ℝ≥0∞) := hhalf_enn
  let H : Set Ω := {ω | firstExitPos A Z Ψ n ω = ⊤}
  have hH_sub : ∀ m : ℕ,
      H ⊆ (⋂ k ∈ Finset.Ico m (2 * m), B k) ∪ (⋃ k ∈ Finset.Ico m (2 * m), F k) := by
    intro m ω hω
    by_cases hF : ω ∈ ⋃ k ∈ Finset.Ico m (2 * m), F k
    · exact Or.inr hF
    · left
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hF
      simp only [Set.mem_iInter]
      intro k hk
      let θ_k : ℝ := Int.cast (j k + 1) / (n : ℝ)
      have hceil0 : (⌈(n : ℝ) * θ_k⌉₊ : ℕ∞) ≤ firstExitPos A Z Ψ n ω := by
        have htop : firstExitPos A Z Ψ n ω = ⊤ := hω
        rw [htop]; exact le_top
      have hmem_rare := (natCeil_le_firstExitPos_iff A Z Ψ n θ_k ω).mp
        hceil0 (j k) (by
          dsimp only [θ_k]
          rw [Finset.mem_Icc, mul_div_cancel₀ _ hn_pos.ne', Int.ceil_intCast, add_sub_cancel_right]
          exact ⟨hj_nonneg k, le_refl _⟩)
      rw [mem_rareEvent_iff, Set.mem_smul_set] at hmem_rare
      rcases hmem_rare with ⟨y, hyΨ, hy_eq⟩
      have hy_norm : δ₀ < ‖y‖ := by
        have hnot_ball := hΨ_sub hyΨ
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hnot_ball
        exact hnot_ball
      have hS_norm : (n : ℝ) * δ₀ < ‖partialSum A Z n (j k) ω‖ := by
        rw [← hy_eq, norm_smul, Real.norm_of_nonneg hn_pos.le]
        exact mul_lt_mul_of_pos_left hy_norm hn_pos
      have hFk_not :
          ¬ (n : ℝ) * (δ₀ / 4) < ‖partialSum A Z n (j k) ω - truncWindowSum A Z n (R k) (j k) ω‖ :=
        hF k hk
      have hFk_le := not_lt.mp hFk_not
      have htri : ‖partialSum A Z n (j k) ω‖ ≤
          ‖truncWindowSum A Z n (R k) (j k) ω‖ +
            ‖partialSum A Z n (j k) ω - truncWindowSum A Z n (R k) (j k) ω‖ := by
        calc ‖partialSum A Z n (j k) ω‖
            = ‖truncWindowSum A Z n (R k) (j k) ω +
                (partialSum A Z n (j k) ω - truncWindowSum A Z n (R k) (j k) ω)‖ := by
              rw [add_sub_cancel]
          _ ≤ ‖truncWindowSum A Z n (R k) (j k) ω‖ +
                ‖partialSum A Z n (j k) ω - truncWindowSum A Z n (R k) (j k) ω‖ :=
              norm_add_le _ _
      have hsum_c : (n : ℝ) * (δ₀ / 2) + (n : ℝ) * (δ₀ / 4) < (n : ℝ) * δ₀ := by
        rw [← mul_add]; exact mul_lt_mul_of_pos_left (by linarith) hn_pos
      simp only [B, Set.mem_ofPred_eq, c]; linarith
  have hH_zero : P H = 0 := by
    have hlim2 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ m + (1 / 2 : ℝ≥0∞) ^ m) atTop (𝓝 0) := by
      have h1 := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ℝ≥0∞) < 1)
      simpa using h1.add h1
    refine le_antisymm (ge_of_tendsto' hlim2 fun m ↦ ?_) bot_le
    have hB_inter : P (⋂ k ∈ Finset.Ico m (2 * m), B k) ≤ (1 / 2 : ℝ≥0∞) ^ m := by
      let R' : ℕ → ℕ := fun r ↦ R (m + r)
      let j' : ℕ → ℤ := fun r ↦ j (m + r)
      have hsub_r : (⋂ k ∈ Finset.Ico m (2 * m), B k) ⊆
          ⋂ r ∈ Finset.range m, {ω | c < ‖truncWindowSum A Z n (R' r) (j' r) ω‖} := by
        intro ω hω; simp only [Set.mem_iInter, Finset.mem_range] at hω ⊢
        intro r hr; exact hω (m + r) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      exact (measure_mono hsub_r).trans
        (prob_iInter_disjoint_truncWindowSum_le h_indep h_ident n R' j'
          (fun r₁ r₂ hr ↦ hj_disj (m + r₁) (m + r₂) (by omega)) c
          (fun r ↦ hB_prob (m + r)) m)
    have hF_union : P (⋃ k ∈ Finset.Ico m (2 * m), F k) ≤ (1 / 2 : ℝ≥0∞) ^ m := by
      have hreal_F : P.real (⋃ k ∈ Finset.Ico m (2 * m), F k) ≤ (1 / 2 : ℝ) ^ m := by
        calc P.real (⋃ k ∈ Finset.Ico m (2 * m), F k)
            ≤ ∑ k ∈ Finset.Ico m (2 * m), P.real (F k) := measureReal_biUnion_finset_le _ _
          _ ≤ ∑ k ∈ Finset.Ico m (2 * m), (1 / 4 : ℝ) ^ (k + 1) :=
              Finset.sum_le_sum fun k _ ↦ hF_prob k
          _ ≤ ∑ _ ∈ Finset.Ico m (2 * m), (1 / 4 : ℝ) ^ (m + 1) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkm : m ≤ k := (Finset.mem_Ico.mp hk).1
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = (m : ℝ) * (1 / 4 : ℝ) ^ (m + 1) := by
              have hcard : (Finset.Ico m (2 * m)).card = m := by simp; omega
              simp [hcard]
          _ ≤ (2 : ℝ) ^ m * ((1 / 4 : ℝ) ^ m * (1 / 4 : ℝ)) := by
              rw [pow_succ]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le) (by positivity)
          _ = ((2 : ℝ) * (1 / 4 : ℝ)) ^ m * (1 / 4 : ℝ) := by rw [mul_pow]; ring
          _ ≤ (1 / 2 : ℝ) ^ m * 1 := by
              rw [show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num]
              exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
          _ = (1 / 2 : ℝ) ^ m := mul_one _
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
      calc ENNReal.ofReal (P.real _) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) :=
            ENNReal.ofReal_le_ofReal hreal_F
        _ = (1 / 2 : ℝ≥0∞) ^ m := by
            rw [ENNReal.ofReal_pow (by norm_num), hhalf_enn]
    exact (measure_mono (hH_sub m)).trans
      ((measure_union_le _ _).trans (add_le_add hB_inter hF_union))
  rw [ae_iff]; simpa [H] using hH_zero

/-- Eventual almost-sure finiteness of both cluster exit times: if $\Psi$ is bounded away from the
origin ($\Psi \subseteq B_0(\delta_0)^c$ for some $\delta_0 > 0$), then for all sufficiently large
$n$, almost surely $J_n^{\Psi, +} < \infty$ and $J_n^{\Psi, -} > -\infty$. -/
theorem eventually_ae_exitTimes_finite
    (h_indep : iIndepFun Z P)
    (hmean0 : ∫ ω, Z 0 ω ∂P = 0)
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P,
      firstExitPos A Z Ψ n ω ≠ ⊤ ∧ lastExitNeg A Z Ψ n ω ≠ ⊥ := by
  have hpos := eventually_ae_firstExitPos_ne_top hA_sum h_ident hRV hα h_indep hmean0 hΨ_bdd
  let A_rev : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := fun i ↦ A (-i)
  let Z_rev : ℤ → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ Z (-i - 1) ω
  have hpos_rev := eventually_ae_firstExitPos_ne_top (A := A_rev) (Z := Z_rev)
    ((Equiv.neg ℤ).summable_iff.mpr hA_sum)
    (fun i ↦ (h_ident (-i - 1)).trans (h_ident (-0 - 1)).symm)
    (isVaguelyRegularlyVarying_of_identDistrib (h_ident (-0 - 1)) hRV)
    hα
    (map_reindexed_seq_eq h_indep h_ident ((Equiv.neg ℤ).trans (Equiv.subRight 1))).2
    ((h_ident (-0 - 1)).integral_eq.trans hmean0)
    hΨ_bdd
  filter_upwards [eventually_ge_atTop 1, hpos, hpos_rev] with n hn1 hω_pos hω_rev
  filter_upwards [hω_pos, hω_rev] with ω h1 h2
  refine ⟨h1, fun hbot ↦ h2 ?_⟩
  rw [firstExitPos_def, sInf_eq_top]
  rintro _ ⟨j, hj_not, rfl⟩
  exfalso; apply hj_not
  have hrev_eq : partialSum A_rev Z_rev n (j : ℤ) ω =
      partialSum A Z n (-((j : ℤ) + (n : ℤ))) ω := by
    simp only [partialSum_apply]
    have hma_rev : ∀ k : ℤ, movingAvg A_rev Z_rev k ω = movingAvg A Z (-k - 1) ω := fun k ↦ by
      simp only [movingAvg_apply, A_rev, Z_rev]
      rw [← (Equiv.neg ℤ).tsum_eq]
      refine tsum_congr fun i ↦ ?_
      have hi : -Equiv.neg ℤ i = i := neg_neg i
      have hidx : -(k - Equiv.neg ℤ i) - 1 = (-k - 1) - i := by rw [Equiv.neg_apply]; omega
      rw [hi, hidx]
    simp_rw [hma_rev]
    have himg : (Finset.Ico (j : ℤ) ((j : ℤ) + (n : ℤ))).image (fun k : ℤ ↦ -k - 1) =
        Finset.Ico (-((j : ℤ) + (n : ℤ))) (-((j : ℤ) + (n : ℤ)) + (n : ℤ)) := by
      ext r; simp only [Finset.mem_image, Finset.mem_Ico]
      exact ⟨fun ⟨k, hk, hr⟩ ↦ by omega, fun ⟨h1, h2⟩ ↦ ⟨-r - 1, by omega, by omega⟩⟩
    rw [← himg, Finset.sum_image fun a _ b _ hab ↦ by omega]
  rw [hrev_eq]
  by_contra hnot_mem
  let q : ℤ := -((j : ℤ) + (n : ℤ))
  have hle_bot : ((q : ℝ) : EReal) ≤ lastExitNeg A Z Ψ n ω := by
    rw [lastExitNeg_def]
    exact le_sSup ⟨q, ⟨by dsimp only [q]; omega, hnot_mem⟩, rfl⟩
  rw [hbot] at hle_bot
  exact not_le.mpr (EReal.bot_lt_coe (q : ℝ)) hle_bot

end ExitTimeMeasurableAndFinite

end ExitTimesProb

end Papers.arxiv_2506_10256

end
