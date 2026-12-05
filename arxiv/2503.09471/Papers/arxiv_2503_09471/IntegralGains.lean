module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Atamas, Sergey Dashkovskiy, Vitalii
   Slynko, "Integral gains for non-autonomous Wazewski systems", arXiv:2503.09471,
   https://arxiv.org/abs/2503.09471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_09471/README.md.
-/

public import Papers.arxiv_2503_09471.CollatzContraction
public import Papers.arxiv_2503_09471.BlockWazewski

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Lattice

/-!
# Weighted Integral Gains and Adjugate Upper-Bound Functions

Formalizes the weighted integral gains and explicit adjugate upper-bound functions from Section III
(`main.tex` lines 231–281, 392–435) of Atamas, Dashkovskiy, and Slynko (`arXiv:2503.09471v1`):
* Weighted supremum `weightedSup` on `[t₀, ∞)`, diagonal and off-diagonal weighted integral gains
  `integralGainDiag` ($\pi_{ii}(t_0)$) and `integralGainOff` ($\pi_{ij}(t_0)$), and the `2 × 2`
  integral gain matrix `integralGainMatrix` ($\Pi(t_0)$).
* Explicit adjugate upper-bound functions `hDiag₁` ($h_{11}(t, t_0)$), `hDiag₂` ($h_{22}(t, t_0)$),
  `hOff` ($h_{12}(t, t_0)$), and `hBound` ($h(t, t_0)$), with nonnegativity, strict positivity, and
  continuity on `[t₀, ∞)`.

## Main declarations

* `Papers.arxiv_2503_09471.weightedSup`, `Papers.arxiv_2503_09471.integralGainDiag`,
  `Papers.arxiv_2503_09471.integralGainOff`, `Papers.arxiv_2503_09471.integralGainMatrix`.
* `Papers.arxiv_2503_09471.hDiag₁`, `Papers.arxiv_2503_09471.hDiag₂`,
  `Papers.arxiv_2503_09471.hOff`, `Papers.arxiv_2503_09471.hBound`.

## Source correspondence

* `main.tex` lines 238–256 (`\eqref{gains-ii}`, `\eqref{gains-ij}`): `weightedSup`,
  `integralGainDiag`, `integralGainOff`, `integralGainMatrix`.
* `main.tex` lines 267–281, 392–435 (`\eqref{h11}`, `\eqref{h22}`, `\eqref{h12}`): `hDiag₁`,
  `hDiag₂`, `hOff`, `hBound`.

## Formalization notes

* In `main.tex` line 248 (`\eqref{gains-ij}`), the off-diagonal expression using outer weight
  `\omega_i(t) \beta_i^2(t)` and `A_{ji}` is labeled `\pi_{ji}(t_0)` instead of `\pi_{ij}(t_0)`,
  and line 367 repeats `\pi_{12}(t_0)` in the `(2, 1)` entry of `\Pi(t_0)` (whereas line 399 uses
  `\pi_{21}(t_0)`); `integralGainMatrix` places `integralGainOff ω₁ ω₂ ... A₂₁` at `(0, 1)` and
  `integralGainOff ω₂ ω₁ ... A₁₂` at `(1, 0)`.
* In `main.tex` lines 271–273 and 410–425, the componentwise adjugate coefficients swap
  `1 - \pi_{22}(t_0)` with `1 - \pi_{11}(t_0)`; `hDiag₁` and `hDiag₂` use the exact adjugate
  cofactors `1 - Π 1 1` and `1 - Π 0 0`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2503_09471

/-! ### 1. Weighted Supremum and Weighted Integral Gains -/

section IntegralGains

/-- Weighted supremum `sup_{t ≥ t₀} ω(t) f(t)` on `[t₀, ∞)`. -/
@[expose] noncomputable def weightedSup (ω f : ℝ → ℝ) (t₀ : ℝ) : ℝ :=
  sSup ((fun t ↦ ω t * f t) '' Ici t₀)

theorem weightedSup_def (ω f : ℝ → ℝ) (t₀ : ℝ) :
    weightedSup ω f t₀ = sSup ((fun t ↦ ω t * f t) '' Ici t₀) := rfl

theorem weightedSup_nonneg {ω f : ℝ → ℝ} {t₀ : ℝ}
    (hnonneg : ∀ t : ℝ, t₀ ≤ t → 0 ≤ ω t * f t) : 0 ≤ weightedSup ω f t₀ :=
  Real.sSup_nonneg <| by rintro _ ⟨t, ht, rfl⟩; exact hnonneg t ht

theorem mul_apply_le_weightedSup {ω f : ℝ → ℝ} {t₀ t : ℝ}
    (hbdd : BddAbove ((fun r ↦ ω r * f r) '' Ici t₀)) (ht : t₀ ≤ t) :
    ω t * f t ≤ weightedSup ω f t₀ :=
  le_csSup hbdd (mem_image_of_mem _ ht)

theorem weightedSup_le {ω f : ℝ → ℝ} {t₀ c : ℝ}
    (hle : ∀ t : ℝ, t₀ ≤ t → ω t * f t ≤ c) : weightedSup ω f t₀ ≤ c :=
  csSup_le (nonempty_Ici.image _) <| by rintro _ ⟨t, ht, rfl⟩; exact hle t ht

theorem weightedSup_antitone {ω f : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hbdd : BddAbove ((fun r ↦ ω r * f r) '' Ici t₀)) :
    weightedSup ω f t₁ ≤ weightedSup ω f t₀ :=
  csSup_le_csSup hbdd (nonempty_Ici.image _) (image_mono (Ici_subset_Ici.mpr ht))

section PairGains

variable {H_i H_j : Type*} [NormedAddCommGroup H_i] [NormedSpace ℝ H_i]
  [NormedAddCommGroup H_j] [NormedSpace ℝ H_j]

/-- Diagonal weighted integral gain `\pi_{ii}(t_0)` (`\eqref{gains-ii}`). -/
@[expose] noncomputable def integralGainDiag (ω_i α_i β_i α_j β_j : ℝ → ℝ)
    (A_ij : ℝ → H_j →L[ℝ] H_i) (A_ji : ℝ → H_i →L[ℝ] H_j) (t₀ : ℝ) : ℝ :=
  2 * weightedSup ω_i
    (fun t ↦ β_i t ^ 2 * ∫ s in Ioi t, α_i s * ‖A_ji s‖ * β_j s *
      ∫ p in Ioi s, α_i p * α_j p * ‖A_ij p‖ / ω_i p) t₀

theorem integralGainDiag_def (ω_i α_i β_i α_j β_j : ℝ → ℝ)
    (A_ij : ℝ → H_j →L[ℝ] H_i) (A_ji : ℝ → H_i →L[ℝ] H_j) (t₀ : ℝ) :
    integralGainDiag ω_i α_i β_i α_j β_j A_ij A_ji t₀ =
      2 * weightedSup ω_i
        (fun t ↦ β_i t ^ 2 * ∫ s in Ioi t, α_i s * ‖A_ji s‖ * β_j s *
          ∫ p in Ioi s, α_i p * α_j p * ‖A_ij p‖ / ω_i p) t₀ := rfl

/-- Off-diagonal weighted integral gain `\pi_{ij}(t_0)`, entry `(i, j)` of `\Pi(t_0)`
(`\eqref{gains-ij}`, where line 248 labels the RHS `\pi_{ji}(t_0)`). -/
@[expose] noncomputable def integralGainOff (ω_i ω_j α_i β_i α_j β_j : ℝ → ℝ)
    (A_ji : ℝ → H_i →L[ℝ] H_j) (t₀ : ℝ) : ℝ :=
  2 * weightedSup ω_i
    (fun t ↦ β_i t ^ 2 * ∫ s in Ioi t, α_i s * ‖A_ji s‖ * β_j s *
      ∫ p in Ioi s, α_i p * α_j p * ‖A_ji p‖ / ω_j p) t₀

theorem integralGainOff_def (ω_i ω_j α_i β_i α_j β_j : ℝ → ℝ)
    (A_ji : ℝ → H_i →L[ℝ] H_j) (t₀ : ℝ) :
    integralGainOff ω_i ω_j α_i β_i α_j β_j A_ji t₀ =
      2 * weightedSup ω_i
        (fun t ↦ β_i t ^ 2 * ∫ s in Ioi t, α_i s * ‖A_ji s‖ * β_j s *
          ∫ p in Ioi s, α_i p * α_j p * ‖A_ji p‖ / ω_j p) t₀ := rfl

end PairGains

section MatrixGains

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]

/-- The `2 × 2` weighted integral gain matrix `\Pi(t_0)`. -/
@[expose] noncomputable def integralGainMatrix (ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ)
    (A₁₂ : ℝ → H₂ →L[ℝ] H₁) (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (t₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2x2
    (integralGainDiag ω₁ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀)
    (integralGainOff ω₁ ω₂ α₁ β₁ α₂ β₂ A₂₁ t₀)
    (integralGainOff ω₂ ω₁ α₂ β₂ α₁ β₁ A₁₂ t₀)
    (integralGainDiag ω₂ α₂ β₂ α₁ β₁ A₂₁ A₁₂ t₀)

theorem integralGainMatrix_def (ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ)
    (A₁₂ : ℝ → H₂ →L[ℝ] H₁) (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (t₀ : ℝ) :
    integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ =
      mat2x2
        (integralGainDiag ω₁ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀)
        (integralGainOff ω₁ ω₂ α₁ β₁ α₂ β₂ A₂₁ t₀)
        (integralGainOff ω₂ ω₁ α₂ β₂ α₁ β₁ A₁₂ t₀)
        (integralGainDiag ω₂ α₂ β₂ α₁ β₁ A₂₁ A₁₂ t₀) := rfl

end MatrixGains

private lemma weighted_gain_nonneg {ω_i ω_in α_i β_i α_j β_j c_out c_in : ℝ → ℝ} {t₀ : ℝ}
    (hωi : ∀ t, t₀ ≤ t → 0 ≤ ω_i t) (hωin : ∀ t, t₀ ≤ t → 0 ≤ ω_in t)
    (hαi : ∀ t, t₀ ≤ t → 0 ≤ α_i t)
    (hαj : ∀ t, t₀ ≤ t → 0 ≤ α_j t) (hβj : ∀ t, t₀ ≤ t → 0 ≤ β_j t)
    (hcout : ∀ t, t₀ ≤ t → 0 ≤ c_out t) (hcin : ∀ t, t₀ ≤ t → 0 ≤ c_in t) :
    0 ≤ 2 * weightedSup ω_i (fun t ↦ β_i t ^ 2 * ∫ s in Ioi t,
      α_i s * c_out s * β_j s * ∫ p in Ioi s, α_i p * α_j p * c_in p / ω_in p) t₀ :=
  mul_nonneg (by norm_num) (weightedSup_nonneg fun t ht ↦
    mul_nonneg (hωi t ht) (mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hαi s (ht.trans hs.le))
        (hcout s (ht.trans hs.le))) (hβj s (ht.trans hs.le)))
        (setIntegral_nonneg measurableSet_Ioi fun p hp ↦
          div_nonneg (mul_nonneg (mul_nonneg (hαi p ((ht.trans hs.le).trans hp.le))
            (hαj p ((ht.trans hs.le).trans hp.le))) (hcin p ((ht.trans hs.le).trans hp.le)))
            (hωin p ((ht.trans hs.le).trans hp.le))))))

theorem integralGainDiag_nonneg {H_i H_j : Type*} [NormedAddCommGroup H_i]
    [NormedSpace ℝ H_i] [NormedAddCommGroup H_j] [NormedSpace ℝ H_j]
    {ω_i α_i β_i α_j β_j : ℝ → ℝ} {A_ij : ℝ → H_j →L[ℝ] H_i}
    {A_ji : ℝ → H_i →L[ℝ] H_j} {t₀ : ℝ}
    (hω : ∀ t, t₀ ≤ t → 0 ≤ ω_i t) (hα : ∀ t, t₀ ≤ t → 0 ≤ α_i t)
    (_hβi : ∀ t, t₀ ≤ t → 0 ≤ β_i t) (hαj : ∀ t, t₀ ≤ t → 0 ≤ α_j t)
    (hβj : ∀ t, t₀ ≤ t → 0 ≤ β_j t) :
    0 ≤ integralGainDiag ω_i α_i β_i α_j β_j A_ij A_ji t₀ :=
  weighted_gain_nonneg hω hω hα hαj hβj (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)

theorem integralGainOff_nonneg {H_i H_j : Type*} [NormedAddCommGroup H_i]
    [NormedSpace ℝ H_i] [NormedAddCommGroup H_j] [NormedSpace ℝ H_j]
    {ω_i ω_j α_i β_i α_j β_j : ℝ → ℝ} {A_ji : ℝ → H_i →L[ℝ] H_j} {t₀ : ℝ}
    (hωi : ∀ t, t₀ ≤ t → 0 ≤ ω_i t) (hωj : ∀ t, t₀ ≤ t → 0 ≤ ω_j t)
    (hαi : ∀ t, t₀ ≤ t → 0 ≤ α_i t) (_hβi : ∀ t, t₀ ≤ t → 0 ≤ β_i t)
    (hαj : ∀ t, t₀ ≤ t → 0 ≤ α_j t) (hβj : ∀ t, t₀ ≤ t → 0 ≤ β_j t) :
    0 ≤ integralGainOff ω_i ω_j α_i β_i α_j β_j A_ji t₀ :=
  weighted_gain_nonneg hωi hωj hαi hαj hβj (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)

theorem integralGainMatrix_nonneg {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {t₀ : ℝ}
    (hω₁ : ∀ t, t₀ ≤ t → 0 ≤ ω₁ t) (hω₂ : ∀ t, t₀ ≤ t → 0 ≤ ω₂ t)
    (hα₁ : ∀ t, t₀ ≤ t → 0 ≤ α₁ t) (hβ₁ : ∀ t, t₀ ≤ t → 0 ≤ β₁ t)
    (hα₂ : ∀ t, t₀ ≤ t → 0 ≤ α₂ t) (hβ₂ : ∀ t, t₀ ≤ t → 0 ≤ β₂ t) :
    ∀ i j, 0 ≤ integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ i j := by
  rw [integralGainMatrix, mat2x2_nonneg_iff]
  exact ⟨integralGainDiag_nonneg hω₁ hα₁ hβ₁ hα₂ hβ₂,
    integralGainOff_nonneg hω₁ hω₂ hα₁ hβ₁ hα₂ hβ₂,
    integralGainOff_nonneg hω₂ hω₁ hα₂ hβ₂ hα₁ hβ₁,
    integralGainDiag_nonneg hω₂ hα₂ hβ₂ hα₁ hβ₁⟩

theorem integralGainMatrix_antitone {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hbdd₀₀ : BddAbove ((fun t ↦ ω₁ t * (β₁ t ^ 2 * ∫ s in Ioi t, α₁ s * ‖A₂₁ s‖ * β₂ s *
      ∫ p in Ioi s, α₁ p * α₂ p * ‖A₁₂ p‖ / ω₁ p)) '' Ici t₀))
    (hbdd₀₁ : BddAbove ((fun t ↦ ω₁ t * (β₁ t ^ 2 * ∫ s in Ioi t, α₁ s * ‖A₂₁ s‖ * β₂ s *
      ∫ p in Ioi s, α₁ p * α₂ p * ‖A₂₁ p‖ / ω₂ p)) '' Ici t₀))
    (hbdd₁₀ : BddAbove ((fun t ↦ ω₂ t * (β₂ t ^ 2 * ∫ s in Ioi t, α₂ s * ‖A₁₂ s‖ * β₁ s *
      ∫ p in Ioi s, α₂ p * α₁ p * ‖A₁₂ p‖ / ω₁ p)) '' Ici t₀))
    (hbdd₁₁ : BddAbove ((fun t ↦ ω₂ t * (β₂ t ^ 2 * ∫ s in Ioi t, α₂ s * ‖A₁₂ s‖ * β₁ s *
      ∫ p in Ioi s, α₂ p * α₁ p * ‖A₂₁ p‖ / ω₂ p)) '' Ici t₀)) :
    ∀ i j, integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₁ i j ≤
      integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ i j := by
  rw [integralGainMatrix_def, integralGainMatrix_def, Fin.forall_fin_two, Fin.forall_fin_two,
    Fin.forall_fin_two]
  simp only [mat2x2_apply_zero_zero, mat2x2_apply_zero_one, mat2x2_apply_one_zero,
    mat2x2_apply_one_one, integralGainDiag_def, integralGainOff_def]
  exact ⟨⟨mul_le_mul_of_nonneg_left (weightedSup_antitone ht hbdd₀₀) (by norm_num),
      mul_le_mul_of_nonneg_left (weightedSup_antitone ht hbdd₀₁) (by norm_num)⟩,
    ⟨mul_le_mul_of_nonneg_left (weightedSup_antitone ht hbdd₁₀) (by norm_num),
      mul_le_mul_of_nonneg_left (weightedSup_antitone ht hbdd₁₁) (by norm_num)⟩⟩

end IntegralGains

private lemma setIntegral_Ioi_eq_sub {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {t₀ t : ℝ} {Gfun : ℝ → G} (hG : IntegrableOn Gfun (Ioi t₀) volume) (ht : t₀ ≤ t) :
    ∫ s in Ioi t, Gfun s = (∫ s in Ioi t₀, Gfun s) - ∫ s in t₀..t, Gfun s := by
  have hunion : Ioi t₀ = Ioc t₀ t ∪ Ioi t := by
    ext s; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun h ↦ (le_or_gt s t).imp (fun hst ↦ ⟨h, hst⟩) id, fun h ↦ h.elim And.left ht.trans_lt⟩
  have hsplit : ∫ s in Ioi t₀, Gfun s = (∫ s in Ioc t₀ t, Gfun s) + ∫ s in Ioi t, Gfun s := by
    conv_lhs => rw [hunion]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2)
      measurableSet_Ioi (hG.mono_set Ioc_subset_Ioi_self) (hG.mono_set (Ioi_subset_Ioi ht))
  rw [intervalIntegral.integral_of_le ht, hsplit, add_sub_cancel_left]

theorem continuousOn_setIntegral_Ioi {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {t₀ : ℝ} {Gfun : ℝ → G} (hG : IntegrableOn Gfun (Ioi t₀) volume) :
    ContinuousOn (fun t ↦ ∫ s in Ioi t, Gfun s) (Ici t₀) := by
  refine ContinuousOn.congr (f := fun t ↦ (∫ s in Ioi t₀, Gfun s) - ∫ s in t₀..t, Gfun s) ?_
    fun t ht ↦ setIntegral_Ioi_eq_sub hG ht
  intro t (ht : t₀ ≤ t)
  have hb : t < t + 1 := lt_add_one t
  have hG_icc : IntegrableOn Gfun (uIcc t₀ (t + 1)) volume := by
    rw [uIcc_of_le (ht.trans hb.le), integrableOn_Icc_iff_integrableOn_Ioc]
    exact hG.mono_set Ioc_subset_Ioi_self
  have hprim : ContinuousOn (fun r ↦ (∫ s in Ioi t₀, Gfun s) - ∫ s in t₀..r, Gfun s)
      (Icc t₀ (t + 1)) :=
    continuousOn_const.sub (by
      have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) hG_icc
      rwa [uIcc_of_le (ht.trans hb.le)] at h)
  exact (hprim t ⟨ht, hb.le⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, hb, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩)

/-! ### 2. Bound Functions `h₁₁, h₂₂, h₁₂, h` -/

section BoundFunctions

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]

/-- Diagonal upper-bound function `h₁₁(t, t₀)` (`\eqref{h11}`) with exact adjugate cofactors. -/
@[expose] noncomputable def hDiag₁ (q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (t₀ t : ℝ) : ℝ :=
  let P := integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀
  let g₁ := weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀
  let g₂ := weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀
  ((1 - P 1 1) * (g₁ / ω₁ t) + P 0 1 * (g₂ / ω₁ t)) / (1 - P.trace + P.det)

theorem hDiag₁_def (q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (t₀ t : ℝ) :
    hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t =
      let P := integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀
      let g₁ := weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀
      let g₂ := weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀
      ((1 - P 1 1) * (g₁ / ω₁ t) + P 0 1 * (g₂ / ω₁ t)) / (1 - P.trace + P.det) := rfl

/-- Diagonal upper-bound function `h₂₂(t, t₀)` (`\eqref{h22}`) with exact adjugate cofactors. -/
@[expose] noncomputable def hDiag₂ (q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (t₀ t : ℝ) : ℝ :=
  let P := integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀
  let g₁ := weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀
  let g₂ := weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀
  (P 1 0 * (g₁ / ω₂ t) + (1 - P 0 0) * (g₂ / ω₂ t)) / (1 - P.trace + P.det)

theorem hDiag₂_def (q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (t₀ t : ℝ) :
    hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t =
      let P := integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀
      let g₁ := weightedSup ω₁ (gWeight q₁ α₁ β₁) t₀
      let g₂ := weightedSup ω₂ (gWeight q₂ α₂ β₂) t₀
      (P 1 0 * (g₁ / ω₂ t) + (1 - P 0 0) * (g₂ / ω₂ t)) / (1 - P.trace + P.det) := rfl

/-- Off-diagonal upper-bound function `h₁₂(t, t₀)` (`\eqref{h12}`). -/
@[expose] noncomputable def hOff (q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (t₀ t : ℝ) : ℝ :=
  β₁ t * β₂ t * ∫ s in Ioi t, α₁ s * α₂ s *
    (‖A₁₂ s‖ * hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s +
     ‖A₂₁ s‖ * hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)

theorem hOff_def (q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (t₀ t : ℝ) :
    hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t =
      β₁ t * β₂ t * ∫ s in Ioi t, α₁ s * α₂ s *
        (‖A₁₂ s‖ * hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s +
         ‖A₂₁ s‖ * hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s) := rfl

/-- Combined quadratic Lyapunov upper-bound function `h(t, t₀)`. -/
@[expose] noncomputable def hBound (q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (t₀ t : ℝ) : ℝ :=
  max (hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t +
        hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t)
      (hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t +
        hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t)

theorem hBound_def (q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (t₀ t : ℝ) :
    hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t =
      max (hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t +
            hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t)
          (hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t +
            hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t) := rfl

private lemma weightedSup_gWeight_nonneg {q ω α β : ℝ → ℝ} {t₀ : ℝ}
    (hq : ∀ t, t₀ ≤ t → 0 ≤ q t) (hω : ∀ t, t₀ ≤ t → 0 ≤ ω t) :
    0 ≤ weightedSup ω (gWeight q α β) t₀ :=
  weightedSup_nonneg fun t ht ↦ mul_nonneg (hω t ht) (mul_nonneg (sq_nonneg _)
    (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      mul_nonneg (hq s (ht.trans hs.le)) (sq_nonneg _)))

private lemma weightedSup_gWeight_pos {q ω α β : ℝ → ℝ} {t₀ : ℝ}
    (hq : ∀ t, t₀ ≤ t → 0 < q t) (hω : 0 < ω t₀) (hα : ∀ t, t₀ ≤ t → 0 < α t) (hβ : 0 < β t₀)
    (hint : IntegrableOn (fun s ↦ q s * α s ^ 2) (Ioi t₀) volume)
    (hbdd : BddAbove ((fun t ↦ ω t * gWeight q α β t) '' Ici t₀)) :
    0 < weightedSup ω (gWeight q α β) t₀ := by
  refine lt_of_lt_of_le ?_ (mul_apply_le_weightedSup hbdd le_rfl)
  rw [gWeight_def]; refine mul_pos hω (mul_pos (sq_pos_of_pos hβ) ?_)
  have hnn : ∀ᵐ s ∂volume.restrict (Ioi t₀), 0 ≤ q s * α s ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t₀ < s)
    exact mul_nonneg (hq s hs.le).le (sq_nonneg _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Ioi t₀ ⊆ (Function.support fun x ↦ q x * α x ^ 2) ∩ Ioi t₀ := fun s (hs : t₀ < s) ↦
    ⟨(mul_pos (hq s hs.le) (sq_pos_of_pos (hα s hs.le))).ne', hs⟩
  exact lt_of_lt_of_le (by simp only [Real.volume_Ioi, ENNReal.zero_lt_top]) (measure_mono hsub)

private lemma adjugate_combo_nonneg {a b g₁ g₂ w d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hw : 0 ≤ w) (hd : 0 ≤ d) :
    0 ≤ (a * (g₁ / w) + b * (g₂ / w)) / d :=
  div_nonneg (add_nonneg (mul_nonneg ha (div_nonneg hg₁ hw))
    (mul_nonneg hb (div_nonneg hg₂ hw))) hd

private lemma adjugate_combo_pos {a b g₁ g₂ w d : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hg₁ : 0 < g₁) (hg₂ : 0 ≤ g₂) (hw : 0 < w) (hd : 0 < d) :
    0 < (a * (g₁ / w) + b * (g₂ / w)) / d :=
  div_pos (add_pos_of_pos_of_nonneg (mul_pos ha (div_pos hg₁ hw))
    (mul_nonneg hb (div_nonneg hg₂ hw.le))) hd

private lemma continuousOn_adjugate_combo {t₀ : ℝ} {ω : ℝ → ℝ} (hω : IsAdmissibleWeight t₀ ω)
    (a b g₁ g₂ d : ℝ) :
    ContinuousOn (fun t ↦ (a * (g₁ / ω t) + b * (g₂ / ω t)) / d) (Ici t₀) := by
  have heq : (fun t ↦ (a * (g₁ / ω t) + b * (g₂ / ω t)) / d) =
      fun t ↦ ((a * g₁ + b * g₂) / d) * (ω t)⁻¹ := by ext t; ring
  rw [heq]
  exact continuousOn_const.mul (hω.1.inv₀ fun t ht ↦ (hω.2 t ht).ne')

theorem hDiag₁_nonneg {q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {t₀ t : ℝ}
    (hq₁ : ∀ r, t₀ ≤ r → 0 ≤ q₁ r) (hq₂ : ∀ r, t₀ ≤ r → 0 ≤ q₂ r)
    (hω₁ : ∀ r, t₀ ≤ r → 0 < ω₁ r) (hω₂ : ∀ r, t₀ ≤ r → 0 < ω₂ r)
    (hα₁ : ∀ r, t₀ ≤ r → 0 ≤ α₁ r) (hβ₁ : ∀ r, t₀ ≤ r → 0 ≤ β₁ r)
    (hα₂ : ∀ r, t₀ ≤ r → 0 ≤ α₂ r) (hβ₂ : ∀ r, t₀ ≤ r → 0 ≤ β₂ r)
    (hρ : Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) < 1)
    (ht : t₀ ≤ t) : 0 ≤ hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t := by
  have hM := integralGainMatrix_nonneg (A₁₂ := A₁₂) (A₂₁ := A₂₁)
    (fun r hr ↦ (hω₁ r hr).le) (fun r hr ↦ (hω₂ r hr).le) hα₁ hβ₁ hα₂ hβ₂
  exact adjugate_combo_nonneg (sub_nonneg.mpr (diag_lt_one_of_perronRoot_lt_one hM hρ).2.2.le)
    (hM 0 1) (weightedSup_gWeight_nonneg (α := α₁) (β := β₁) hq₁ fun r hr ↦ (hω₁ r hr).le)
    (weightedSup_gWeight_nonneg (α := α₂) (β := β₂) hq₂ fun r hr ↦ (hω₂ r hr).le)
    (hω₁ t ht).le (one_sub_trace_add_det_pos hM hρ).le

theorem hDiag₁_pos {q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {t₀ t : ℝ}
    (_hq₁_cont : ContinuousOn q₁ (Ici t₀)) (hq₁ : ∀ r, t₀ ≤ r → 0 < q₁ r)
    (hq₂ : ∀ r, t₀ ≤ r → 0 ≤ q₂ r) (hω₁ : ∀ r, t₀ ≤ r → 0 < ω₁ r) (hω₂ : ∀ r, t₀ ≤ r → 0 < ω₂ r)
    (_hα₁_cont : ContinuousOn α₁ (Ici t₀)) (hα₁ : ∀ r, t₀ ≤ r → 0 < α₁ r)
    (hβ₁ : ∀ r, t₀ ≤ r → 0 < β₁ r) (hα₂ : ∀ r, t₀ ≤ r → 0 ≤ α₂ r) (hβ₂ : ∀ r, t₀ ≤ r → 0 ≤ β₂ r)
    (hint₁ : IntegrableOn (fun s ↦ q₁ s * α₁ s ^ 2) (Ioi t₀) volume)
    (hbdd₁ : BddAbove ((fun r ↦ ω₁ r * gWeight q₁ α₁ β₁ r) '' Ici t₀))
    (hρ : Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) < 1)
    (ht : t₀ ≤ t) : 0 < hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t := by
  have hM := integralGainMatrix_nonneg (A₁₂ := A₁₂) (A₂₁ := A₂₁)
    (fun r hr ↦ (hω₁ r hr).le) (fun r hr ↦ (hω₂ r hr).le)
    (fun r hr ↦ (hα₁ r hr).le) (fun r hr ↦ (hβ₁ r hr).le) hα₂ hβ₂
  exact adjugate_combo_pos (sub_pos.mpr (diag_lt_one_of_perronRoot_lt_one hM hρ).2.2) (hM 0 1)
    (weightedSup_gWeight_pos hq₁ (hω₁ t₀ le_rfl) hα₁ (hβ₁ t₀ le_rfl) hint₁ hbdd₁)
    (weightedSup_gWeight_nonneg (α := α₂) (β := β₂) hq₂ fun r hr ↦ (hω₂ r hr).le)
    (hω₁ t ht) (one_sub_trace_add_det_pos hM hρ)

theorem hDiag₂_nonneg {q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {t₀ t : ℝ}
    (hq₁ : ∀ r, t₀ ≤ r → 0 ≤ q₁ r) (hq₂ : ∀ r, t₀ ≤ r → 0 ≤ q₂ r)
    (hω₁ : ∀ r, t₀ ≤ r → 0 < ω₁ r) (hω₂ : ∀ r, t₀ ≤ r → 0 < ω₂ r)
    (hα₁ : ∀ r, t₀ ≤ r → 0 ≤ α₁ r) (hβ₁ : ∀ r, t₀ ≤ r → 0 ≤ β₁ r)
    (hα₂ : ∀ r, t₀ ≤ r → 0 ≤ α₂ r) (hβ₂ : ∀ r, t₀ ≤ r → 0 ≤ β₂ r)
    (hρ : Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) < 1)
    (ht : t₀ ≤ t) : 0 ≤ hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t := by
  have hM := integralGainMatrix_nonneg (A₁₂ := A₁₂) (A₂₁ := A₂₁)
    (fun r hr ↦ (hω₁ r hr).le) (fun r hr ↦ (hω₂ r hr).le) hα₁ hβ₁ hα₂ hβ₂
  exact adjugate_combo_nonneg (hM 1 0)
    (sub_nonneg.mpr (diag_lt_one_of_perronRoot_lt_one hM hρ).1.2.le)
    (weightedSup_gWeight_nonneg (α := α₁) (β := β₁) hq₁ fun r hr ↦ (hω₁ r hr).le)
    (weightedSup_gWeight_nonneg (α := α₂) (β := β₂) hq₂ fun r hr ↦ (hω₂ r hr).le)
    (hω₂ t ht).le (one_sub_trace_add_det_pos hM hρ).le

theorem hDiag₂_pos {q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {t₀ t : ℝ}
    (hq₁ : ∀ r, t₀ ≤ r → 0 ≤ q₁ r) (_hq₂_cont : ContinuousOn q₂ (Ici t₀))
    (hq₂ : ∀ r, t₀ ≤ r → 0 < q₂ r) (hω₁ : ∀ r, t₀ ≤ r → 0 < ω₁ r) (hω₂ : ∀ r, t₀ ≤ r → 0 < ω₂ r)
    (hα₁ : ∀ r, t₀ ≤ r → 0 ≤ α₁ r) (hβ₁ : ∀ r, t₀ ≤ r → 0 ≤ β₁ r)
    (_hα₂_cont : ContinuousOn α₂ (Ici t₀)) (hα₂ : ∀ r, t₀ ≤ r → 0 < α₂ r)
    (hβ₂ : ∀ r, t₀ ≤ r → 0 < β₂ r)
    (hint₂ : IntegrableOn (fun s ↦ q₂ s * α₂ s ^ 2) (Ioi t₀) volume)
    (hbdd₂ : BddAbove ((fun r ↦ ω₂ r * gWeight q₂ α₂ β₂ r) '' Ici t₀))
    (hρ : Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) < 1)
    (ht : t₀ ≤ t) : 0 < hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t := by
  have hM := integralGainMatrix_nonneg (A₁₂ := A₁₂) (A₂₁ := A₂₁)
    (fun r hr ↦ (hω₁ r hr).le) (fun r hr ↦ (hω₂ r hr).le) hα₁ hβ₁
    (fun r hr ↦ (hα₂ r hr).le) (fun r hr ↦ (hβ₂ r hr).le)
  rw [hDiag₂_def]; dsimp only; rw [add_comm]
  exact adjugate_combo_pos (sub_pos.mpr (diag_lt_one_of_perronRoot_lt_one hM hρ).1.2) (hM 1 0)
    (weightedSup_gWeight_pos hq₂ (hω₂ t₀ le_rfl) hα₂ (hβ₂ t₀ le_rfl) hint₂ hbdd₂)
    (weightedSup_gWeight_nonneg (α := α₁) (β := β₁) hq₁ fun r hr ↦ (hω₁ r hr).le)
    (hω₂ t ht) (one_sub_trace_add_det_pos hM hρ)

theorem hOff_nonneg {q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {t₀ t : ℝ}
    (hq₁ : ∀ r, t₀ ≤ r → 0 ≤ q₁ r) (hq₂ : ∀ r, t₀ ≤ r → 0 ≤ q₂ r)
    (hω₁ : ∀ r, t₀ ≤ r → 0 < ω₁ r) (hω₂ : ∀ r, t₀ ≤ r → 0 < ω₂ r)
    (hα₁ : ∀ r, t₀ ≤ r → 0 ≤ α₁ r) (hβ₁ : ∀ r, t₀ ≤ r → 0 ≤ β₁ r)
    (hα₂ : ∀ r, t₀ ≤ r → 0 ≤ α₂ r) (hβ₂ : ∀ r, t₀ ≤ r → 0 ≤ β₂ r)
    (hρ : Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) < 1)
    (ht : t₀ ≤ t) : 0 ≤ hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t :=
  mul_nonneg (mul_nonneg (hβ₁ t ht) (hβ₂ t ht)) (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
    mul_nonneg (mul_nonneg (hα₁ s (ht.trans hs.le)) (hα₂ s (ht.trans hs.le))) (add_nonneg
      (mul_nonneg (norm_nonneg _)
        (hDiag₁_nonneg hq₁ hq₂ hω₁ hω₂ hα₁ hβ₁ hα₂ hβ₂ hρ (ht.trans hs.le)))
      (mul_nonneg (norm_nonneg _)
        (hDiag₂_nonneg hq₁ hq₂ hω₁ hω₂ hα₁ hβ₁ hα₂ hβ₂ hρ (ht.trans hs.le)))))

theorem hBound_nonneg {q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {t₀ t : ℝ}
    (hq₁ : ∀ r, t₀ ≤ r → 0 ≤ q₁ r) (hq₂ : ∀ r, t₀ ≤ r → 0 ≤ q₂ r)
    (hω₁ : ∀ r, t₀ ≤ r → 0 < ω₁ r) (hω₂ : ∀ r, t₀ ≤ r → 0 < ω₂ r)
    (hα₁ : ∀ r, t₀ ≤ r → 0 ≤ α₁ r) (hβ₁ : ∀ r, t₀ ≤ r → 0 ≤ β₁ r)
    (hα₂ : ∀ r, t₀ ≤ r → 0 ≤ α₂ r) (hβ₂ : ∀ r, t₀ ≤ r → 0 ≤ β₂ r)
    (hρ : Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) < 1)
    (ht : t₀ ≤ t) : 0 ≤ hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t :=
  le_trans (add_nonneg (hDiag₁_nonneg hq₁ hq₂ hω₁ hω₂ hα₁ hβ₁ hα₂ hβ₂ hρ ht)
    (hOff_nonneg hq₁ hq₂ hω₁ hω₂ hα₁ hβ₁ hα₂ hβ₂ hρ ht)) (le_max_left _ _)

theorem hBound_pos {q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {t₀ t : ℝ}
    (hq₁_cont : ContinuousOn q₁ (Ici t₀)) (hq₁ : ∀ r, t₀ ≤ r → 0 < q₁ r)
    (hq₂ : ∀ r, t₀ ≤ r → 0 ≤ q₂ r) (hω₁ : ∀ r, t₀ ≤ r → 0 < ω₁ r) (hω₂ : ∀ r, t₀ ≤ r → 0 < ω₂ r)
    (hα₁_cont : ContinuousOn α₁ (Ici t₀)) (hα₁ : ∀ r, t₀ ≤ r → 0 < α₁ r)
    (hβ₁ : ∀ r, t₀ ≤ r → 0 < β₁ r) (hα₂ : ∀ r, t₀ ≤ r → 0 ≤ α₂ r) (hβ₂ : ∀ r, t₀ ≤ r → 0 ≤ β₂ r)
    (hint₁ : IntegrableOn (fun s ↦ q₁ s * α₁ s ^ 2) (Ioi t₀) volume)
    (hbdd₁ : BddAbove ((fun r ↦ ω₁ r * gWeight q₁ α₁ β₁ r) '' Ici t₀))
    (hρ : Matrix.perronRoot (integralGainMatrix ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) < 1)
    (ht : t₀ ≤ t) : 0 < hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t :=
  lt_of_lt_of_le (add_pos_of_pos_of_nonneg
    (hDiag₁_pos hq₁_cont hq₁ hq₂ hω₁ hω₂ hα₁_cont hα₁ hβ₁ hα₂ hβ₂ hint₁ hbdd₁ hρ ht)
    (hOff_nonneg (fun r hr ↦ (hq₁ r hr).le) hq₂ hω₁ hω₂
      (fun r hr ↦ (hα₁ r hr).le) (fun r hr ↦ (hβ₁ r hr).le) hα₂ hβ₂ hρ ht)) (le_max_left _ _)

theorem continuousOn_hDiag₁ (q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) {t₀ : ℝ} (hω₁ : IsAdmissibleWeight t₀ ω₁) :
    ContinuousOn (hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) (Ici t₀) :=
  continuousOn_adjugate_combo hω₁ _ _ _ _ _

theorem continuousOn_hDiag₂ (q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) {t₀ : ℝ} (hω₂ : IsAdmissibleWeight t₀ ω₂) :
    ContinuousOn (hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) (Ici t₀) :=
  continuousOn_adjugate_combo hω₂ _ _ _ _ _

theorem continuousOn_hOff (q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) {t₀ : ℝ}
    (hβ₁ : ContinuousOn β₁ (Ici t₀)) (hβ₂ : ContinuousOn β₂ (Ici t₀))
    (hint : IntegrableOn (fun s ↦ α₁ s * α₂ s *
      (‖A₁₂ s‖ * hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s +
       ‖A₂₁ s‖ * hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) (Ioi t₀) volume) :
    ContinuousOn (hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) (Ici t₀) :=
  (hβ₁.mul hβ₂).mul (continuousOn_setIntegral_Ioi hint)

theorem continuousOn_hBound (q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) {t₀ : ℝ}
    (hω₁ : IsAdmissibleWeight t₀ ω₁) (hω₂ : IsAdmissibleWeight t₀ ω₂)
    (hβ₁ : ContinuousOn β₁ (Ici t₀)) (hβ₂ : ContinuousOn β₂ (Ici t₀))
    (hint : IntegrableOn (fun s ↦ α₁ s * α₂ s *
      (‖A₁₂ s‖ * hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s +
       ‖A₂₁ s‖ * hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ s)) (Ioi t₀) volume) :
    ContinuousOn (hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀) (Ici t₀) :=
  ContinuousOn.sup ((continuousOn_hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ hω₁).add
      (continuousOn_hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ hβ₁ hβ₂ hint))
    ((continuousOn_hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ hω₂).add
      (continuousOn_hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ hβ₁ hβ₂ hint))

theorem hDiag₁_add_hOff_le_hBound (q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (t₀ t : ℝ) :
    hDiag₁ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t +
      hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t ≤
    hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t :=
  le_max_left _ _

theorem hDiag₂_add_hOff_le_hBound (q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ : ℝ → ℝ) (A₁₂ : ℝ → H₂ →L[ℝ] H₁)
    (A₂₁ : ℝ → H₁ →L[ℝ] H₂) (t₀ t : ℝ) :
    hDiag₂ q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t +
      hOff q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t ≤
    hBound q₁ q₂ ω₁ ω₂ α₁ β₁ α₂ β₂ A₁₂ A₂₁ t₀ t :=
  le_max_right _ _

end BoundFunctions


end Papers.arxiv_2503_09471
