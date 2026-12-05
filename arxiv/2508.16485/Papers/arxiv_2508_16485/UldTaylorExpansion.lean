module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2508_16485.UldTaylorIdentities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stochastic Taylor Expansions of Underdamped Langevin Dynamics

This module completes the formalization of `thm:ULD_taylor_expansion` (Appendix C of
`arXiv:2508.16485v1`), proving all six position and momentum Taylor expansions of order 1, 2,
and 3 for general `SolvesULD` solutions and `(uldPos, uldVel)`, together with measurability of
the six remainders, building on `UldTaylorIdentities.lean` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».uld_pos_expansion_1`, `uld_pos_expansion_2`, `uld_pos_expansion_3`,
  `uld_vel_expansion_1`, `uld_vel_expansion_2`, `uld_vel_expansion_3`: all six
  `thm:ULD_taylor_expansion` identities for `SolvesULD`.
* `Papers.«arxiv-2508.16485».uldPos_expansion_1`..`3`, `uldVel_expansion_1`..`3`: specializations
  to `(uldPos, uldVel)`.
* `Papers.«arxiv-2508.16485».measurable_uldRemX1`..`3`,
  `Papers.«arxiv-2508.16485».measurable_uldRemV1`..`3`, and `aestronglyMeasurable_uldRemX1`..`3`,
  `aestronglyMeasurable_uldRemV1`..`3`: measurability of the six remainders.

## Source correspondence

* `thm:ULD_taylor_expansion`, `eq:ULD_position_expansion_1`–`eq:ULD_position_expansion_3`, and
  `eq:ULD_momentum_expansion_1`–`eq:ULD_momentum_expansion_3` in Section C of `arXiv:2508.16485v1`.

## Formalization notes

* `eq:ULD_position_expansion_2` (line 1366): repaired sign
  `+ (1 / 2) h_n^2 (-γ v_{t_n} - u ∇ f(x_{t_n}))`.
* `eq:ULD_momentum_expansion_3` (line 1383): repaired `+ u^2 ∇^2 f(x_{t_n}) ∇ f(x_{t_n})` term.
* `eq:ULD_position_remainder_expansion_2` (line 1393): repaired inner upper limit `r₂`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory Real Set Filter
open scoped BigOperators Topology

private lemma cont_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : Y → Z} (hg : Continuous g) {S : Set X} {f : X → Y}
    (hf : ContinuousOn f S) : ContinuousOn (fun x ↦ g (f x)) S := hg.comp_continuousOn hf

private lemma cont_add {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [Add E]
    [ContinuousAdd E] {S : Set X} {a b : X → E} (ha : ContinuousOn a S)
    (hb : ContinuousOn b S) : ContinuousOn (fun x ↦ a x + b x) S := ha.add hb

private lemma cont_sub {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [Sub E]
    [ContinuousSub E] {S : Set X} {a b : X → E} (ha : ContinuousOn a S)
    (hb : ContinuousOn b S) : ContinuousOn (fun x ↦ a x - b x) S := ha.sub hb

private lemma cont_smul {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [SMul ℝ E]
    [ContinuousConstSMul ℝ E] {S : Set X} (c : ℝ) {a : X → E} (ha : ContinuousOn a S) :
    ContinuousOn (fun x ↦ c • a x) S := ha.const_smul c

private lemma cont2_1 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ g p.1) (Icc a b ×ˢ Icc a b) :=
  hg.comp continuousOn_fst fun _ (h : _ ∈ Icc a b ×ˢ Icc a b) ↦ h.1

private lemma cont2_2 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ g p.2) (Icc a b ×ˢ Icc a b) :=
  hg.comp continuousOn_snd fun _ (h : _ ∈ Icc a b ×ˢ Icc a b) ↦ h.2

private lemma cont3_1 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.1) (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) :=
  hg.comp continuousOn_fst fun _ (h : _ ∈ Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) ↦ h.1

private lemma cont3_21 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.2.1) (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) :=
  hg.comp (continuous_fst.comp continuous_snd).continuousOn
    fun _ (h : _ ∈ Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) ↦ h.2.1

private lemma cont3_22 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.2.2) (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) :=
  hg.comp (continuous_snd.comp continuous_snd).continuousOn
    fun _ (h : _ ∈ Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) ↦ h.2.2

private lemma cont4_21 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ g p.2.1)
      (Icc a b ×ˢ (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) :=
  hg.comp (continuous_fst.comp continuous_snd).continuousOn
    fun _ (h : _ ∈ Icc a b ×ˢ (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) ↦ h.2.1

private lemma cont4_221 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ g p.2.2.1)
      (Icc a b ×ˢ (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) :=
  hg.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn
    fun _ (h : _ ∈ Icc a b ×ˢ (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) ↦ h.2.2.1

private lemma cont4_222 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ g p.2.2.2)
      (Icc a b ×ˢ (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) :=
  hg.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousOn
    fun _ (h : _ ∈ Icc a b ×ˢ (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) ↦ h.2.2.2

/-! ### Stochastic Taylor Expansions (`thm:ULD_taylor_expansion`) -/

section TaylorExpansions

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma continuousOn.intervalIntegrable_Icc {g : ℝ → E} {t₀ t₁ r : ℝ}
    (hg : ContinuousOn g (Icc t₀ t₁)) (hr : r ∈ Icc t₀ t₁) : IntervalIntegrable g volume t₀ r :=
  (hg.mono (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2)).intervalIntegrable

private lemma integral_add_Icc {t₀ t₁ r : ℝ} (hr : r ∈ Icc t₀ t₁)
    {a b : ℝ → E} (ha : ContinuousOn a (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₀ t₁)) :
    (∫ s in t₀..r, a s + b s) = (∫ s in t₀..r, a s) + ∫ s in t₀..r, b s :=
  intervalIntegral.integral_add (continuousOn.intervalIntegrable_Icc ha hr)
    (continuousOn.intervalIntegrable_Icc hb hr)

private lemma integral_sub_Icc {t₀ t₁ r : ℝ} (hr : r ∈ Icc t₀ t₁)
    {a b : ℝ → E} (ha : ContinuousOn a (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₀ t₁)) :
    (∫ s in t₀..r, a s - b s) = (∫ s in t₀..r, a s) - ∫ s in t₀..r, b s :=
  intervalIntegral.integral_sub (continuousOn.intervalIntegrable_Icc ha hr)
    (continuousOn.intervalIntegrable_Icc hb hr)

private lemma integral_congr_Icc {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {a b : ℝ → E}
    (h : ∀ r ∈ Icc t₀ t₁, a r = b r) : (∫ r in t₀..t₁, a r) = ∫ r in t₀..t₁, b r :=
  intervalIntegral.integral_congr fun r hr ↦ h r (uIcc_of_le ht ▸ hr)

private lemma integral2_congr_Icc {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {a b : ℝ → E}
    (h : ∀ r ∈ Icc t₀ t₁, a r = b r) :
    (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, a r₂) = ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, b r₂ :=
  integral_congr_Icc ht fun _ hr₁ ↦ integral_congr_Icc hr₁.1 fun r₂ hr₂ ↦
    h r₂ ⟨hr₂.1, hr₂.2.trans hr₁.2⟩

private lemma integral2_add_Icc {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {a b : ℝ → E}
    (ha : ContinuousOn a (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₀ t₁)) :
    (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, a r₂ + b r₂) =
      (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, a r₂) + ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, b r₂ := by
  rw [integral_congr_Icc ht fun r₁ hr₁ ↦ integral_add_Icc hr₁ ha hb]
  exact integral_add_Icc (right_mem_Icc.mpr ht) (continuousOn_intervalIntegral_Icc ht ha)
    (continuousOn_intervalIntegral_Icc ht hb)

private lemma integral2_sub_Icc {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {a b : ℝ → E}
    (ha : ContinuousOn a (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₀ t₁)) :
    (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, a r₂ - b r₂) =
      (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, a r₂) - ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, b r₂ := by
  rw [integral_congr_Icc ht fun r₁ hr₁ ↦ integral_sub_Icc hr₁ ha hb]
  exact integral_sub_Icc (right_mem_Icc.mpr ht) (continuousOn_intervalIntegral_Icc ht ha)
    (continuousOn_intervalIntegral_Icc ht hb)

private lemma integral3_add_Icc {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {a b : ℝ → E}
    (ha : ContinuousOn a (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₀ t₁)) :
    (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, a r₃ + b r₃) =
      (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, a r₃) +
        ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, b r₃ := by
  rw [integral_congr_Icc ht fun r₁ hr₁ ↦ integral2_add_Icc hr₁.1
    (ha.mono (Icc_subset_Icc_right hr₁.2)) (hb.mono (Icc_subset_Icc_right hr₁.2))]
  exact integral_add_Icc (right_mem_Icc.mpr ht)
    (continuousOn_intervalIntegral_Icc ht (continuousOn_intervalIntegral_Icc ht ha))
    (continuousOn_intervalIntegral_Icc ht (continuousOn_intervalIntegral_Icc ht hb))

private lemma integral3_sub_Icc {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {a b : ℝ → E}
    (ha : ContinuousOn a (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₀ t₁)) :
    (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, a r₃ - b r₃) =
      (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, a r₃) -
        ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, b r₃ := by
  rw [integral_congr_Icc ht fun r₁ hr₁ ↦ integral2_sub_Icc hr₁.1
    (ha.mono (Icc_subset_Icc_right hr₁.2)) (hb.mono (Icc_subset_Icc_right hr₁.2))]
  exact integral_sub_Icc (right_mem_Icc.mpr ht)
    (continuousOn_intervalIntegral_Icc ht (continuousOn_intervalIntegral_Icc ht ha))
    (continuousOn_intervalIntegral_Icc ht (continuousOn_intervalIntegral_Icc ht hb))

private lemma clm_integral2_comm [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (L : E →L[ℝ] F) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {g : ℝ → E}
    (hg : ContinuousOn g (Icc t₀ t₁)) :
    (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, L (g r₂)) = L (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, g r₂) := by
  rw [← L.intervalIntegral_comp_comm
    ((continuousOn_intervalIntegral_Icc ht hg).mono (by rw [uIcc_of_le ht])).intervalIntegrable]
  exact integral_congr_Icc ht fun _ hr₁ ↦
    L.intervalIntegral_comp_comm (continuousOn.intervalIntegrable_Icc hg hr₁)

private lemma clm_integral3_comm [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (L : E →L[ℝ] F) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {g : ℝ → E}
    (hg : ContinuousOn g (Icc t₀ t₁)) :
    (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, L (g r₃)) =
      L (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, g r₃) := by
  rw [← L.intervalIntegral_comp_comm ((continuousOn_intervalIntegral_Icc ht
    (continuousOn_intervalIntegral_Icc ht hg)).mono (by rw [uIcc_of_le ht])).intervalIntegrable]
  exact integral_congr_Icc ht fun _ hr₁ ↦
    clm_integral2_comm L hr₁.1 (hg.mono (Icc_subset_Icc_right hr₁.2))

end

section
variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {γ u σ t₀ t₁ : ℝ}
  {x v w : ℝ → EuclideanSpace ℝ (Fin d)}

private lemma integral_vel_of_path (hgc : Continuous (gradient f)) (ht : t₀ ≤ t₁)
    (hx : ContinuousOn x (Icc t₀ t₁)) (hv : ContinuousOn v (Icc t₀ t₁))
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hv_eq : ∀ r ∈ Icc t₀ t₁, v r = v t₀ - γ • (∫ s in t₀..r, v s) -
      u • (∫ s in t₀..r, gradient f (x s)) + σ • (w r - w t₀)) :
    (∫ r₁ in t₀..t₁, v r₁) = (t₁ - t₀) • v t₀ - γ • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, v r₂) -
      u • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, gradient f (x r₂)) +
      σ • (∫ r₁ in t₀..t₁, w r₁ - w t₀) := by
  have hiv := cont_smul γ (continuousOn_intervalIntegral_Icc ht hv)
  have hig := cont_smul u (continuousOn_intervalIntegral_Icc ht (cont_comp hgc hx))
  have hiw := cont_smul σ (cont_sub hw (continuousOn_const (c := w t₀)))
  rw [integral_congr_Icc ht hv_eq,
    integral_add_Icc (right_mem_Icc.mpr ht) (cont_sub (cont_sub continuousOn_const hiv) hig) hiw,
    integral_sub_Icc (right_mem_Icc.mpr ht) (cont_sub continuousOn_const hiv) hig,
    integral_sub_Icc (right_mem_Icc.mpr ht) (continuousOn_const (c := v t₀)) hiv]
  simp_rw [intervalIntegral.integral_const, intervalIntegral.integral_smul]

private lemma integral2_vel_of_path (hgc : Continuous (gradient f)) (ht : t₀ ≤ t₁)
    (hx : ContinuousOn x (Icc t₀ t₁)) (hv : ContinuousOn v (Icc t₀ t₁))
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hv_eq : ∀ r ∈ Icc t₀ t₁, v r = v t₀ - γ • (∫ s in t₀..r, v s) -
      u • (∫ s in t₀..r, gradient f (x s)) + σ • (w r - w t₀)) :
    (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, v r₂) = ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) • v t₀ -
      γ • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, v r₃) -
      u • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, gradient f (x r₃)) +
      σ • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, w r₂ - w t₀) := by
  have hiv := cont_smul γ (continuousOn_intervalIntegral_Icc ht hv)
  have hig := cont_smul u (continuousOn_intervalIntegral_Icc ht (cont_comp hgc hx))
  have hiw := cont_smul σ (cont_sub hw (continuousOn_const (c := w t₀)))
  rw [integral2_congr_Icc ht hv_eq,
    integral2_add_Icc ht (cont_sub (cont_sub continuousOn_const hiv) hig) hiw,
    integral2_sub_Icc ht (cont_sub continuousOn_const hiv) hig,
    integral2_sub_Icc ht (continuousOn_const (c := v t₀)) hiv, integral_integral_const]
  simp_rw [intervalIntegral.integral_smul]

private lemma integral2_grad_of_path {M₂ : ℝ} (ha3 : HasPotentialA3 M₂ f) (ht : t₀ ≤ t₁)
    (hx : ContinuousOn x (Icc t₀ t₁)) (hv : ContinuousOn v (Icc t₀ t₁))
    (hx_eq : ∀ r ∈ Icc t₀ t₁, x r = x t₀ + ∫ s in t₀..r, v s) :
    (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, gradient f (x r₂)) =
      ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) • gradient f (x t₀) +
        ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, hessian f (x r₃) (v r₃) := by
  have hh := (cont_comp ha3.continuous_hessian hx).clm_apply hv
  rw [integral2_congr_Icc ht fun _ hr ↦ gradient_eq_add_integral_hessian ha3 hx hv hx_eq hr,
    integral2_add_Icc ht (continuousOn_const (c := gradient f (x t₀)))
      (continuousOn_intervalIntegral_Icc ht hh), integral_integral_const]

private lemma integral3_vel_of_path (hgc : Continuous (gradient f)) (ht : t₀ ≤ t₁)
    (hx : ContinuousOn x (Icc t₀ t₁)) (hv : ContinuousOn v (Icc t₀ t₁))
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hv_eq : ∀ r ∈ Icc t₀ t₁, v r = v t₀ - γ • (∫ s in t₀..r, v s) -
      u • (∫ s in t₀..r, gradient f (x s)) + σ • (w r - w t₀)) :
    (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, v r₃) =
      ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) • v t₀ -
        γ • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, v r₄) -
        u • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
          gradient f (x r₄)) +
        σ • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, w r₃ - w t₀) := by
  have hiv := cont_smul γ (continuousOn_intervalIntegral_Icc ht hv)
  have hig := cont_smul u (continuousOn_intervalIntegral_Icc ht (cont_comp hgc hx))
  have hiw := cont_smul σ (cont_sub hw (continuousOn_const (c := w t₀)))
  rw [integral_congr_Icc ht fun _ hr₁ ↦ integral2_congr_Icc hr₁.1
      fun r₃ hr₃ ↦ hv_eq r₃ ⟨hr₃.1, hr₃.2.trans hr₁.2⟩,
    integral3_add_Icc ht (cont_sub (cont_sub continuousOn_const hiv) hig) hiw,
    integral3_sub_Icc ht (cont_sub continuousOn_const hiv) hig,
    integral3_sub_Icc ht (continuousOn_const (c := v t₀)) hiv, integral_integral_integral_const]
  simp_rw [intervalIntegral.integral_smul]

private lemma integral3_grad_of_path {M₂ : ℝ} (ha3 : HasPotentialA3 M₂ f) (ht : t₀ ≤ t₁)
    (hx : ContinuousOn x (Icc t₀ t₁)) (hv : ContinuousOn v (Icc t₀ t₁))
    (hx_eq : ∀ r ∈ Icc t₀ t₁, x r = x t₀ + ∫ s in t₀..r, v s) :
    (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, gradient f (x r₃)) =
      ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) • gradient f (x t₀) +
        ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
          hessian f (x r₄) (v r₄) := by
  have hh := (cont_comp ha3.continuous_hessian hx).clm_apply hv
  rw [integral_congr_Icc ht fun _ hr₁ ↦ integral2_congr_Icc hr₁.1
      fun _ hr₃ ↦ gradient_eq_add_integral_hessian ha3 hx hv hx_eq ⟨hr₃.1, hr₃.2.trans hr₁.2⟩,
    integral3_add_Icc ht (continuousOn_const (c := gradient f (x t₀)))
      (continuousOn_intervalIntegral_Icc ht hh), integral_integral_integral_const]

private lemma integral3_hess_of_path {M₃ : ℝ} (ha4 : HasPotentialA4 M₃ f) (ht : t₀ ≤ t₁)
    (hx : ContinuousOn x (Icc t₀ t₁)) (hv : ContinuousOn v (Icc t₀ t₁))
    (hx_eq : ∀ r ∈ Icc t₀ t₁, x r = x t₀ + ∫ s in t₀..r, v s) :
    (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, hessian f (x r₃) (v r₃)) =
      hessian f (x t₀) (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, v r₃) +
        ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
          thirdDeriv f (x r₄) (v r₄) (v r₃) := by
  have hh0 := cont_comp (hessian f (x t₀)).continuous hv
  have ht_cont := continuousOn_parametric_intervalIntegral_Icc ht
    (G := fun r₁ r₂ ↦ thirdDeriv f (x r₂) (v r₂) (v r₁))
    (((cont_comp ha4.continuous_thirdDeriv (cont2_2 hx)).clm_apply (cont2_2 hv)).clm_apply
      (cont2_1 hv))
  rw [integral_congr_Icc ht fun _ hr₁ ↦ integral2_congr_Icc hr₁.1 fun r₃ hr₃ ↦
      hessian_apply_eq_add_integral_thirdDeriv ha4 hx hv hx_eq ⟨hr₃.1, hr₃.2.trans hr₁.2⟩ (v r₃),
    integral3_add_Icc ht hh0 ht_cont, clm_integral3_comm (hessian f (x t₀)) ht hv]

private lemma pos_expansion_1_path (hgc : Continuous (gradient f)) (ht : t₀ ≤ t₁)
    (hx : ContinuousOn x (Icc t₀ t₁)) (hv : ContinuousOn v (Icc t₀ t₁))
    (hw : ContinuousOn w (Icc t₀ t₁)) (hx_eq : ∀ r ∈ Icc t₀ t₁, x r = x t₀ + ∫ s in t₀..r, v s)
    (hv_eq : ∀ r ∈ Icc t₀ t₁, v r = v t₀ - γ • (∫ s in t₀..r, v s) -
      u • (∫ s in t₀..r, gradient f (x s)) + σ • (w r - w t₀)) :
    x t₁ = x t₀ + (t₁ - t₀) • v t₀ + σ • (∫ r₁ in t₀..t₁, w r₁ - w t₀) +
      uldRemX1 f γ u t₀ t₁ x v := by
  rw [hx_eq t₁ (right_mem_Icc.mpr ht), integral_vel_of_path hgc ht hx hv hw hv_eq, uldRemX1_def]
  module

private lemma vel_expansion_1_path (hgc : Continuous (gradient f)) (ht : t₀ ≤ t₁)
    (hx : ContinuousOn x (Icc t₀ t₁)) (hv : ContinuousOn v (Icc t₀ t₁))
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hv_eq : ∀ r ∈ Icc t₀ t₁, v r = v t₀ - γ • (∫ s in t₀..r, v s) -
      u • (∫ s in t₀..r, gradient f (x s)) + σ • (w r - w t₀)) :
    v t₁ = v t₀ + σ • (w t₁ - w t₀) + (t₁ - t₀) • (-(γ • v t₀) - u • gradient f (x t₀)) -
      (γ * σ) • (∫ r₁ in t₀..t₁, w r₁ - w t₀) + uldRemV1 f γ u t₀ t₁ x v := by
  have hint_g : (∫ r₁ in t₀..t₁, gradient f (x r₁)) =
      (t₁ - t₀) • gradient f (x t₀) + ∫ r₁ in t₀..t₁, gradient f (x r₁) - gradient f (x t₀) := by
    rw [integral_congr_Icc ht (fun r₁ _ ↦ show gradient f (x r₁) =
        gradient f (x t₀) + (gradient f (x r₁) - gradient f (x t₀)) by abel),
      integral_add_Icc (right_mem_Icc.mpr ht) (continuousOn_const (c := gradient f (x t₀)))
        (cont_sub (cont_comp hgc hx) (continuousOn_const (c := gradient f (x t₀)))),
      intervalIntegral.integral_const]
  rw [hv_eq t₁ (right_mem_Icc.mpr ht), integral_vel_of_path hgc ht hx hv hw hv_eq, hint_g,
    uldRemV1_def]; module

private lemma uldRemX1_eq_add_uldRemX2_path {M₂ : ℝ} (ha3 : HasPotentialA3 M₂ f) (ht : t₀ ≤ t₁)
    (hx : ContinuousOn x (Icc t₀ t₁)) (hv : ContinuousOn v (Icc t₀ t₁))
    (hw : ContinuousOn w (Icc t₀ t₁)) (hx_eq : ∀ r ∈ Icc t₀ t₁, x r = x t₀ + ∫ s in t₀..r, v s)
    (hv_eq : ∀ r ∈ Icc t₀ t₁, v r = v t₀ - γ • (∫ s in t₀..r, v s) -
      u • (∫ s in t₀..r, gradient f (x s)) + σ • (w r - w t₀)) :
    uldRemX1 f γ u t₀ t₁ x v =
      ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) • (-(γ • v t₀) - u • gradient f (x t₀)) -
        (γ * σ) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, w r₂ - w t₀) + uldRemX2 f γ u t₀ t₁ x v := by
  rw [uldRemX1_def, integral2_vel_of_path ha3.continuous_gradient ht hx hv hw hv_eq,
    integral2_grad_of_path ha3 ht hx hv hx_eq, uldRemX2_def]; module

private lemma uldRemV1_eq_add_uldRemV2_path {M₂ : ℝ} (ha3 : HasPotentialA3 M₂ f) (ht : t₀ ≤ t₁)
    (hx : ContinuousOn x (Icc t₀ t₁)) (hv : ContinuousOn v (Icc t₀ t₁))
    (hw : ContinuousOn w (Icc t₀ t₁)) (hx_eq : ∀ r ∈ Icc t₀ t₁, x r = x t₀ + ∫ s in t₀..r, v s)
    (hv_eq : ∀ r ∈ Icc t₀ t₁, v r = v t₀ - γ • (∫ s in t₀..r, v s) -
      u • (∫ s in t₀..r, gradient f (x s)) + σ • (w r - w t₀)) :
    uldRemV1 f γ u t₀ t₁ x v = ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) •
        (γ ^ 2 • v t₀ + (γ * u) • gradient f (x t₀) - u • hessian f (x t₀) (v t₀)) +
        σ • (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, w r₂ - w t₀) -
          u • hessian f (x t₀) (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, w r₂ - w t₀)) +
        uldRemV2 f γ u t₀ t₁ x v := by
  have hh := (cont_comp ha3.continuous_hessian hx).clm_apply hv
  have hh0 := cont_comp (hessian f (x t₀)).continuous hv
  have h1g : (∫ r₁ in t₀..t₁, gradient f (x r₁) - gradient f (x t₀)) =
      hessian f (x t₀) (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, v r₂) +
        (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, hessian f (x r₂) (v r₂) - hessian f (x t₀) (v r₂)) := by
    rw [integral_congr_Icc ht fun _ hr₁ ↦ by
        rw [gradient_eq_add_integral_hessian ha3 hx hv hx_eq hr₁, add_sub_cancel_left],
      integral2_congr_Icc ht (fun r₂ _ ↦ show hessian f (x r₂) (v r₂) =
        hessian f (x t₀) (v r₂) + (hessian f (x r₂) (v r₂) - hessian f (x t₀) (v r₂)) by abel),
      integral2_add_Icc ht hh0 (cont_sub hh hh0)]
    congr 1; exact clm_integral2_comm (hessian f (x t₀)) ht hv
  rw [uldRemV1_def, h1g, integral2_vel_of_path ha3.continuous_gradient ht hx hv hw hv_eq,
    integral2_grad_of_path ha3 ht hx hv hx_eq, uldRemV2_def]
  simp only [map_add, map_sub, map_smul]; module

private lemma uldRemX2_eq_add_uldRemX3_path {M₂ M₃ : ℝ} (ha3 : HasPotentialA3 M₂ f)
    (ha4 : HasPotentialA4 M₃ f) (ht : t₀ ≤ t₁) (hx : ContinuousOn x (Icc t₀ t₁))
    (hv : ContinuousOn v (Icc t₀ t₁)) (hw : ContinuousOn w (Icc t₀ t₁))
    (hx_eq : ∀ r ∈ Icc t₀ t₁, x r = x t₀ + ∫ s in t₀..r, v s)
    (hv_eq : ∀ r ∈ Icc t₀ t₁, v r = v t₀ - γ • (∫ s in t₀..r, v s) -
      u • (∫ s in t₀..r, gradient f (x s)) + σ • (w r - w t₀)) :
    uldRemX2 f γ u t₀ t₁ x v = ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) •
        (γ ^ 2 • v t₀ + (γ * u) • gradient f (x t₀) - u • hessian f (x t₀) (v t₀)) +
        σ • (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, w r₃ - w t₀) -
          u • hessian f (x t₀) (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, w r₃ - w t₀)) +
        uldRemX3 f γ u t₀ t₁ x v := by
  rw [uldRemX2_def, integral3_hess_of_path ha4 ht hx hv hx_eq,
    integral3_vel_of_path ha4.continuous_gradient ht hx hv hw hv_eq,
    integral3_grad_of_path ha3 ht hx hv hx_eq, uldRemX3_def]
  simp only [map_add, map_sub, map_smul]; module

private lemma uldRemV2_eq_add_uldRemV3_path {M₂ M₃ : ℝ} (ha3 : HasPotentialA3 M₂ f)
    (ha4 : HasPotentialA4 M₃ f) (ht : t₀ ≤ t₁) (hx : ContinuousOn x (Icc t₀ t₁))
    (hv : ContinuousOn v (Icc t₀ t₁)) (hw : ContinuousOn w (Icc t₀ t₁))
    (hx_eq : ∀ r ∈ Icc t₀ t₁, x r = x t₀ + ∫ s in t₀..r, v s)
    (hv_eq : ∀ r ∈ Icc t₀ t₁, v r = v t₀ - γ • (∫ s in t₀..r, v s) -
      u • (∫ s in t₀..r, gradient f (x s)) + σ • (w r - w t₀)) :
    uldRemV2 f γ u t₀ t₁ x v =
      ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) • (-(γ ^ 3 • v t₀) - (γ ^ 2 * u) • gradient f (x t₀)) +
        ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) • ((2 * γ * u) • hessian f (x t₀) (v t₀) +
          u ^ 2 • hessian f (x t₀) (gradient f (x t₀)) - u • thirdDeriv f (x t₀) (v t₀) (v t₀)) -
        (γ * σ) • (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, w r₃ - w t₀) -
          (2 * u) • hessian f (x t₀)
            (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, w r₃ - w t₀)) -
        (σ * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
          thirdDeriv f (x t₀) (v r₂) (w r₃ - w t₀)) -
        (σ * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁,
          thirdDeriv f (x t₀) (v t₀) ((r₂ - t₀) • (w r₂ - w t₀))) +
        uldRemV3 f γ u t₀ t₁ x v := by
  have hg := cont_comp ha4.continuous_gradient hx
  let T0 := thirdDeriv f (x t₀)
  let cT02 : ContinuousOn (fun _ : ℝ × ℝ ↦ T0) (Icc t₀ t₁ ×ˢ Icc t₀ t₁) := continuousOn_const
  let cT03 : ContinuousOn (fun _ : ℝ × ℝ × ℝ ↦ T0) (Icc t₀ t₁ ×ˢ (Icc t₀ t₁ ×ˢ Icc t₀ t₁)) :=
    continuousOn_const
  let ct02 : ContinuousOn (fun _ : ℝ × ℝ ↦ t₀) (Icc t₀ t₁ ×ˢ Icc t₀ t₁) := continuousOn_const
  let cw02 : ContinuousOn (fun _ : ℝ × ℝ ↦ w t₀) (Icc t₀ t₁ ×ˢ Icc t₀ t₁) := continuousOn_const
  have hT4_main_inner : ∀ r₂ ∈ Icc t₀ t₁,
      (∫ r₃ in t₀..r₂, thirdDeriv f (x t₀) (v r₃) (v r₂)) =
        (r₂ - t₀) • T0 (v t₀) (v t₀) - γ • (∫ r₃ in t₀..r₂, T0 (v r₃) ((r₂ - t₀) • v t₀)) -
          u • (∫ r₃ in t₀..r₂, T0 (gradient f (x r₃)) ((r₂ - t₀) • v t₀)) +
          σ • T0 (v t₀) ((r₂ - t₀) • (w r₂ - w t₀)) -
          γ • (∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, T0 (v r₄) (v r₂)) -
          u • (∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, T0 (gradient f (x r₄)) (v r₂)) +
          σ • (∫ r₃ in t₀..r₂, T0 (v r₂) (w r₃ - w t₀)) := by
    intro r₂ hr₂
    let L₂ := T0 (v r₂); let L₀ := T0 (v t₀)
    have hpt : ∀ r₃ ∈ Icc t₀ r₂, T0 (v r₃) (v r₂) = L₂ (v t₀) -
        γ • (∫ r₄ in t₀..r₃, T0 (v r₄) (v r₂)) -
        u • (∫ r₄ in t₀..r₃, T0 (gradient f (x r₄)) (v r₂)) + σ • L₂ (w r₃ - w t₀) := by
      intro r₃ hr₃
      have hm : r₃ ∈ Icc t₀ t₁ := ⟨hr₃.1, hr₃.2.trans hr₂.2⟩
      rw [ha4.thirdDeriv_symm (x t₀) (v r₃) (v r₂)]
      change L₂ (v r₃) = _
      rw [hv_eq r₃ hm, map_add, map_sub, map_sub, map_smul, map_smul, map_smul,
        ← L₂.intervalIntegral_comp_comm (continuousOn.intervalIntegrable_Icc hv hm),
        ← L₂.intervalIntegral_comp_comm (continuousOn.intervalIntegrable_Icc hg hm),
        show (fun r₄ ↦ L₂ (v r₄)) = fun r₄ ↦ T0 (v r₄) (v r₂) from
          funext fun r₄ ↦ ha4.thirdDeriv_symm (x t₀) (v r₂) (v r₄),
        show (fun r₄ ↦ L₂ (gradient f (x r₄))) = fun r₄ ↦ T0 (gradient f (x r₄)) (v r₂) from
          funext fun r₄ ↦ ha4.thirdDeriv_symm (x t₀) (v r₂) (gradient f (x r₄))]
    have hsub : Icc t₀ r₂ ⊆ Icc t₀ t₁ := Icc_subset_Icc_right hr₂.2
    have cT0' : ContinuousOn (fun _ : ℝ ↦ T0) (Icc t₀ r₂) := continuousOn_const
    have hB := cont_smul γ (continuousOn_intervalIntegral_Icc hr₂.1
      ((cT0'.clm_apply (hv.mono hsub)).clm_apply (continuousOn_const (c := v r₂))))
    have hC := cont_smul u (continuousOn_intervalIntegral_Icc hr₂.1
      ((cT0'.clm_apply (hg.mono hsub)).clm_apply (continuousOn_const (c := v r₂))))
    have hD := cont_smul σ (cont_comp L₂.continuous
      (cont_sub (hw.mono hsub) (continuousOn_const (c := w t₀))))
    rw [integral_congr_Icc hr₂.1 hpt,
      integral_add_Icc (right_mem_Icc.mpr hr₂.1) (cont_sub (cont_sub continuousOn_const hB) hC) hD,
      integral_sub_Icc (right_mem_Icc.mpr hr₂.1) (cont_sub continuousOn_const hB) hC,
      integral_sub_Icc (right_mem_Icc.mpr hr₂.1) (continuousOn_const (c := L₂ (v t₀))) hB]
    simp_rw [intervalIntegral.integral_const, intervalIntegral.integral_smul]
    have hA : (r₂ - t₀) • L₂ (v t₀) = (r₂ - t₀) • L₀ (v t₀) -
        γ • (∫ r₃ in t₀..r₂, T0 (v r₃) ((r₂ - t₀) • v t₀)) -
        u • (∫ r₃ in t₀..r₂, T0 (gradient f (x r₃)) ((r₂ - t₀) • v t₀)) +
        σ • L₀ ((r₂ - t₀) • (w r₂ - w t₀)) := by
      rw [ha4.thirdDeriv_symm (x t₀) (v r₂) (v t₀), ← map_smul (c := r₂ - t₀) L₀, hv_eq r₂ hr₂,
        smul_add, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, mul_comm (r₂ - t₀) γ,
        mul_comm (r₂ - t₀) u, mul_comm (r₂ - t₀) σ, mul_smul, mul_smul, mul_smul, map_add,
        map_sub, map_sub, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
        ← L₀.intervalIntegral_comp_comm (continuousOn.intervalIntegrable_Icc hv hr₂),
        ← L₀.intervalIntegral_comp_comm (continuousOn.intervalIntegrable_Icc hg hr₂),
        ← intervalIntegral.integral_smul (r₂ - t₀) (fun r₃ ↦ L₀ (v r₃)),
        ← intervalIntegral.integral_smul (r₂ - t₀) (fun r₃ ↦ L₀ (gradient f (x r₃))),
        show (fun r₃ ↦ (r₂ - t₀) • L₀ (v r₃)) = fun r₃ ↦ T0 (v r₃) ((r₂ - t₀) • v t₀) from
          funext fun r₃ ↦ by
            dsimp only [L₀]; rw [ha4.thirdDeriv_symm (x t₀) (v t₀) (v r₃), map_smul],
        show (fun r₃ ↦ (r₂ - t₀) • L₀ (gradient f (x r₃))) =
          fun r₃ ↦ T0 (gradient f (x r₃)) ((r₂ - t₀) • v t₀) from funext fun r₃ ↦ by
            dsimp only [L₀]
            rw [ha4.thirdDeriv_symm (x t₀) (v t₀) (gradient f (x r₃)), map_smul]]
    rw [hA]
  have cA : ContinuousOn (fun r₂ : ℝ ↦ (r₂ - t₀) • T0 (v t₀) (v t₀)) (Icc t₀ t₁) :=
    (cont_sub continuousOn_id (continuousOn_const (c := t₀))).smul continuousOn_const
  have cB : ContinuousOn (fun r₂ ↦ γ • ∫ r₃ in t₀..r₂, T0 (v r₃) ((r₂ - t₀) • v t₀))
      (Icc t₀ t₁) := cont_smul γ (continuousOn_parametric_intervalIntegral_Icc ht
    ((cT02.clm_apply (cont2_2 hv)).clm_apply ((cont_sub continuousOn_fst ct02).smul
      continuousOn_const)))
  have cC : ContinuousOn (fun r₂ ↦ u • ∫ r₃ in t₀..r₂, T0 (gradient f (x r₃)) ((r₂ - t₀) • v t₀))
      (Icc t₀ t₁) := cont_smul u (continuousOn_parametric_intervalIntegral_Icc ht
    ((cT02.clm_apply (cont2_2 hg)).clm_apply ((cont_sub continuousOn_fst ct02).smul
      continuousOn_const)))
  have cD : ContinuousOn (fun r₂ ↦ σ • T0 (v t₀) ((r₂ - t₀) • (w r₂ - w t₀))) (Icc t₀ t₁) :=
    cont_smul σ (cont_comp (T0 (v t₀)).continuous
      ((cont_sub continuousOn_id (continuousOn_const (c := t₀))).smul
        (cont_sub hw (continuousOn_const (c := w t₀)))))
  have cE : ContinuousOn (fun r₂ ↦ γ • ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, T0 (v r₄) (v r₂))
      (Icc t₀ t₁) := cont_smul γ (continuousOn_parametric_intervalIntegral_Icc ht
    (continuousOn_parametric_intervalIntegral2_Icc ht (G := fun r₂ _ r₄ ↦ T0 (v r₄) (v r₂))
      ((cT03.clm_apply (cont3_22 hv)).clm_apply (cont3_1 hv))))
  have cF : ContinuousOn (fun r₂ ↦ u • ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
      T0 (gradient f (x r₄)) (v r₂)) (Icc t₀ t₁) := cont_smul u
    (continuousOn_parametric_intervalIntegral_Icc ht (continuousOn_parametric_intervalIntegral2_Icc
      ht (G := fun r₂ _ r₄ ↦ T0 (gradient f (x r₄)) (v r₂))
      ((cT03.clm_apply (cont3_22 hg)).clm_apply (cont3_1 hv))))
  have cG : ContinuousOn (fun r₂ ↦ σ • ∫ r₃ in t₀..r₂, T0 (v r₂) (w r₃ - w t₀)) (Icc t₀ t₁) :=
    cont_smul σ (continuousOn_parametric_intervalIntegral_Icc ht
      ((cT02.clm_apply (cont2_1 hv)).clm_apply (cont_sub (cont2_2 hw) cw02)))
  have hT4_main_eq := integral2_congr_Icc ht hT4_main_inner
  rw [integral2_add_Icc ht (cont_sub (cont_sub (cont_add (cont_sub (cont_sub cA cB) cC) cD)
      cE) cF) cG,
    integral2_sub_Icc ht (cont_sub (cont_add (cont_sub (cont_sub cA cB) cC) cD) cE) cF,
    integral2_sub_Icc ht (cont_add (cont_sub (cont_sub cA cB) cC) cD) cE,
    integral2_add_Icc ht (cont_sub (cont_sub cA cB) cC) cD,
    integral2_sub_Icc ht (cont_sub cA cB) cC, integral2_sub_Icc ht cA cB,
    integral_integral_sub_smul_const] at hT4_main_eq
  simp_rw [intervalIntegral.integral_smul] at hT4_main_eq
  have c_main := continuousOn_parametric_intervalIntegral_Icc ht
    (G := fun r₁ r₂ ↦ T0 (v r₂) (v r₁))
    ((cT02.clm_apply (cont2_2 hv)).clm_apply (cont2_1 hv))
  have c_diff := continuousOn_parametric_intervalIntegral_Icc ht
    (G := fun r₁ r₂ ↦ thirdDeriv f (x r₂) (v r₂) (v r₁) - T0 (v r₂) (v r₁)) (cont_sub
    (((cont_comp ha4.continuous_thirdDeriv (cont2_2 hx)).clm_apply (cont2_2 hv)).clm_apply
      (cont2_1 hv)) ((cT02.clm_apply (cont2_2 hv)).clm_apply (cont2_1 hv)))
  have hT4_1 : (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁,
        hessian f (x r₂) (v r₂) - hessian f (x t₀) (v r₂)) =
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, thirdDeriv f (x r₃) (v r₃) (v r₂) :=
    integral2_congr_Icc ht fun r₂ hr₂ ↦ by
      rw [hessian_apply_eq_add_integral_thirdDeriv ha4 hx hv hx_eq hr₂ (v r₂), add_sub_cancel_left]
  have hT4_2 : (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, thirdDeriv f (x r₃) (v r₃) (v r₂)) =
      (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, T0 (v r₃) (v r₂)) +
        ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
          thirdDeriv f (x r₃) (v r₃) (v r₂) - T0 (v r₃) (v r₂) := by
    rw [← integral2_add_Icc ht c_main c_diff]
    refine integral2_congr_Icc ht fun r₂ hr₂ ↦ ?_
    have hsub : Icc t₀ r₂ ⊆ Icc t₀ t₁ := Icc_subset_Icc_right hr₂.2
    have ha' : ContinuousOn (fun r₃ ↦ T0 (v r₃) (v r₂)) (Icc t₀ r₂) :=
      ((continuousOn_const (c := T0)).clm_apply (hv.mono hsub)).clm_apply continuousOn_const
    have hb' : ContinuousOn (fun r₃ ↦ thirdDeriv f (x r₃) (v r₃) (v r₂) - T0 (v r₃) (v r₂))
        (Icc t₀ r₂) := cont_sub (((cont_comp ha4.continuous_thirdDeriv (hx.mono hsub)).clm_apply
      (hv.mono hsub)).clm_apply continuousOn_const) ha'
    rw [integral_congr_Icc hr₂.1 (fun r₃ _ ↦ show thirdDeriv f (x r₃) (v r₃) (v r₂) =
        T0 (v r₃) (v r₂) + (thirdDeriv f (x r₃) (v r₃) (v r₂) - T0 (v r₃) (v r₂)) by abel),
      integral_add_Icc (right_mem_Icc.mpr hr₂.1) ha' hb']
  rw [uldRemV2_def, hT4_1.trans hT4_2, hT4_main_eq, integral3_hess_of_path ha4 ht hx hv hx_eq,
    integral3_vel_of_path ha4.continuous_gradient ht hx hv hw hv_eq,
    integral3_grad_of_path ha3 ht hx hv hx_eq, uldRemV3_def]
  simp only [map_add, map_sub, map_smul]; module

end

private lemma continuousOn_W_of_solvesULD {Ω : Type*} {d : ℕ} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) {γ u : ℝ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) (hσ : langevinSigma γ u ≠ 0)
    (ω : Ω) : ContinuousOn (fun r ↦ W r ω) (Icc t₀ t₁) := by
  rcases (solvesULD_iff.mp hsol) with ⟨hx_c, hv_c, _⟩
  have hsub := Icc_subset_Icc ht₀ ht₁
  have hx' := (hx_c ω).mono hsub; have hv' := (hv_c ω).mono hsub
  have hg' := ha2.continuous_gradient.comp_continuousOn hx'
  have hrhs : ContinuousOn (fun r ↦ W t₀ ω + (langevinSigma γ u)⁻¹ •
      (v r ω - v t₀ ω + γ • (∫ s in t₀..r, v s ω) + u • (∫ s in t₀..r, gradient f (x s ω))))
      (Icc t₀ t₁) := ((((hv'.sub (continuousOn_const (c := v t₀ ω))).add
        ((continuousOn_intervalIntegral_Icc ht hv').const_smul γ)).add
        ((continuousOn_intervalIntegral_Icc ht hg').const_smul u)).const_smul
        (langevinSigma γ u)⁻¹).const_add (W t₀ ω)
  refine hrhs.congr fun r hr ↦ ?_
  have hsm : v r ω - v t₀ ω + γ • (∫ s in t₀..r, v s ω) + u • (∫ s in t₀..r, gradient f (x s ω)) =
      langevinSigma γ u • (W r ω - W t₀ ω) := by
    rw [hsol.vel_sub_eq ha2 ht₀ hr.1 (hr.2.trans ht₁) ω]; abel
  dsimp only; rw [hsm, smul_smul, inv_mul_cancel₀ hσ, one_smul]; abel

private noncomputable def effW {Ω : Type*} {d : ℕ} (γ u : ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ → EuclideanSpace ℝ (Fin d) :=
  if langevinSigma γ u = 0 then 0 else fun r ↦ W r ω

private lemma solvesULD_eff {Ω : Type*} {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) {γ u : ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁)
    (ht₁ : t₁ ≤ T) (ω : Ω) :
    ContinuousOn (fun r ↦ x r ω) (Icc t₀ t₁) ∧ ContinuousOn (fun r ↦ v r ω) (Icc t₀ t₁) ∧
      ContinuousOn (effW γ u W ω) (Icc t₀ t₁) ∧
      (∀ r ∈ Icc t₀ t₁, x r ω = x t₀ ω + ∫ s in t₀..r, v s ω) ∧
      (∀ r ∈ Icc t₀ t₁, v r ω = v t₀ ω - γ • (∫ s in t₀..r, v s ω) -
        u • (∫ s in t₀..r, gradient f (x s ω)) +
        langevinSigma γ u • (effW γ u W ω r - effW γ u W ω t₀)) := by
  rcases (solvesULD_iff.mp hsol) with ⟨hx_c, hv_c, _⟩
  have hsub := Icc_subset_Icc ht₀ ht₁
  by_cases hσ : langevinSigma γ u = 0
  · refine ⟨(hx_c ω).mono hsub, (hv_c ω).mono hsub, ?_,
      fun r hr ↦ hsol.pos_sub_eq ht₀ hr.1 (hr.2.trans ht₁) ω, fun r hr ↦ ?_⟩
    · simp only [effW, hσ, ↓reduceIte]; exact continuousOn_const
    · simpa only [effW, hσ, ↓reduceIte, Pi.zero_apply, sub_zero, zero_smul, add_zero] using
        hsol.vel_sub_eq ha2 ht₀ hr.1 (hr.2.trans ht₁) ω
  · refine ⟨(hx_c ω).mono hsub, (hv_c ω).mono hsub, ?_,
      fun r hr ↦ hsol.pos_sub_eq ht₀ hr.1 (hr.2.trans ht₁) ω, fun r hr ↦ ?_⟩
    · simp only [effW, hσ, ↓reduceIte]; exact continuousOn_W_of_solvesULD ha2 hsol ht₀ ht ht₁ hσ ω
    · simp only [effW, hσ, ↓reduceIte]; exact hsol.vel_sub_eq ha2 ht₀ hr.1 (hr.2.trans ht₁) ω

/-- First-order ULD position expansion (`eq:ULD_position_expansion_1`, `thm:ULD_taylor_expansion`)
under `(A.2)`. -/
theorem uld_pos_expansion_1 {Ω : Type*} {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) {γ u : ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁)
    (ht₁ : t₁ ≤ T) (ω : Ω) :
    x t₁ ω = x t₀ ω + (t₁ - t₀) • v t₀ ω +
      langevinSigma γ u • (∫ r₁ in t₀..t₁, W r₁ ω - W t₀ ω) +
      uldRemX1 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω) := by
  obtain ⟨hx, hv, hw, hx_eq, hv_eq⟩ := solvesULD_eff ha2 hsol ht₀ ht ht₁ ω
  have h0 := pos_expansion_1_path ha2.continuous_gradient ht hx hv hw hx_eq hv_eq
  by_cases hσ : langevinSigma γ u = 0
  · simpa only [effW, hσ, ↓reduceIte, Pi.zero_apply, sub_zero, zero_smul, add_zero] using h0
  · simpa only [effW, hσ, ↓reduceIte] using h0

/-- First-order ULD momentum expansion (`eq:ULD_momentum_expansion_1`, `thm:ULD_taylor_expansion`)
under `(A.2)`. -/
theorem uld_vel_expansion_1 {Ω : Type*} {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) {γ u : ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁)
    (ht₁ : t₁ ≤ T) (ω : Ω) :
    v t₁ ω = v t₀ ω + langevinSigma γ u • (W t₁ ω - W t₀ ω) +
      (t₁ - t₀) • (-(γ • v t₀ ω) - u • gradient f (x t₀ ω)) -
      (γ * langevinSigma γ u) • (∫ r₁ in t₀..t₁, W r₁ ω - W t₀ ω) +
      uldRemV1 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω) := by
  obtain ⟨hx, hv, hw, _, hv_eq⟩ := solvesULD_eff ha2 hsol ht₀ ht ht₁ ω
  have h0 := vel_expansion_1_path ha2.continuous_gradient ht hx hv hw hv_eq
  by_cases hσ : langevinSigma γ u = 0
  · simpa only [effW, hσ, ↓reduceIte, Pi.zero_apply, sub_zero, zero_smul, mul_zero,
      add_zero] using h0
  · simpa only [effW, hσ, ↓reduceIte] using h0

/-- Second-order ULD position expansion (`eq:ULD_position_expansion_2`, `thm:ULD_taylor_expansion`)
under `(A.2)` and `(A.3)`, using the repaired `+ (1 / 2) * h ^ 2 • (-γ • v - u • ∇f x)`
sign. -/
theorem uld_pos_expansion_2 {Ω : Type*} {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₁ M₂ : ℝ} (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f) {γ u : ℝ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) (ω : Ω) :
    x t₁ ω = x t₀ ω + (t₁ - t₀) • v t₀ ω +
      langevinSigma γ u • (∫ r₁ in t₀..t₁, W r₁ ω - W t₀ ω) +
      ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) • (-(γ • v t₀ ω) - u • gradient f (x t₀ ω)) -
      (γ * langevinSigma γ u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, W r₂ ω - W t₀ ω) +
      uldRemX2 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω) := by
  obtain ⟨hx, hv, hw, hx_eq, hv_eq⟩ := solvesULD_eff ha2 hsol ht₀ ht ht₁ ω
  have hrem := uldRemX1_eq_add_uldRemX2_path ha3 ht hx hv hw hx_eq hv_eq
  rw [uld_pos_expansion_1 ha2 hsol ht₀ ht ht₁ ω]
  by_cases hσ : langevinSigma γ u = 0
  · simp only [effW, hσ, ↓reduceIte, Pi.zero_apply, sub_zero, zero_smul, mul_zero,
      add_zero] at hrem ⊢; rw [hrem]; module
  · simp only [effW, hσ, ↓reduceIte] at hrem; rw [hrem]; module

/-- Second-order ULD momentum expansion (`eq:ULD_momentum_expansion_2`, `thm:ULD_taylor_expansion`)
under `(A.2)` and `(A.3)`. -/
theorem uld_vel_expansion_2 {Ω : Type*} {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₁ M₂ : ℝ} (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f) {γ u : ℝ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) (ω : Ω) :
    v t₁ ω = v t₀ ω + langevinSigma γ u • (W t₁ ω - W t₀ ω) +
      (t₁ - t₀) • (-(γ • v t₀ ω) - u • gradient f (x t₀ ω)) -
      (γ * langevinSigma γ u) • (∫ r₁ in t₀..t₁, W r₁ ω - W t₀ ω) +
      ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) •
        (γ ^ 2 • v t₀ ω + (γ * u) • gradient f (x t₀ ω) - u • hessian f (x t₀ ω) (v t₀ ω)) +
      langevinSigma γ u • (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, W r₂ ω - W t₀ ω) -
        u • hessian f (x t₀ ω) (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, W r₂ ω - W t₀ ω)) +
      uldRemV2 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω) := by
  obtain ⟨hx, hv, hw, hx_eq, hv_eq⟩ := solvesULD_eff ha2 hsol ht₀ ht ht₁ ω
  have hrem := uldRemV1_eq_add_uldRemV2_path ha3 ht hx hv hw hx_eq hv_eq
  rw [uld_vel_expansion_1 ha2 hsol ht₀ ht ht₁ ω]
  by_cases hσ : langevinSigma γ u = 0
  · simp only [effW, hσ, ↓reduceIte, Pi.zero_apply, sub_zero, zero_smul, mul_zero,
      add_zero] at hrem ⊢; rw [hrem]; module
  · simp only [effW, hσ, ↓reduceIte] at hrem; rw [hrem]; module

/-- Third-order ULD position expansion (`eq:ULD_position_expansion_3`, `thm:ULD_taylor_expansion`)
under `(A.2)`, `(A.3)`, and `(A.4)`. -/
theorem uld_pos_expansion_3 {Ω : Type*} {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₁ M₂ M₃ : ℝ} (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    (ha4 : HasPotentialA4 M₃ f) {γ u : ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁)
    (ht₁ : t₁ ≤ T) (ω : Ω) :
    x t₁ ω = x t₀ ω + (t₁ - t₀) • v t₀ ω +
      langevinSigma γ u • (∫ r₁ in t₀..t₁, W r₁ ω - W t₀ ω) +
      ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) • (-(γ • v t₀ ω) - u • gradient f (x t₀ ω)) -
      (γ * langevinSigma γ u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, W r₂ ω - W t₀ ω) +
      ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) •
        (γ ^ 2 • v t₀ ω + (γ * u) • gradient f (x t₀ ω) - u • hessian f (x t₀ ω) (v t₀ ω)) +
      langevinSigma γ u •
        (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, W r₃ ω - W t₀ ω) -
          u • hessian f (x t₀ ω)
            (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, W r₃ ω - W t₀ ω)) +
      uldRemX3 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω) := by
  obtain ⟨hx, hv, hw, hx_eq, hv_eq⟩ := solvesULD_eff ha2 hsol ht₀ ht ht₁ ω
  have hrem := uldRemX2_eq_add_uldRemX3_path ha3 ha4 ht hx hv hw hx_eq hv_eq
  rw [uld_pos_expansion_2 ha2 ha3 hsol ht₀ ht ht₁ ω]
  by_cases hσ : langevinSigma γ u = 0
  · simp only [effW, hσ, ↓reduceIte, Pi.zero_apply, sub_zero, zero_smul, mul_zero,
      add_zero] at hrem ⊢; rw [hrem]; module
  · simp only [effW, hσ, ↓reduceIte] at hrem; rw [hrem]; module

/-- Third-order ULD momentum expansion (`eq:ULD_momentum_expansion_3`, `thm:ULD_taylor_expansion`)
under `(A.2)`, `(A.3)`, and `(A.4)`, incorporating the repaired
`+ u ^ 2 • hessian f x (gradient f x)` term. -/
theorem uld_vel_expansion_3 {Ω : Type*} {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₁ M₂ M₃ : ℝ} (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    (ha4 : HasPotentialA4 M₃ f) {γ u : ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁)
    (ht₁ : t₁ ≤ T) (ω : Ω) :
    v t₁ ω = v t₀ ω + langevinSigma γ u • (W t₁ ω - W t₀ ω) +
      (t₁ - t₀) • (-(γ • v t₀ ω) - u • gradient f (x t₀ ω)) -
      (γ * langevinSigma γ u) • (∫ r₁ in t₀..t₁, W r₁ ω - W t₀ ω) +
      ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) •
        (γ ^ 2 • v t₀ ω + (γ * u) • gradient f (x t₀ ω) - u • hessian f (x t₀ ω) (v t₀ ω)) +
      langevinSigma γ u • (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, W r₂ ω - W t₀ ω) -
        u • hessian f (x t₀ ω) (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, W r₂ ω - W t₀ ω)) +
      ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) • (-(γ ^ 3 • v t₀ ω) - (γ ^ 2 * u) • gradient f (x t₀ ω)) +
      ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) • ((2 * γ * u) • hessian f (x t₀ ω) (v t₀ ω) +
        u ^ 2 • hessian f (x t₀ ω) (gradient f (x t₀ ω)) -
        u • thirdDeriv f (x t₀ ω) (v t₀ ω) (v t₀ ω)) -
      (γ * langevinSigma γ u) •
        (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, W r₃ ω - W t₀ ω) -
          (2 * u) • hessian f (x t₀ ω)
            (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, W r₃ ω - W t₀ ω)) -
      (langevinSigma γ u * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
        thirdDeriv f (x t₀ ω) (v r₂ ω) (W r₃ ω - W t₀ ω)) -
      (langevinSigma γ u * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁,
        thirdDeriv f (x t₀ ω) (v t₀ ω) ((r₂ - t₀) • (W r₂ ω - W t₀ ω))) +
      uldRemV3 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω) := by
  obtain ⟨hx, hv, hw, hx_eq, hv_eq⟩ := solvesULD_eff ha2 hsol ht₀ ht ht₁ ω
  have hrem := uldRemV2_eq_add_uldRemV3_path ha3 ha4 ht hx hv hw hx_eq hv_eq
  rw [uld_vel_expansion_2 ha2 ha3 hsol ht₀ ht ht₁ ω]
  by_cases hσ : langevinSigma γ u = 0
  · simp only [effW, hσ, ↓reduceIte, Pi.zero_apply, sub_zero, zero_smul, mul_zero, zero_mul,
      add_zero] at hrem ⊢; rw [hrem]; module
  · simp only [effW, hσ, ↓reduceIte] at hrem; rw [hrem]; module

/-- Specialization of `uld_pos_expansion_1` to `(uldPos, uldVel)`. -/
theorem uldPos_expansion_1 {Ω : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ}
    (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ) {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : ∀ ω, Continuous (fun s ↦ W s ω)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d))
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (ω : Ω) :
    uldPos f γ u W x₀ v₀ t₁ ω = uldPos f γ u W x₀ v₀ t₀ ω +
      (t₁ - t₀) • uldVel f γ u W x₀ v₀ t₀ ω +
      langevinSigma γ u • (∫ r₁ in t₀..t₁, W r₁ ω - W t₀ ω) +
      uldRemX1 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) :=
  uld_pos_expansion_1 ha2 (solvesULD_uldPos_uldVel t₁ ha2 γ u hW x₀ v₀) ht₀ ht le_rfl ω

/-- Specialization of `uld_pos_expansion_2` to `(uldPos, uldVel)`. -/
theorem uldPos_expansion_2 {Ω : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ : ℝ}
    (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ ω, Continuous (fun s ↦ W s ω))
    (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (ω : Ω) :
    uldPos f γ u W x₀ v₀ t₁ ω = uldPos f γ u W x₀ v₀ t₀ ω +
      (t₁ - t₀) • uldVel f γ u W x₀ v₀ t₀ ω +
      langevinSigma γ u • (∫ r₁ in t₀..t₁, W r₁ ω - W t₀ ω) +
      ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) •
        (-(γ • uldVel f γ u W x₀ v₀ t₀ ω) - u • gradient f (uldPos f γ u W x₀ v₀ t₀ ω)) -
      (γ * langevinSigma γ u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, W r₂ ω - W t₀ ω) +
      uldRemX2 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) :=
  uld_pos_expansion_2 ha2 ha3 (solvesULD_uldPos_uldVel t₁ ha2 γ u hW x₀ v₀) ht₀ ht le_rfl ω

/-- Specialization of `uld_pos_expansion_3` to `(uldPos, uldVel)`. -/
theorem uldPos_expansion_3 {Ω : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ M₃ : ℝ}
    (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    (γ u : ℝ) {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ ω, Continuous (fun s ↦ W s ω))
    (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (ω : Ω) :
    uldPos f γ u W x₀ v₀ t₁ ω = uldPos f γ u W x₀ v₀ t₀ ω +
      (t₁ - t₀) • uldVel f γ u W x₀ v₀ t₀ ω +
      langevinSigma γ u • (∫ r₁ in t₀..t₁, W r₁ ω - W t₀ ω) + ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) •
        (-(γ • uldVel f γ u W x₀ v₀ t₀ ω) - u • gradient f (uldPos f γ u W x₀ v₀ t₀ ω)) -
      (γ * langevinSigma γ u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, W r₂ ω - W t₀ ω) +
      ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) • (γ ^ 2 • uldVel f γ u W x₀ v₀ t₀ ω +
        (γ * u) • gradient f (uldPos f γ u W x₀ v₀ t₀ ω) -
        u • hessian f (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω)) +
      langevinSigma γ u •
        (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, W r₃ ω - W t₀ ω) -
          u • hessian f (uldPos f γ u W x₀ v₀ t₀ ω)
            (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, W r₃ ω - W t₀ ω)) +
      uldRemX3 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) :=
  uld_pos_expansion_3 ha2 ha3 ha4 (solvesULD_uldPos_uldVel t₁ ha2 γ u hW x₀ v₀) ht₀ ht le_rfl ω

/-- Specialization of `uld_vel_expansion_1` to `(uldPos, uldVel)`. -/
theorem uldVel_expansion_1 {Ω : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ}
    (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ) {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : ∀ ω, Continuous (fun s ↦ W s ω)) (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d))
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (ω : Ω) :
    uldVel f γ u W x₀ v₀ t₁ ω = uldVel f γ u W x₀ v₀ t₀ ω +
      langevinSigma γ u • (W t₁ ω - W t₀ ω) + (t₁ - t₀) •
        (-(γ • uldVel f γ u W x₀ v₀ t₀ ω) - u • gradient f (uldPos f γ u W x₀ v₀ t₀ ω)) -
      (γ * langevinSigma γ u) • (∫ r₁ in t₀..t₁, W r₁ ω - W t₀ ω) +
      uldRemV1 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) :=
  uld_vel_expansion_1 ha2 (solvesULD_uldPos_uldVel t₁ ha2 γ u hW x₀ v₀) ht₀ ht le_rfl ω

/-- Specialization of `uld_vel_expansion_2` to `(uldPos, uldVel)`. -/
theorem uldVel_expansion_2 {Ω : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ : ℝ}
    (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ ω, Continuous (fun s ↦ W s ω))
    (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (ω : Ω) :
    uldVel f γ u W x₀ v₀ t₁ ω = uldVel f γ u W x₀ v₀ t₀ ω +
      langevinSigma γ u • (W t₁ ω - W t₀ ω) + (t₁ - t₀) •
        (-(γ • uldVel f γ u W x₀ v₀ t₀ ω) - u • gradient f (uldPos f γ u W x₀ v₀ t₀ ω)) -
      (γ * langevinSigma γ u) • (∫ r₁ in t₀..t₁, W r₁ ω - W t₀ ω) +
      ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) • (γ ^ 2 • uldVel f γ u W x₀ v₀ t₀ ω +
        (γ * u) • gradient f (uldPos f γ u W x₀ v₀ t₀ ω) -
        u • hessian f (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω)) +
      langevinSigma γ u • (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, W r₂ ω - W t₀ ω) -
        u • hessian f (uldPos f γ u W x₀ v₀ t₀ ω)
          (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, W r₂ ω - W t₀ ω)) +
      uldRemV2 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) :=
  uld_vel_expansion_2 ha2 ha3 (solvesULD_uldPos_uldVel t₁ ha2 γ u hW x₀ v₀) ht₀ ht le_rfl ω

/-- Specialization of `uld_vel_expansion_3` to `(uldPos, uldVel)`. -/
theorem uldVel_expansion_3 {Ω : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ M₃ : ℝ}
    (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    (γ u : ℝ) {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ ω, Continuous (fun s ↦ W s ω))
    (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (ω : Ω) :
    uldVel f γ u W x₀ v₀ t₁ ω = uldVel f γ u W x₀ v₀ t₀ ω +
      langevinSigma γ u • (W t₁ ω - W t₀ ω) + (t₁ - t₀) •
        (-(γ • uldVel f γ u W x₀ v₀ t₀ ω) - u • gradient f (uldPos f γ u W x₀ v₀ t₀ ω)) -
      (γ * langevinSigma γ u) • (∫ r₁ in t₀..t₁, W r₁ ω - W t₀ ω) +
      ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) • (γ ^ 2 • uldVel f γ u W x₀ v₀ t₀ ω +
        (γ * u) • gradient f (uldPos f γ u W x₀ v₀ t₀ ω) -
        u • hessian f (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω)) +
      langevinSigma γ u • (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, W r₂ ω - W t₀ ω) -
        u • hessian f (uldPos f γ u W x₀ v₀ t₀ ω)
          (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, W r₂ ω - W t₀ ω)) +
      ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) • (-(γ ^ 3 • uldVel f γ u W x₀ v₀ t₀ ω) -
        (γ ^ 2 * u) • gradient f (uldPos f γ u W x₀ v₀ t₀ ω)) +
      ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) • ((2 * γ * u) • hessian f (uldPos f γ u W x₀ v₀ t₀ ω)
          (uldVel f γ u W x₀ v₀ t₀ ω) + u ^ 2 • hessian f (uldPos f γ u W x₀ v₀ t₀ ω)
            (gradient f (uldPos f γ u W x₀ v₀ t₀ ω)) - u • thirdDeriv f
              (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω)
              (uldVel f γ u W x₀ v₀ t₀ ω)) -
      (γ * langevinSigma γ u) •
        (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, W r₃ ω - W t₀ ω) -
          (2 * u) • hessian f (uldPos f γ u W x₀ v₀ t₀ ω)
            (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, W r₃ ω - W t₀ ω)) -
      (langevinSigma γ u * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
        thirdDeriv f (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ r₂ ω)
          (W r₃ ω - W t₀ ω)) -
      (langevinSigma γ u * u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, thirdDeriv f
        (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω) ((r₂ - t₀) • (W r₂ ω - W t₀ ω))) +
      uldRemV3 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) :=
  uld_vel_expansion_3 ha2 ha3 ha4 (solvesULD_uldPos_uldVel t₁ ha2 γ u hW x₀ v₀) ht₀ ht le_rfl ω

end TaylorExpansions

/-! ### Measurability of ULD Remainder Terms -/

section RemainderMeasurability

section
variable {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ} {t₀ t₁ : ℝ}

private lemma measurable_hessian_apply {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous (hessian f)) {x y : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable[m] x)
    (hy : Measurable[m] y) : Measurable[m] (fun ω ↦ hessian f (x ω) (y ω)) :=
  ((hf.comp continuous_fst).clm_apply continuous_snd).measurable.comp (hx.prodMk hy)

private lemma measurable_thirdDeriv_apply {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous (thirdDeriv f)) {x y z : Ω → EuclideanSpace ℝ (Fin d)}
    (hx : Measurable[m] x) (hy : Measurable[m] y) (hz : Measurable[m] z) :
    Measurable[m] (fun ω ↦ thirdDeriv f (x ω) (y ω) (z ω)) :=
  (((hf.comp continuous_fst).clm_apply (continuous_fst.comp continuous_snd)).clm_apply
    (continuous_snd.comp continuous_snd)).measurable.comp (hx.prodMk (hy.prodMk hz))

private lemma measurable_int2_id (ht : t₀ ≤ t₁) {z : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hz_c : ∀ ω, ContinuousOn (fun r ↦ z r ω) (Icc t₀ t₁))
    (hz_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (z r)) :
    Measurable[m] (fun ω ↦ ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, z r₂ ω) :=
  measurable_iteratedIntegral2_of_continuousOn_of_measurable ht (fun ω ↦ cont2_2 (hz_c ω))
    fun _ _ r₂ hr₂ ↦ hz_m r₂ hr₂

private lemma measurable_int3_id (ht : t₀ ≤ t₁) {z : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hz_c : ∀ ω, ContinuousOn (fun r ↦ z r ω) (Icc t₀ t₁))
    (hz_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (z r)) :
    Measurable[m] (fun ω ↦ ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, z r₃ ω) :=
  measurable_iteratedIntegral3_of_continuousOn_of_measurable ht (fun ω ↦ cont3_22 (hz_c ω))
    fun _ _ _ _ r₃ hr₃ ↦ hz_m r₃ hr₃

private lemma measurable_int4_id (ht : t₀ ≤ t₁) {z : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hz_c : ∀ ω, ContinuousOn (fun r ↦ z r ω) (Icc t₀ t₁))
    (hz_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (z r)) :
    Measurable[m]
      (fun ω ↦ ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, z r₄ ω) :=
  measurable_iteratedIntegral4_of_continuousOn_of_measurable ht (fun ω ↦ cont4_222 (hz_c ω))
    fun _ _ _ _ _ _ r₄ hr₄ ↦ hz_m r₄ hr₄

private lemma measurable_int4_third_self {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (htc : Continuous (thirdDeriv f)) (ht : t₀ ≤ t₁) {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_c : ∀ ω, ContinuousOn (fun r ↦ x r ω) (Icc t₀ t₁))
    (hv_c : ∀ ω, ContinuousOn (fun r ↦ v r ω) (Icc t₀ t₁))
    (hx_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (x r))
    (hv_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (v r)) :
    Measurable[m] (fun ω ↦ ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
      thirdDeriv f (x r₄ ω) (v r₄ ω) (v r₃ ω)) :=
  measurable_iteratedIntegral4_of_continuousOn_of_measurable ht
    (F := fun _ _ r₃ r₄ ω ↦ thirdDeriv f (x r₄ ω) (v r₄ ω) (v r₃ ω))
    (fun ω ↦ ((cont_comp htc (cont4_222 (hx_c ω))).clm_apply
      (cont4_222 (hv_c ω))).clm_apply (cont4_221 (hv_c ω)))
    fun _ _ _ _ r₃ hr₃ r₄ hr₄ ↦ measurable_thirdDeriv_apply htc (hx_m r₄ hr₄) (hv_m r₄ hr₄)
      (hv_m r₃ hr₃)

private lemma measurable_int4_third_const {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (htc : Continuous (thirdDeriv f)) (ht : t₀ ≤ t₁) {x₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : Measurable[m] x₀) {a b : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (ha_c : ∀ ω, ContinuousOn (fun r ↦ a r ω) (Icc t₀ t₁))
    (hb_c : ∀ ω, ContinuousOn (fun r ↦ b r ω) (Icc t₀ t₁))
    (ha_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (a r))
    (hb_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (b r)) :
    Measurable[m] (fun ω ↦ ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
      thirdDeriv f (x₀ ω) (a r₄ ω) (b r₂ ω)) :=
  measurable_iteratedIntegral4_of_continuousOn_of_measurable ht
    (fun ω ↦ (((continuousOn_const (c := thirdDeriv f (x₀ ω))).clm_apply
      (cont4_222 (ha_c ω))).clm_apply (cont4_21 (hb_c ω))))
    fun _ _ r₂ hr₂ _ _ r₄ hr₄ ↦ measurable_thirdDeriv_apply htc hx0 (ha_m r₄ hr₄) (hb_m r₂ hr₂)

private lemma measurable_int3_third_smul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (htc : Continuous (thirdDeriv f)) (ht : t₀ ≤ t₁) {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx0 : Measurable[m] x₀) (hv0 : Measurable[m] v₀) {a : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (ha_c : ∀ ω, ContinuousOn (fun r ↦ a r ω) (Icc t₀ t₁))
    (ha_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (a r)) :
    Measurable[m] (fun ω ↦ ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
      thirdDeriv f (x₀ ω) (a r₃ ω) ((r₂ - t₀) • v₀ ω)) :=
  measurable_iteratedIntegral3_of_continuousOn_of_measurable ht
    (fun ω ↦ ((continuousOn_const (c := thirdDeriv f (x₀ ω))).clm_apply
      (cont3_22 (ha_c ω))).clm_apply
      ((cont_sub (cont3_21 continuousOn_id) (continuousOn_const (c := t₀))).smul
        continuousOn_const))
    fun _ _ r₂ _ r₃ hr₃ ↦ measurable_thirdDeriv_apply htc hx0 (ha_m r₃ hr₃)
      (hv0.const_smul (r₂ - t₀))

end

/-- `m`-measurability of `uldRemX1` under `(A.2)`. -/
theorem measurable_uldRemX1 {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_c : ∀ ω, ContinuousOn (fun r ↦ x r ω) (Icc t₀ t₁))
    (hv_c : ∀ ω, ContinuousOn (fun r ↦ v r ω) (Icc t₀ t₁))
    (hx_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (x r)) (hv_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (v r)) :
    Measurable[m] (fun ω ↦ uldRemX1 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) := by
  simp_rw [uldRemX1_def]
  have mg := measurable_int2_id ht (fun ω ↦ cont_comp ha2.continuous_gradient (hx_c ω))
    fun r hr ↦ ha2.continuous_gradient.measurable.comp (hx_m r hr)
  exact ((measurable_int2_id ht hv_c hv_m).const_smul γ).neg.sub (mg.const_smul u)

/-- `m`-measurability of `uldRemV1` under `(A.2)`. -/
theorem measurable_uldRemV1 {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_c : ∀ ω, ContinuousOn (fun r ↦ x r ω) (Icc t₀ t₁))
    (hv_c : ∀ ω, ContinuousOn (fun r ↦ v r ω) (Icc t₀ t₁))
    (hx_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (x r)) (hv_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (v r)) :
    Measurable[m] (fun ω ↦ uldRemV1 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) := by
  simp_rw [uldRemV1_def]
  have m1 := measurable_int2_id ht hv_c hv_m
  have m2 := measurable_int2_id ht (fun ω ↦ cont_comp ha2.continuous_gradient (hx_c ω))
    fun r hr ↦ ha2.continuous_gradient.measurable.comp (hx_m r hr)
  have m3 := measurable_intervalIntegral_of_continuousOn_of_measurable ht
    (fun ω ↦ cont_sub (cont_comp ha2.continuous_gradient (hx_c ω))
      (continuousOn_const (c := gradient f (x t₀ ω))))
    fun r₁ hr₁ ↦ (ha2.continuous_gradient.measurable.comp (hx_m r₁ hr₁)).sub
      (ha2.continuous_gradient.measurable.comp (hx_m t₀ (left_mem_Icc.mpr ht)))
  exact ((m1.const_smul (γ ^ 2)).add (m2.const_smul (γ * u))).sub (m3.const_smul u)

/-- `m`-measurability of `uldRemX2` under `(A.3)`. -/
theorem measurable_uldRemX2 {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₂ : ℝ} (ha3 : HasPotentialA3 M₂ f) (γ u : ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_c : ∀ ω, ContinuousOn (fun r ↦ x r ω) (Icc t₀ t₁))
    (hv_c : ∀ ω, ContinuousOn (fun r ↦ v r ω) (Icc t₀ t₁))
    (hx_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (x r)) (hv_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (v r)) :
    Measurable[m] (fun ω ↦ uldRemX2 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) := by
  simp_rw [uldRemX2_def]
  have m1 := measurable_int3_id ht hv_c hv_m
  have m2 := measurable_int3_id ht (fun ω ↦ cont_comp ha3.continuous_gradient (hx_c ω))
    fun r hr ↦ ha3.continuous_gradient.measurable.comp (hx_m r hr)
  have m3 := measurable_int3_id ht
    (fun ω ↦ (cont_comp ha3.continuous_hessian (hx_c ω)).clm_apply (hv_c ω))
    fun r hr ↦ measurable_hessian_apply ha3.continuous_hessian (hx_m r hr) (hv_m r hr)
  exact ((m1.const_smul (γ ^ 2)).add (m2.const_smul (γ * u))).sub (m3.const_smul u)

/-- `m`-measurability of `uldRemV2` under `(A.3)`. -/
theorem measurable_uldRemV2 {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₂ : ℝ} (ha3 : HasPotentialA3 M₂ f) (γ u : ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_c : ∀ ω, ContinuousOn (fun r ↦ x r ω) (Icc t₀ t₁))
    (hv_c : ∀ ω, ContinuousOn (fun r ↦ v r ω) (Icc t₀ t₁))
    (hx_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (x r)) (hv_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (v r)) :
    Measurable[m] (fun ω ↦ uldRemV2 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) := by
  simp_rw [uldRemV2_def]
  have mx0 := hx_m t₀ (left_mem_Icc.mpr ht); have hh := ha3.continuous_hessian
  have mv3 := measurable_int3_id ht hv_c hv_m
  have mg3 := measurable_int3_id ht (fun ω ↦ cont_comp ha3.continuous_gradient (hx_c ω))
    fun r hr ↦ ha3.continuous_gradient.measurable.comp (hx_m r hr)
  have mhv3 := measurable_int3_id ht (fun ω ↦ (cont_comp hh (hx_c ω)).clm_apply (hv_c ω))
    fun r hr ↦ measurable_hessian_apply hh (hx_m r hr) (hv_m r hr)
  have mdiff := measurable_int2_id ht
    (fun ω ↦ cont_sub ((cont_comp hh (hx_c ω)).clm_apply (hv_c ω))
      (cont_comp (hessian f (x t₀ ω)).continuous (hv_c ω)))
    fun r hr ↦ (measurable_hessian_apply hh (hx_m r hr) (hv_m r hr)).sub
      (measurable_hessian_apply hh mx0 (hv_m r hr))
  have mt1 := (((mv3.const_smul (γ ^ 2)).sub
    ((measurable_hessian_apply hh mx0 mv3).const_smul u)).const_smul γ).neg
  have mt2 := ((mg3.const_smul (γ ^ 2)).sub
    ((measurable_hessian_apply hh mx0 mg3).const_smul u)).const_smul u
  exact ((mt1.sub mt2).add (mhv3.const_smul (γ * u))).sub (mdiff.const_smul u)

/-- `m`-measurability of `uldRemX3` under `(A.4)`. -/
theorem measurable_uldRemX3 {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₃ : ℝ} (ha4 : HasPotentialA4 M₃ f) (γ u : ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_c : ∀ ω, ContinuousOn (fun r ↦ x r ω) (Icc t₀ t₁))
    (hv_c : ∀ ω, ContinuousOn (fun r ↦ v r ω) (Icc t₀ t₁))
    (hx_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (x r)) (hv_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (v r)) :
    Measurable[m] (fun ω ↦ uldRemX3 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) := by
  simp_rw [uldRemX3_def]
  have mx0 := hx_m t₀ (left_mem_Icc.mpr ht); have hh := ha4.continuous_hessian
  have miv := measurable_int4_id ht hv_c hv_m
  have mig := measurable_int4_id ht (fun ω ↦ cont_comp ha4.continuous_gradient (hx_c ω))
    fun r hr ↦ ha4.continuous_gradient.measurable.comp (hx_m r hr)
  have mihv := measurable_int4_id ht (fun ω ↦ (cont_comp hh (hx_c ω)).clm_apply (hv_c ω))
    fun r hr ↦ measurable_hessian_apply hh (hx_m r hr) (hv_m r hr)
  have m3d := measurable_int4_third_self ha4.continuous_thirdDeriv ht hx_c hv_c hx_m hv_m
  have mt1 := (((miv.const_smul (γ ^ 2)).sub
    ((measurable_hessian_apply hh mx0 miv).const_smul u)).const_smul γ).neg
  have mt2 := ((mig.const_smul (γ ^ 2)).sub
    ((measurable_hessian_apply hh mx0 mig).const_smul u)).const_smul u
  exact ((mt1.sub mt2).add (mihv.const_smul (γ * u))).sub (m3d.const_smul u)

/-- `m`-measurability of `uldRemV3` under `(A.4)`. -/
theorem measurable_uldRemV3 {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₃ : ℝ} (ha4 : HasPotentialA4 M₃ f) (γ u : ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_c : ∀ ω, ContinuousOn (fun r ↦ x r ω) (Icc t₀ t₁))
    (hv_c : ∀ ω, ContinuousOn (fun r ↦ v r ω) (Icc t₀ t₁))
    (hx_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (x r)) (hv_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (v r)) :
    Measurable[m] (fun ω ↦ uldRemV3 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) := by
  simp_rw [uldRemV3_def]
  have mx0 := hx_m t₀ (left_mem_Icc.mpr ht); have mv0 := hv_m t₀ (left_mem_Icc.mpr ht)
  have hgc := ha4.continuous_gradient; have hh := ha4.continuous_hessian
  have htc := ha4.continuous_thirdDeriv
  have hg_c : ∀ ω, ContinuousOn (fun r ↦ gradient f (x r ω)) (Icc t₀ t₁) :=
    fun ω ↦ cont_comp hgc (hx_c ω)
  have hg_m : ∀ r ∈ Icc t₀ t₁, Measurable[m] (fun ω ↦ gradient f (x r ω)) :=
    fun r hr ↦ hgc.measurable.comp (hx_m r hr)
  have miv := measurable_int4_id ht hv_c hv_m; have mig := measurable_int4_id ht hg_c hg_m
  have mihv := measurable_int4_id ht (fun ω ↦ (cont_comp hh (hx_c ω)).clm_apply (hv_c ω))
    fun r hr ↦ measurable_hessian_apply hh (hx_m r hr) (hv_m r hr)
  have m4a := measurable_int4_third_self htc ht hx_c hv_c hx_m hv_m
  have m4b := measurable_int4_third_const htc ht mx0 hv_c hv_c hv_m hv_m
  have m4c := measurable_int4_third_const htc ht mx0 hg_c hv_c hg_m hv_m
  have m3a := measurable_int3_third_smul htc ht mx0 mv0 hv_c hv_m
  have m3b := measurable_int3_third_smul htc ht mx0 mv0 hg_c hg_m
  have m3c := measurable_iteratedIntegral3_of_continuousOn_of_measurable ht
    (fun ω ↦ cont_sub (((cont_comp htc (cont3_22 (hx_c ω))).clm_apply
        (cont3_22 (hv_c ω))).clm_apply (cont3_21 (hv_c ω)))
      (((continuousOn_const (c := thirdDeriv f (x t₀ ω))).clm_apply
        (cont3_22 (hv_c ω))).clm_apply (cont3_21 (hv_c ω))))
    fun _ _ r₂ hr₂ r₃ hr₃ ↦ (measurable_thirdDeriv_apply htc (hx_m r₃ hr₃) (hv_m r₃ hr₃)
      (hv_m r₂ hr₂)).sub (measurable_thirdDeriv_apply htc mx0 (hv_m r₃ hr₃) (hv_m r₂ hr₂))
  have mt1 := ((miv.const_smul (γ ^ 2)).sub
    ((measurable_hessian_apply hh mx0 miv).const_smul (2 * u))).const_smul (γ ^ 2)
  have mt2 := ((mig.const_smul (γ ^ 2)).sub
    ((measurable_hessian_apply hh mx0 mig).const_smul (2 * u))).const_smul (γ * u)
  have mt3 := ((mihv.const_smul (γ ^ 2)).sub
    ((measurable_hessian_apply hh mx0 mihv).const_smul u)).const_smul u
  exact (((((((mt1.add mt2).sub mt3).add (m4a.const_smul (γ * u))).add
    (m4b.const_smul (γ * u))).add (m4c.const_smul (u ^ 2))).add
    (m3a.const_smul (γ * u))).add (m3b.const_smul (u ^ 2))).sub (m3c.const_smul u)

/-- `AEStronglyMeasurable` version of `measurable_uldRemX1` under `(A.2)`. -/
theorem aestronglyMeasurable_uldRemX1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_c : ∀ ω, ContinuousOn (fun r ↦ x r ω) (Icc t₀ t₁))
    (hv_c : ∀ ω, ContinuousOn (fun r ↦ v r ω) (Icc t₀ t₁))
    (hx_m : ∀ r ∈ Icc t₀ t₁, Measurable (x r)) (hv_m : ∀ r ∈ Icc t₀ t₁, Measurable (v r)) :
    AEStronglyMeasurable (fun ω ↦ uldRemX1 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) P :=
  (measurable_uldRemX1 ha2 γ u ht hx_c hv_c hx_m hv_m).aestronglyMeasurable

/-- `AEStronglyMeasurable` version of `measurable_uldRemV1` under `(A.2)`. -/
theorem aestronglyMeasurable_uldRemV1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f) (γ u : ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_c : ∀ ω, ContinuousOn (fun r ↦ x r ω) (Icc t₀ t₁))
    (hv_c : ∀ ω, ContinuousOn (fun r ↦ v r ω) (Icc t₀ t₁))
    (hx_m : ∀ r ∈ Icc t₀ t₁, Measurable (x r)) (hv_m : ∀ r ∈ Icc t₀ t₁, Measurable (v r)) :
    AEStronglyMeasurable (fun ω ↦ uldRemV1 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) P :=
  (measurable_uldRemV1 ha2 γ u ht hx_c hv_c hx_m hv_m).aestronglyMeasurable

/-- `AEStronglyMeasurable` version of `measurable_uldRemX2` under `(A.3)`. -/
theorem aestronglyMeasurable_uldRemX2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₂ : ℝ} (ha3 : HasPotentialA3 M₂ f) (γ u : ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_c : ∀ ω, ContinuousOn (fun r ↦ x r ω) (Icc t₀ t₁))
    (hv_c : ∀ ω, ContinuousOn (fun r ↦ v r ω) (Icc t₀ t₁))
    (hx_m : ∀ r ∈ Icc t₀ t₁, Measurable (x r)) (hv_m : ∀ r ∈ Icc t₀ t₁, Measurable (v r)) :
    AEStronglyMeasurable (fun ω ↦ uldRemX2 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) P :=
  (measurable_uldRemX2 ha3 γ u ht hx_c hv_c hx_m hv_m).aestronglyMeasurable

/-- `AEStronglyMeasurable` version of `measurable_uldRemV2` under `(A.3)`. -/
theorem aestronglyMeasurable_uldRemV2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₂ : ℝ} (ha3 : HasPotentialA3 M₂ f) (γ u : ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_c : ∀ ω, ContinuousOn (fun r ↦ x r ω) (Icc t₀ t₁))
    (hv_c : ∀ ω, ContinuousOn (fun r ↦ v r ω) (Icc t₀ t₁))
    (hx_m : ∀ r ∈ Icc t₀ t₁, Measurable (x r)) (hv_m : ∀ r ∈ Icc t₀ t₁, Measurable (v r)) :
    AEStronglyMeasurable (fun ω ↦ uldRemV2 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) P :=
  (measurable_uldRemV2 ha3 γ u ht hx_c hv_c hx_m hv_m).aestronglyMeasurable

/-- `AEStronglyMeasurable` version of `measurable_uldRemX3` under `(A.4)`. -/
theorem aestronglyMeasurable_uldRemX3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₃ : ℝ} (ha4 : HasPotentialA4 M₃ f) (γ u : ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_c : ∀ ω, ContinuousOn (fun r ↦ x r ω) (Icc t₀ t₁))
    (hv_c : ∀ ω, ContinuousOn (fun r ↦ v r ω) (Icc t₀ t₁))
    (hx_m : ∀ r ∈ Icc t₀ t₁, Measurable (x r)) (hv_m : ∀ r ∈ Icc t₀ t₁, Measurable (v r)) :
    AEStronglyMeasurable (fun ω ↦ uldRemX3 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) P :=
  (measurable_uldRemX3 ha4 γ u ht hx_c hv_c hx_m hv_m).aestronglyMeasurable

/-- `AEStronglyMeasurable` version of `measurable_uldRemV3` under `(A.4)`. -/
theorem aestronglyMeasurable_uldRemV3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₃ : ℝ} (ha4 : HasPotentialA4 M₃ f) (γ u : ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_c : ∀ ω, ContinuousOn (fun r ↦ x r ω) (Icc t₀ t₁))
    (hv_c : ∀ ω, ContinuousOn (fun r ↦ v r ω) (Icc t₀ t₁))
    (hx_m : ∀ r ∈ Icc t₀ t₁, Measurable (x r)) (hv_m : ∀ r ∈ Icc t₀ t₁, Measurable (v r)) :
    AEStronglyMeasurable (fun ω ↦ uldRemV3 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) P :=
  (measurable_uldRemV3 ha4 γ u ht hx_c hv_c hx_m hv_m).aestronglyMeasurable

end RemainderMeasurability

end Papers.arxiv_2508_16485

end
