module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07650.DensityLaws
public import Papers.arxiv_2511_07650.Volterra
public import TauCeti.Probability.Cdf

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Deterministic Volterra Uniqueness and Four-Regime Characterization for Finite-Buffer Queues

Formalizes Section 4.4 and Section 5.2.2 deterministic Volterra theory in `arXiv:2511.07650v2`
(`\label{thm:solVoln}`, `\label{thm:solVolnw}`, `\label{eq:p=z3*la}`,
`\label{eq:rhoVolnbuf}`–`\label{eq:DVolnbuf}`, `\label{eq:rho-c-b}`–`\label{eq:w-c-b}`).

-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

/-- Solution predicate for the `(c, β)`-scaled finite-buffer discontinuous Volterra integral
system on `[0, T]` (`\label{eq:rhown}`–`\label{eq:solbdn}`, `\label{eq:rho-c-b}`). -/
def IsFiniteBufferVolterraSol (T c β r₀ : ℝ) (lam : ℝ → ℝ) (F_lim G : Measure ℝ)
    (ρ η D d z₁ z₂ z₃ : ℝ → ℝ) : Prop :=
  IntegrableOn d (Ioc 0 T) volume ∧ (∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ d u) ∧
    (∀ t ∈ Icc 0 T, D t = ∫ u in Ioc 0 t, d u) ∧ AEStronglyMeasurable z₁ (volume.restrict (Icc 0 T))
    ∧ AEStronglyMeasurable z₂ (volume.restrict (Icc 0 T)) ∧
    AEStronglyMeasurable z₃ (volume.restrict (Icc 0 T)) ∧
    (∀ᵐ u ∂(volume.restrict (Icc 0 T)), ((if ρ u < c then (1 : ℝ) else 0) ≤ z₁ u ∧ z₁ u ≤ 1) ∧
      ((if 0 < η u then (1 : ℝ) else 0) ≤ z₂ u ∧ z₂ u ≤ 1) ∧
      ((if η u < β then (1 : ℝ) else 0) ≤ z₃ u ∧ z₃ u ≤ 1)) ∧
    (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c ∧ 0 ≤ η t ∧ η t ≤ β ∧ η t * (c - ρ t) = 0) ∧
    (∀ t ∈ Icc 0 T, ρ t = min r₀ c * (1 - (cdf F_lim t : ℝ)) + (∫ u in Ioc 0 t,
      z₁ u * (1 - (cdf G (t - u) : ℝ)) * lam u) + ∫ u in Ioc 0 t,
      z₂ u * (1 - (cdf G (t - u) : ℝ)) * d u) ∧ (∀ t ∈ Icc 0 T, η t = max (r₀ - c) 0 +
      (∫ u in Ioc 0 t, (z₃ u - z₁ u) * lam u) - ∫ u in Ioc 0 t, z₂ u * d u) ∧
    (∀ t ∈ Icc 0 T, D t = min r₀ c * (cdf F_lim t : ℝ) + (∫ u in Ioc 0 t,
      z₁ u * (cdf G (t - u) : ℝ) * lam u) + ∫ u in Ioc 0 t, z₂ u * (cdf G (t - u) : ℝ) * d u)

/-- Equivalence unfolding `IsFiniteBufferVolterraSol`. -/
@[simp] theorem isFiniteBufferVolterraSol_iff (T c β r₀ : ℝ) (lam : ℝ → ℝ) (F_lim G : Measure ℝ)
    (ρ η D d z₁ z₂ z₃ : ℝ → ℝ) : IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d z₁ z₂ z₃ ↔
      IntegrableOn d (Ioc 0 T) volume ∧ (∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ d u) ∧
        (∀ t ∈ Icc 0 T, D t = ∫ u in Ioc 0 t, d u) ∧
        AEStronglyMeasurable z₁ (volume.restrict (Icc 0 T)) ∧
        AEStronglyMeasurable z₂ (volume.restrict (Icc 0 T)) ∧
        AEStronglyMeasurable z₃ (volume.restrict (Icc 0 T)) ∧
        (∀ᵐ u ∂(volume.restrict (Icc 0 T)), ((if ρ u < c then (1 : ℝ) else 0) ≤ z₁ u ∧ z₁ u ≤ 1) ∧
          ((if 0 < η u then (1 : ℝ) else 0) ≤ z₂ u ∧ z₂ u ≤ 1) ∧
          ((if η u < β then (1 : ℝ) else 0) ≤ z₃ u ∧ z₃ u ≤ 1)) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c ∧ 0 ≤ η t ∧ η t ≤ β ∧ η t * (c - ρ t) = 0) ∧
        (∀ t ∈ Icc 0 T, ρ t = min r₀ c * (1 - (cdf F_lim t : ℝ)) + (∫ u in Ioc 0 t,
          z₁ u * (1 - (cdf G (t - u) : ℝ)) * lam u) + ∫ u in Ioc 0 t,
          z₂ u * (1 - (cdf G (t - u) : ℝ)) * d u) ∧ (∀ t ∈ Icc 0 T, η t = max (r₀ - c) 0 +
          (∫ u in Ioc 0 t, (z₃ u - z₁ u) * lam u) - ∫ u in Ioc 0 t, z₂ u * d u) ∧
        (∀ t ∈ Icc 0 T, D t = min r₀ c * (cdf F_lim t : ℝ) + (∫ u in Ioc 0 t,
          z₁ u * (cdf G (t - u) : ℝ) * lam u) + ∫ u in Ioc 0 t,
          z₂ u * (cdf G (t - u) : ℝ) * d u) := by rfl

/-- Definitional equation for `IsFiniteBufferVolterraSol`. -/
theorem isFiniteBufferVolterraSol_def (T c β r₀ : ℝ) (lam : ℝ → ℝ) (F_lim G : Measure ℝ)
    (ρ η D d z₁ z₂ z₃ : ℝ → ℝ) : IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d z₁ z₂ z₃ =
      (IntegrableOn d (Ioc 0 T) volume ∧ (∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ d u) ∧
        (∀ t ∈ Icc 0 T, D t = ∫ u in Ioc 0 t, d u) ∧
        AEStronglyMeasurable z₁ (volume.restrict (Icc 0 T)) ∧
        AEStronglyMeasurable z₂ (volume.restrict (Icc 0 T)) ∧
        AEStronglyMeasurable z₃ (volume.restrict (Icc 0 T)) ∧
        (∀ᵐ u ∂(volume.restrict (Icc 0 T)), ((if ρ u < c then (1 : ℝ) else 0) ≤ z₁ u ∧ z₁ u ≤ 1) ∧
          ((if 0 < η u then (1 : ℝ) else 0) ≤ z₂ u ∧ z₂ u ≤ 1) ∧
          ((if η u < β then (1 : ℝ) else 0) ≤ z₃ u ∧ z₃ u ≤ 1)) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c ∧ 0 ≤ η t ∧ η t ≤ β ∧ η t * (c - ρ t) = 0) ∧
        (∀ t ∈ Icc 0 T, ρ t = min r₀ c * (1 - (cdf F_lim t : ℝ)) + (∫ u in Ioc 0 t,
          z₁ u * (1 - (cdf G (t - u) : ℝ)) * lam u) + ∫ u in Ioc 0 t,
          z₂ u * (1 - (cdf G (t - u) : ℝ)) * d u) ∧ (∀ t ∈ Icc 0 T, η t = max (r₀ - c) 0 +
          (∫ u in Ioc 0 t, (z₃ u - z₁ u) * lam u) - ∫ u in Ioc 0 t, z₂ u * d u) ∧
        (∀ t ∈ Icc 0 T, D t = min r₀ c * (cdf F_lim t : ℝ) + (∫ u in Ioc 0 t,
          z₁ u * (cdf G (t - u) : ℝ) * lam u) + ∫ u in Ioc 0 t,
          z₂ u * (cdf G (t - u) : ℝ) * d u)) := by rfl

section Helpers

private lemma abs_min_sub_min_le (x y c : ℝ) : |min x c - min y c| ≤ |x - y| := by
  rw [abs_le]; rcases le_total x c with hx | hx <;> rcases le_total y c with hy | hy <;>
    simp only [min_eq_left, min_eq_right, hx, hy] <;> constructor <;>
    linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private lemma state_rho_eq_min {ρ η c : ℝ} (hρ : ρ ≤ c) (hη : 0 ≤ η) (hc : η * (c - ρ) = 0) :
    ρ = min (ρ + η) c := by
  rcases mul_eq_zero.mp hc with h0 | hcρ
  · rw [h0, add_zero, min_eq_left hρ]
  · rw [show ρ = c by linarith, min_eq_right (le_add_of_nonneg_right hη)]

private lemma state_eta_lt_of_sum_lt {ρ η c β : ℝ} (hβ : 0 < β) (hc : η * (c - ρ) = 0)
    (hs : ρ + η < c + β) : η < β := by
  by_contra h; push Not at h
  have := (mul_eq_zero.mp hc).resolve_left (hβ.trans_le h).ne'; linarith

private lemma state_four_cases {ρ η c β : ℝ} (hρ : ρ ≤ c) (hη0 : 0 ≤ η) (hηβ : η ≤ β)
    (hc : η * (c - ρ) = 0) :
    (ρ < c ∧ η = 0) ∨ (ρ = c ∧ η = 0) ∨ (ρ = c ∧ 0 < η ∧ η < β) ∨ (ρ = c ∧ η = β) := by
  rcases eq_or_lt_of_le hη0 with h0 | hp
  · exact (lt_or_eq_of_le hρ).imp (fun h ↦ ⟨h, h0.symm⟩) fun h ↦ Or.inl ⟨h, h0.symm⟩
  · have hρc : ρ = c := by linarith [(mul_eq_zero.mp hc).resolve_left hp.ne']
    exact Or.inr (Or.inr ((lt_or_eq_of_le hηβ).imp (fun h ↦ ⟨hρc, hp, h⟩) fun h ↦ ⟨hρc, h⟩))

private lemma ae_01_env₃ {T c β : ℝ} {ρ η z₁ z₂ z₃ : ℝ → ℝ}
    (hz : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), ((if ρ u < c then (1 : ℝ) else 0) ≤ z₁ u ∧ z₁ u ≤ 1) ∧
      ((if 0 < η u then (1 : ℝ) else 0) ≤ z₂ u ∧ z₂ u ≤ 1) ∧
      ((if η u < β then (1 : ℝ) else 0) ≤ z₃ u ∧ z₃ u ≤ 1)) :
    (∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ z₁ u ∧ z₁ u ≤ 1) ∧
      (∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ z₂ u ∧ z₂ u ≤ 1) ∧
      (∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ z₃ u ∧ z₃ u ≤ 1) :=
  ⟨hz.mono fun _ h ↦ ⟨le_trans (by split_ifs <;> norm_num) h.1.1, h.1.2⟩,
   hz.mono fun _ h ↦ ⟨le_trans (by split_ifs <;> norm_num) h.2.1.1, h.2.1.2⟩,
   hz.mono fun _ h ↦ ⟨le_trans (by split_ifs <;> norm_num) h.2.2.1, h.2.2.2⟩⟩

private lemma setIntegral_Ioc_sub {T : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 T) volume)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (∫ u in Ioc 0 b, f u) - ∫ u in Ioc 0 a, f u = ∫ u in Ioc a b, f u := by
  have hun := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hf.mono_set (Ioc_subset_Ioc_right (hab.trans hb)))
    (hf.mono_set ((Ioc_subset_Ioc_left ha).trans (Ioc_subset_Ioc_right hb)))
  rw [Ioc_union_Ioc_eq_Ioc ha hab] at hun; linarith

private lemma int_mul_01 {T : ℝ} {w φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioc 0 T) volume)
    (hφ_nn : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ φ u)
    (hw_m : AEStronglyMeasurable w (volume.restrict (Icc 0 T)))
    (hw_bd : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ w u ∧ w u ≤ 1) :
    IntegrableOn (fun u ↦ w u * φ u) (Ioc 0 T) volume := by
  rw [IntegrableOn, restrict_Ioc_eq_restrict_Icc] at hφ ⊢
  refine hφ.mono' (hw_m.mul hφ.aestronglyMeasurable) ((hw_bd.and hφ_nn).mono fun u ⟨hw, h⟩ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg h]
  exact mul_le_of_le_one_left h hw.2

private lemma int_kern_mul {T : ℝ} {w φ K : ℝ → ℝ} (hφ : IntegrableOn φ (Ioc 0 T) volume)
    (hφ_nn : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ φ u)
    (hw_m : AEStronglyMeasurable w (volume.restrict (Icc 0 T)))
    (hw_bd : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ w u ∧ w u ≤ 1) (hK_m : Measurable K)
    (hK_bd : ∀ x, 0 ≤ K x ∧ K x ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun u ↦ w u * K (t - u) * φ u) (Ioc 0 t) volume := by
  have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hφs := hφ.mono_set (Ioc_subset_Ioc_right ht.2)
  refine hφs.mono' (((hw_m.mono_measure (Measure.restrict_mono hsub le_rfl)).mul
    (hK_m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
      hφs.aestronglyMeasurable) ((ae_restrict_of_ae_restrict_of_subset hsub
        (hw_bd.and hφ_nn)).mono fun u ⟨hw, h⟩ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg (hK_bd _).1,
    abs_of_nonneg h]
  exact mul_le_of_le_one_left h ((mul_le_of_le_one_right hw.1 (hK_bd _).2).trans hw.2)

private lemma int_surv_add_cdf {T : ℝ} {w φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioc 0 T) volume)
    (hφ_nn : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ φ u)
    (hw_m : AEStronglyMeasurable w (volume.restrict (Icc 0 T)))
    (hw_bd : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ w u ∧ w u ≤ 1) (G : Measure ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 T) : (∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * φ u) +
      (∫ u in Ioc 0 t, w u * (cdf G (t - u) : ℝ) * φ u) = ∫ u in Ioc 0 t, w u * φ u := by
  have hm : Measurable (fun x : ℝ ↦ (cdf G x : ℝ)) := (monotone_cdf G).measurable
  rw [← integral_add (int_kern_mul hφ hφ_nn hw_m hw_bd (K := fun x ↦ 1 - (cdf G x : ℝ))
    (measurable_const.sub hm) (fun x ↦ ⟨sub_nonneg.mpr (cdf_le_one G x),
      sub_le_self 1 (cdf_nonneg G x)⟩) ht)
    (int_kern_mul hφ hφ_nn hw_m hw_bd hm (fun x ↦ ⟨cdf_nonneg G x, cdf_le_one G x⟩) ht)]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring

private lemma int_kern_sum {T : ℝ} {z₁ z₂ lam d K : ℝ → ℝ}
    (hlam_i : IntegrableOn lam (Ioc 0 T) volume)
    (hlam_nn : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ lam u)
    (hd_i : IntegrableOn d (Ioc 0 T) volume) (hd_nn : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ d u)
    (hz₁_m : AEStronglyMeasurable z₁ (volume.restrict (Icc 0 T)))
    (hz₁_01 : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ z₁ u ∧ z₁ u ≤ 1)
    (hz₂_m : AEStronglyMeasurable z₂ (volume.restrict (Icc 0 T)))
    (hz₂_01 : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ z₂ u ∧ z₂ u ≤ 1) (hK_m : Measurable K)
    (hK_bd : ∀ x, 0 ≤ K x ∧ K x ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ u in Ioc 0 t, z₁ u * K (t - u) * lam u) + (∫ u in Ioc 0 t, z₂ u * K (t - u) * d u) =
      ∫ u in Ioc 0 t, (z₁ u * lam u + z₂ u * d u) * K (t - u) := by
  rw [← integral_add (int_kern_mul hlam_i hlam_nn hz₁_m hz₁_01 hK_m hK_bd ht)
    (int_kern_mul hd_i hd_nn hz₂_m hz₂_01 hK_m hK_bd ht)]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring

private lemma int_eta_flux_eq {t : ℝ} {lam d w₁ w₂ w₃ : ℝ → ℝ}
    (h1 : IntegrableOn (fun u ↦ w₁ u * lam u) (Ioc 0 t) volume)
    (h2 : IntegrableOn (fun u ↦ w₂ u * d u) (Ioc 0 t) volume)
    (h3 : IntegrableOn (fun u ↦ w₃ u * lam u) (Ioc 0 t) volume) :
    (∫ u in Ioc 0 t, (w₃ u - w₁ u) * lam u) - ∫ u in Ioc 0 t, w₂ u * d u =
      (∫ u in Ioc 0 t, w₃ u * lam u) - ∫ u in Ioc 0 t, (w₁ u * lam u + w₂ u * d u) := by
  have hsub : ∫ u in Ioc 0 t, (w₃ u - w₁ u) * lam u = (∫ u in Ioc 0 t, w₃ u * lam u) -
      ∫ u in Ioc 0 t, w₁ u * lam u := by
    rw [← integral_sub h3 h1]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  linarith [(integral_add h1 h2).symm]

private lemma ae_hasDerivAt_const_add_Ioc {T c : ℝ} (hT : 0 ≤ T) {F φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioc 0 T) volume) (hF : ∀ t ∈ Icc 0 T, F t = c + ∫ s in Ioc 0 t, φ s) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), HasDerivAt F (φ t) t := by
  filter_upwards [ae_hasDerivAt_integral_Ioc hT hφ, ae_restrict_mem measurableSet_Ioo]
    with t hdt htI
  exact (HasDerivAt.const_add c hdt).congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioo_mem_nhds htI.1 htI.2) fun s hs ↦ hF s ⟨hs.1.le, hs.2.le⟩)

private lemma ae_eq_of_int_Ioc_eq {T : ℝ} (hT : 0 ≤ T) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IntegrableOn f₁ (Ioc 0 T) volume) (hf₂ : IntegrableOn f₂ (Ioc 0 T) volume)
    (heq : ∀ t ∈ Icc 0 T, (∫ u in Ioc 0 t, f₁ u) = ∫ u in Ioc 0 t, f₂ u) :
    f₁ =ᵐ[volume.restrict (Icc 0 T)] f₂ := by
  have hae : (fun u ↦ f₁ u - f₂ u) =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
    filter_upwards [ae_hasDerivAt_integral_Ioc hT (hf₁.sub hf₂), ae_restrict_mem measurableSet_Ioo]
      with t hdt htI
    exact hdt.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.mono
      (Ioo_mem_nhds htI.1 htI.2) fun s hs ↦ by
        change (∫ u in Ioc 0 s, (f₁ u - f₂ u)) = 0
        rw [integral_sub (hf₁.mono_set (Ioc_subset_Ioc_right hs.2.le))
          (hf₂.mono_set (Ioc_subset_Ioc_right hs.2.le)), heq s ⟨hs.1.le, hs.2.le⟩, sub_self]))
  rw [restrict_Ioo_eq_restrict_Icc] at hae; exact hae.mono fun _ hu ↦ sub_eq_zero.mp hu

end Helpers

/-- Service-plus-departure conservation law `\label{eq:rho+D}`:
`ρ t + D t = min r₀ c + ∫ u in Ioc 0 t, (z₁ u * lam u + z₂ u * d u)` for all `t ∈ [0, T]`. -/
theorem IsFiniteBufferVolterraSol.rho_add_D_eq {T c β r₀ : ℝ} {lam : ℝ → ℝ}
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : IntegrableOn lam (Ioc 0 T) volume)
    {F_lim G : Measure ℝ} {ρ η D d z₁ z₂ z₃ : ℝ → ℝ}
    (hsol : IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d z₁ z₂ z₃) :
    ∀ t ∈ Icc 0 T, ρ t + D t = min r₀ c + ∫ u in Ioc 0 t, (z₁ u * lam u + z₂ u * d u) := by
  rw [isFiniteBufferVolterraSol_iff] at hsol
  obtain ⟨hd_i, hd_nn, _, hz₁_m, hz₂_m, _, hz_env, _, hρ_eq, _, hD_eq⟩ := hsol
  obtain ⟨hz₁_01, hz₂_01, _⟩ := ae_01_env₃ hz_env
  have hlam_ae : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ lam u := ae_of_all _ hlam_nn
  intro t ht; linarith [hρ_eq t ht, hD_eq t ht, int_surv_add_cdf hlam_int hlam_ae hz₁_m hz₁_01 G ht,
    int_surv_add_cdf hd_i hd_nn hz₂_m hz₂_01 G ht,
    integral_add ((int_mul_01 hlam_int hlam_ae hz₁_m hz₁_01).mono_set (Ioc_subset_Ioc_right ht.2))
      ((int_mul_01 hd_i hd_nn hz₂_m hz₂_01).mono_set (Ioc_subset_Ioc_right ht.2))]

/-- Total-system conservation law `\label{eq:rho+eta+D}`:
`ρ t + η t + D t = r₀ + ∫ u in Ioc 0 t, z₃ u * lam u` for all `t ∈ [0, T]`. -/
theorem IsFiniteBufferVolterraSol.rho_add_eta_add_D_eq {T c β r₀ : ℝ} {lam : ℝ → ℝ}
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : IntegrableOn lam (Ioc 0 T) volume)
    {F_lim G : Measure ℝ} {ρ η D d z₁ z₂ z₃ : ℝ → ℝ}
    (hsol : IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d z₁ z₂ z₃) :
    ∀ t ∈ Icc 0 T, ρ t + η t + D t = r₀ + ∫ u in Ioc 0 t, z₃ u * lam u := by
  have hρD := hsol.rho_add_D_eq hlam_nn hlam_int; rw [isFiniteBufferVolterraSol_iff] at hsol
  obtain ⟨hd_i, hd_nn, _, hz₁_m, hz₂_m, hz₃_m, hz_env, _, _, hη_eq, _⟩ := hsol
  obtain ⟨hz₁_01, hz₂_01, hz₃_01⟩ := ae_01_env₃ hz_env
  have hlam_ae : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ lam u := ae_of_all _ hlam_nn
  have hmin : min r₀ c + max (r₀ - c) 0 = r₀ := by
    rcases le_total r₀ c with h | h <;> [rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h),
      add_zero]; (rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring)]
  intro t ht; linarith [hρD t ht, hη_eq t ht, hmin, int_eta_flux_eq
    ((int_mul_01 hlam_int hlam_ae hz₁_m hz₁_01).mono_set (Ioc_subset_Ioc_right ht.2))
    ((int_mul_01 hd_i hd_nn hz₂_m hz₂_01).mono_set (Ioc_subset_Ioc_right ht.2))
    ((int_mul_01 hlam_int hlam_ae hz₃_m hz₃_01).mono_set (Ioc_subset_Ioc_right ht.2))]

/-- Continuity of `(ρ, η, D)` on `[0, T]` for any solution of `IsFiniteBufferVolterraSol`. -/
theorem IsFiniteBufferVolterraSol.continuousOn {T c β r₀ : ℝ} (hT : 0 ≤ T) {lam : ℝ → ℝ}
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : IntegrableOn lam (Ioc 0 T) volume)
    {F_lim G : Measure ℝ} {ρ η D d z₁ z₂ z₃ : ℝ → ℝ}
    (hsol : IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d z₁ z₂ z₃) :
    ContinuousOn ρ (Icc 0 T) ∧ ContinuousOn η (Icc 0 T) ∧ ContinuousOn D (Icc 0 T) := by
  have hρD := hsol.rho_add_D_eq hlam_nn hlam_int; rw [isFiniteBufferVolterraSol_iff] at hsol
  obtain ⟨hd_i, hd_nn, hD_i, hz₁_m, hz₂_m, hz₃_m, hz_env, _, _, hη_eq, _⟩ := hsol
  obtain ⟨hz₁_01, hz₂_01, hz₃_01⟩ := ae_01_env₃ hz_env
  have hlam_ae : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ lam u := ae_of_all _ hlam_nn
  have hz₁l := int_mul_01 hlam_int hlam_ae hz₁_m hz₁_01
  have hz₂d := int_mul_01 hd_i hd_nn hz₂_m hz₂_01
  have h31 : IntegrableOn (fun u ↦ (z₃ u - z₁ u) * lam u) (Ioc 0 T) volume :=
    ((int_mul_01 hlam_int hlam_ae hz₃_m hz₃_01).sub hz₁l).congr_fun
      (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioc
  have hD_c := (continuousOn_integral_Ioc hT hd_i).congr fun t ht ↦ hD_i t ht
  exact ⟨(((continuousOn_const (c := min r₀ c)).add (continuousOn_integral_Ioc hT
      (hz₁l.add hz₂d))).sub hD_c).congr fun t ht ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply]; linarith [hρD t ht],
    (((continuousOn_const (c := max (r₀ - c) 0)).add (continuousOn_integral_Ioc hT h31)).sub
      (continuousOn_integral_Ioc hT hz₂d)).congr fun t ht ↦ hη_eq t ht, hD_c⟩

/-- Canonical server-admission selector `w_{c,β}^1` (`\label{eq:z123-sp}`, `\label{eq:w-c-b}`). -/
def fbCanonicalZ1 (c : ℝ) (ρ η : ℝ → ℝ) (t : ℝ) : ℝ := if ρ t < c ∨ η t = 0 then 1 else 0

/-- Definitional equation for `fbCanonicalZ1`. -/
theorem fbCanonicalZ1_def (c : ℝ) (ρ η : ℝ → ℝ) (t : ℝ) :
    fbCanonicalZ1 c ρ η t = if ρ t < c ∨ η t = 0 then 1 else 0 := by rfl

/-- Under `η t * (c - ρ t) = 0`, `fbCanonicalZ1 c ρ η t = if η t = 0 then 1 else 0`. -/
theorem fbCanonicalZ1_eq_ite_eta_zero {c : ℝ} {ρ η : ℝ → ℝ} {t : ℝ}
    (hcompl : η t * (c - ρ t) = 0) : fbCanonicalZ1 c ρ η t = if η t = 0 then 1 else 0 := by
  rw [fbCanonicalZ1_def]; by_cases hη : η t = 0; · simp [hη]
  · simp [hη, show ¬ ρ t < c by linarith [(mul_eq_zero.mp hcompl).resolve_left hη]]

/-- Pointwise `[0, 1]` and envelope bounds for `fbCanonicalZ1`. -/
theorem fbCanonicalZ1_bounds (c : ℝ) (ρ η : ℝ → ℝ) (t : ℝ) :
    (0 ≤ fbCanonicalZ1 c ρ η t ∧ fbCanonicalZ1 c ρ η t ≤ 1) ∧
      (if ρ t < c then (1 : ℝ) else 0) ≤ fbCanonicalZ1 c ρ η t := by
  rw [fbCanonicalZ1_def]; by_cases hρ : ρ t < c <;> [simp [hρ];
    (by_cases hη : η t = 0 <;> simp [hρ, hη])]

/-- Canonical buffer-to-server selector `w_{c,β}^2` (`\label{eq:z123-sp}`, `\label{eq:w-c-b}`). -/
def fbCanonicalZ2 (η : ℝ → ℝ) (t : ℝ) : ℝ := if 0 < η t then 1 else 0

/-- Definitional equation for `fbCanonicalZ2`. -/
theorem fbCanonicalZ2_def (η : ℝ → ℝ) (t : ℝ) :
    fbCanonicalZ2 η t = if 0 < η t then 1 else 0 := by rfl

/-- Pointwise `[0, 1]` and envelope bounds for `fbCanonicalZ2`. -/
theorem fbCanonicalZ2_bounds (η : ℝ → ℝ) (t : ℝ) :
    (0 ≤ fbCanonicalZ2 η t ∧ fbCanonicalZ2 η t ≤ 1) ∧
      (if 0 < η t then (1 : ℝ) else 0) ≤ fbCanonicalZ2 η t := by
  rw [fbCanonicalZ2_def]; split_ifs <;> norm_num

/-- Canonical buffer-admission selector `w_{c,β}^3` (`\label{eq:z123-sp}`, `\label{eq:w-c-b}`). -/
def fbCanonicalZ3 (c β : ℝ) (lam ρ η d : ℝ → ℝ) (t : ℝ) : ℝ :=
  if ρ t = c ∧ η t = β then if lam t = 0 then 1 else min (d t / lam t) 1 else 1

/-- Definitional equation for `fbCanonicalZ3`. -/
theorem fbCanonicalZ3_def (c β : ℝ) (lam ρ η d : ℝ → ℝ) (t : ℝ) :
    fbCanonicalZ3 c β lam ρ η d t =
      if ρ t = c ∧ η t = β then if lam t = 0 then 1 else min (d t / lam t) 1 else 1 := by rfl

/-- Pointwise `[0, 1]` and envelope bounds for `fbCanonicalZ3` when `0 ≤ lam t` and `0 ≤ d t`. -/
theorem fbCanonicalZ3_bounds_of_nonneg (c β : ℝ) {lam ρ η d : ℝ → ℝ} {t : ℝ}
    (hlam : 0 ≤ lam t) (hd : 0 ≤ d t) :
    (0 ≤ fbCanonicalZ3 c β lam ρ η d t ∧ fbCanonicalZ3 c β lam ρ η d t ≤ 1) ∧
      (if η t < β then (1 : ℝ) else 0) ≤ fbCanonicalZ3 c β lam ρ η d t := by
  rw [fbCanonicalZ3_def]; by_cases hst : ρ t = c ∧ η t = β
  · by_cases hl0 : lam t = 0 <;> [simp [hst, hl0];
      (simp only [hst, and_self, lt_irrefl, ↓reduceIte, hl0]; exact ⟨⟨le_min (div_nonneg hd hlam)
        zero_le_one, min_le_right _ _⟩, le_min (div_nonneg hd hlam) zero_le_one⟩)]
  · simp only [hst, ↓reduceIte]; exact ⟨⟨zero_le_one, le_rfl⟩, by split_ifs <;> norm_num⟩

private lemma fbCanonical_meas_env {T c β : ℝ} {lam ρ η d : ℝ → ℝ} (hlam_m : Measurable lam)
    (hlam_nn : ∀ u, 0 ≤ lam u) (hρ_a : AEStronglyMeasurable ρ (volume.restrict (Icc 0 T)))
    (hη_a : AEStronglyMeasurable η (volume.restrict (Icc 0 T)))
    (hd_a : AEStronglyMeasurable d (volume.restrict (Icc 0 T)))
    (hd_nn : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ d u) :
    AEStronglyMeasurable (fbCanonicalZ1 c ρ η) (volume.restrict (Icc 0 T)) ∧
      AEStronglyMeasurable (fbCanonicalZ2 η) (volume.restrict (Icc 0 T)) ∧
      AEStronglyMeasurable (fbCanonicalZ3 c β lam ρ η d) (volume.restrict (Icc 0 T)) ∧
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)),
        ((if ρ u < c then (1 : ℝ) else 0) ≤ fbCanonicalZ1 c ρ η u ∧ fbCanonicalZ1 c ρ η u ≤ 1) ∧
        ((if 0 < η u then (1 : ℝ) else 0) ≤ fbCanonicalZ2 η u ∧ fbCanonicalZ2 η u ≤ 1) ∧
        ((if η u < β then (1 : ℝ) else 0) ≤ fbCanonicalZ3 c β lam ρ η d u ∧
          fbCanonicalZ3 c β lam ρ η d u ≤ 1) := by
  have hρ_m := hρ_a.stronglyMeasurable_mk.measurable
  have hη_m := hη_a.stronglyMeasurable_mk.measurable
  have h1 : Measurable (fun t ↦ if hρ_a.mk ρ t < c ∨ hη_a.mk η t = 0 then (1 : ℝ) else 0) :=
    Measurable.ite ((measurableSet_lt hρ_m (measurable_const (a := c))).union
      (measurableSet_eq_fun hη_m (measurable_const (a := (0 : ℝ)))))
      (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ)))
  have h2 : Measurable (fun t ↦ if 0 < hη_a.mk η t then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt (measurable_const (a := (0 : ℝ))) hη_m)
      (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ)))
  have h3 : Measurable (fun t ↦ if hρ_a.mk ρ t = c ∧ hη_a.mk η t = β then
      if lam t = 0 then (1 : ℝ) else min (hd_a.mk d t / lam t) 1 else 1) :=
    Measurable.ite ((measurableSet_eq_fun hρ_m (measurable_const (a := c))).inter
      (measurableSet_eq_fun hη_m (measurable_const (a := β))))
      (Measurable.ite (measurableSet_eq_fun hlam_m (measurable_const (a := (0 : ℝ))))
        (measurable_const (a := (1 : ℝ)))
        ((hd_a.stronglyMeasurable_mk.measurable.div hlam_m).min
          (measurable_const (a := (1 : ℝ)))))
      (measurable_const (a := (1 : ℝ)))
  refine ⟨h1.aestronglyMeasurable.congr ((hρ_a.ae_eq_mk.and hη_a.ae_eq_mk).mono fun t ⟨a, b⟩ ↦ by
      dsimp only; rw [fbCanonicalZ1_def, ← a, ← b]),
    h2.aestronglyMeasurable.congr (hη_a.ae_eq_mk.mono fun t b ↦ by
      dsimp only; rw [fbCanonicalZ2_def, ← b]),
    h3.aestronglyMeasurable.congr ((hρ_a.ae_eq_mk.and (hη_a.ae_eq_mk.and hd_a.ae_eq_mk)).mono
      fun t ⟨a, b, d0⟩ ↦ by
        dsimp only; rw [fbCanonicalZ3_def, ← a, ← b, ← d0]),
    hd_nn.mono fun u hdu ↦ ⟨⟨(fbCanonicalZ1_bounds c ρ η u).2, (fbCanonicalZ1_bounds c ρ η u).1.2⟩,
      ⟨(fbCanonicalZ2_bounds η u).2, (fbCanonicalZ2_bounds η u).1.2⟩,
      ⟨(fbCanonicalZ3_bounds_of_nonneg c β (hlam_nn u) hdu).2,
        (fbCanonicalZ3_bounds_of_nonneg c β (hlam_nn u) hdu).1.2⟩⟩⟩

private lemma sol_of_ae_flux {T c β r₀ : ℝ} {lam : ℝ → ℝ}
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : IntegrableOn lam (Ioc 0 T) volume)
    {F_lim G : Measure ℝ} {ρ η D d z₁ z₂ z₃ d' w₁ w₂ w₃ : ℝ → ℝ}
    (hsol : IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d z₁ z₂ z₃)
    (hd'_ae : d =ᵐ[volume.restrict (Icc 0 T)] d')
    (hd'_nn : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ d' u)
    (hw₁_m : AEStronglyMeasurable w₁ (volume.restrict (Icc 0 T)))
    (hw₂_m : AEStronglyMeasurable w₂ (volume.restrict (Icc 0 T)))
    (hw₃_m : AEStronglyMeasurable w₃ (volume.restrict (Icc 0 T)))
    (hw_env : ∀ᵐ u ∂(volume.restrict (Icc 0 T)),
      ((if ρ u < c then (1 : ℝ) else 0) ≤ w₁ u ∧ w₁ u ≤ 1) ∧
      ((if 0 < η u then (1 : ℝ) else 0) ≤ w₂ u ∧ w₂ u ≤ 1) ∧
      ((if η u < β then (1 : ℝ) else 0) ≤ w₃ u ∧ w₃ u ≤ 1))
    (hw₃_lam : (fun u ↦ w₃ u * lam u) =ᵐ[volume.restrict (Icc 0 T)] fun u ↦ z₃ u * lam u)
    (hw₁₂_q : (fun u ↦ w₁ u * lam u + w₂ u * d' u) =ᵐ[volume.restrict (Icc 0 T)]
      fun u ↦ z₁ u * lam u + z₂ u * d u) :
    IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d' w₁ w₂ w₃ := by
  rw [isFiniteBufferVolterraSol_iff] at hsol ⊢
  obtain ⟨hd_i, hd_nn, hD_i, hz₁_m, hz₂_m, hz₃_m, hz_env, hst, hρ_eq, hη_eq, hD_eq⟩ := hsol
  obtain ⟨hz₁_01, hz₂_01, hz₃_01⟩ := ae_01_env₃ hz_env
  obtain ⟨hw₁_01, hw₂_01, hw₃_01⟩ := ae_01_env₃ hw_env
  have hlam_ae : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ lam u := ae_of_all _ hlam_nn
  have hd'_i : IntegrableOn d' (Ioc 0 T) volume :=
    hd_i.congr_fun_ae (by rw [restrict_Ioc_eq_restrict_Icc]; exact hd'_ae)
  have hcdf_m : Measurable (fun x : ℝ ↦ (cdf G x : ℝ)) := (monotone_cdf G).measurable
  have hkern {K : ℝ → ℝ} (hKm : Measurable K) (hKbd : ∀ x, 0 ≤ K x ∧ K x ≤ 1) {t : ℝ}
      (ht : t ∈ Icc 0 T) : (∫ u in Ioc 0 t, z₁ u * K (t - u) * lam u) +
        (∫ u in Ioc 0 t, z₂ u * K (t - u) * d u) = (∫ u in Ioc 0 t, w₁ u * K (t - u) * lam u) +
          ∫ u in Ioc 0 t, w₂ u * K (t - u) * d' u := by
    rw [int_kern_sum hlam_int hlam_ae hd_i hd_nn hz₁_m hz₁_01 hz₂_m hz₂_01 hKm hKbd ht,
      int_kern_sum hlam_int hlam_ae hd'_i hd'_nn hw₁_m hw₁_01 hw₂_m hw₂_01 hKm hKbd ht]
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hw₁₂_q.symm).mono
      fun _ hu ↦ by dsimp only at hu ⊢; rw [hu])
  refine ⟨hd'_i, hd'_nn, fun t ht ↦ ?_, hw₁_m, hw₂_m, hw₃_m, hw_env, hst, fun t ht ↦ ?_,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩ <;>
    have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  · rw [hD_i t ht]; exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hd'_ae)
  · have hk := hkern (K := fun x ↦ 1 - (cdf G x : ℝ)) (measurable_const.sub hcdf_m)
      (fun x ↦ ⟨sub_nonneg.mpr (cdf_le_one G x), sub_le_self 1 (cdf_nonneg G x)⟩) ht
    change _ = _ at hk; rw [hρ_eq t ht, add_assoc, add_assoc, hk]
  · rw [hη_eq t ht, add_sub_assoc, add_sub_assoc,
      int_eta_flux_eq ((int_mul_01 hlam_int hlam_ae hz₁_m hz₁_01).mono_set
        (Ioc_subset_Ioc_right ht.2)) ((int_mul_01 hd_i hd_nn hz₂_m hz₂_01).mono_set
          (Ioc_subset_Ioc_right ht.2)) ((int_mul_01 hlam_int hlam_ae hz₃_m hz₃_01).mono_set
            (Ioc_subset_Ioc_right ht.2)),
      int_eta_flux_eq ((int_mul_01 hlam_int hlam_ae hw₁_m hw₁_01).mono_set
        (Ioc_subset_Ioc_right ht.2)) ((int_mul_01 hd'_i hd'_nn hw₂_m hw₂_01).mono_set
          (Ioc_subset_Ioc_right ht.2)) ((int_mul_01 hlam_int hlam_ae hw₃_m hw₃_01).mono_set
            (Ioc_subset_Ioc_right ht.2))]
    congr 1; exact congrArg₂ (· - ·)
      (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hw₃_lam.symm))
      (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hw₁₂_q.symm))
  · rw [hD_eq t ht, add_assoc, add_assoc,
      hkern hcdf_m (fun x ↦ ⟨cdf_nonneg G x, cdf_le_one G x⟩) ht]

section Deterministic

variable {T : ℝ} (hT : 0 ≤ T) {lam : ℝ → ℝ}
  (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : IntegrableOn lam (Ioc 0 T) volume)
  {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
include hT hlam_nn hlam_int hG

/-- Uniqueness for the `(c, β)`-scaled finite-buffer Volterra system: any two solutions of
`IsFiniteBufferVolterraSol T c β r₀ lam F_lim G` have identical `(ρ, η, D)` on `[0, T]` and a.e.
equal `d`, `z₃ * lam`, and `z₁ * lam + z₂ * d` on `[0, T]`. -/
theorem finiteBuffer_volterra_unique_of_cap {c β r₀ : ℝ} (hβ : 0 < β) {F_lim : Measure ℝ}
    {ρ₁ η₁ D₁ d₁ z₁₁ z₁₂ z₁₃ ρ₂ η₂ D₂ d₂ z₂₁ z₂₂ z₂₃ : ℝ → ℝ}
    (hsol₁ : IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ₁ η₁ D₁ d₁ z₁₁ z₁₂ z₁₃)
    (hsol₂ : IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ₂ η₂ D₂ d₂ z₂₁ z₂₂ z₂₃) :
    (∀ t ∈ Icc 0 T, ρ₁ t = ρ₂ t ∧ η₁ t = η₂ t ∧ D₁ t = D₂ t) ∧
      d₁ =ᵐ[volume.restrict (Icc 0 T)] d₂ ∧
      ((fun u ↦ z₁₃ u * lam u) =ᵐ[volume.restrict (Icc 0 T)] fun u ↦ z₂₃ u * lam u) ∧
      ((fun u ↦ z₁₁ u * lam u + z₁₂ u * d₁ u) =ᵐ[volume.restrict (Icc 0 T)]
        fun u ↦ z₂₁ u * lam u + z₂₂ u * d₂ u) := by
  have : NullSingletonClass G := hG.nullSingletonClass
  have hρD₁ := hsol₁.rho_add_D_eq hlam_nn hlam_int; have hρD₂ := hsol₂.rho_add_D_eq hlam_nn hlam_int
  have htot₁ := hsol₁.rho_add_eta_add_D_eq hlam_nn hlam_int
  have htot₂ := hsol₂.rho_add_eta_add_D_eq hlam_nn hlam_int
  rw [isFiniteBufferVolterraSol_iff] at hsol₁ hsol₂
  obtain ⟨hd₁_i, hd₁_nn, hD₁_i, hz₁₁_m, hz₁₂_m, hz₁₃_m, hz₁_env, hst₁, _, _, hD₁_eq⟩ := hsol₁
  obtain ⟨hd₂_i, hd₂_nn, hD₂_i, hz₂₁_m, hz₂₂_m, hz₂₃_m, hz₂_env, hst₂, _, _, hD₂_eq⟩ := hsol₂
  obtain ⟨hz₁₁_01, hz₁₂_01, hz₁₃_01⟩ := ae_01_env₃ hz₁_env
  obtain ⟨hz₂₁_01, hz₂₂_01, hz₂₃_01⟩ := ae_01_env₃ hz₂_env
  have hlam_ae : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ lam u := ae_of_all _ hlam_nn
  let p₁ u := z₁₃ u * lam u; let p₂ u := z₂₃ u * lam u; let dp u := p₁ u - p₂ u
  let q₁ u := z₁₁ u * lam u + z₁₂ u * d₁ u; let q₂ u := z₂₁ u * lam u + z₂₂ u * d₂ u
  let dq u := q₁ u - q₂ u; let P t := ∫ u in Ioc 0 t, dp u; let Q t := ∫ u in Ioc 0 t, dq u
  let X₁ t := ρ₁ t + η₁ t; let X₂ t := ρ₂ t + η₂ t; let Y t := X₁ t - X₂ t
  let U t := ρ₁ t - ρ₂ t; let O t := D₁ t - D₂ t
  have hp₁_i : IntegrableOn p₁ (Ioc 0 T) volume := int_mul_01 hlam_int hlam_ae hz₁₃_m hz₁₃_01
  have hp₂_i : IntegrableOn p₂ (Ioc 0 T) volume := int_mul_01 hlam_int hlam_ae hz₂₃_m hz₂₃_01
  have hdp_i : IntegrableOn dp (Ioc 0 T) volume := hp₁_i.sub hp₂_i
  have hq₁_i : IntegrableOn q₁ (Ioc 0 T) volume := (int_mul_01 hlam_int hlam_ae hz₁₁_m hz₁₁_01).add
    (int_mul_01 hd₁_i hd₁_nn hz₁₂_m hz₁₂_01)
  have hq₂_i : IntegrableOn q₂ (Ioc 0 T) volume := (int_mul_01 hlam_int hlam_ae hz₂₁_m hz₂₁_01).add
    (int_mul_01 hd₂_i hd₂_nn hz₂₂_m hz₂₂_01)
  have hdq_i : IntegrableOn dq (Ioc 0 T) volume := hq₁_i.sub hq₂_i
  have hP_c : ContinuousOn P (Icc 0 T) := continuousOn_integral_Ioc hT hdp_i
  have hQ_c : ContinuousOn Q (Icc 0 T) := continuousOn_integral_Ioc hT hdq_i
  have hY_PO (t : ℝ) (ht : t ∈ Icc 0 T) : Y t = P t - O t := by
    have hPe := integral_sub (hp₁_i.mono_set (Ioc_subset_Ioc_right ht.2))
      (hp₂_i.mono_set (Ioc_subset_Ioc_right ht.2))
    dsimp only [P, dp, p₁, p₂, Y, X₁, X₂, O, Pi.sub_apply] at hPe ⊢
    linarith [htot₁ t ht, htot₂ t ht, hPe]
  have hU_QO (t : ℝ) (ht : t ∈ Icc 0 T) : U t = Q t - O t := by
    have hQe := integral_sub (hq₁_i.mono_set (Ioc_subset_Ioc_right ht.2))
      (hq₂_i.mono_set (Ioc_subset_Ioc_right ht.2))
    dsimp only [Q, dq, q₁, q₂, U, O, Pi.sub_apply] at hQe ⊢
    linarith [hρD₁ t ht, hρD₂ t ht, hQe]
  have hcdf_m : Measurable (fun x : ℝ ↦ (cdf G x : ℝ)) := (monotone_cdf G).measurable
  have hcdf_bd (x : ℝ) : 0 ≤ (cdf G x : ℝ) ∧ (cdf G x : ℝ) ≤ 1 := ⟨cdf_nonneg G x, cdf_le_one G x⟩
  have hO_ibp (t : ℝ) (ht : t ∈ Icc 0 T) : O t = ∫ v in Ioc 0 t, Q v * g (t - v) := by
    have hqG (q : ℝ → ℝ) (hq : IntegrableOn q (Ioc 0 T) volume) :
        IntegrableOn (fun u ↦ q u * (cdf G (t - u) : ℝ)) (Ioc 0 t) volume :=
      (hq.mono_set (Ioc_subset_Ioc_right ht.2)).norm.mono' ((hq.mono_set
        (Ioc_subset_Ioc_right ht.2)).aestronglyMeasurable.mul
          (hcdf_m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
        (ae_of_all _ fun _ ↦ by
          simp_rw [Real.norm_eq_abs]; rw [abs_mul, abs_of_nonneg (cdf_nonneg G _)]
          exact mul_le_of_le_one_right (abs_nonneg _) (cdf_le_one G _))
    have hO_cdf : O t = ∫ u in Ioc 0 t, dq u * (cdf G (t - u) : ℝ) := by
      dsimp only [O]; rw [hD₁_eq t ht, hD₂_eq t ht, add_assoc, add_assoc,
        int_kern_sum hlam_int hlam_ae hd₁_i hd₁_nn hz₁₁_m hz₁₁_01 hz₁₂_m hz₁₂_01 hcdf_m hcdf_bd ht,
        int_kern_sum hlam_int hlam_ae hd₂_i hd₂_nn hz₂₁_m hz₂₁_01 hz₂₂_m hz₂₂_01 hcdf_m hcdf_bd ht,
        add_sub_add_left_eq_sub, ← integral_sub (hqG q₁ hq₁_i) (hqG q₂ hq₂_i)]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by dsimp only [dq]; ring
    have hker : (∫ u in Ioc 0 t, dq u * (cdf G (t - u) : ℝ)) =
        ∫ u in Ioc 0 t, dq u * ∫ x in Ioc 0 (t - u), g x := setIntegral_congr_fun
      measurableSet_Ioc fun _ hu ↦ by rw [hG.cdf_eq_integral (sub_nonneg.mpr hu.2)]
    rw [hO_cdf, hker, integral_Ioc_mul_kernelIntegral_ibp hdq_i (hG.integrableOn_Ioc T) ht]
  have hsign : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), Y u * dp u ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hz₁_env, hz₂_env] with u hu hz1 hz2
    rcases lt_trichotomy (X₁ u) (X₂ u) with hlt | heq | hgt
    · have hη1 := state_eta_lt_of_sum_lt hβ (hst₁ u hu).2.2.2.2
        (hlt.trans_le (add_le_add (hst₂ u hu).2.1 (hst₂ u hu).2.2.2.1))
      have hz13 := hz1.2.2; simp only [hη1, ↓reduceIte] at hz13
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) (by
        dsimp only [dp, p₁, p₂]; rw [← sub_mul]
        exact mul_nonneg (by linarith [hz2.2.2.2]) (hlam_nn u))
    · dsimp only [Y]; rw [heq, sub_self, zero_mul]
    · have hη2 := state_eta_lt_of_sum_lt hβ (hst₂ u hu).2.2.2.2
        (hgt.trans_le (add_le_add (hst₁ u hu).2.1 (hst₁ u hu).2.2.2.1))
      have hz23 := hz2.2.2; simp only [hη2, ↓reduceIte] at hz23
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgt.le) (by
        dsimp only [dp, p₁, p₂]; rw [← sub_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hz1.2.2.2]) (hlam_nn u))
  obtain ⟨δ, hδ, hGδ⟩ : ∃ δ > 0, (cdf G δ : ℝ) < 1 / 3 := by
    have h0 : (cdf G 0 : ℝ) = 0 := by rw [hG.cdf_eq_integral le_rfl]; simp
    obtain ⟨r, hr, hlt⟩ := Metric.continuousAt_iff.mp
      (Measure.continuous_cdf_of_noAtoms G).continuousAt (1 / 3) (by norm_num)
    have hd := hlt (x := r / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)
    rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg (cdf_nonneg G _)] at hd
    exact ⟨r / 2, half_pos hr, hd⟩
  have hstep (a : ℝ) (ha : a ∈ Icc 0 T) (ha0 : ∀ t ∈ Icc 0 a, P t = 0 ∧ Q t = 0) :
      ∀ t ∈ Icc 0 (min T (a + δ)), P t = 0 ∧ Q t = 0 := by
    let b := min T (a + δ); have hab : a ≤ b := le_min ha.2 (by linarith)
    have hbT : b ≤ T := min_le_left _ _
    obtain ⟨t₀, ht₀, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
      (hQ_c.abs.mono (Icc_subset_Icc ha.1 hbT))
    let M := |Q t₀|; have hM_nn : 0 ≤ M := abs_nonneg _
    have hO_bd (t : ℝ) (ht : t ∈ Icc a b) : |O t| ≤ (cdf G δ : ℝ) * M := by
      have htT : t ∈ Icc 0 T := ⟨ha.1.trans ht.1, ht.2.trans hbT⟩
      by_cases hQg : IntegrableOn (fun v ↦ Q v * g (t - v)) (Ioc 0 t) volume
      · have hgs : IntegrableOn (fun v ↦ g (t - v)) (Ioc 0 t) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.1.trans ht.1)).mp (by
            simpa using (((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.1.trans ht.1)).mpr
              ((hG.integrableOn_Ioc T).mono_set
                (Ioc_subset_Ioc_right htT.2))).comp_sub_left t).symm)
        have h0a : ∫ v in Ioc 0 a, Q v * g (t - v) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ by simp [(ha0 v ⟨hv.1.le, hv.2⟩).2]
        have hun := setIntegral_Ioc_sub hQg ha.1 ht.1 le_rfl; rw [h0a, sub_zero] at hun
        have hle_M : |∫ v in Ioc a t, Q v * g (t - v)| ≤ ∫ v in Ioc a t, M * g (t - v) := by
          refine abs_integral_le_integral_abs.trans (setIntegral_mono_ae_restrict
            (hQg.mono_set (Ioc_subset_Ioc_left ha.1)).abs ((hgs.mono_set
              (Ioc_subset_Ioc_left ha.1)).const_mul M) ?_)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          rw [abs_mul, abs_of_nonneg (hG.1 _)]
          exact mul_le_mul_of_nonneg_right (ht₀_max ⟨hv.1.le, hv.2.trans ht.2⟩) (hG.1 _)
        have hsub_eq : ∫ v in Ioc a t, g (t - v) = ∫ x in Ioc 0 (t - a), g x := by
          rw [← intervalIntegral.integral_of_le ht.1, ← intervalIntegral.integral_of_le
            (sub_nonneg.mpr ht.1), intervalIntegral.integral_comp_sub_left g t]; simp
        rw [hO_ibp t htT, hun]; rw [integral_const_mul, hsub_eq,
          ← hG.cdf_eq_integral (sub_nonneg.mpr ht.1)] at hle_M
        exact hle_M.trans ((mul_le_mul_of_nonneg_left (monotone_cdf G
          (by linarith [ht.2, min_le_right T (a + δ)])) hM_nn).trans_eq (mul_comm _ _))
      · rw [hO_ibp t htT, integral_undef hQg, abs_zero]; exact mul_nonneg (cdf_nonneg G δ) hM_nn
    have hPa : P a = 0 := (ha0 a ⟨ha.1, le_rfl⟩).1
    have hsign_ab := ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha.1 hbT)) hsign
    have hP_ab (u v : ℝ) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
        P v - P u = ∫ s in Ioc u v, dp s :=
      setIntegral_Ioc_sub hdp_i (ha.1.trans hu) huv (hv.trans hbT)
    have hP_bd (t : ℝ) (ht : t ∈ Icc a b) : |P t| ≤ (cdf G δ : ℝ) * M := abs_le.mpr
      ⟨const_le_integral_Ioc_of_ae_deriv_ge_zero (hP_c.mono (Icc_subset_Icc ha.1 hbT)) hP_ab
        (by rw [hPa]; linarith [mul_nonneg (cdf_nonneg G δ) hM_nn])
        (by filter_upwards [hsign_ab, ae_restrict_mem measurableSet_Ioc] with s hs hsI hlt
            have := (abs_le.mp (hO_bd s ⟨hsI.1.le, hsI.2⟩)).1
            have : Y s < 0 := by rw [hY_PO s ⟨ha.1.trans hsI.1.le, hsI.2.trans hbT⟩]; linarith
            nlinarith) t ht,
       integral_Ioc_le_const_of_ae_deriv_le_zero (hP_c.mono (Icc_subset_Icc ha.1 hbT)) hP_ab
        (by rw [hPa]; exact mul_nonneg (cdf_nonneg G δ) hM_nn)
        (by filter_upwards [hsign_ab, ae_restrict_mem measurableSet_Ioc] with s hs hsI hgt
            have := (abs_le.mp (hO_bd s ⟨hsI.1.le, hsI.2⟩)).2
            have : 0 < Y s := by rw [hY_PO s ⟨ha.1.trans hsI.1.le, hsI.2.trans hbT⟩]; linarith
            nlinarith) t ht⟩
    have hQ_bd (t : ℝ) (ht : t ∈ Icc a b) : |Q t| ≤ 3 * ((cdf G δ : ℝ) * M) := by
      have htT : t ∈ Icc 0 T := ⟨ha.1.trans ht.1, ht.2.trans hbT⟩
      have hU_bd : |U t| ≤ |Y t| := by
        dsimp only [U, Y]
        rw [state_rho_eq_min (hst₁ t htT).2.1 (hst₁ t htT).2.2.1 (hst₁ t htT).2.2.2.2,
          state_rho_eq_min (hst₂ t htT).2.1 (hst₂ t htT).2.2.1 (hst₂ t htT).2.2.2.2]
        exact abs_min_sub_min_le (X₁ t) (X₂ t) c
      have hY_bd : |Y t| ≤ 2 * ((cdf G δ : ℝ) * M) := by
        rw [hY_PO t htT]; exact (abs_sub _ _).trans (by linarith [hP_bd t ht, hO_bd t ht])
      rw [show Q t = U t + O t by linarith [hU_QO t htT]]
      exact (abs_add_le _ _).trans (by linarith [hU_bd.trans hY_bd, hO_bd t ht])
    have hM_eq : M = 0 := by have h0 := hQ_bd t₀ ht₀; nlinarith [cdf_nonneg G δ]
    intro t ht; by_cases hta : t ≤ a; · exact ha0 t ⟨ht.1, hta⟩
    · have htab : t ∈ Icc a b := ⟨(not_le.mp hta).le, ht.2⟩
      exact ⟨abs_nonpos_iff.mp (by simpa [hM_eq] using hP_bd t htab),
        abs_nonpos_iff.mp (by simpa [hM_eq] using hQ_bd t htab)⟩
  have hN_zero (N : ℕ) : ∀ t ∈ Icc 0 (min T ((N : ℝ) * δ)), P t = 0 ∧ Q t = 0 := by
    induction N with
    | zero => intro t ht; simp [P, Q, le_antisymm (ht.2.trans (min_le_right _ _ |>.trans
        (by simp))) ht.1]
    | succ N ih =>
      intro t ht; refine hstep (min T ((N : ℝ) * δ)) ⟨le_min hT (by positivity), min_le_left _ _⟩
        ih t ⟨ht.1, ht.2.trans (le_min (min_le_left _ _) ?_)⟩
      rw [Nat.cast_succ, add_mul, one_mul]; rcases le_total T ((N : ℝ) * δ) with h | h
      · exact (min_le_left _ _).trans (by linarith [min_eq_left h, hδ])
      · exact (min_le_right _ _).trans (by linarith [min_eq_right h])
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hPQ_zero : ∀ t ∈ Icc 0 T, P t = 0 ∧ Q t = 0 := by
    simpa [min_eq_left ((div_lt_iff₀ hδ).mp hN).le] using hN_zero N
  have hO_zero (t : ℝ) (ht : t ∈ Icc 0 T) : O t = 0 := by
    rw [hO_ibp t ht]; exact setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ by
      simp [(hPQ_zero v ⟨hv.1.le, hv.2.trans ht.2⟩).2]
  refine ⟨fun t ht ↦ ?_, ae_eq_of_int_Ioc_eq hT hd₁_i hd₂_i fun t ht ↦ by
      rw [← hD₁_i t ht, ← hD₂_i t ht, sub_eq_zero.mp (hO_zero t ht)],
    ae_eq_of_int_Ioc_eq hT hp₁_i hp₂_i fun t ht ↦ sub_eq_zero.mp (by
      rw [← integral_sub (hp₁_i.mono_set (Ioc_subset_Ioc_right ht.2))
        (hp₂_i.mono_set (Ioc_subset_Ioc_right ht.2))]; exact (hPQ_zero t ht).1),
    ae_eq_of_int_Ioc_eq hT hq₁_i hq₂_i fun t ht ↦ sub_eq_zero.mp (by
      rw [← integral_sub (hq₁_i.mono_set (Ioc_subset_Ioc_right ht.2))
        (hq₂_i.mono_set (Ioc_subset_Ioc_right ht.2))]; exact (hPQ_zero t ht).2)⟩
  have hO0 := hO_zero t ht
  have hρt : ρ₁ t = ρ₂ t := sub_eq_zero.mp
    (by dsimp only [U] at hU_QO; rw [hU_QO t ht, (hPQ_zero t ht).2, hO0, sub_zero])
  have hXt : X₁ t = X₂ t := sub_eq_zero.mp
    (by dsimp only [Y] at hY_PO; rw [hY_PO t ht, (hPQ_zero t ht).1, hO0, sub_zero])
  exact ⟨hρt, by dsimp only [X₁, X₂] at hXt; linarith, sub_eq_zero.mp hO0⟩

/-- Uniqueness for the unit-capacity (`c = 1`) finite-buffer Volterra system: `(ρ, η, D)` is
unique on `[0, T]`, and `d`, `z₃ * lam`, and `z₁ * lam + z₂ * d` are uniquely determined a.e. -/
theorem finiteBuffer_volterra_unique {β r₀ : ℝ} (hβ : 0 < β) {F_lim : Measure ℝ}
    {ρ₁ η₁ D₁ d₁ z₁₁ z₁₂ z₁₃ ρ₂ η₂ D₂ d₂ z₂₁ z₂₂ z₂₃ : ℝ → ℝ}
    (hsol₁ : IsFiniteBufferVolterraSol T 1 β r₀ lam F_lim G ρ₁ η₁ D₁ d₁ z₁₁ z₁₂ z₁₃)
    (hsol₂ : IsFiniteBufferVolterraSol T 1 β r₀ lam F_lim G ρ₂ η₂ D₂ d₂ z₂₁ z₂₂ z₂₃) :
    (∀ t ∈ Icc 0 T, ρ₁ t = ρ₂ t ∧ η₁ t = η₂ t ∧ D₁ t = D₂ t) ∧
      d₁ =ᵐ[volume.restrict (Icc 0 T)] d₂ ∧
      ((fun u ↦ z₁₃ u * lam u) =ᵐ[volume.restrict (Icc 0 T)] fun u ↦ z₂₃ u * lam u) ∧
      ((fun u ↦ z₁₁ u * lam u + z₁₂ u * d₁ u) =ᵐ[volume.restrict (Icc 0 T)]
        fun u ↦ z₂₁ u * lam u + z₂₂ u * d₂ u) :=
  finiteBuffer_volterra_unique_of_cap hT hlam_nn hlam_int hG hβ hsol₁ hsol₂

variable (hlam_meas : Measurable lam)
include hlam_meas

/-- Characterization of `(c, β)`-scaled finite-buffer Volterra solutions: departure-density
VIE, flow-balance integral and a.e. derivative identities, four-regime characterization, and
canonical selector solution. -/
theorem finiteBuffer_volterra_char_of_cap {c β r₀ : ℝ} (hβ : 0 < β)
    {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f)
    {ρ η D d z₁ z₂ z₃ : ℝ → ℝ}
    (hsol : IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d z₁ z₂ z₃) :
    (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      d t = min r₀ c * f t + ∫ u in Ioc 0 t, (z₁ u * lam u + z₂ u * d u) * g (t - u)) ∧
      ((∀ t ∈ Icc 0 T, ρ t = min r₀ c + ∫ s in Ioc 0 t, (z₁ s * lam s + z₂ s * d s - d s)) ∧
        (∀ t ∈ Icc 0 T, ρ t + η t = r₀ + ∫ s in Ioc 0 t, (z₃ s * lam s - d s)) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
          HasDerivAt ρ (z₁ t * lam t + z₂ t * d t - d t) t ∧
            HasDerivAt η ((z₃ t - z₁ t) * lam t - z₂ t * d t) t ∧
            HasDerivAt (fun s ↦ ρ s + η s) (z₃ t * lam t - d t) t)) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        (ρ t < c ∧ η t = 0 → z₁ t = 1 ∧ z₂ t * d t = 0 ∧ z₃ t = 1) ∧
          (ρ t = c ∧ η t = 0 → z₁ t * lam t + z₂ t * d t = lam t ∧ z₃ t = 1) ∧
          (ρ t = c ∧ 0 < η t ∧ η t < β → z₁ t * lam t = 0 ∧ z₂ t = 1 ∧ z₃ t = 1) ∧
          (ρ t = c ∧ η t = β → z₁ t * lam t = 0 ∧ z₂ t = 1 ∧ z₃ t * lam t = d t)) ∧
      IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d
        (fbCanonicalZ1 c ρ η) (fbCanonicalZ2 η) (fbCanonicalZ3 c β lam ρ η d) ∧
      ((fun u ↦ fbCanonicalZ3 c β lam ρ η d u * lam u) =ᵐ[volume.restrict (Icc 0 T)]
        fun u ↦ z₃ u * lam u) ∧
      ((fun u ↦ fbCanonicalZ1 c ρ η u * lam u + fbCanonicalZ2 η u * d u)
        =ᵐ[volume.restrict (Icc 0 T)] fun u ↦ z₁ u * lam u + z₂ u * d u) := by
  have hρD := hsol.rho_add_D_eq hlam_nn hlam_int
  have htot := hsol.rho_add_eta_add_D_eq hlam_nn hlam_int
  have hcont := hsol.continuousOn hT hlam_nn hlam_int; have hsol₀ := hsol
  rw [isFiniteBufferVolterraSol_iff] at hsol
  obtain ⟨hd_i, hd_nn, hD_i, hz₁_m, hz₂_m, hz₃_m, hz_env, hst, _, hη_eq, hD_eq⟩ := hsol
  obtain ⟨hz₁_01, hz₂_01, hz₃_01⟩ := ae_01_env₃ hz_env
  have hlam_ae : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ lam u := ae_of_all _ hlam_nn
  let q u := z₁ u * lam u + z₂ u * d u
  have hz₁l := int_mul_01 hlam_int hlam_ae hz₁_m hz₁_01
  have hz₂d := int_mul_01 hd_i hd_nn hz₂_m hz₂_01
  have hz₃l := int_mul_01 hlam_int hlam_ae hz₃_m hz₃_01
  have hq_i : IntegrableOn q (Ioc 0 T) volume := hz₁l.add hz₂d
  have hconv_i := integrableOn_conv_Ioc hT hq_i (hG.integrableOn_Ioc T)
  have hf_i : IntegrableOn (fun x ↦ min r₀ c * f x) (Ioc 0 T) volume :=
    (hF_lim.integrableOn_Ioc T).const_mul (min r₀ c)
  have hd_vie : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      d t = min r₀ c * f t + ∫ u in Ioc 0 t, (z₁ u * lam u + z₂ u * d u) * g (t - u) := by
    refine ae_eq_of_int_Ioc_eq hT hd_i (hf_i.add hconv_i) fun t ht ↦ ?_
    have hq_ker : (∫ u in Ioc 0 t, q u * (cdf G (t - u) : ℝ)) =
        ∫ u in Ioc 0 t, q u * ∫ x in Ioc 0 (t - u), g x := setIntegral_congr_fun
      measurableSet_Ioc fun _ hu ↦ by rw [hG.cdf_eq_integral (sub_nonneg.mpr hu.2)]
    rw [← hD_i t ht, hD_eq t ht, add_assoc, int_kern_sum hlam_int hlam_ae hd_i hd_nn hz₁_m hz₁_01
      hz₂_m hz₂_01 (monotone_cdf G).measurable (fun x ↦ ⟨cdf_nonneg G x, cdf_le_one G x⟩) ht,
      hF_lim.cdf_eq_integral ht.1, ← integral_const_mul, hq_ker,
      integral_Ioc_mul_kernelIntegral_eq hq_i (hG.integrableOn_Ioc T) ht,
      ← integral_add (hf_i.mono_set (Ioc_subset_Ioc_right ht.2))
        (hconv_i.mono_set (Ioc_subset_Ioc_right ht.2))]
  have hρ_flow (t : ℝ) (ht : t ∈ Icc 0 T) :
      ρ t = min r₀ c + ∫ s in Ioc 0 t, (z₁ s * lam s + z₂ s * d s - d s) := by
    have hs := integral_sub (hq_i.mono_set (Ioc_subset_Ioc_right ht.2))
      (hd_i.mono_set (Ioc_subset_Ioc_right ht.2))
    dsimp only [q, Pi.sub_apply] at hs; linarith [hρD t ht, hD_i t ht, hs]
  have htot_flow (t : ℝ) (ht : t ∈ Icc 0 T) :
      ρ t + η t = r₀ + ∫ s in Ioc 0 t, (z₃ s * lam s - d s) := by
    have hs := integral_sub (hz₃l.mono_set (Ioc_subset_Ioc_right ht.2))
      (hd_i.mono_set (Ioc_subset_Ioc_right ht.2)); linarith [htot t ht, hD_i t ht]
  have h31_i : IntegrableOn (fun u ↦ (z₃ u - z₁ u) * lam u) (Ioc 0 T) volume :=
    (hz₃l.sub hz₁l).congr_fun (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioc
  have hderiv_ρ : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      HasDerivAt ρ (z₁ t * lam t + z₂ t * d t - d t) t := ae_hasDerivAt_const_add_Ioc hT
    (F := ρ) (φ := fun s ↦ z₁ s * lam s + z₂ s * d s - d s) (hq_i.sub hd_i) hρ_flow
  have hderiv_η : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      HasDerivAt η ((z₃ t - z₁ t) * lam t - z₂ t * d t) t := ae_hasDerivAt_const_add_Ioc hT
    (F := η) (φ := fun u ↦ (z₃ u - z₁ u) * lam u - z₂ u * d u) (h31_i.sub hz₂d) fun t ht ↦ by
      have hs := integral_sub (h31_i.mono_set (Ioc_subset_Ioc_right ht.2))
        (hz₂d.mono_set (Ioc_subset_Ioc_right ht.2)); rw [hη_eq t ht, add_sub_assoc, ← hs]
  have hderiv_tot : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      HasDerivAt (fun s ↦ ρ s + η s) (z₃ t * lam t - d t) t :=
    (hderiv_ρ.and hderiv_η).mono fun _ ⟨hdρ, hdη⟩ ↦ (HasDerivAt.add hdρ hdη).congr_deriv (by ring)
  have hρ_max := ae_deriv_eq_zero_of_leOn (fun t ht ↦ (hst t ht).2.1) hderiv_ρ
  have hη_min := ae_deriv_eq_zero_of_geOn (fun t ht ↦ (hst t ht).2.2.1) hderiv_η
  have hη_max := ae_deriv_eq_zero_of_leOn (fun t ht ↦ (hst t ht).2.2.2.1) hderiv_η
  rw [restrict_Ioo_eq_restrict_Icc] at hρ_max hη_min hη_max
  have hregimes : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      (ρ t < c ∧ η t = 0 → z₁ t = 1 ∧ z₂ t * d t = 0 ∧ z₃ t = 1) ∧
        (ρ t = c ∧ η t = 0 → z₁ t * lam t + z₂ t * d t = lam t ∧ z₃ t = 1) ∧
        (ρ t = c ∧ 0 < η t ∧ η t < β → z₁ t * lam t = 0 ∧ z₂ t = 1 ∧ z₃ t = 1) ∧
        (ρ t = c ∧ η t = β → z₁ t * lam t = 0 ∧ z₂ t = 1 ∧ z₃ t * lam t = d t) := by
    filter_upwards [hz_env, hρ_max, hη_min, hη_max] with t hze hρc hη0 hηβ
    refine ⟨fun ⟨hρ_lt, hη_eq⟩ ↦ ?_, fun ⟨hρ_eqc, hη_eq⟩ ↦ ?_,
      fun ⟨hρ_eqc, hη_pos, hη_lt⟩ ↦ ?_, fun ⟨hρ_eqc, hη_eqβ⟩ ↦ ?_⟩
    · have hz1 : z₁ t = 1 := le_antisymm hze.1.2 (by simpa [hρ_lt] using hze.1.1)
      have hz3 : z₃ t = 1 := le_antisymm hze.2.2.2 (by simpa [hη_eq, hβ] using hze.2.2.1)
      have hz0 : (z₃ t - z₁ t) * lam t = 0 := by rw [hz1, hz3]; ring
      exact ⟨hz1, by linarith [hη0 hη_eq], hz3⟩
    · have hz3 : z₃ t = 1 := le_antisymm hze.2.2.2 (by simpa [hη_eq, hβ] using hze.2.2.1)
      have h1 : z₁ t * lam t + z₂ t * d t - d t = 0 := hρc hρ_eqc; have h2 := hη0 hη_eq
      exact ⟨by rw [hz3] at h2; linarith, hz3⟩
    · have hz2 : z₂ t = 1 := le_antisymm hze.2.1.2 (by simpa [hη_pos] using hze.2.1.1)
      have hz3 : z₃ t = 1 := le_antisymm hze.2.2.2 (by simpa [hη_lt] using hze.2.2.1)
      have h1 : z₁ t * lam t + z₂ t * d t - d t = 0 := hρc hρ_eqc
      exact ⟨by rw [hz2] at h1; linarith, hz2, hz3⟩
    · have hz2 : z₂ t = 1 := le_antisymm hze.2.1.2 (by simpa [hη_eqβ, hβ] using hze.2.1.1)
      have h1 : z₁ t * lam t + z₂ t * d t - d t = 0 := hρc hρ_eqc; have h2 := hηβ hη_eqβ
      have hz1l : z₁ t * lam t = 0 := by rw [hz2] at h1; linarith
      exact ⟨hz1l, hz2, by rw [sub_mul, hz1l, hz2] at h2; linarith⟩
  have hw₃_lam : (fun u ↦ fbCanonicalZ3 c β lam ρ η d u * lam u) =ᵐ[volume.restrict (Icc 0 T)]
      fun u ↦ z₃ u * lam u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hregimes, hz₃_01] with t ht hreg hz3b
    rw [fbCanonicalZ3_def]; rcases state_four_cases (hst t ht).2.1 (hst t ht).2.2.1
      (hst t ht).2.2.2.1 (hst t ht).2.2.2.2 with h1 | h2 | h3 | h4
    · simp [show ¬(ρ t = c ∧ η t = β) from fun h ↦ h1.1.ne h.1, (hreg.1 h1).2.2]
    · simp [show ¬(ρ t = c ∧ η t = β) from fun h ↦ by linarith [h2.2, h.2], (hreg.2.1 h2).2]
    · simp [show ¬(ρ t = c ∧ η t = β) from fun h ↦ h3.2.2.ne h.2, (hreg.2.2.1 h3).2.2]
    · simp only [h4, and_self, ↓reduceIte]; by_cases hl0 : lam t = 0; · simp [hl0]
      · have hdt_eq := (hreg.2.2.2 h4).2.2
        have hdiv_le : d t / lam t ≤ 1 := by
          rw [← hdt_eq, div_le_one (lt_of_le_of_ne (hlam_nn t) (Ne.symm hl0))]
          exact mul_le_of_le_one_left (hlam_nn t) hz3b.2
        simp only [hl0, ↓reduceIte]; rw [min_eq_left hdiv_le, div_mul_cancel₀ _ hl0, hdt_eq]
  have hw₁₂_q : (fun u ↦ fbCanonicalZ1 c ρ η u * lam u + fbCanonicalZ2 η u * d u) =ᵐ[
      volume.restrict (Icc 0 T)] fun u ↦ z₁ u * lam u + z₂ u * d u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hregimes] with t ht hreg
    rw [fbCanonicalZ1_def, fbCanonicalZ2_def]; rcases state_four_cases (hst t ht).2.1
      (hst t ht).2.2.1 (hst t ht).2.2.2.1 (hst t ht).2.2.2.2 with h1 | h2 | h3 | h4
    · obtain ⟨hz1, hz2d, _⟩ := hreg.1 h1; simp [h1.1, h1.2, hz1, hz2d]
    · simp [h2.2, (hreg.2.1 h2).1]
    · obtain ⟨hz1l, hz2, _⟩ := hreg.2.2.1 h3
      simp [show ¬ ρ t < c by linarith [h3.1], h3.2.1, h3.2.1.ne', hz1l, hz2]
    · obtain ⟨hz1l, hz2, _⟩ := hreg.2.2.2 h4; have hη_pos : 0 < η t := h4.2 ▸ hβ
      simp [show ¬ ρ t < c by linarith [h4.1], hη_pos, hη_pos.ne', hz1l, hz2]
  obtain ⟨hw₁_m, hw₂_m, hw₃_m, hw_env⟩ := fbCanonical_meas_env hlam_meas hlam_nn
    (hcont.1.aestronglyMeasurable measurableSet_Icc)
    (hcont.2.1.aestronglyMeasurable measurableSet_Icc)
    (by rw [← restrict_Ioc_eq_restrict_Icc]; exact hd_i.aestronglyMeasurable) hd_nn
  exact ⟨hd_vie, ⟨hρ_flow, htot_flow, hderiv_ρ.and (hderiv_η.and hderiv_tot)⟩, hregimes,
    sol_of_ae_flux hlam_nn hlam_int hsol₀ Filter.EventuallyEq.rfl hd_nn hw₁_m hw₂_m hw₃_m hw_env
      hw₃_lam hw₁₂_q, hw₃_lam, hw₁₂_q⟩

/-- Characterization of unit-capacity (`c = 1`) finite-buffer Volterra solutions:
departure-density VIE, flow-balance derivatives, four-regime characterization, and canonical
selector solution. -/
theorem finiteBuffer_volterra_char {β r₀ : ℝ} (hβ : 0 < β)
    {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f)
    {ρ η D d z₁ z₂ z₃ : ℝ → ℝ}
    (hsol : IsFiniteBufferVolterraSol T 1 β r₀ lam F_lim G ρ η D d z₁ z₂ z₃) :
    (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      d t = min r₀ 1 * f t + ∫ u in Ioc 0 t, (z₁ u * lam u + z₂ u * d u) * g (t - u)) ∧
      ((∀ t ∈ Icc 0 T, ρ t = min r₀ 1 + ∫ s in Ioc 0 t, (z₁ s * lam s + z₂ s * d s - d s)) ∧
        (∀ t ∈ Icc 0 T, ρ t + η t = r₀ + ∫ s in Ioc 0 t, (z₃ s * lam s - d s)) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
          HasDerivAt ρ (z₁ t * lam t + z₂ t * d t - d t) t ∧
            HasDerivAt η ((z₃ t - z₁ t) * lam t - z₂ t * d t) t ∧
            HasDerivAt (fun s ↦ ρ s + η s) (z₃ t * lam t - d t) t)) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        (ρ t < 1 ∧ η t = 0 → z₁ t = 1 ∧ z₂ t * d t = 0 ∧ z₃ t = 1) ∧
          (ρ t = 1 ∧ η t = 0 → z₁ t * lam t + z₂ t * d t = lam t ∧ z₃ t = 1) ∧
          (ρ t = 1 ∧ 0 < η t ∧ η t < β → z₁ t * lam t = 0 ∧ z₂ t = 1 ∧ z₃ t = 1) ∧
          (ρ t = 1 ∧ η t = β → z₁ t * lam t = 0 ∧ z₂ t = 1 ∧ z₃ t * lam t = d t)) ∧
      IsFiniteBufferVolterraSol T 1 β r₀ lam F_lim G ρ η D d
        (fbCanonicalZ1 1 ρ η) (fbCanonicalZ2 η) (fbCanonicalZ3 1 β lam ρ η d) ∧
      ((fun u ↦ fbCanonicalZ3 1 β lam ρ η d u * lam u) =ᵐ[volume.restrict (Icc 0 T)]
        fun u ↦ z₃ u * lam u) ∧
      ((fun u ↦ fbCanonicalZ1 1 ρ η u * lam u + fbCanonicalZ2 η u * d u)
        =ᵐ[volume.restrict (Icc 0 T)] fun u ↦ z₁ u * lam u + z₂ u * d u) :=
  finiteBuffer_volterra_char_of_cap hT hlam_nn hlam_int hG hlam_meas hβ hF_lim hsol

/-- Pointwise-nonnegative canonical departure-density version of `(w_c¹, w_c², w_c³)` when
`0 ≤ r₀`, giving pointwise `[0, 1]` and envelope bounds on `[0, T]` for all three selectors. -/
theorem finiteBuffer_volterra_canonical_of_nonneg_init {c β r₀ : ℝ} (hβ : 0 < β) (hr₀ : 0 ≤ r₀)
    {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f)
    {ρ η D d z₁ z₂ z₃ : ℝ → ℝ}
    (hsol : IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d z₁ z₂ z₃) :
    let d_can : ℝ → ℝ := fun t ↦
      min r₀ c * f t + ∫ u in Ioc 0 t, (z₁ u * lam u + z₂ u * d u) * g (t - u)
    (d =ᵐ[volume.restrict (Icc 0 T)] d_can) ∧ (∀ t ∈ Icc 0 T, 0 ≤ d_can t) ∧
      (∀ t ∈ Icc 0 T,
        ((if ρ t < c then (1 : ℝ) else 0) ≤ fbCanonicalZ1 c ρ η t ∧ fbCanonicalZ1 c ρ η t ≤ 1) ∧
          ((if 0 < η t then (1 : ℝ) else 0) ≤ fbCanonicalZ2 η t ∧ fbCanonicalZ2 η t ≤ 1) ∧
          ((if η t < β then (1 : ℝ) else 0) ≤ fbCanonicalZ3 c β lam ρ η d_can t ∧
            fbCanonicalZ3 c β lam ρ η d_can t ≤ 1)) ∧
      IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d_can
        (fbCanonicalZ1 c ρ η) (fbCanonicalZ2 η) (fbCanonicalZ3 c β lam ρ η d_can) := by
  intro d_can
  have hchar := finiteBuffer_volterra_char_of_cap hT hlam_nn hlam_int hG hlam_meas hβ hF_lim hsol
  have hsol₀ := hsol; have hsol_can := hchar.2.2.2.1
  rw [isFiniteBufferVolterraSol_iff] at hsol hsol_can
  obtain ⟨_, hd_nn, _, _, _, _, hz_env, hst, _, _, _⟩ := hsol
  obtain ⟨_, _, _, hw₁_m, hw₂_m, hw₃_m, _, _, _, _, _⟩ := hsol_can
  obtain ⟨hz₁_01, hz₂_01, _⟩ := ae_01_env₃ hz_env
  have hc_nn : 0 ≤ c := (hst 0 ⟨le_rfl, hT⟩).1.trans (hst 0 ⟨le_rfl, hT⟩).2.1
  have hd_can_nn (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ d_can t :=
    add_nonneg (mul_nonneg (le_min hr₀ hc_nn) (hF_lim.1 t)) (setIntegral_nonneg_of_ae_restrict
      ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
        (hz₁_01.and (hz₂_01.and hd_nn))).mono fun u ⟨hz1, hz2, hdu⟩ ↦
          mul_nonneg (add_nonneg (mul_nonneg hz1.1 (hlam_nn u)) (mul_nonneg hz2.1 hdu)) (hG.1 _)))
  have hpt_env (t : ℝ) (ht : t ∈ Icc 0 T) :
      ((if ρ t < c then (1 : ℝ) else 0) ≤ fbCanonicalZ1 c ρ η t ∧ fbCanonicalZ1 c ρ η t ≤ 1) ∧
        ((if 0 < η t then (1 : ℝ) else 0) ≤ fbCanonicalZ2 η t ∧ fbCanonicalZ2 η t ≤ 1) ∧
        ((if η t < β then (1 : ℝ) else 0) ≤ fbCanonicalZ3 c β lam ρ η d_can t ∧
          fbCanonicalZ3 c β lam ρ η d_can t ≤ 1) :=
    ⟨⟨(fbCanonicalZ1_bounds c ρ η t).2, (fbCanonicalZ1_bounds c ρ η t).1.2⟩,
     ⟨(fbCanonicalZ2_bounds η t).2, (fbCanonicalZ2_bounds η t).1.2⟩,
     ⟨(fbCanonicalZ3_bounds_of_nonneg c β (hlam_nn t) (hd_can_nn t ht)).2,
      (fbCanonicalZ3_bounds_of_nonneg c β (hlam_nn t) (hd_can_nn t ht)).1.2⟩⟩
  have hd_ae := hchar.1
  have hw₃_eq : fbCanonicalZ3 c β lam ρ η d =ᵐ[volume.restrict (Icc 0 T)]
      fbCanonicalZ3 c β lam ρ η d_can :=
    hd_ae.mono fun u hu ↦ by dsimp only [d_can] at hu ⊢; simp only [fbCanonicalZ3_def, hu]
  have hw₃_symm : (fun u ↦ fbCanonicalZ3 c β lam ρ η d_can u) =ᵐ[volume.restrict (Icc 0 T)]
      fbCanonicalZ3 c β lam ρ η d := Filter.EventuallyEq.symm hw₃_eq
  exact ⟨hd_ae, hd_can_nn, hpt_env, sol_of_ae_flux hlam_nn hlam_int hsol₀ hd_ae
    (ae_restrict_of_forall_mem measurableSet_Icc hd_can_nn) hw₁_m hw₂_m (hw₃_m.congr hw₃_eq)
    (ae_restrict_of_forall_mem measurableSet_Icc hpt_env)
    (Filter.EventuallyEq.trans (hw₃_symm.mono fun u hu ↦ by
      change fbCanonicalZ3 c β lam ρ η d_can u = _ at hu; dsimp only; rw [hu]) hchar.2.2.2.2.1)
    (Filter.EventuallyEq.trans (hd_ae.mono fun u hu ↦ by
      have hdu : d u = d_can u := hu; dsimp only; rw [← hdu]) hchar.2.2.2.2.2)⟩

/-- **Remark `\label{eq:p=z3*la}` (State-4 Flow-Balance and Right-Exit Characterization)**:
in State 4 (`ρ t = c ∧ η t = β`), `d t ≤ lam t` a.e. on `[0, T]`, and `t₀ ∈ [0, T)` in State 4 is
a right exit point iff `{s ∈ Ioc t₀ (min T (t₀ + ε)) | lam s < d s}` has positive Lebesgue measure
for every `ε > 0`. -/
theorem finiteBuffer_state4_rightExit_iff {c β r₀ : ℝ} (hβ : 0 < β)
    {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f)
    {ρ η D d z₁ z₂ z₃ : ℝ → ℝ}
    (hsol : IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d z₁ z₂ z₃) :
    (∀ᵐ t ∂(volume.restrict (Icc 0 T)), ρ t = c ∧ η t = β → d t ≤ lam t) ∧
      ∀ t₀ ∈ Ico 0 T, ρ t₀ = c ∧ η t₀ = β →
        ((∀ ε > 0, ∃ u ∈ Ioc t₀ (min T (t₀ + ε)), ¬ (ρ u = c ∧ η u = β)) ↔
          ∀ ε > 0, volume {s ∈ Ioc t₀ (min T (t₀ + ε)) | lam s < d s} ≠ 0) := by
  have hchar := finiteBuffer_volterra_char_of_cap hT hlam_nn hlam_int hG hlam_meas hβ hF_lim hsol
  have hcont := hsol.continuousOn hT hlam_nn hlam_int; rw [isFiniteBufferVolterraSol_iff] at hsol
  obtain ⟨hd_i, _, _, _, _, hz₃_m, hz_env, hst, _, _, _⟩ := hsol
  obtain ⟨_, _, hz₃_01⟩ := ae_01_env₃ hz_env
  have hst4_le : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ρ t = c ∧ η t = β → d t ≤ lam t :=
    (hchar.2.2.1.and hz₃_01).mono fun t ⟨hreg, hz3b⟩ h4 ↦ by
      rw [← (hreg.2.2.2 h4).2.2]; exact mul_le_of_le_one_left (hlam_nn t) hz3b.2
  have hset_eq (t₀ ε : ℝ) : {a | ¬ d a ≤ lam a} ∩ Ioc t₀ (min T (t₀ + ε)) =
      {s ∈ Ioc t₀ (min T (t₀ + ε)) | lam s < d s} := by ext s; simp [not_le, and_comm]
  refine ⟨hst4_le, fun t₀ ht₀ ht₀4 ↦ ⟨fun hexit ε hε hvol0 ↦ ?_, fun hpos ↦ ?_⟩⟩
  · have hbT : min T (t₀ + ε) ≤ T := min_le_left _ _
    have hsub := Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₀.1 hbT)
    have hd_le_ae : ∀ᵐ s ∂(volume.restrict (Ioc t₀ (min T (t₀ + ε)))), d s ≤ lam s := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc, hset_eq]; exact hvol0
    let k s := z₃ s * lam s - d s
    have hk_i := (int_mul_01 hlam_int (ae_of_all _ hlam_nn) hz₃_m hz₃_01).sub hd_i
    have hX_int (u v : ℝ) (hu : t₀ ≤ u) (huv : u ≤ v) (hv : v ≤ min T (t₀ + ε)) :
        (ρ v + η v) - (ρ u + η u) = ∫ s in Ioc u v, k s := by
      have huT : u ∈ Icc 0 T := ⟨ht₀.1.trans hu, (huv.trans hv).trans hbT⟩
      have hvT : v ∈ Icc 0 T := ⟨(ht₀.1.trans hu).trans huv, hv.trans hbT⟩
      have hke : ∫ s in Ioc u v, k s =
          (∫ s in Ioc 0 v, z₃ s * lam s - d s) - ∫ s in Ioc 0 u, z₃ s * lam s - d s :=
        (setIntegral_Ioc_sub hk_i huT.1 huv hvT.2).symm
      linarith [hchar.2.1.2.1 u huT, hchar.2.1.2.1 v hvT, hke]
    have hX_ge := const_le_integral_Ioc_of_ae_deriv_ge_zero (c := c + β) (K := fun s ↦ ρ s + η s)
      ((hcont.1.add hcont.2.1).mono (Icc_subset_Icc ht₀.1 hbT)) hX_int
      (by linarith [ht₀4.1, ht₀4.2]) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hz_env,
          ae_restrict_mem measurableSet_Ioc, hd_le_ae] with s hzs hsI hdle hXlt
        have hη_lt := state_eta_lt_of_sum_lt hβ (hst s (hsub hsI)).2.2.2.2 hXlt
        have hz3_eq : z₃ s = 1 := le_antisymm hzs.2.2.2 (by simpa [hη_lt] using hzs.2.2.1)
        dsimp only [k]; rw [hz3_eq, one_mul]; linarith)
    obtain ⟨u, hu, hnot4⟩ := hexit ε hε
    have hXu := hX_ge u ⟨hu.1.le, hu.2⟩; have hsu := hst u ⟨ht₀.1.trans hu.1.le, hu.2.trans hbT⟩
    exact hnot4 ⟨by linarith [hsu.2.1, hsu.2.2.2.1], by linarith [hsu.2.1, hsu.2.2.2.1]⟩
  · by_contra hnot; push Not at hnot; obtain ⟨ε, hε, hall4⟩ := hnot
    have hsub : Ioc t₀ (min T (t₀ + ε)) ⊆ Icc 0 T :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₀.1 (min_le_left T (t₀ + ε)))
    have hd_le_ae : ∀ᵐ s ∂(volume.restrict (Ioc t₀ (min T (t₀ + ε)))), d s ≤ lam s :=
      ((ae_restrict_of_ae_restrict_of_subset hsub hst4_le).and
        (ae_restrict_mem measurableSet_Ioc)).mono fun s ⟨hs4, hsI⟩ ↦ hs4 (hall4 s hsI)
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc, hset_eq] at hd_le_ae
    exact hpos ε hε hd_le_ae

end Deterministic

/-- Equivalence of `IsFiniteBufferVolterraSol` with its `essInfLim` / `essSupLim` discontinuous
Volterra envelope formulation. -/
theorem isFiniteBufferVolterraSol_iff_essLim (T c β r₀ : ℝ) (lam : ℝ → ℝ) (F_lim G : Measure ℝ)
    (ρ η D d z₁ z₂ z₃ : ℝ → ℝ) : IsFiniteBufferVolterraSol T c β r₀ lam F_lim G ρ η D d z₁ z₂ z₃ ↔
      IntegrableOn d (Ioc 0 T) volume ∧ (∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ d u) ∧
        (∀ t ∈ Icc 0 T, D t = ∫ u in Ioc 0 t, d u) ∧
        AEStronglyMeasurable z₁ (volume.restrict (Icc 0 T)) ∧
        AEStronglyMeasurable z₂ (volume.restrict (Icc 0 T)) ∧
        AEStronglyMeasurable z₃ (volume.restrict (Icc 0 T)) ∧
        (∀ᵐ u ∂(volume.restrict (Icc 0 T)),
          (essInfLim (fun s ↦ if s < c then (1 : ℝ) else 0) (ρ u) ≤ z₁ u ∧
            z₁ u ≤ essSupLim (fun s ↦ if s < c then (1 : ℝ) else 0) (ρ u)) ∧
          (essInfLim (fun s ↦ if 0 < s then (1 : ℝ) else 0) (η u) ≤ z₂ u ∧
            z₂ u ≤ essSupLim (fun s ↦ if 0 < s then (1 : ℝ) else 0) (η u)) ∧
          (essInfLim (fun s ↦ if s < β then (1 : ℝ) else 0) (η u) ≤ z₃ u ∧
            z₃ u ≤ essSupLim (fun s ↦ if s < β then (1 : ℝ) else 0) (η u))) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c ∧ 0 ≤ η t ∧ η t ≤ β ∧ η t * (c - ρ t) = 0) ∧
        (∀ t ∈ Icc 0 T, ρ t = min r₀ c * (1 - (cdf F_lim t : ℝ)) + (∫ u in Ioc 0 t,
          z₁ u * (1 - (cdf G (t - u) : ℝ)) * lam u) + ∫ u in Ioc 0 t,
          z₂ u * (1 - (cdf G (t - u) : ℝ)) * d u) ∧
        (∀ t ∈ Icc 0 T, η t = max (r₀ - c) 0 + (∫ u in Ioc 0 t, (z₃ u - z₁ u) * lam u) -
          ∫ u in Ioc 0 t, z₂ u * d u) ∧ (∀ t ∈ Icc 0 T, D t = min r₀ c * (cdf F_lim t : ℝ) +
          (∫ u in Ioc 0 t, z₁ u * (cdf G (t - u) : ℝ) * lam u) +
          ∫ u in Ioc 0 t, z₂ u * (cdf G (t - u) : ℝ) * d u) := by
  rw [isFiniteBufferVolterraSol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩ <;>
    rintro ⟨henv, hst, hρ, hη, hD⟩ <;> refine ⟨?_, hst, hρ, hη, hD⟩ <;>
    filter_upwards [ae_restrict_mem measurableSet_Icc, henv] with u hu hzu
  · rw [essInfLim_lt, essSupLim_lt, essInfLim_gt, essSupLim_gt, essInfLim_lt, essSupLim_lt]
    simpa [(hst u hu).2.1, (hst u hu).2.2.1, (hst u hu).2.2.2.1] using hzu
  · rw [essInfLim_lt, essSupLim_lt, essInfLim_gt, essSupLim_gt, essInfLim_lt, essSupLim_lt] at hzu
    simpa [(hst u hu).2.1, (hst u hu).2.2.1, (hst u hu).2.2.2.1] using hzu

/-- Componentwise compatibility with `IsDiscontinuousVolterraSol` (`\label{def:sol_Vol}`) for
constant arrival rate `lam ≡ lam₀ ≥ 0`, connecting `\label{eq:rhoVolnbuf}` (`(ρ, z₁)`),
`\label{eq:etaVolnbuf}` (`(η, z₃)`), `\label{eq:DVolnbuf}` (`(ρ, z₁)` departure-kernel form), and
the `z₂` essential envelope `essInfLim` / `essSupLim` of `1_{0 < s}`. -/
theorem finiteBuffer_isDiscontinuousVolterraSol_components {T c β r₀ lam₀ : ℝ}
    (hlam₀ : 0 ≤ lam₀) {F_lim G : Measure ℝ} {ρ η D d z₁ z₂ z₃ : ℝ → ℝ}
    (hz_bd : ∃ M, ∀ t ∈ Icc 0 T, |z₁ t| ≤ M ∧ |z₂ t| ≤ M ∧ |z₃ t| ≤ M)
    (hsol : IsFiniteBufferVolterraSol T c β r₀ (fun _ ↦ lam₀) F_lim G ρ η D d z₁ z₂ z₃) :
    IsDiscontinuousVolterraSol (fun s ↦ if s < c then (1 : ℝ) else 0)
        (fun r ↦ -(lam₀ * (1 - (cdf G r : ℝ))))
        (fun t ↦ min r₀ c * (1 - (cdf F_lim t : ℝ)) +
          ∫ u in Ioc 0 t, z₂ u * (1 - (cdf G (t - u) : ℝ)) * d u) ρ z₁ T ∧
      IsDiscontinuousVolterraSol (fun s ↦ if s < β then (1 : ℝ) else 0) (fun _ ↦ -lam₀)
        (fun t ↦ max (r₀ - c) 0 - (∫ u in Ioc 0 t, z₁ u * lam₀) - ∫ u in Ioc 0 t, z₂ u * d u)
        η z₃ T ∧
      IsDiscontinuousVolterraSol (fun s ↦ if s < c then (1 : ℝ) else 0)
        (fun r ↦ -(lam₀ * (cdf G r : ℝ)))
        (fun t ↦ ρ t - D t + min r₀ c * (cdf F_lim t : ℝ) +
          ∫ u in Ioc 0 t, z₂ u * (cdf G (t - u) : ℝ) * d u) ρ z₁ T ∧
      (∀ᵐ u ∂(volume.restrict (Icc 0 T)),
        essInfLim (fun s ↦ if 0 < s then (1 : ℝ) else 0) (η u) ≤ z₂ u ∧
          z₂ u ≤ essSupLim (fun s ↦ if 0 < s then (1 : ℝ) else 0) (η u)) := by
  obtain ⟨M, hM⟩ := hz_bd
  have hsol_ess := (isFiniteBufferVolterraSol_iff_essLim T c β r₀ (fun _ ↦ lam₀) F_lim G ρ η D d
    z₁ z₂ z₃).mp hsol
  rw [isFiniteBufferVolterraSol_iff] at hsol
  obtain ⟨hz₁_01, _, hz₃_01⟩ := ae_01_env₃ hsol.2.2.2.2.2.2.1
  obtain ⟨_, _, _, hz₁_m, _, hz₃_m, henv, hst, hρ_eq, hη_eq, hD_eq⟩ := hsol_ess
  have hρ_bd_M : ∃ B, ∀ t ∈ Icc 0 T, |ρ t| ≤ B ∧ |z₁ t| ≤ B :=
    ⟨max |c| M, fun t ht ↦ ⟨(abs_of_nonneg (hst t ht).1).trans_le
      ((hst t ht).2.1.trans ((le_abs_self c).trans (le_max_left _ _))),
      (hM t ht).1.trans (le_max_right _ _)⟩⟩
  have hη_bd_M : ∃ B, ∀ t ∈ Icc 0 T, |η t| ≤ B ∧ |z₃ t| ≤ B :=
    ⟨max |β| M, fun t ht ↦ ⟨(abs_of_nonneg (hst t ht).2.2.1).trans_le
      ((hst t ht).2.2.2.1.trans ((le_abs_self β).trans (le_max_left _ _))),
      (hM t ht).2.2.trans (le_max_right _ _)⟩⟩
  have hneg (K : ℝ → ℝ) (z : ℝ → ℝ) (t : ℝ) : (∫ s in Ioc 0 t, -(lam₀ * K (t - s)) * z s) =
      -∫ s in Ioc 0 t, z s * K (t - s) * lam₀ := by
    rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  refine ⟨?_, ?_, ?_, henv.mono fun _ h ↦ h.2.1⟩
  · rw [isDiscontinuousVolterraSol_iff]; refine ⟨hρ_bd_M, hz₁_m, henv.mono fun _ h ↦ h.1, ?_⟩
    intro t ht; rw [hneg (fun r ↦ 1 - (cdf G r : ℝ)), hρ_eq t ht]; ring
  · rw [isDiscontinuousVolterraSol_iff]
    refine ⟨hη_bd_M, hz₃_m, henv.mono fun _ h ↦ h.2.2, fun t ht ↦ ?_⟩
    have hlam_c : IntegrableOn (fun _ : ℝ ↦ lam₀) (Ioc 0 T) volume := integrableOn_const (by simp)
    have hz₁l := (int_mul_01 hlam_c (ae_of_all _ fun _ ↦ hlam₀) hz₁_m
      hz₁_01).mono_set (Ioc_subset_Ioc_right ht.2)
    have hz₃l := (int_mul_01 hlam_c (ae_of_all _ fun _ ↦ hlam₀) hz₃_m
      hz₃_01).mono_set (Ioc_subset_Ioc_right ht.2)
    have h31 : ∫ u in Ioc 0 t, (z₃ u - z₁ u) * lam₀ =
        (∫ u in Ioc 0 t, z₃ u * lam₀) - ∫ u in Ioc 0 t, z₁ u * lam₀ := by
      rw [← integral_sub hz₃l hz₁l]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    have hneg3 : ∫ s in Ioc 0 t, -lam₀ * z₃ s = -∫ s in Ioc 0 t, z₃ s * lam₀ := by
      rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    rw [hneg3, hη_eq t ht, h31]; ring
  · rw [isDiscontinuousVolterraSol_iff]; refine ⟨hρ_bd_M, hz₁_m, henv.mono fun _ h ↦ h.1, ?_⟩
    intro t ht; rw [hneg (fun r ↦ (cdf G r : ℝ)), hD_eq t ht]; ring

end Papers.arxiv_2511_07650
