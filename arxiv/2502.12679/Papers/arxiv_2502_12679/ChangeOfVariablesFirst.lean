module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswaldo Rio Branco de Oliveira, "The Change
   of Variable Formula Integrals, do they have equal value?", arXiv:2502.12679,
   https://arxiv.org/abs/2502.12679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Oswaldo Rio Branco de Oliveira,
"The Change of Variable Formula Integrals, do they have equal value?",
arXiv:2502.12679 (v5), https://arxiv.org/abs/2502.12679.
Original paper copyright (c) 2025 Oswaldo Rio Branco de Oliveira, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2502_12679/README.md.
-/

public import Papers.arxiv_2502_12679.Approximation
public import Papers.arxiv_2502_12679.CriticalPoints

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# First Change of Variable Theorem and Endpoint-Null Indicator Corollary

This module formalizes Section 5 (First theorem) of Oswaldo Rio Branco de Oliveira,
*The Change of Variable Formula Integrals, do they have equal value?* (`arXiv:2502.12679v5`),
proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_12679.changeOfVariable_of_ae_continuousAt_deriv`: Theorem `\label{T1}` —
  if $f : I \to \mathbb{R}$ is Riemann integrable on compact subintervals of an interval $I$,
  $\varphi : [\alpha, \beta] \to I$ is continuous on $[\alpha, \beta]$ and differentiable on
  $(\alpha, \beta)$ with $\varphi'$ continuous almost everywhere, and $(f \circ \varphi)\varphi'$
  is Riemann integrable on $[\alpha, \beta]$, then
  $\int_{\varphi(\alpha)}^{\varphi(\beta)} f(x)\,dx =
  \int_\alpha^\beta f(\varphi(t))\varphi'(t)\,dt$.
* `Papers.arxiv_2502_12679.changeOfVariable_indicator_Icc_of_ae_continuousAt_deriv`: Corollary
  `\label{C1}` — under the hypotheses of Theorem `\label{T1}` together with
  $m(\varphi^{-1}(\{\varphi(\alpha), \varphi(\beta)\})) = 0$, truncating $f$ by the indicator of
  the closed interval $J$ with endpoints $\varphi(\alpha)$ and $\varphi(\beta)$ preserves Riemann
  integrability of $(g \circ \varphi)\varphi'$ on $[\alpha, \beta]$ and yields the four-way
  integral identity.
-/

open MeasureTheory Filter Topology Set

namespace Papers.arxiv_2502_12679

private lemma image_Icc_eq_Icc_of_continuousOn {φ : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hφ_cont : ContinuousOn φ (Icc α β)) :
    let a := sInf (φ '' Icc α β)
    let b := sSup (φ '' Icc α β)
    a ≤ b ∧ a ∈ φ '' Icc α β ∧ b ∈ φ '' Icc α β ∧ φ '' Icc α β = Icc a b := by
  have hcomp : IsCompact (φ '' Icc α β) := isCompact_Icc.image_of_continuousOn hφ_cont
  have hne : (φ '' Icc α β).Nonempty := ⟨φ α, α, left_mem_Icc.mpr hαβ, rfl⟩
  have hconn : IsConnected (φ '' Icc α β) := (isConnected_Icc hαβ).image φ hφ_cont
  refine ⟨csInf_le hcomp.bddBelow (hcomp.sSup_mem hne),
    hcomp.sInf_mem hne, hcomp.sSup_mem hne, ?_⟩
  refine Subset.antisymm (fun x hx ↦ ⟨csInf_le hcomp.bddBelow hx, le_csSup hcomp.bddAbove hx⟩) ?_
  exact hconn.Icc_subset (hcomp.sInf_mem hne) (hcomp.sSup_mem hne)

private lemma isRiemannIntegrableOn_of_bdd_ae_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hb : ∃ C : ℝ, ∀ x ∈ Icc a b, |f x| ≤ C)
    (hc : ∀ᵐ x ∂volume, x ∈ Ioo a b → ContinuousAt f x) :
    IsRiemannIntegrableOn f a b := by
  obtain ⟨C, hC⟩ := hb
  let g : ℝ → ℝ := (Icc a b).indicator f
  have hg : IsRiemannIntegrableOn g a b := by
    refine isRiemannIntegrableOn_of_bdd_ae_continuousAt ⟨max C 0, fun x hx ↦ ?_⟩ ?_
    · simpa [g, indicator_of_mem hx] using (hC x hx).trans (le_max_left C 0)
    · have hnull : volume ({a, b} : Set ℝ) = 0 :=
        measure_union_null (measure_singleton a) (measure_singleton b)
      have hnot_mem : ∀ᵐ x ∂volume, x ∉ ({a, b} : Set ℝ) := by
        rw [ae_iff]
        convert hnull using 2
        ext x
        simp only [mem_ofPred_eq, not_not]
      filter_upwards [hc, hnot_mem] with x hcx hx_ne
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx_ne
      by_cases hx_mem : x ∈ Icc a b
      · have hx_Ioo : x ∈ Ioo a b :=
          ⟨lt_of_le_of_ne hx_mem.1 (Ne.symm hx_ne.1), lt_of_le_of_ne hx_mem.2 hx_ne.2⟩
        exact (hcx hx_Ioo).congr (by
          filter_upwards [Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2] with y hy
          exact (indicator_of_mem (Ioo_subset_Icc_self hy) f).symm)
      · exact continuousAt_const.congr (by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx_mem] with y hy
          exact (indicator_of_notMem hy f).symm)
  exact hg.congr fun x hx ↦ indicator_of_mem hx f

private lemma isRiemannIntegrableOn_mul {u v : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hu : IsRiemannIntegrableOn u α β) (hv : IsRiemannIntegrableOn v α β) :
    IsRiemannIntegrableOn (fun t ↦ u t * v t) α β := by
  rcases hαβ.eq_or_lt with rfl | hlt
  · exact (isRiemannIntegrableOn_const (u α * v α) α α).congr fun t ht ↦ by
      rw [Icc_self, mem_singleton_iff] at ht
      subst ht
      rfl
  · obtain ⟨Mu, hMu0, hMu⟩ := hu.exists_bound_Icc hlt
    obtain ⟨Mv, hMv0, hMv⟩ := hv.exists_bound_Icc hlt
    have hu_ae := ae_continuousAt_Ioo_of_isRiemannIntegrableOn hlt hu
    have hv_ae := ae_continuousAt_Ioo_of_isRiemannIntegrableOn hlt hv
    refine isRiemannIntegrableOn_of_bdd_ae_Ioo ⟨Mu * Mv, fun t ht ↦ ?_⟩ ?_
    · rw [abs_mul]
      exact mul_le_mul (hMu t ht) (hMv t ht) (abs_nonneg _) hMu0
    · filter_upwards [hu_ae, hv_ae] with t htu htv ht
      exact (htu ht).mul (htv ht)

private lemma abs_max_zero_le (y : ℝ) : |max y 0| ≤ |y| := by
  rcases le_total y 0 with h | h
  · rw [max_eq_right h, abs_zero]
    exact abs_nonneg y
  · rw [max_eq_left h]

private lemma isRiemannIntegrableOn_posPart_comp_mul_deriv {I : Set ℝ}
    {f φ : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hf : ∀ u v : ℝ, u ∈ I → v ∈ I → u ≤ v → IsRiemannIntegrableOn f u v)
    (hφ_cont : ContinuousOn φ (Icc α β)) (hφ_maps : MapsTo φ (Icc α β) I)
    (hφ'_ae : ∀ᵐ t ∂volume, t ∈ Ioo α β → ContinuousAt (deriv φ) t)
    (hprod : IsRiemannIntegrableOn (fun t ↦ f (φ t) * deriv φ t) α β) :
    IsRiemannIntegrableOn (fun t ↦ max (f (φ t)) 0 * deriv φ t) α β := by
  obtain ⟨hab, ha_mem, hb_mem, himg⟩ := image_Icc_eq_Icc_of_continuousOn hαβ.le hφ_cont
  set a := sInf (φ '' Icc α β)
  set b := sSup (φ '' Icc α β)
  obtain ⟨t_a, ht_a, hta_eq⟩ := ha_mem
  obtain ⟨t_b, ht_b, htb_eq⟩ := hb_mem
  have haI : a ∈ I := hta_eq ▸ hφ_maps ht_a
  have hbI : b ∈ I := htb_eq ▸ hφ_maps ht_b
  obtain ⟨Mf, hMf0, hMf⟩ : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ x ∈ Icc a b, |f x| ≤ Mf := by
    rcases hab.eq_or_lt with hab_eq | hlt_ab
    · refine ⟨|f a|, abs_nonneg _, fun x hx ↦ ?_⟩
      have hxa : x = a := by linarith [hx.1, hx.2, hab_eq]
      rw [hxa]
    · exact (hf a b haI hbI hlt_ab.le).exists_bound_Icc hlt_ab
  obtain ⟨Mp, _, hMp⟩ := hprod.exists_bound_Icc hαβ
  have hprod_ae := ae_continuousAt_Ioo_of_isRiemannIntegrableOn hαβ hprod
  refine isRiemannIntegrableOn_of_bdd_ae_Ioo ⟨Mp, fun t ht ↦ ?_⟩ ?_
  · calc |max (f (φ t)) 0 * deriv φ t|
        = |max (f (φ t)) 0| * |deriv φ t| := abs_mul _ _
      _ ≤ |f (φ t)| * |deriv φ t| := mul_le_mul_of_nonneg_right (abs_max_zero_le _) (abs_nonneg _)
      _ = |f (φ t) * deriv φ t| := (abs_mul _ _).symm
      _ ≤ Mp := hMp t ht
  · filter_upwards [hprod_ae, hφ'_ae] with t₀ ht₀_prod ht₀_φ' ht₀
    have hcont_prod := ht₀_prod ht₀
    have hcont_φ' := ht₀_φ' ht₀
    by_cases hd0 : deriv φ t₀ = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hε' : 0 < ε / (Mf + 1) := div_pos hε (by linarith)
      obtain ⟨δ₁, hδ₁, hφ'_small⟩ :=
        Metric.continuousAt_iff.mp hcont_φ' (ε / (Mf + 1)) hε'
      refine ⟨min δ₁ (min (t₀ - α) (β - t₀)),
        lt_min hδ₁ (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2)), fun t ht ↦ ?_⟩
      have ht_Icc : t ∈ Icc α β := by
        rw [Real.dist_eq, abs_lt] at ht
        have h1 : |t - t₀| < min (t₀ - α) (β - t₀) :=
          lt_of_lt_of_le (abs_lt.mpr ht) (min_le_right _ _)
        rw [abs_lt] at h1
        exact ⟨by linarith [h1.1, min_le_left (t₀ - α) (β - t₀)],
               by linarith [h1.2, min_le_right (t₀ - α) (β - t₀)]⟩
      have hφt_ab : φ t ∈ Icc a b := himg ▸ mem_image_of_mem φ ht_Icc
      have hmax_bd : |max (f (φ t)) 0| ≤ Mf :=
        (abs_max_zero_le _).trans (hMf (φ t) hφt_ab)
      have hd_bd : |deriv φ t| < ε / (Mf + 1) := by
        simpa [Real.dist_eq, hd0] using hφ'_small (lt_of_lt_of_le ht (min_le_left _ _))
      rw [Real.dist_eq, hd0, mul_zero, sub_zero, abs_mul]
      calc |max (f (φ t)) 0| * |deriv φ t|
          ≤ Mf * |deriv φ t| := mul_le_mul_of_nonneg_right hmax_bd (abs_nonneg _)
        _ ≤ Mf * (ε / (Mf + 1)) := mul_le_mul_of_nonneg_left hd_bd.le hMf0
        _ < ε := by
            rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
            nlinarith
    · have hquot : ContinuousAt (fun t ↦ (f (φ t) * deriv φ t) / deriv φ t) t₀ :=
        hcont_prod.div hcont_φ' hd0
      have hev : (fun t ↦ (f (φ t) * deriv φ t) / deriv φ t) =ᶠ[𝓝 t₀] fun t ↦ f (φ t) := by
        filter_upwards [hcont_φ'.eventually_ne hd0] with t hne
        exact mul_div_cancel_right₀ _ hne
      have hfφ_cont : ContinuousAt (fun t ↦ f (φ t)) t₀ := hquot.congr_of_eventuallyEq hev.symm
      exact (hfφ_cont.max continuousAt_const).mul hcont_φ'

private lemma changeOfVariable_of_ae_continuousAt_deriv_nonneg {I : Set ℝ}
    {f φ : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hf : ∀ u v : ℝ, u ∈ I → v ∈ I → u ≤ v → IsRiemannIntegrableOn f u v)
    (hf0 : ∀ x ∈ φ '' Icc α β, 0 ≤ f x)
    (hφ_cont : ContinuousOn φ (Icc α β)) (hφ_maps : MapsTo φ (Icc α β) I)
    (hφ_diff : DifferentiableOn ℝ φ (Ioo α β))
    (hφ'_ae : ∀ᵐ t ∂volume, t ∈ Ioo α β → ContinuousAt (deriv φ) t)
    (hprod : IsRiemannIntegrableOn (fun t ↦ f (φ t) * deriv φ t) α β) :
    ∫ x in φ α..φ β, f x = ∫ t in α..β, f (φ t) * deriv φ t := by
  rcases hαβ.eq_or_lt with rfl | hlt_αβ
  · simp
  · obtain ⟨hab, ha_mem, hb_mem, himg⟩ := image_Icc_eq_Icc_of_continuousOn hlt_αβ.le hφ_cont
    set a := sInf (φ '' Icc α β)
    set b := sSup (φ '' Icc α β)
    rcases hab.eq_or_lt with hab_eq | hlt_ab
    · have hconst : ∀ t ∈ Icc α β, φ t = a := by
        intro t ht
        have hmem : φ t ∈ Icc a b := himg ▸ mem_image_of_mem φ ht
        linarith [hmem.1, hmem.2]
      have hlhs : ∫ x in φ α..φ β, f x = 0 := by
        rw [hconst α (left_mem_Icc.mpr hlt_αβ.le), hconst β (right_mem_Icc.mpr hlt_αβ.le),
          intervalIntegral.integral_same]
      have hrhs : ∫ t in α..β, f (φ t) * deriv φ t = 0 := by
        rw [intervalIntegral.integral_of_le hlt_αβ.le]
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        have hne_β : ∀ᵐ t ∂volume, t ≠ β := by rw [ae_iff]; simp
        filter_upwards [hne_β] with t ht_ne ht_Ioc
        have ht_Ioo : t ∈ Ioo α β := ⟨ht_Ioc.1, lt_of_le_of_ne ht_Ioc.2 ht_ne⟩
        have hev : φ =ᶠ[𝓝 t] fun _ ↦ a := by
          filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
          exact hconst s (Ioo_subset_Icc_self hs)
        have hd0 : deriv φ t = 0 :=
          ((hasDerivAt_const t a).congr_of_eventuallyEq hev).deriv
        simp [hd0]
      exact hlhs.trans hrhs.symm
    · obtain ⟨t_a, ht_a, hta_eq⟩ := ha_mem
      obtain ⟨t_b, ht_b, htb_eq⟩ := hb_mem
      have haI : a ∈ I := hta_eq ▸ hφ_maps ht_a
      have hbI : b ∈ I := htb_eq ▸ hφ_maps ht_b
      have hfab : IsRiemannIntegrableOn f a b := hf a b haI hbI hlt_ab.le
      have hf0_ab : ∀ x ∈ Icc a b, 0 ≤ f x := fun x hx ↦ hf0 x (himg.symm ▸ hx)
      let fn : ℕ → ℝ → ℝ := fun n ↦ approxPiecewiseLinear f a b n
      have hf_ae_cont := ae_continuousAt_Ioo_of_isRiemannIntegrableOn hlt_ab hfab
      let N : Set ℝ := {x ∈ Icc a b | ¬ ContinuousAt f x}
      have hN_null : volume N = 0 := by
        have hsub : N ⊆ {x ∈ Ioo a b | ¬ ContinuousAt f x} ∪ ({a, b} : Set ℝ) := by
          rintro x ⟨hx, hnc⟩
          rcases hx.1.eq_or_lt with rfl | hgt
          · exact Or.inr (Or.inl rfl)
          · rcases hx.2.eq_or_lt with rfl | hlt
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl ⟨⟨hgt, hlt⟩, hnc⟩
        refine measure_mono_null hsub
          (measure_union_null ?_ (measure_union_null (measure_singleton a) (measure_singleton b)))
        simpa [ae_iff, and_assoc] using hf_ae_cont
      let M : Set ℝ := {t ∈ Ioo α β | φ t ∈ N}
      have hφM_null : volume (φ '' M) = 0 :=
        measure_mono_null (by rintro _ ⟨t, ht, rfl⟩; exact ht.2) hN_null
      have hφ'_zero_M : ∀ᵐ t ∂volume, t ∈ M → deriv φ t = 0 :=
        ae_deriv_eq_zero_of_differentiableAt_of_image_null
          (fun t ht ↦ hφ_diff.differentiableAt (isOpen_Ioo.mem_nhds ht.1)) hφM_null
      have hae_conv : ∀ᵐ t ∂volume, t ∈ Ioo α β →
          Tendsto (fun n ↦ fn n (φ t) * deriv φ t) atTop (𝓝 (f (φ t) * deriv φ t)) := by
        filter_upwards [hφ'_zero_M] with t htM ht_Ioo
        have hφt_ab : φ t ∈ Icc a b := himg ▸ mem_image_of_mem φ (Ioo_subset_Icc_self ht_Ioo)
        by_cases hc : ContinuousAt f (φ t)
        · exact (tendsto_approxPiecewiseLinear_of_continuousAt hlt_ab hf0_ab hφt_ab hc).mul_const
            (deriv φ t)
        · have hd0 : deriv φ t = 0 := htM ⟨ht_Ioo, hφt_ab, hc⟩
          simp [hd0]
      obtain ⟨Mp, _, hMp⟩ := hprod.exists_bound_Icc hlt_αβ
      have hmap_ab : MapsTo φ (Icc α β) (Icc a b) := fun t ht ↦ himg ▸ mem_image_of_mem φ ht
      have hfn_prod_int : ∀ n : ℕ, IsRiemannIntegrableOn (fun t ↦ fn n (φ t) * deriv φ t) α β := by
        intro n
        have hfn_cont := continuousOn_approxPiecewiseLinear f hlt_ab n
        refine isRiemannIntegrableOn_of_bdd_ae_Ioo ⟨Mp, fun t ht ↦ ?_⟩ ?_
        · have hφt_ab := hmap_ab ht
          have hnn := approxPiecewiseLinear_nonneg hlt_ab hf0_ab n hφt_ab
          have hle := approxPiecewiseLinear_le hlt_ab hf0_ab n hφt_ab
          calc |fn n (φ t) * deriv φ t|
              = |fn n (φ t)| * |deriv φ t| := abs_mul _ _
            _ ≤ |f (φ t)| * |deriv φ t| := by
                rw [abs_of_nonneg hnn, abs_of_nonneg (hf0_ab _ hφt_ab)]
                exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
            _ = |f (φ t) * deriv φ t| := (abs_mul _ _).symm
            _ ≤ Mp := hMp t ht
        · filter_upwards [hφ'_ae] with t ht_φ' ht_Ioo
          have hcomp : ContinuousAt (fn n ∘ φ) t :=
            (hfn_cont.comp hφ_cont hmap_ab).continuousAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)
          exact hcomp.mul (ht_φ' ht_Ioo)
      have hstep4 : ∀ n : ℕ,
          ∫ x in φ α..φ β, fn n x = ∫ t in α..β, fn n (φ t) * deriv φ t := by
        intro n
        have hfn_cont := continuousOn_approxPiecewiseLinear f hlt_ab n
        have hprim : HasPrimitiveOn (fn n) (Icc a b) :=
          hasPrimitiveOn_of_continuousOn_Icc hfn_cont
        have hfn_J : IsRiemannIntegrableOn (fn n) (min (φ α) (φ β)) (max (φ α) (φ β)) := by
          have hJ_sub : Icc (min (φ α) (φ β)) (max (φ α) (φ β)) ⊆ Icc a b :=
            ordConnected_Icc.uIcc_subset (hmap_ab (left_mem_Icc.mpr hlt_αβ.le))
              (hmap_ab (right_mem_Icc.mpr hlt_αβ.le))
          exact isRiemannIntegrableOn_of_continuousOn (hfn_cont.mono hJ_sub)
        exact changeOfVariable_of_hasPrimitiveOn ordConnected_Icc hlt_αβ.le hprim hmap_ab
          hφ_cont (fun t ht ↦ hφ_diff.differentiableAt (isOpen_Ioo.mem_nhds ht))
          hfn_J (hfn_prod_int n)
      have hstep5 : Tendsto (fun n ↦ ∫ x in φ α..φ β, fn n x) atTop (𝓝 (∫ x in φ α..φ β, f x)) := by
        rw [Metric.tendsto_atTop]
        have hlim_ab := Metric.tendsto_atTop.mp
          (tendsto_integral_abs_approxPiecewiseLinear_sub hlt_ab le_rfl hlt_ab.le le_rfl
            hf0_ab hfab)
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := hlim_ab ε hε
        refine ⟨N₀, fun n hn ↦ ?_⟩
        have hfn_cont := continuousOn_approxPiecewiseLinear f hlt_ab n
        have hsub_uIcc : uIcc (φ α) (φ β) ⊆ Icc a b :=
          ordConnected_Icc.uIcc_subset
            (hmap_ab (left_mem_Icc.mpr hlt_αβ.le))
            (hmap_ab (right_mem_Icc.mpr hlt_αβ.le))
        have hsub_uIcc' : uIcc (φ α) (φ β) ⊆ uIcc a b := by
          rwa [uIcc_of_le hlt_ab.le]
        have hfn_int_ab : IntervalIntegrable (fn n) volume a b :=
          hfn_cont.intervalIntegrable_of_Icc hlt_ab.le
        have hf_int_ab : IntervalIntegrable f volume a b :=
          hfab.intervalIntegrable hlt_ab.le
        have habs_int_ab : IntervalIntegrable (fun x ↦ |fn n x - f x|) volume a b :=
          (hfn_int_ab.sub hf_int_ab).abs
        have hdist_le : dist (∫ x in φ α..φ β, fn n x) (∫ x in φ α..φ β, f x) ≤
            ∫ x in a..b, |fn n x - f x| := by
          rw [Real.dist_eq, ← intervalIntegral.integral_sub
            (hfn_int_ab.mono_set hsub_uIcc') (hf_int_ab.mono_set hsub_uIcc')]
          have hbound_Ioc : |∫ x in φ α..φ β, (fn n x - f x)| ≤
              ∫ x in Ioc a b, |fn n x - f x| := by
            rcases le_total (φ α) (φ β) with hle | hge
            · have hsub_Icc : Icc (φ α) (φ β) ⊆ Icc a b := by
                rwa [uIcc_of_le hle] at hsub_uIcc
              have hbounds := (Icc_subset_Icc_iff hle).mp hsub_Icc
              calc |∫ x in φ α..φ β, (fn n x - f x)|
                    ≤ ∫ x in φ α..φ β, |fn n x - f x| :=
                      intervalIntegral.abs_integral_le_integral_abs hle
                  _ = ∫ x in Ioc (φ α) (φ β), |fn n x - f x| :=
                      intervalIntegral.integral_of_le hle
                  _ ≤ ∫ x in Ioc a b, |fn n x - f x| :=
                      setIntegral_mono_set habs_int_ab.1 (Eventually.of_forall fun _ ↦ abs_nonneg _)
                        (Eventually.of_forall (Ioc_subset_Ioc hbounds.1 hbounds.2))
            · have hsub_Icc : Icc (φ β) (φ α) ⊆ Icc a b := by
                have h2 : uIcc (φ β) (φ α) ⊆ Icc a b := uIcc_comm (φ β) (φ α) ▸ hsub_uIcc
                rwa [uIcc_of_le hge] at h2
              have hbounds := (Icc_subset_Icc_iff hge).mp hsub_Icc
              rw [intervalIntegral.integral_symm (φ β) (φ α), abs_neg]
              calc |∫ x in φ β..φ α, (fn n x - f x)|
                    ≤ ∫ x in φ β..φ α, |fn n x - f x| :=
                      intervalIntegral.abs_integral_le_integral_abs hge
                  _ = ∫ x in Ioc (φ β) (φ α), |fn n x - f x| :=
                      intervalIntegral.integral_of_le hge
                  _ ≤ ∫ x in Ioc a b, |fn n x - f x| :=
                      setIntegral_mono_set habs_int_ab.1
                        (Eventually.of_forall fun _ ↦ abs_nonneg _)
                        (Eventually.of_forall (Ioc_subset_Ioc hbounds.1 hbounds.2))
          exact hbound_Ioc.trans_eq (intervalIntegral.integral_of_le hlt_ab.le).symm
        have hN_lt : ∫ x in a..b, |fn n x - f x| < ε := by
          have h1 := hN₀ n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg
            (intervalIntegral.integral_nonneg hlt_ab.le fun _ _ ↦ abs_nonneg _)] at h1
          exact h1
        exact hdist_le.trans_lt hN_lt
      have hstep6 : Tendsto (fun n ↦ ∫ t in α..β, fn n (φ t) * deriv φ t) atTop
          (𝓝 (∫ t in α..β, f (φ t) * deriv φ t)) := by
        simp_rw [intervalIntegral.integral_of_le hlt_αβ.le]
        refine MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun t ↦ |f (φ t) * deriv φ t|)
          (fun n ↦ ((hfn_prod_int n).integrableOn_Ioc).aestronglyMeasurable)
          ((hprod.abs).integrableOn_Ioc) ?_ ?_
        · intro n
          rw [ae_restrict_iff' measurableSet_Ioc]
          refine Eventually.of_forall fun t ht ↦ ?_
          have hφt_ab : φ t ∈ Icc a b := hmap_ab (Ioc_subset_Icc_self ht)
          have hnn := approxPiecewiseLinear_nonneg hlt_ab hf0_ab n hφt_ab
          have hle := approxPiecewiseLinear_le hlt_ab hf0_ab n hφt_ab
          rw [Real.norm_eq_abs, abs_mul]
          calc |fn n (φ t)| * |deriv φ t|
              ≤ |f (φ t)| * |deriv φ t| := by
                rw [abs_of_nonneg hnn, abs_of_nonneg (hf0_ab _ hφt_ab)]
                exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
            _ = |f (φ t) * deriv φ t| := (abs_mul _ _).symm
        · rw [ae_restrict_iff' measurableSet_Ioc]
          have hne_β : ∀ᵐ t ∂volume, t ≠ β := by rw [ae_iff]; simp
          filter_upwards [hae_conv, hne_β] with t ht_conv ht_ne ht_Ioc
          exact ht_conv ⟨ht_Ioc.1, lt_of_le_of_ne ht_Ioc.2 ht_ne⟩
      have hstep5' : Tendsto (fun n ↦ ∫ t in α..β, fn n (φ t) * deriv φ t) atTop
          (𝓝 (∫ x in φ α..φ β, f x)) := by
        simpa only [hstep4] using hstep5
      exact tendsto_nhds_unique hstep5' hstep6

public section

/-- **First Change of Variable Theorem**: if `f : ℝ → ℝ` is Riemann integrable on
every compact subinterval `[u, v]` of an interval `I`, `φ : ℝ → ℝ` is continuous on `[α, β]`
(`α ≤ β`) mapping into `I`, differentiable on `(α, β)` with `deriv φ` continuous almost
everywhere on `(α, β)`, and `(f ∘ φ) * deriv φ` is Riemann integrable on `[α, β]`, then
`∫ x in φ α..φ β, f x = ∫ t in α..β, f (φ t) * deriv φ t`. -/
theorem changeOfVariable_of_ae_continuousAt_deriv {I : Set ℝ}
    {f φ : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hf : ∀ u v : ℝ, u ∈ I → v ∈ I → u ≤ v → IsRiemannIntegrableOn f u v)
    (hφ_cont : ContinuousOn φ (Icc α β)) (hφ_maps : MapsTo φ (Icc α β) I)
    (hφ_diff : DifferentiableOn ℝ φ (Ioo α β))
    (hφ'_ae : ∀ᵐ t ∂volume, t ∈ Ioo α β → ContinuousAt (deriv φ) t)
    (hprod : IsRiemannIntegrableOn (fun t ↦ f (φ t) * deriv φ t) α β) :
    ∫ x in φ α..φ β, f x = ∫ t in α..β, f (φ t) * deriv φ t := by
  rcases hαβ.eq_or_lt with rfl | hlt
  · simp
  · let fpos : ℝ → ℝ := fun x ↦ max (f x) 0
    let fneg : ℝ → ℝ := fun x ↦ max (-f x) 0
    have hfpos_int : ∀ u v : ℝ, u ∈ I → v ∈ I → u ≤ v → IsRiemannIntegrableOn fpos u v := by
      intro u v hu hv huv
      have h1 := hf u v hu hv huv
      have h2 := (h1.add h1.abs).smul (1 / 2 : ℝ)
      refine h2.congr fun x _ ↦ ?_
      dsimp only [fpos]
      rcases le_total (f x) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, abs_of_nonneg h]; ring
    have hfneg_int : ∀ u v : ℝ, u ∈ I → v ∈ I → u ≤ v → IsRiemannIntegrableOn fneg u v := by
      intro u v hu hv huv
      have h1 := (hf u v hu hv huv).neg
      have h2 := (h1.add h1.abs).smul (1 / 2 : ℝ)
      refine h2.congr fun x _ ↦ ?_
      dsimp only [fneg]
      rcases le_total (-f x) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, abs_of_nonneg h]; ring
    have hprod_pos : IsRiemannIntegrableOn (fun t ↦ fpos (φ t) * deriv φ t) α β :=
      isRiemannIntegrableOn_posPart_comp_mul_deriv (f := f) hlt hf hφ_cont hφ_maps hφ'_ae hprod
    have hprod_neg : IsRiemannIntegrableOn (fun t ↦ fneg (φ t) * deriv φ t) α β := by
      have hneg_prod : IsRiemannIntegrableOn (fun t ↦ (-f) (φ t) * deriv φ t) α β :=
        hprod.neg.congr fun t _ ↦ by simp [neg_mul]
      exact isRiemannIntegrableOn_posPart_comp_mul_deriv (f := -f) hlt
        (fun u v hu hv huv ↦ (hf u v hu hv huv).neg) hφ_cont hφ_maps hφ'_ae hneg_prod
    have hid_pos : ∫ x in φ α..φ β, fpos x = ∫ t in α..β, fpos (φ t) * deriv φ t :=
      changeOfVariable_of_ae_continuousAt_deriv_nonneg (f := fpos) hlt.le hfpos_int
        (fun _ _ ↦ le_max_right _ _) hφ_cont hφ_maps hφ_diff hφ'_ae hprod_pos
    have hid_neg : ∫ x in φ α..φ β, fneg x = ∫ t in α..β, fneg (φ t) * deriv φ t :=
      changeOfVariable_of_ae_continuousAt_deriv_nonneg (f := fneg) hlt.le hfneg_int
        (fun _ _ ↦ le_max_right _ _) hφ_cont hφ_maps hφ_diff hφ'_ae hprod_neg
    have hdecomp : ∀ x, f x = fpos x - fneg x := by
      intro x
      dsimp only [fpos, fneg]
      rcases le_total (f x) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    have hfu : IntervalIntegrable fpos volume (φ α) (φ β) := by
      rcases le_total (φ α) (φ β) with hle | hge
      · exact (hfpos_int (φ α) (φ β) (hφ_maps (left_mem_Icc.mpr hlt.le))
          (hφ_maps (right_mem_Icc.mpr hlt.le)) hle).intervalIntegrable hle
      · exact ((hfpos_int (φ β) (φ α) (hφ_maps (right_mem_Icc.mpr hlt.le))
          (hφ_maps (left_mem_Icc.mpr hlt.le)) hge).intervalIntegrable hge).symm
    have hfv : IntervalIntegrable fneg volume (φ α) (φ β) := by
      rcases le_total (φ α) (φ β) with hle | hge
      · exact (hfneg_int (φ α) (φ β) (hφ_maps (left_mem_Icc.mpr hlt.le))
          (hφ_maps (right_mem_Icc.mpr hlt.le)) hle).intervalIntegrable hle
      · exact ((hfneg_int (φ β) (φ α) (hφ_maps (right_mem_Icc.mpr hlt.le))
          (hφ_maps (left_mem_Icc.mpr hlt.le)) hge).intervalIntegrable hge).symm
    have hlhs : ∫ x in φ α..φ β, f x =
        (∫ x in φ α..φ β, fpos x) - ∫ x in φ α..φ β, fneg x := by
      simp_rw [hdecomp]
      exact intervalIntegral.integral_sub hfu hfv
    have hrhs : ∫ t in α..β, f (φ t) * deriv φ t =
        (∫ t in α..β, fpos (φ t) * deriv φ t) - ∫ t in α..β, fneg (φ t) * deriv φ t := by
      have heq : ∀ t, f (φ t) * deriv φ t =
          fpos (φ t) * deriv φ t - fneg (φ t) * deriv φ t := by
        intro t
        rw [hdecomp (φ t), sub_mul]
      simp_rw [heq]
      exact intervalIntegral.integral_sub (hprod_pos.intervalIntegrable hlt.le)
        (hprod_neg.intervalIntegrable hlt.le)
    rw [hlhs, hrhs, hid_pos, hid_neg]

/-- **Corollary to First Change of Variable Theorem**: under the hypotheses of
Theorem `\label{T1}` together with `volume {t ∈ Icc α β | φ t = φ α ∨ φ t = φ β} = 0`, truncating
`f` by the indicator `g := (uIcc (φ α) (φ β)).indicator f` preserves Riemann integrability of
`(g ∘ φ) * deriv φ` on `[α, β]` and yields the four-way integral equality. -/
theorem changeOfVariable_indicator_Icc_of_ae_continuousAt_deriv {I : Set ℝ}
    {f φ : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hf : ∀ u v : ℝ, u ∈ I → v ∈ I → u ≤ v → IsRiemannIntegrableOn f u v)
    (hφ_cont : ContinuousOn φ (Icc α β)) (hφ_maps : MapsTo φ (Icc α β) I)
    (hφ_diff : DifferentiableOn ℝ φ (Ioo α β))
    (hφ'_ae : ∀ᵐ t ∂volume, t ∈ Ioo α β → ContinuousAt (deriv φ) t)
    (hprod : IsRiemannIntegrableOn (fun t ↦ f (φ t) * deriv φ t) α β)
    (hnull : volume {t ∈ Icc α β | φ t = φ α ∨ φ t = φ β} = 0) :
    let g := (uIcc (φ α) (φ β)).indicator f
    IsRiemannIntegrableOn (fun t ↦ g (φ t) * deriv φ t) α β ∧
      ∫ x in φ α..φ β, g x = ∫ x in φ α..φ β, f x ∧
      ∫ x in φ α..φ β, f x = ∫ t in α..β, f (φ t) * deriv φ t ∧
      ∫ t in α..β, f (φ t) * deriv φ t = ∫ t in α..β, g (φ t) * deriv φ t := by
  intro g
  let J : Set ℝ := uIcc (φ α) (φ β)
  let S : Set ℝ := Icc α β ∩ φ ⁻¹' J
  have hS_closed : IsClosed S :=
    hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_uIcc
  have hfront_S : frontier S ⊆ ({α, β} : Set ℝ) ∪ {t ∈ Icc α β | φ t = φ α ∨ φ t = φ β} := by
    intro t ht
    rw [hS_closed.frontier_eq] at ht
    rcases ht with ⟨htS, hnot_int⟩
    by_cases hα : t = α
    · exact Or.inl (Or.inl hα)
    · by_cases hβ : t = β
      · exact Or.inl (Or.inr hβ)
      · by_cases hφα : φ t = φ α
        · exact Or.inr ⟨htS.1, Or.inl hφα⟩
        · by_cases hφβ : φ t = φ β
          · exact Or.inr ⟨htS.1, Or.inr hφβ⟩
          · exfalso
            have ht_Ioo : t ∈ Ioo α β :=
              ⟨lt_of_le_of_ne htS.1.1 (Ne.symm hα), lt_of_le_of_ne htS.1.2 hβ⟩
            have hφt_Ioo : φ t ∈ Ioo (min (φ α) (φ β)) (max (φ α) (φ β)) := by
              refine ⟨lt_of_le_of_ne htS.2.1 ?_, lt_of_le_of_ne htS.2.2 ?_⟩
              · rcases le_total (φ α) (φ β) with hle | hge
                · rw [min_eq_left hle]; exact Ne.symm hφα
                · rw [min_eq_right hge]; exact Ne.symm hφβ
              · rcases le_total (φ α) (φ β) with hle | hge
                · rw [max_eq_right hle]; exact hφβ
                · rw [max_eq_left hge]; exact hφα
            have hnhds : Ioo α β ∩ φ ⁻¹' Ioo (min (φ α) (φ β)) (max (φ α) (φ β)) ∈ 𝓝 t :=
              inter_mem (Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2)
                ((hφ_cont.continuousAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)).preimage_mem_nhds
                  (Ioo_mem_nhds hφt_Ioo.1 hφt_Ioo.2))
            have hsub : Ioo α β ∩ φ ⁻¹' Ioo (min (φ α) (φ β)) (max (φ α) (φ β)) ⊆ S :=
              fun s hs ↦ ⟨Ioo_subset_Icc_self hs.1, Ioo_subset_Icc_self hs.2⟩
            exact hnot_int (mem_interior_iff_mem_nhds.mpr (mem_of_superset hnhds hsub))
  have hfront_S_null : volume (frontier S) = 0 :=
    measure_mono_null hfront_S
      (measure_union_null (measure_union_null (measure_singleton α) (measure_singleton β)) hnull)
  have hχS : IsRiemannIntegrableOn (S.indicator fun _ ↦ (1 : ℝ)) α β :=
    isRiemannIntegrableOn_indicator_of_measure_frontier_zero hfront_S_null
      ⟨1, fun _ _ ↦ by norm_num⟩ (Eventually.of_forall fun _ ↦ continuousAt_const)
  have hχφJ : IsRiemannIntegrableOn ((φ ⁻¹' J).indicator fun _ ↦ (1 : ℝ)) α β :=
    hχS.congr fun t ht ↦ by
      by_cases hmem : φ t ∈ J <;> simp [S, ht, hmem]
  have hg_prod : IsRiemannIntegrableOn (fun t ↦ g (φ t) * deriv φ t) α β := by
    refine (isRiemannIntegrableOn_mul hαβ hχφJ hprod).congr fun t _ ↦ ?_
    by_cases ht : φ t ∈ J <;> simp [g, J, ht]
  have hg_int : ∀ u v : ℝ, u ∈ I → v ∈ I → u ≤ v → IsRiemannIntegrableOn g u v := by
    intro u v hu hv huv
    have hfront_J : volume (frontier J) = 0 := by
      have hsub : frontier J ⊆ ({min (φ α) (φ β), max (φ α) (φ β)} : Set ℝ) := by
        rw [isClosed_uIcc.frontier_eq]
        rintro x ⟨hx1, hx2⟩
        by_cases h1 : x = min (φ α) (φ β)
        · exact Or.inl h1
        · by_cases h2 : x = max (φ α) (φ β)
          · exact Or.inr h2
          · exfalso
            have hx_Ioo : x ∈ Ioo (min (φ α) (φ β)) (max (φ α) (φ β)) :=
              ⟨lt_of_le_of_ne hx1.1 (Ne.symm h1), lt_of_le_of_ne hx1.2 h2⟩
            exact hx2 (mem_interior_iff_mem_nhds.mpr
              (mem_of_superset (Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2) Ioo_subset_Icc_self))
      exact measure_mono_null hsub
        (measure_union_null (measure_singleton _) (measure_singleton _))
    have hχJ :=
      isRiemannIntegrableOn_indicator_of_measure_frontier_zero (g := fun _ ↦ (1 : ℝ))
        (a := u) (b := v) hfront_J
        ⟨1, fun _ _ ↦ by norm_num⟩ (Eventually.of_forall fun _ ↦ continuousAt_const)
    refine (isRiemannIntegrableOn_mul huv hχJ (hf u v hu hv huv)).congr fun x _ ↦ ?_
    by_cases hx : x ∈ J <;> simp [g, J, hx]
  have hid_f :=
    changeOfVariable_of_ae_continuousAt_deriv hαβ hf hφ_cont hφ_maps hφ_diff hφ'_ae hprod
  have hid_g :=
    changeOfVariable_of_ae_continuousAt_deriv hαβ hg_int hφ_cont hφ_maps hφ_diff hφ'_ae hg_prod
  have hgf : ∫ x in φ α..φ β, g x = ∫ x in φ α..φ β, f x :=
    intervalIntegral.integral_congr fun x hx ↦ indicator_of_mem hx f
  exact ⟨hg_prod, hgf, hid_f, hid_f.symm.trans (hgf.symm.trans hid_g)⟩

end

end Papers.arxiv_2502_12679
