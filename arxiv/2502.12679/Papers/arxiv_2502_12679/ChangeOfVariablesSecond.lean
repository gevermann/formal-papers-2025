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

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Second and Third Change of Variable Theorems

This module formalizes Sections 6 and 7 of Oswaldo Rio Branco de Oliveira,
*The Change of Variable Formula Integrals, do they have equal value?* (`arXiv:2502.12679v5`),
proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_12679.changeOfVariable_of_ae_continuousWithinAt`: Theorem `\label{T2}` —
  if $f : I \to \mathbb{R}$ is almost everywhere continuous within an interval $I$,
  $\varphi : [\alpha, \beta] \to I$ is continuous on $[\alpha, \beta]$ and differentiable on
  $(\alpha, \beta)$ (with no continuity or integrability hypothesis on $\varphi'$), $f$ is
  Riemann integrable on the closed interval $J$ with endpoints $\varphi(\alpha)$ and
  $\varphi(\beta)$ (even if $f$ is unbounded outside $J$), and $(f \circ \varphi)\varphi'$ is
  Riemann integrable on $[\alpha, \beta]$, then
  $\int_{\varphi(\alpha)}^{\varphi(\beta)} f(x)\,dx =
  \int_\alpha^\beta f(\varphi(t))\varphi'(t)\,dt$.
* `Papers.arxiv_2502_12679.changeOfVariable_of_locally_integrable_deriv`: Corollary `\label{C2}` —
  when $\varphi'$ is Riemann integrable on every closed subinterval
  $[c, d] \subset (\alpha, \beta)$, $(f \circ \varphi)\varphi'$ is Riemann integrable on
  $[\alpha, \beta]$, and $f|_J$ is bounded, $f|_J$ is Riemann integrable and the
  change-of-variable formula holds.
* `Papers.arxiv_2502_12679.changeOfVariable_Icc`: Theorem `\label{T3}` — when
  $f : [a, b] \to \mathbb{R}$ is Riemann integrable and $\varphi : [\alpha, \beta] \to [a, b]$ is
  continuous on $[\alpha, \beta]$, differentiable on $(\alpha, \beta)$, maps $\varphi(\alpha) = a$
  and $\varphi(\beta) = b$, and
  $(f \circ \varphi)\varphi'$ is Riemann integrable on $[\alpha, \beta]$, then
  $\int_a^b f(x)\,dx = \int_\alpha^\beta f(\varphi(t))\varphi'(t)\,dt$.
-/

open MeasureTheory Filter Topology Set

namespace Papers.arxiv_2502_12679

private lemma image_Icc_eq_Icc_of_continuousOn' {φ : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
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

private lemma isRiemannIntegrableOn_of_bdd_ae_Ioo' {f : ℝ → ℝ} {a b : ℝ}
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

private lemma abs_max_zero_le' (y : ℝ) : |max y 0| ≤ |y| := by
  rcases le_total y 0 with h | h
  · rw [max_eq_right h, abs_zero]
    exact abs_nonneg y
  · rw [max_eq_left h]

private lemma changeOfVariable_of_ae_continuousWithinAt_posPart {I : Set ℝ} (hI : I.OrdConnected)
    {f φ : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hf_ae : ∀ᵐ x ∂volume, x ∈ I → ContinuousWithinAt f I x)
    (hfJ : IsRiemannIntegrableOn f (min (φ α) (φ β)) (max (φ α) (φ β)))
    (hφ_cont : ContinuousOn φ (Icc α β)) (hφ_maps : MapsTo φ (Icc α β) I)
    (hφ_diff : DifferentiableOn ℝ φ (Ioo α β))
    (hprod : IsRiemannIntegrableOn (fun t ↦ f (φ t) * deriv φ t) α β) :
    let p : ℝ → ℝ := fun x ↦ max (f x) 0
    IntegrableOn (fun t ↦ p (φ t) * deriv φ t) (Ioc α β) volume ∧
      ∫ x in φ α..φ β, p x = ∫ t in α..β, p (φ t) * deriv φ t := by
  intro p
  obtain ⟨hab, ha_mem, hb_mem, himg⟩ := image_Icc_eq_Icc_of_continuousOn' hαβ.le hφ_cont
  set a := sInf (φ '' Icc α β)
  set b := sSup (φ '' Icc α β)
  have hprod_int : IntegrableOn (fun t ↦ |f (φ t) * deriv φ t|) (Ioc α β) volume :=
    (hprod.abs).integrableOn_Ioc
  rcases hab.eq_or_lt with hab_eq | hlt_ab
  · have hconst : ∀ t ∈ Icc α β, φ t = a := by
      intro t ht
      have hmem : φ t ∈ Icc a b := himg ▸ mem_image_of_mem φ ht
      linarith [hmem.1, hmem.2]
    have hae_zero : ∀ᵐ t ∂volume, t ∈ Ioc α β → p (φ t) * deriv φ t = 0 := by
      have hne_β : ∀ᵐ t ∂volume, t ≠ β := by rw [ae_iff]; simp
      filter_upwards [hne_β] with t ht_ne ht_Ioc
      have ht_Ioo : t ∈ Ioo α β := ⟨ht_Ioc.1, lt_of_le_of_ne ht_Ioc.2 ht_ne⟩
      have hev : φ =ᶠ[𝓝 t] fun _ ↦ a := by
        filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
        exact hconst s (Ioo_subset_Icc_self hs)
      have hd0 : deriv φ t = 0 :=
        ((hasDerivAt_const t a).congr_of_eventuallyEq hev).deriv
      simp [hd0]
    have hae_zero_res : (fun t ↦ p (φ t) * deriv φ t) =ᵐ[volume.restrict (Ioc α β)] 0 := by
      change ∀ᵐ t ∂volume.restrict (Ioc α β), p (φ t) * deriv φ t = 0
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact hae_zero
    refine ⟨integrableOn_zero.congr_fun_ae hae_zero_res.symm, ?_⟩
    have hlhs : ∫ x in φ α..φ β, p x = 0 := by
      rw [hconst α (left_mem_Icc.mpr hαβ.le), hconst β (right_mem_Icc.mpr hαβ.le),
        intervalIntegral.integral_same]
    have hrhs : ∫ t in α..β, p (φ t) * deriv φ t = 0 := by
      rw [intervalIntegral.integral_of_le hαβ.le]
      exact setIntegral_eq_zero_of_ae_eq_zero hae_zero
    exact hlhs.trans hrhs.symm
  · obtain ⟨t_a, ht_a, hta_eq⟩ := ha_mem
    obtain ⟨t_b, ht_b, htb_eq⟩ := hb_mem
    have hab_sub : Icc a b ⊆ I :=
      hta_eq ▸ htb_eq ▸ hI.out (hφ_maps ht_a) (hφ_maps ht_b)
    have hmap_ab : MapsTo φ (Icc α β) (Icc a b) := fun t ht ↦ himg ▸ mem_image_of_mem φ ht
    set c := min (φ α) (φ β)
    set d := max (φ α) (φ β)
    have hcd : c ≤ d := min_le_max
    have hJ_sub : Icc c d ⊆ Icc a b :=
      ordConnected_Icc.uIcc_subset (hmap_ab (left_mem_Icc.mpr hαβ.le))
        (hmap_ab (right_mem_Icc.mpr hαβ.le))
    have hpJ : IsRiemannIntegrableOn p c d := by
      refine ((hfJ.add hfJ.abs).smul (1 / 2 : ℝ)).congr fun x _ ↦ ?_
      dsimp only [p]
      rcases le_total (f x) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, abs_of_nonneg h]; ring
    let pn : ℕ → ℝ → ℝ := fun n ↦ approxPiecewiseLinear p a b n
    let N : Set ℝ := {x ∈ Icc a b | ¬ ContinuousWithinAt f I x}
    have hN_null : volume N = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hf_ae)
      exact Classical.not_imp.mpr ⟨hab_sub hx.1, hx.2⟩
    let M : Set ℝ := {t ∈ Ioo α β | φ t ∈ N}
    have hφM_null : volume (φ '' M) = 0 :=
      measure_mono_null (by rintro _ ⟨t, ht, rfl⟩; exact ht.2) hN_null
    have hφ'_zero_M : ∀ᵐ t ∂volume, t ∈ M → deriv φ t = 0 :=
      ae_deriv_eq_zero_of_differentiableAt_of_image_null
        (fun t ht ↦ hφ_diff.differentiableAt (isOpen_Ioo.mem_nhds ht.1)) hφM_null
    have hae_conv : ∀ᵐ t ∂volume, t ∈ Ioo α β →
        Tendsto (fun n ↦ pn n (φ t) * deriv φ t) atTop (𝓝 (p (φ t) * deriv φ t)) := by
      filter_upwards [hφ'_zero_M] with t htM ht_Ioo
      have hφt_ab : φ t ∈ Icc a b := himg ▸ mem_image_of_mem φ (Ioo_subset_Icc_self ht_Ioo)
      by_cases hc : ContinuousWithinAt f I (φ t)
      · have hcp : ContinuousWithinAt p (Icc a b) (φ t) := by
          have hcp_I : ContinuousWithinAt p I (φ t) := hc.max continuousWithinAt_const
          exact hcp_I.mono hab_sub
        exact (tendsto_approxPiecewiseLinear_of_continuousWithinAt hlt_ab
          (fun _ _ ↦ le_max_right _ _) hφt_ab hcp).mul_const (deriv φ t)
      · have hd0 : deriv φ t = 0 := htM ⟨ht_Ioo, hφt_ab, hc⟩
        simp [hd0]
    have hae_conv_Ioc : ∀ᵐ t ∂volume.restrict (Ioc α β),
        Tendsto (fun n ↦ pn n (φ t) * deriv φ t) atTop (𝓝 (p (φ t) * deriv φ t)) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne_β : ∀ᵐ t ∂volume, t ≠ β := by rw [ae_iff]; simp
      filter_upwards [hae_conv, hne_β] with t ht_conv ht_ne ht_Ioc
      exact ht_conv ⟨ht_Ioc.1, lt_of_le_of_ne ht_Ioc.2 ht_ne⟩
    have hpn_meas : ∀ n : ℕ,
        AEStronglyMeasurable (fun t ↦ pn n (φ t) * deriv φ t) (volume.restrict (Ioc α β)) := by
      intro n
      have hpn_cont := continuousOn_approxPiecewiseLinear p hlt_ab n
      have hcomp_aem : AEMeasurable (fun t ↦ pn n (φ t)) (volume.restrict (Ioc α β)) :=
        ((hpn_cont.comp hφ_cont hmap_ab).aemeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      exact (hcomp_aem.mul (measurable_deriv φ).aemeasurable).aestronglyMeasurable
    have hpn_int : ∀ n : ℕ,
        IntegrableOn (fun t ↦ pn n (φ t) * deriv φ t) (Ioc α β) volume := by
      intro n
      refine hprod_int.mono' (hpn_meas n) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t ht ↦ ?_
      have hφt_ab : φ t ∈ Icc a b := hmap_ab (Ioc_subset_Icc_self ht)
      have hnn := approxPiecewiseLinear_nonneg (f := p) hlt_ab (fun _ _ ↦ le_max_right _ _) n hφt_ab
      have hle := approxPiecewiseLinear_le (f := p) hlt_ab (fun _ _ ↦ le_max_right _ _) n hφt_ab
      rw [Real.norm_eq_abs, abs_mul]
      calc |pn n (φ t)| * |deriv φ t|
          ≤ |f (φ t)| * |deriv φ t| := by
            rw [abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_right
              (hle.trans ((le_abs_self _).trans (abs_max_zero_le' _))) (abs_nonneg _)
        _ = |f (φ t) * deriv φ t| := (abs_mul _ _).symm
    have hp_meas :
        AEStronglyMeasurable (fun t ↦ p (φ t) * deriv φ t) (volume.restrict (Ioc α β)) :=
      aestronglyMeasurable_of_tendsto_ae atTop hpn_meas
        (hae_conv_Ioc.mono fun _ ht ↦ ht)
    have hp_int : IntegrableOn (fun t ↦ p (φ t) * deriv φ t) (Ioc α β) volume := by
      refine hprod_int.mono' hp_meas ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t _ ↦ ?_
      dsimp only [p]
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_max_zero_le' _) (abs_nonneg _)).trans_eq
        (abs_mul _ _).symm
    have hstep4 : ∀ n : ℕ,
        ∫ x in φ α..φ β, pn n x = ∫ t in α..β, pn n (φ t) * deriv φ t := by
      intro n
      have hpn_cont := continuousOn_approxPiecewiseLinear p hlt_ab n
      obtain ⟨Pn, hPn⟩ := hasPrimitiveOn_iff.mp (hasPrimitiveOn_of_continuousOn_Icc hpn_cont)
      let g : ℝ → ℝ := fun t ↦ pn n (φ t) * deriv φ t
      have hg_int : IntervalIntegrable g volume α β :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ.le).mpr (hpn_int n)
      have hhalf : 0 < (β - α) / 2 := half_pos (sub_pos.mpr hαβ)
      have hlim_rhs : Tendsto (fun ε : ℝ ↦ Pn (φ (β - ε)) - Pn (φ (α + ε)))
          (𝓝[>] 0) (𝓝 (Pn (φ β) - Pn (φ α))) := by
        have hPnφ_cont : ContinuousOn (Pn ∘ φ) (Icc α β) :=
          hPn.continuousOn.comp hφ_cont hmap_ab
        have hβ0 : Tendsto (fun ε : ℝ ↦ β - ε) (𝓝 0) (𝓝 β) := by
          simpa using (tendsto_const_nhds (x := β)).sub (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
        have hα0 : Tendsto (fun ε : ℝ ↦ α + ε) (𝓝 0) (𝓝 α) := by
          simpa using (tendsto_const_nhds (x := α)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
        have hβ_tend : Tendsto (fun ε : ℝ ↦ β - ε) (𝓝[>] 0) (𝓝[Icc α β] β) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨hβ0.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε
          exact ⟨by linarith [hε.1, hε.2], by linarith [hε.1]⟩
        have hα_tend : Tendsto (fun ε : ℝ ↦ α + ε) (𝓝[>] 0) (𝓝[Icc α β] α) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨hα0.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε
          exact ⟨by linarith [hε.1], by linarith [hε.1, hε.2]⟩
        exact ((hPnφ_cont.continuousWithinAt (right_mem_Icc.mpr hαβ.le)).tendsto.comp hβ_tend).sub
          ((hPnφ_cont.continuousWithinAt (left_mem_Icc.mpr hαβ.le)).tendsto.comp hα_tend)
      have hlim_lhs : Tendsto (fun ε : ℝ ↦ ∫ t in (α + ε)..(β - ε), g t)
          (𝓝[>] 0) (𝓝 (∫ t in α..β, g t)) := by
        have hprim_cont :=
          (intervalIntegral.continuousOn_primitive
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hαβ.le).mp hg_int)).congr
              fun _ hy ↦ intervalIntegral.integral_of_le hy.1
        have hβ0 : Tendsto (fun ε : ℝ ↦ β - ε) (𝓝 0) (𝓝 β) := by
          simpa using (tendsto_const_nhds (x := β)).sub (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
        have hα0 : Tendsto (fun ε : ℝ ↦ α + ε) (𝓝 0) (𝓝 α) := by
          simpa using (tendsto_const_nhds (x := α)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
        have hβ_tend : Tendsto (fun ε : ℝ ↦ β - ε) (𝓝[>] 0) (𝓝[Icc α β] β) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨hβ0.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε
          exact ⟨by linarith [hε.1, hε.2], by linarith [hε.1]⟩
        have hα_tend : Tendsto (fun ε : ℝ ↦ α + ε) (𝓝[>] 0) (𝓝[Icc α β] α) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨hα0.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε
          exact ⟨by linarith [hε.1], by linarith [hε.1, hε.2]⟩
        have h1 : Tendsto (fun ε : ℝ ↦ ∫ t in α..(β - ε), g t)
            (𝓝[>] 0) (𝓝 (∫ t in α..β, g t)) :=
          (hprim_cont β (right_mem_Icc.mpr hαβ.le)).tendsto.comp hβ_tend
        have h2 : Tendsto (fun ε : ℝ ↦ ∫ t in α..(α + ε), g t)
            (𝓝[>] 0) (𝓝 (∫ t in α..α, g t)) :=
          (hprim_cont α (left_mem_Icc.mpr hαβ.le)).tendsto.comp hα_tend
        have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
            ∫ t in (α + ε)..(β - ε), g t =
              (∫ t in α..(β - ε), g t) - (∫ t in α..(α + ε), g t) := by
          filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε
          have hα_mem : α + ε ∈ uIcc α β := by
            rw [uIcc_of_le hαβ.le]; exact ⟨by linarith [hε.1], by linarith [hε.1, hε.2]⟩
          have hβ_mem : β - ε ∈ uIcc α β := by
            rw [uIcc_of_le hαβ.le]; exact ⟨by linarith [hε.1, hε.2], by linarith [hε.1]⟩
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hα_mem))
            (hg_int.mono_set (uIcc_subset_uIcc hα_mem hβ_mem))
          linarith
        rw [tendsto_congr' heq]
        simpa using h1.sub h2
      have hev_eq : (fun ε : ℝ ↦ ∫ t in (α + ε)..(β - ε), g t) =ᶠ[𝓝[>] 0]
          (fun ε : ℝ ↦ Pn (φ (β - ε)) - Pn (φ (α + ε))) := by
        filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε
        have hα_mem : α + ε ∈ uIcc α β := by
          rw [uIcc_of_le hαβ.le]; exact ⟨by linarith [hε.1], by linarith [hε.1, hε.2]⟩
        have hβ_mem : β - ε ∈ uIcc α β := by
          rw [uIcc_of_le hαβ.le]; exact ⟨by linarith [hε.1, hε.2], by linarith [hε.1]⟩
        have hsub_le : α + ε ≤ β - ε := by linarith [hε.1, hε.2]
        have hcomp_deriv := hPn.hasDerivAt_comp (hmap_ab.mono Ioo_subset_Icc_self Subset.rfl)
          (fun t ht ↦ (hφ_diff.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt)
        have hd_sub : ∀ t ∈ Icc (α + ε) (β - ε),
            HasDerivWithinAt (Pn ∘ φ) (g t) (Icc (α + ε) (β - ε)) t :=
          fun t ht ↦
            (hcomp_deriv t ⟨by linarith [hε.1, ht.1], by linarith [hε.1, ht.2]⟩).hasDerivWithinAt
        exact intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hsub_le hd_sub
          (hg_int.mono_set (uIcc_subset_uIcc hα_mem hβ_mem))
      have h_id_ab : ∫ t in α..β, g t = Pn (φ β) - Pn (φ α) :=
        tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hlim_rhs
      have h_id_cd : ∫ x in φ α..φ β, pn n x = Pn (φ β) - Pn (φ α) := by
        rcases le_total (φ α) (φ β) with hle | hge
        · have hsub' : Icc (φ α) (φ β) ⊆ Icc a b := by
            simpa [c, d, min_eq_left hle, max_eq_right hle] using hJ_sub
          exact intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hle
            (fun x hx ↦ (isPrimitiveOn_iff.mp hPn x (hsub' hx)).mono hsub')
            ((hpn_cont.mono hsub').intervalIntegrable_of_Icc hle)
        · have hsub' : Icc (φ β) (φ α) ⊆ Icc a b := by
            simpa [c, d, min_eq_right hge, max_eq_left hge] using hJ_sub
          rw [intervalIntegral.integral_symm (φ β) (φ α),
            intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hge
              (fun x hx ↦ (isPrimitiveOn_iff.mp hPn x (hsub' hx)).mono hsub')
              ((hpn_cont.mono hsub').intervalIntegrable_of_Icc hge),
            neg_sub]
      exact h_id_cd.trans h_id_ab.symm
    have hstep5 : Tendsto (fun n ↦ ∫ x in φ α..φ β, pn n x) atTop (𝓝 (∫ x in φ α..φ β, p x)) := by
      rw [Metric.tendsto_atTop]
      have hJ_bounds := (Icc_subset_Icc_iff hcd).mp hJ_sub
      have hlim_cd := Metric.tendsto_atTop.mp
        (tendsto_integral_abs_approxPiecewiseLinear_sub hlt_ab hJ_bounds.1 hcd hJ_bounds.2
          (fun _ _ ↦ le_max_right _ _) hpJ)
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hlim_cd ε hε
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hpn_cont := (continuousOn_approxPiecewiseLinear p hlt_ab n).mono hJ_sub
      have hpn_int_cd : IntervalIntegrable (pn n) volume c d :=
        hpn_cont.intervalIntegrable_of_Icc hcd
      have hp_int_cd : IntervalIntegrable p volume c d := hpJ.intervalIntegrable hcd
      have hdist_le : dist (∫ x in φ α..φ β, pn n x) (∫ x in φ α..φ β, p x) ≤
          ∫ x in c..d, |pn n x - p x| := by
        rcases le_total (φ α) (φ β) with hle | hge
        · have hc_eq : c = φ α := min_eq_left hle
          have hd_eq : d = φ β := max_eq_right hle
          rw [Real.dist_eq, ← hc_eq, ← hd_eq, ← intervalIntegral.integral_sub hpn_int_cd hp_int_cd]
          exact intervalIntegral.abs_integral_le_integral_abs hcd
        · have hc_eq : c = φ β := min_eq_right hge
          have hd_eq : d = φ α := max_eq_left hge
          rw [Real.dist_eq, intervalIntegral.integral_symm (φ β) (φ α),
            intervalIntegral.integral_symm (φ β) (φ α), sub_neg_eq_add, neg_add_eq_sub,
            abs_sub_comm, ← hc_eq, ← hd_eq, ← intervalIntegral.integral_sub hpn_int_cd hp_int_cd]
          exact intervalIntegral.abs_integral_le_integral_abs hcd
      have hN_lt : ∫ x in c..d, |pn n x - p x| < ε := by
        have h1 := hN₀ n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg
          (intervalIntegral.integral_nonneg hcd fun _ _ ↦ abs_nonneg _)] at h1
        exact h1
      exact hdist_le.trans_lt hN_lt
    have hstep6 : Tendsto (fun n ↦ ∫ t in α..β, pn n (φ t) * deriv φ t) atTop
        (𝓝 (∫ t in α..β, p (φ t) * deriv φ t)) := by
      simp_rw [intervalIntegral.integral_of_le hαβ.le]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun t ↦ |f (φ t) * deriv φ t|) hpn_meas hprod_int ?_ hae_conv_Ioc
      intro n
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t ht ↦ ?_
      have hφt_ab : φ t ∈ Icc a b := hmap_ab (Ioc_subset_Icc_self ht)
      have hnn := approxPiecewiseLinear_nonneg (f := p) hlt_ab (fun _ _ ↦ le_max_right _ _) n hφt_ab
      have hle := approxPiecewiseLinear_le (f := p) hlt_ab (fun _ _ ↦ le_max_right _ _) n hφt_ab
      rw [Real.norm_eq_abs, abs_mul]
      calc |pn n (φ t)| * |deriv φ t|
          ≤ |f (φ t)| * |deriv φ t| := by
            rw [abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_right
              (hle.trans ((le_abs_self _).trans (abs_max_zero_le' _))) (abs_nonneg _)
        _ = |f (φ t) * deriv φ t| := (abs_mul _ _).symm
    have hstep5' : Tendsto (fun n ↦ ∫ t in α..β, pn n (φ t) * deriv φ t) atTop
        (𝓝 (∫ x in φ α..φ β, p x)) := by
      simpa only [hstep4] using hstep5
    exact ⟨hp_int, tendsto_nhds_unique hstep5' hstep6⟩

public section

/-- **Second Change of Variable Theorem**: if `f : ℝ → ℝ` is almost everywhere
continuous within an interval `I`, `φ : ℝ → ℝ` is continuous on `[α, β]` (`α ≤ β`) mapping into
`I` and differentiable on `(α, β)` (with no continuity or integrability assumption on `deriv φ`),
`f` is Riemann integrable on the closed interval `J` with endpoints `φ α` and `φ β` (even if `f`
is unbounded outside `J`), and `(f ∘ φ) * deriv φ` is Riemann integrable on `[α, β]`, then
`∫ x in φ α..φ β, f x = ∫ t in α..β, f (φ t) * deriv φ t`. -/
theorem changeOfVariable_of_ae_continuousWithinAt {I : Set ℝ} (hI : I.OrdConnected)
    {f φ : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hf_ae : ∀ᵐ x ∂volume, x ∈ I → ContinuousWithinAt f I x)
    (hfJ : IsRiemannIntegrableOn f (min (φ α) (φ β)) (max (φ α) (φ β)))
    (hφ_cont : ContinuousOn φ (Icc α β)) (hφ_maps : MapsTo φ (Icc α β) I)
    (hφ_diff : DifferentiableOn ℝ φ (Ioo α β))
    (hprod : IsRiemannIntegrableOn (fun t ↦ f (φ t) * deriv φ t) α β) :
    ∫ x in φ α..φ β, f x = ∫ t in α..β, f (φ t) * deriv φ t := by
  rcases hαβ.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨hp_int, hp_id⟩ := changeOfVariable_of_ae_continuousWithinAt_posPart hI hlt hf_ae hfJ
      hφ_cont hφ_maps hφ_diff hprod
    have hneg_ae : ∀ᵐ x ∂volume, x ∈ I → ContinuousWithinAt (-f) I x := by
      filter_upwards [hf_ae] with x hx hxI
      exact (hx hxI).neg
    have hneg_prod : IsRiemannIntegrableOn (fun t ↦ (-f) (φ t) * deriv φ t) α β :=
      hprod.neg.congr fun t _ ↦ by simp [neg_mul]
    obtain ⟨hq_int, hq_id⟩ := changeOfVariable_of_ae_continuousWithinAt_posPart hI hlt hneg_ae
      hfJ.neg hφ_cont hφ_maps hφ_diff hneg_prod
    let p : ℝ → ℝ := fun x ↦ max (f x) 0
    let q : ℝ → ℝ := fun x ↦ max (-f x) 0
    have hp_int' : IntegrableOn (fun t ↦ p (φ t) * deriv φ t) (Ioc α β) volume := hp_int
    have hq_int' : IntegrableOn (fun t ↦ q (φ t) * deriv φ t) (Ioc α β) volume := hq_int
    have hp_id' : ∫ x in φ α..φ β, p x = ∫ t in α..β, p (φ t) * deriv φ t := hp_id
    have hq_id' : ∫ x in φ α..φ β, q x = ∫ t in α..β, q (φ t) * deriv φ t := hq_id
    have hdecomp : ∀ x, f x = p x - q x := by
      intro x
      dsimp only [p, q]
      rcases le_total (f x) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    have hpJ : IsRiemannIntegrableOn p (min (φ α) (φ β)) (max (φ α) (φ β)) := by
      refine ((hfJ.add hfJ.abs).smul (1 / 2 : ℝ)).congr fun x _ ↦ ?_
      dsimp only [p]
      rcases le_total (f x) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, abs_of_nonneg h]; ring
    have hqJ : IsRiemannIntegrableOn q (min (φ α) (φ β)) (max (φ α) (φ β)) := by
      refine ((hfJ.neg.add hfJ.neg.abs).smul (1 / 2 : ℝ)).congr fun x _ ↦ ?_
      dsimp only [q]
      rcases le_total (-f x) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, abs_of_nonneg h]; ring
    have hpu : IntervalIntegrable p volume (φ α) (φ β) := by
      rcases le_total (φ α) (φ β) with hle | hge
      · simpa [min_eq_left hle, max_eq_right hle] using hpJ.intervalIntegrable min_le_max
      · exact (by simpa [min_eq_right hge, max_eq_left hge] using
          hpJ.intervalIntegrable min_le_max : IntervalIntegrable p volume (φ β) (φ α)).symm
    have hqu : IntervalIntegrable q volume (φ α) (φ β) := by
      rcases le_total (φ α) (φ β) with hle | hge
      · simpa [min_eq_left hle, max_eq_right hle] using hqJ.intervalIntegrable min_le_max
      · exact (by simpa [min_eq_right hge, max_eq_left hge] using
          hqJ.intervalIntegrable min_le_max : IntervalIntegrable q volume (φ β) (φ α)).symm
    have hlhs : ∫ x in φ α..φ β, f x =
        (∫ x in φ α..φ β, p x) - ∫ x in φ α..φ β, q x := by
      simp_rw [hdecomp]
      exact intervalIntegral.integral_sub hpu hqu
    have hrhs : ∫ t in α..β, f (φ t) * deriv φ t =
        (∫ t in α..β, p (φ t) * deriv φ t) - ∫ t in α..β, q (φ t) * deriv φ t := by
      simp_rw [intervalIntegral.integral_of_le hlt.le]
      rw [← integral_sub hp_int' hq_int']
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      rw [hdecomp (φ t), sub_mul]
    rw [hlhs, hrhs, hp_id', hq_id']

/-- **Corollary to Second Change of Variable Theorem**: if `φ : ℝ → ℝ` is continuous
on `[α, β]` (`α ≤ β`) mapping into `I`, differentiable on `(α, β)` with `deriv φ` Riemann
integrable on every closed subinterval `[c, d] ⊂ (α, β)`, `(f ∘ φ) * deriv φ` is Riemann
integrable on `[α, β]`, and `f` is bounded on the closed interval `J` with endpoints `φ α` and
`φ β`, then `f` is Riemann integrable on `J` and
`∫ x in φ α..φ β, f x = ∫ t in α..β, f (φ t) * deriv φ t`. -/
theorem changeOfVariable_of_locally_integrable_deriv {I : Set ℝ}
    {f φ : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hφ_cont : ContinuousOn φ (Icc α β)) (hφ_maps : MapsTo φ (Icc α β) I)
    (hφ_diff : DifferentiableOn ℝ φ (Ioo α β))
    (hφ'_loc : ∀ c d : ℝ, α < c → c ≤ d → d < β → IsRiemannIntegrableOn (deriv φ) c d)
    (hprod : IsRiemannIntegrableOn (fun t ↦ f (φ t) * deriv φ t) α β)
    (hf_bdd : ∃ M : ℝ, ∀ x ∈ uIcc (φ α) (φ β), |f x| ≤ M) :
    IsRiemannIntegrableOn f (min (φ α) (φ β)) (max (φ α) (φ β)) ∧
      ∫ x in φ α..φ β, f x = ∫ t in α..β, f (φ t) * deriv φ t := by
  rcases hαβ.eq_or_lt with rfl | hlt_αβ
  · simp only [min_self, max_self, intervalIntegral.integral_same, and_true]
    exact (isRiemannIntegrableOn_const (f (φ α)) (φ α) (φ α)).congr fun x hx ↦ by
      rw [Icc_self, mem_singleton_iff] at hx
      subst hx
      rfl
  · let c : ℕ → ℝ := fun m ↦ α + (β - α) / ((m : ℝ) + 3)
    let d : ℕ → ℝ := fun m ↦ β - (β - α) / ((m : ℝ) + 3)
    have hcd_bounds : ∀ m : ℕ, α < c m ∧ c m < d m ∧ d m < β := by
      intro m
      have hba : 0 < β - α := sub_pos.mpr hlt_αβ
      have hm : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hstep_pos : 0 < (β - α) / ((m : ℝ) + 3) := div_pos hba (by linarith)
      have hstep_lt : (β - α) / ((m : ℝ) + 3) ≤ (β - α) / 3 :=
        div_le_div_of_nonneg_left hba.le (by norm_num) hm
      exact ⟨by dsimp [c]; linarith, by dsimp [c, d]; linarith, by dsimp [d]; linarith⟩
    have hIoo_union : ⋃ m : ℕ, Icc (c m) (d m) = Ioo α β := by
      refine Subset.antisymm
        (iUnion_subset fun m ↦ Icc_subset_Ioo (hcd_bounds m).1 (hcd_bounds m).2.2)
        fun t ht ↦ ?_
      have hba : 0 < β - α := sub_pos.mpr hlt_αβ
      have hδ : 0 < min (t - α) (β - t) := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
      obtain ⟨m, hm⟩ := exists_nat_gt ((β - α) / min (t - α) (β - t))
      have hstep_lt : (β - α) / ((m : ℝ) + 3) < min (t - α) (β - t) := by
        rw [div_lt_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])]
        have h1 : β - α < (m : ℝ) * min (t - α) (β - t) := (div_lt_iff₀ hδ).mp hm
        nlinarith
      refine mem_iUnion.mpr ⟨m, ?_⟩
      dsimp only [c, d, mem_Icc]
      exact ⟨by linarith [hstep_lt.le, min_le_left (t - α) (β - t)],
             by linarith [hstep_lt.le, min_le_right (t - α) (β - t)]⟩
    have hφ_null_image : ∀ E : Set ℝ, E ⊆ Icc α β → volume E = 0 → volume (φ '' E) = 0 := by
      intro E hE_sub hE_null
      have hE_decomp : E ⊆ ({α, β} : Set ℝ) ∪ ⋃ m : ℕ, (E ∩ Icc (c m) (d m)) := by
        intro t ht
        rcases (hE_sub ht).1.eq_or_lt with rfl | hgt
        · exact Or.inl (Or.inl rfl)
        · rcases (hE_sub ht).2.eq_or_lt with rfl | hlt
          · exact Or.inl (Or.inr rfl)
          · have hmem : t ∈ ⋃ m : ℕ, Icc (c m) (d m) := hIoo_union ▸ ⟨hgt, hlt⟩
            obtain ⟨m, hm⟩ := mem_iUnion.mp hmem
            exact Or.inr (mem_iUnion.mpr ⟨m, ht, hm⟩)
      have himg_sub : φ '' E ⊆ ({φ α, φ β} : Set ℝ) ∪ ⋃ m : ℕ, φ '' (E ∩ Icc (c m) (d m)) := by
        rintro _ ⟨t, ht, rfl⟩
        rcases hE_decomp ht with (rfl | rfl) | hm
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · obtain ⟨m, hm'⟩ := mem_iUnion.mp hm
          exact Or.inr (mem_iUnion.mpr ⟨m, t, hm', rfl⟩)
      refine measure_mono_null himg_sub
        (measure_union_null (measure_union_null (measure_singleton _) (measure_singleton _)) ?_)
      refine measure_iUnion_null fun m ↦ ?_
      have hb := hcd_bounds m
      exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (volume : Measure ℝ)
        (hφ_diff.mono (inter_subset_right.trans (Icc_subset_Ioo hb.1 hb.2.2)))
        (measure_mono_null inter_subset_left hE_null)
    have hφ'_ae : ∀ᵐ t ∂volume, t ∈ Ioo α β → ContinuousAt (deriv φ) t := by
      have hall : ∀ᵐ t ∂volume, ∀ m : ℕ, t ∈ Ioo (c m) (d m) → ContinuousAt (deriv φ) t := by
        rw [ae_all_iff]
        intro m
        have hb := hcd_bounds m
        exact ae_continuousAt_Ioo_of_isRiemannIntegrableOn hb.2.1
          (hφ'_loc (c m) (d m) hb.1 hb.2.1.le hb.2.2)
      filter_upwards [hall] with t ht ht_Ioo
      have hmem : t ∈ ⋃ m : ℕ, Icc (c m) (d m) := hIoo_union ▸ ht_Ioo
      obtain ⟨m, hm⟩ := mem_iUnion.mp hmem
      have hb := hcd_bounds m
      exact ht (m + 1) ⟨by
        have hba : 0 < β - α := sub_pos.mpr hlt_αβ
        have hlt_step : (β - α) / (((m + 1 : ℕ) : ℝ) + 3) < (β - α) / ((m : ℝ) + 3) :=
          div_lt_div_of_pos_left hba (by linarith [Nat.cast_nonneg (α := ℝ) m])
            (by push_cast; linarith)
        dsimp [c] at hm ⊢; linarith [hm.1], by
        have hba : 0 < β - α := sub_pos.mpr hlt_αβ
        have hlt_step : (β - α) / (((m + 1 : ℕ) : ℝ) + 3) < (β - α) / ((m : ℝ) + 3) :=
          div_lt_div_of_pos_left hba (by linarith [Nat.cast_nonneg (α := ℝ) m])
            (by push_cast; linarith)
        dsimp [d] at hm ⊢; linarith [hm.2]⟩
    have hprod_ae := ae_continuousAt_Ioo_of_isRiemannIntegrableOn hlt_αβ hprod
    let D : Set ℝ := {t ∈ Ioo α β |
      ¬ ContinuousAt (deriv φ) t ∨ ¬ ContinuousAt (fun s ↦ f (φ s) * deriv φ s) t}
    have hD_null : volume D = 0 := by
      have hsub : D ⊆ {t ∈ Ioo α β | ¬ ContinuousAt (deriv φ) t} ∪
          {t ∈ Ioo α β | ¬ ContinuousAt (fun s ↦ f (φ s) * deriv φ s) t} := by
        rintro t ⟨ht, h1 | h2⟩
        · exact Or.inl ⟨ht, h1⟩
        · exact Or.inr ⟨ht, h2⟩
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · simpa [ae_iff, and_assoc] using hφ'_ae
      · simpa [ae_iff, and_assoc] using hprod_ae
    let T₀ : Set ℝ := {t ∈ Ioo α β | deriv φ t = 0}
    have hφT₀_null : volume (φ '' T₀) = 0 :=
      volume_image_eq_zero_of_differentiableAt_of_ae_deriv_eq_zero
        (fun t ht ↦ hφ_diff.differentiableAt (isOpen_Ioo.mem_nhds ht.1))
        (Eventually.of_forall fun _ ht ↦ ht.2)
    have hcont_off : ∀ t ∈ Ioo α β, t ∉ D → t ∉ T₀ → ContinuousAt f (φ t) := by
      intro t ht_Ioo htD htT₀
      have hcont_φ' : ContinuousAt (deriv φ) t := by
        by_contra hnc; exact htD ⟨ht_Ioo, Or.inl hnc⟩
      have hcont_prod : ContinuousAt (fun s ↦ f (φ s) * deriv φ s) t := by
        by_contra hnc; exact htD ⟨ht_Ioo, Or.inr hnc⟩
      have hd_ne : deriv φ t ≠ 0 := fun hd0 ↦ htT₀ ⟨ht_Ioo, hd0⟩
      obtain ⟨r, hr_pos, hr⟩ := exists_offset_apply_eq_add_of_deriv_ne_zero hφ_cont ht_Ioo
        (hφ_diff.differentiableAt (isOpen_Ioo.mem_nhds ht_Ioo)) hd_ne
      let κ_of : ℝ → ℝ := fun h ↦
        if hh : |h| < r then Classical.choose (hr h hh) else 0
      have hκ_spec : ∀ h : ℝ, |h| < r →
          t + κ_of h ∈ Ioo α β ∧ φ (t + κ_of h) = φ t + h ∧
          |κ_of h| ≤ (2 / |deriv φ t|) * |h| := by
        intro h hh
        dsimp only [κ_of]
        rw [dite_eq_left hh]
        exact Classical.choose_spec (hr h hh)
      have hκ_tend : Tendsto κ_of (𝓝 0) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        let C : ℝ := 2 / |deriv φ t| + 1
        have hC_pos : 0 < C := by positivity
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hr_pos (div_pos hε hC_pos))] with h hh
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        have hhr : |h| < r := lt_of_lt_of_le hh (min_le_left _ _)
        have hhe : |h| < ε / C := lt_of_lt_of_le hh (min_le_right _ _)
        rw [Real.dist_eq, sub_zero]
        calc |κ_of h| ≤ (2 / |deriv φ t|) * |h| := (hκ_spec h hhr).2.2
          _ ≤ C * |h| := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (abs_nonneg _)
          _ < C * (ε / C) := mul_lt_mul_of_pos_left hhe hC_pos
          _ = ε := mul_div_cancel₀ _ hC_pos.ne'
      have htκ_tend : Tendsto (fun h ↦ t + κ_of h) (𝓝 0) (𝓝 t) := by
        simpa using (tendsto_const_nhds (x := t)).add hκ_tend
      have hnum_tend : Tendsto (fun h ↦ f (φ (t + κ_of h)) * deriv φ (t + κ_of h))
          (𝓝 0) (𝓝 (f (φ t) * deriv φ t)) :=
        hcont_prod.tendsto.comp htκ_tend
      have hden_tend : Tendsto (fun h ↦ deriv φ (t + κ_of h)) (𝓝 0) (𝓝 (deriv φ t)) :=
        hcont_φ'.tendsto.comp htκ_tend
      have hquot_tend : Tendsto (fun h ↦ (f (φ (t + κ_of h)) * deriv φ (t + κ_of h)) /
          deriv φ (t + κ_of h)) (𝓝 0) (𝓝 ((f (φ t) * deriv φ t) / deriv φ t)) :=
        hnum_tend.div hden_tend hd_ne
      rw [mul_div_cancel_right₀ _ hd_ne] at hquot_tend
      have hev_eq : (fun h ↦ (f (φ (t + κ_of h)) * deriv φ (t + κ_of h)) /
          deriv φ (t + κ_of h)) =ᶠ[𝓝 0] fun h ↦ f (φ t + h) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos,
          hden_tend.eventually_ne hd_ne] with h hh hd_h_ne
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        rw [mul_div_cancel_right₀ _ hd_h_ne, (hκ_spec h hh).2.1]
      have hshift : Tendsto (fun x ↦ x - φ t) (𝓝 (φ t)) (𝓝 0) := by
        simpa using
          (tendsto_id : Tendsto id (𝓝 (φ t)) (𝓝 (φ t))).sub (tendsto_const_nhds (x := φ t))
      have hlim_f : Tendsto (fun x ↦ f (φ t + (x - φ t))) (𝓝 (φ t)) (𝓝 (f (φ t))) :=
        (hquot_tend.congr' hev_eq).comp hshift
      simpa [ContinuousAt] using hlim_f
    let I' : Set ℝ := φ '' Icc α β
    have hI'_conn : I'.OrdConnected :=
      ((isConnected_Icc hlt_αβ.le).image φ hφ_cont).isPreconnected.ordConnected
    have hf_ae_I' : ∀ᵐ x ∂volume, x ∈ I' → ContinuousWithinAt f I' x := by
      have hbad_null : volume (({φ α, φ β} : Set ℝ) ∪ φ '' D ∪ φ '' T₀) = 0 :=
        measure_union_null
          (measure_union_null (measure_union_null (measure_singleton _) (measure_singleton _))
            (hφ_null_image D (fun _ ht ↦ Ioo_subset_Icc_self ht.1) hD_null))
          hφT₀_null
      have hnot_bad : ∀ᵐ x ∂volume, x ∉ (({φ α, φ β} : Set ℝ) ∪ φ '' D ∪ φ '' T₀) := by
        rw [ae_iff]
        convert hbad_null using 2
        ext x
        simp only [mem_ofPred_eq, not_not]
      filter_upwards [hnot_bad] with x hx_not_bad hxI'
      simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hx_not_bad
      obtain ⟨t, ht_Icc, rfl⟩ := hxI'
      rcases ht_Icc.1.eq_or_lt with rfl | hgt
      · exact False.elim (hx_not_bad.1.1.1 rfl)
      · rcases ht_Icc.2.eq_or_lt with rfl | hlt
        · exact False.elim (hx_not_bad.1.1.2 rfl)
        · have htD : t ∉ D := fun h ↦ hx_not_bad.1.2 ⟨t, h, rfl⟩
          have htT₀ : t ∉ T₀ := fun h ↦ hx_not_bad.2 ⟨t, h, rfl⟩
          exact (hcont_off t ⟨hgt, hlt⟩ htD htT₀).continuousWithinAt
    have hJ_sub_I' : uIcc (φ α) (φ β) ⊆ I' :=
      hI'_conn.uIcc_subset (mem_image_of_mem φ (left_mem_Icc.mpr hlt_αβ.le))
        (mem_image_of_mem φ (right_mem_Icc.mpr hlt_αβ.le))
    have hfJ : IsRiemannIntegrableOn f (min (φ α) (φ β)) (max (φ α) (φ β)) := by
      rcases min_le_max (a := φ α) (b := φ β) |>.eq_or_lt with heq | _
      · exact (isRiemannIntegrableOn_const (f (min (φ α) (φ β)))
          (min (φ α) (φ β)) (max (φ α) (φ β))).congr fun x hx ↦ by
            rw [← heq, Icc_self, mem_singleton_iff] at hx
            subst hx
            rfl
      · obtain ⟨M, hM⟩ := hf_bdd
        refine isRiemannIntegrableOn_of_bdd_ae_Ioo' ⟨M, hM⟩ ?_
        filter_upwards [hf_ae_I'] with x hx hx_Ioo
        have hx_J : x ∈ uIcc (φ α) (φ β) := Ioo_subset_Icc_self hx_Ioo
        have hnhds : Ioo (min (φ α) (φ β)) (max (φ α) (φ β)) ∈ 𝓝 x :=
          Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2
        exact (hx (hJ_sub_I' hx_J)).continuousAt
          (mem_of_superset hnhds (Ioo_subset_Icc_self.trans hJ_sub_I'))
    exact ⟨hfJ, changeOfVariable_of_ae_continuousWithinAt hI'_conn hlt_αβ.le hf_ae_I' hfJ
      hφ_cont (fun t ht ↦ mem_image_of_mem φ ht) hφ_diff hprod⟩

/-- **Third Change of Variable Theorem**: if `f : ℝ → ℝ` is Riemann integrable on
`[a, b]` (`a ≤ b`), `φ : ℝ → ℝ` is continuous on `[α, β]` (`α ≤ β`) mapping `[α, β]` into
`[a, b]`, differentiable on `(α, β)` with `φ α = a` and `φ β = b`, and `(f ∘ φ) * deriv φ` is
Riemann integrable on `[α, β]`, then `∫ x in a..b, f x = ∫ t in α..β, f (φ t) * deriv φ t`. -/
theorem changeOfVariable_Icc {f φ : ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b) (hαβ : α ≤ β)
    (hf : IsRiemannIntegrableOn f a b)
    (hφ_cont : ContinuousOn φ (Icc α β)) (hφ_maps : MapsTo φ (Icc α β) (Icc a b))
    (hφ_diff : DifferentiableOn ℝ φ (Ioo α β))
    (hφα : φ α = a) (hφβ : φ β = b)
    (hprod : IsRiemannIntegrableOn (fun t ↦ f (φ t) * deriv φ t) α β) :
    ∫ x in a..b, f x = ∫ t in α..β, f (φ t) * deriv φ t := by
  have hfJ : IsRiemannIntegrableOn f (min (φ α) (φ β)) (max (φ α) (φ β)) := by
    rw [hφα, hφβ, min_eq_left hab, max_eq_right hab]
    exact hf
  have hid := changeOfVariable_of_ae_continuousWithinAt ordConnected_Icc hαβ
    (ae_continuousWithinAt_Icc_of_isRiemannIntegrableOn hf) hfJ hφ_cont hφ_maps hφ_diff hprod
  rwa [hφα, hφβ] at hid

end

end Papers.arxiv_2502_12679
