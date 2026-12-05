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

public import PaperLib.Dynamics.Flow.RescaledFlowbox
public import Papers.arxiv_2510_27216.RescaledDefs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact
import Papers.arxiv_2510_27216.FixedPointFreeBV

/-!
# Bounded Variation for Singular Flows (Section 2: Lemmas 2.2–2.3, Claim, Proposition 2.1)

This module formalizes Section 2 of Meijie Zhao and Xiao Wen, *Topological and Metric Pressure for
Singular Flows* (`arXiv:2510.27216`), establishing the bounded variation property of continuous
observables along $C^1$ singular flows on compact boundaryless smooth Riemannian manifolds for
both Type-2 and Type-3 rescaled Bowen balls $B_2^*$ and $B_3^*$.

## Main declarations

- `Papers.arxiv_2510_27216.lemma_2_2_flowbox`: Lemma 2.2 (uniform rescaled flowbox theorem of
  Wen–Wen, Proposition 2.2).
- `Papers.arxiv_2510_27216.exists_short_orbit_rescaled_dist`: short-orbit rescaled distance
  estimate derived from Lemma 2.2.
- `Papers.arxiv_2510_27216.lemma_2_3_control_of_reparametrization`,
  `Papers.arxiv_2510_27216.lemma_2_3_control_of_reparametrization_right`,
  `Papers.arxiv_2510_27216.lemma_2_3_control_of_reparametrization_left`: Lemma 2.3 (control of
  time reparametrizations for `B_3^*` and `B_2^*` proximity).
- `Papers.arxiv_2510_27216.section_2_claim_reparam_interval`: Section 2 Claim bounding the
  variation of reparametrizations across subintervals `[k * r, (k + 1) * r]`.
- `Papers.arxiv_2510_27216.prop_2_1_uniform_bound_ball2`,
  `Papers.arxiv_2510_27216.prop_2_1_uniform_bound_ball3`,
  `Papers.arxiv_2510_27216.prop_2_1_bounded_variation`: Proposition 2.1 (rescaled bounded
  variation for `γ_{2, t}` and `γ_{3, t}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.27216`), Section 2
(lines 243–549): Proposition 2.1, Lemma 2.2, Lemma 2.3, and the Section 2 Claim.

## Formalization Notes

None in Section 2.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2510_27216

/-! ### Pure Real, Integral, and Flow-Reparametrization Helpers -/

section RealAndFlowHelpers

/-- Telescoping a uniform short-time shift bound `|α (u + a) - α a - u| ≤ δ` across `[0, T]`
yields `|α t - t| ≤ lam * t` on `[b, T]` and `|α t - t| ≤ lam * b` on `[0, b]`. -/
private lemma reparam_iterate_bound
    {lam b h δ T : ℝ} (hlam : 0 < lam) (hh : 0 < h) (hhb : h ≤ b)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ lam * h / 2) (hbT : b ≤ T)
    {α : ℝ → ℝ} (hα0 : α 0 = 0)
    (hstep : ∀ a ∈ Icc 0 T, ∀ u ∈ Icc 0 (min (T - a) h), |α (u + a) - α a - u| ≤ δ) :
    (∀ t ∈ Icc b T, |α t - t| ≤ lam * t) ∧ (∀ t ∈ Icc 0 b, |α t - t| ≤ lam * b) := by
  have hT0 : 0 ≤ T := (hh.le.trans hhb).trans hbT
  have hbound_ge_h : ∀ t ∈ Icc h T, |α t - t| ≤ lam * t := by
    intro t ht
    have ht0 : 0 ≤ t := hh.le.trans ht.1
    set k : ℕ := Nat.floor (t / h)
    have hkh : (k : ℝ) * h ≤ t :=
      (le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg ht0 hh.le))
    have hrem : t - (k : ℝ) * h < h := by
      have h1 := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one (t / h))
      linarith
    have hstep_j : ∀ j : ℕ, j < k → |α (((j : ℝ) + 1) * h) - α ((j : ℝ) * h) - h| ≤ δ := by
      intro j hj
      have hj1 : ((j : ℝ) + 1) * h ≤ t := by
        have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
        nlinarith
      have hja : (j : ℝ) * h ∈ Icc 0 T :=
        ⟨mul_nonneg (Nat.cast_nonneg j) hh.le, (by linarith : (j : ℝ) * h ≤ t).trans ht.2⟩
      have hhmem : h ∈ Icc 0 (min (T - (j : ℝ) * h) h) :=
        ⟨hh.le, le_min (by linarith [ht.2]) le_rfl⟩
      have hres := hstep ((j : ℝ) * h) hja h hhmem
      have heq : h + (j : ℝ) * h = ((j : ℝ) + 1) * h := by ring
      rwa [heq] at hres
    have hlast : |α t - α ((k : ℝ) * h) - (t - (k : ℝ) * h)| ≤ δ := by
      have hka : (k : ℝ) * h ∈ Icc 0 T :=
        ⟨mul_nonneg (Nat.cast_nonneg k) hh.le, hkh.trans ht.2⟩
      have hrmem : t - (k : ℝ) * h ∈ Icc 0 (min (T - (k : ℝ) * h) h) :=
        ⟨by linarith, le_min (by linarith [ht.2]) hrem.le⟩
      have hres := hstep ((k : ℝ) * h) hka (t - (k : ℝ) * h) hrmem
      rwa [sub_add_cancel] at hres
    have htel : α ((k : ℝ) * h) - (k : ℝ) * h =
        ∑ j ∈ Finset.range k, (α (((j : ℝ) + 1) * h) - α ((j : ℝ) * h) - h) := by
      have hsum := Finset.sum_range_sub (fun j : ℕ ↦ α ((j : ℝ) * h) - (j : ℝ) * h) k
      calc α ((k : ℝ) * h) - (k : ℝ) * h
          = (α ((k : ℝ) * h) - (k : ℝ) * h) - (α ((0 : ℕ) * h) - (0 : ℕ) * h) := by
              simp [hα0]
        _ = ∑ j ∈ Finset.range k,
              ((α (((j + 1 : ℕ) : ℝ) * h) - ((j + 1 : ℕ) : ℝ) * h) -
                (α ((j : ℝ) * h) - (j : ℝ) * h)) := hsum.symm
        _ = ∑ j ∈ Finset.range k, (α (((j : ℝ) + 1) * h) - α ((j : ℝ) * h) - h) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              push_cast
              ring
    have hsum_le : |α ((k : ℝ) * h) - (k : ℝ) * h| ≤ (k : ℝ) * δ := by
      rw [htel]
      calc |∑ j ∈ Finset.range k, (α (((j : ℝ) + 1) * h) - α ((j : ℝ) * h) - h)|
          ≤ ∑ j ∈ Finset.range k, |α (((j : ℝ) + 1) * h) - α ((j : ℝ) * h) - h| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range k, δ :=
            Finset.sum_le_sum fun j hj ↦ hstep_j j (Finset.mem_range.1 hj)
        _ = (k : ℝ) * δ := by simp
    have hsplit : α t - t =
        (α ((k : ℝ) * h) - (k : ℝ) * h) + (α t - α ((k : ℝ) * h) - (t - (k : ℝ) * h)) := by
      ring
    have htot : |α t - t| ≤ ((k : ℝ) + 1) * δ := by
      have htri : |α t - t| ≤ |α ((k : ℝ) * h) - (k : ℝ) * h| +
          |α t - α ((k : ℝ) * h) - (t - (k : ℝ) * h)| := by
        rw [hsplit]
        exact abs_add_le _ _
      linarith
    have hfl : (k : ℝ) ≤ t / h := Nat.floor_le (div_nonneg ht0 hh.le)
    have hone : (1 : ℝ) ≤ t / h := (one_le_div hh).2 ht.1
    have hprod : ((k : ℝ) + 1) * δ ≤ lam * t := by
      calc ((k : ℝ) + 1) * δ
          ≤ (t / h + t / h) * (lam * h / 2) :=
            mul_le_mul (by linarith) hδ_le hδ0 (by positivity)
        _ = lam * t := by field_simp [hh.ne']; ring
    exact htot.trans hprod
  constructor
  · intro t ht
    exact hbound_ge_h t ⟨hhb.trans ht.1, ht.2⟩
  · intro t ht
    by_cases hth : t ≤ h
    · have hres := hstep 0 ⟨le_rfl, hT0⟩ t ⟨ht.1, le_min (by linarith [ht.2, hbT]) hth⟩
      rw [add_zero, hα0, sub_zero] at hres
      exact hres.trans (by nlinarith)
    · push Not at hth
      exact (hbound_ge_h t ⟨hth.le, ht.2.trans hbT⟩).trans
        (mul_le_mul_of_nonneg_left ht.2 hlam.le)

/-- Strict integral bound `|∫_0^L (g₁ s - g₂ s) ds| < c * L` for continuous functions with
pointwise strict bound `|g₁ s - g₂ s| < c` on `[0, L]`. -/
private lemma abs_integral_sub_lt_of_pointwise_lt {g₁ g₂ : ℝ → ℝ} {L c : ℝ} (hL : 0 < L)
    (hg₁ : ContinuousOn g₁ (Icc 0 L)) (hg₂ : ContinuousOn g₂ (Icc 0 L))
    (hpt : ∀ s ∈ Icc 0 L, |g₁ s - g₂ s| < c) :
    |∫ s in (0 : ℝ)..L, (g₁ s - g₂ s)| < c * L := by
  have hle : |∫ s in (0 : ℝ)..L, (g₁ s - g₂ s)| ≤ ∫ s in (0 : ℝ)..L, |g₁ s - g₂ s| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := fun s ↦ g₁ s - g₂ s) (μ := volume) hL.le
  have hlt : ∫ s in (0 : ℝ)..L, |g₁ s - g₂ s| < ∫ _s in (0 : ℝ)..L, c :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL (hg₁.sub hg₂).abs
      continuousOn_const (fun s hs ↦ (hpt s ⟨hs.1.le, hs.2⟩).le)
      ⟨0, ⟨le_rfl, hL.le⟩, hpt 0 ⟨le_rfl, hL.le⟩⟩
  have hconst : ∫ _s in (0 : ℝ)..L, c = c * L := by
    simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  linarith

/-- Shared integral-reparametrization estimate along any orbit `p` and reparametrization `γ`:
`|∫_0^{n r} (f (ϕ (γ s) p) - f (ϕ s p)) ds| < (σ / 4) * t`. -/
private lemma abs_integral_reparam_sub_lt {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (ϕ : Flow ℝ M) (f : C(M, ℝ)) {σ r t : ℝ} (hσ : 0 < σ) (hrpos : 0 < r) (hrt : r ≤ t)
    (p : M) {γ : ℝ → ℝ} (hγ : IsRep (Icc 0 t) γ)
    (hγ_nr : |γ (((Nat.floor (t / r) : ℕ) : ℝ) * r) - ((Nat.floor (t / r) : ℕ) : ℝ) * r| <
      (σ / (8 * (‖f‖ + 1))) * (((Nat.floor (t / r) : ℕ) : ℝ) * r))
    (hγ_block : ∀ k : ℕ, ((k : ℝ) + 1) * r ≤ t →
      |γ (((k : ℝ) + 1) * r) - γ ((k : ℝ) * r) - r| < (σ / (8 * (‖f‖ + 1))) * r ∧
      ∀ s₁ ∈ Icc ((k : ℝ) * r) (((k : ℝ) + 1) * r),
        ∀ s₂ ∈ Icc ((k : ℝ) * r) (((k : ℝ) + 1) * r), |γ s₁ - γ s₂| < 4 * r)
    (hshort_f : ∀ u₁ u₂ : ℝ, |u₁ - u₂| < 4 * r →
      |f (ϕ u₁ p) - f (ϕ u₂ p)| < σ / (8 * (‖f‖ + 1))) :
    |∫ s in (0 : ℝ)..(((Nat.floor (t / r) : ℕ) : ℝ) * r),
        (f (ϕ (γ s) p) - f (ϕ s p))| < (σ / 4) * t := by
  set c_σ : ℝ := σ / (8 * (‖f‖ + 1))
  set n : ℕ := Nat.floor (t / r)
  have hγc : ContinuousOn γ (Icc 0 t) := (isRep_iff.1 hγ).1
  have hγ0 : γ 0 = 0 := (isRep_iff.1 hγ).2.2
  have htpos : 0 < t := hrpos.trans_le hrt
  have hn_pos : 1 ≤ n := Nat.le_floor (by simpa using (one_le_div hrpos).2 hrt)
  have hnr_le_t : (n : ℝ) * r ≤ t :=
    (le_div_iff₀ hrpos).1 (Nat.floor_le (div_nonneg htpos.le hrpos.le))
  have hnr_pos : 0 < (n : ℝ) * r := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    nlinarith
  have hcont_γ : ContinuousOn (fun s ↦ f (ϕ (γ s) p)) (Icc 0 t) :=
    f.continuous.comp_continuousOn
      ((ϕ.continuous continuous_fst continuous_snd).comp_continuousOn
        (hγc.prodMk continuousOn_const))
  have hint_γ : IntervalIntegrable (fun s ↦ f (ϕ (γ s) p)) volume 0 ((n : ℝ) * r) :=
    (hcont_γ.mono (Icc_subset_Icc_right hnr_le_t)).intervalIntegrable_of_Icc hnr_pos.le
  have hint_p : IntervalIntegrable (fun s ↦ f (ϕ s p)) volume 0 ((n : ℝ) * r) :=
    intervalIntegrable_comp_flow ϕ f p 0 _
  have hpart1 : |(∫ s in (0 : ℝ)..(γ ((n : ℝ) * r)), f (ϕ s p)) -
      (∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ s p))| < (σ / 8) * t := by
    have hsub := abs_integral_comp_flow_sub_le ϕ f p ((n : ℝ) * r) (γ ((n : ℝ) * r))
    have hfnorm : ‖f‖ * (c_σ * ((n : ℝ) * r)) < (σ / 8) * t := by
      have hden : 0 < ‖f‖ + 1 := by positivity
      have h1 : ‖f‖ / (‖f‖ + 1) < 1 := (div_lt_one hden).2 (by linarith)
      have h2 : ‖f‖ * c_σ = (‖f‖ / (‖f‖ + 1)) * (σ / 8) := by
        simp only [c_σ]; field_simp [hden.ne']
      have h3 : ‖f‖ * c_σ < σ / 8 := by nlinarith
      nlinarith
    calc |(∫ s in (0 : ℝ)..(γ ((n : ℝ) * r)), f (ϕ s p)) -
            (∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ s p))|
        ≤ ‖f‖ * |γ ((n : ℝ) * r) - (n : ℝ) * r| := hsub
      _ ≤ ‖f‖ * (c_σ * ((n : ℝ) * r)) := mul_le_mul_of_nonneg_left hγ_nr.le (norm_nonneg f)
      _ < (σ / 8) * t := hfnorm
  have hpart2 : |(∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ (γ s) p)) -
      (∫ s in (0 : ℝ)..(γ ((n : ℝ) * r)), f (ϕ s p))| < (σ / 8) * t := by
    have hsum_γ : ∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ (γ s) p) =
        ∑ k ∈ Finset.range n,
          ∫ s in ((k : ℝ) * r)..(((k : ℝ) + 1) * r), f (ϕ (γ s) p) := by
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ ↦ (k : ℝ) * r) (f := fun s ↦ f (ϕ (γ s) p)) (μ := volume) (n := n)
        (fun k hk ↦ by
          have hk1 : ((k : ℝ) + 1) * r ≤ (n : ℝ) * r := by
            have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
            nlinarith
          have hsub : Icc ((k : ℝ) * r) (((k : ℝ) + 1) * r) ⊆ Icc 0 t :=
            Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg k) hrpos.le) (hk1.trans hnr_le_t)
          simpa [Nat.cast_add, Nat.cast_one] using
            (hcont_γ.mono hsub).intervalIntegrable_of_Icc (by nlinarith))
      simpa [Nat.cast_add, Nat.cast_one] using h.symm
    have hsum_p : ∫ s in (0 : ℝ)..(γ ((n : ℝ) * r)), f (ϕ s p) =
        ∑ k ∈ Finset.range n,
          ∫ s in (γ ((k : ℝ) * r))..(γ (((k : ℝ) + 1) * r)), f (ϕ s p) := by
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ ↦ γ ((k : ℝ) * r)) (f := fun s ↦ f (ϕ s p)) (μ := volume) (n := n)
        (fun k _ ↦ intervalIntegrable_comp_flow ϕ f p _ _)
      simpa [hγ0, Nat.cast_add, Nat.cast_one] using h.symm
    rw [hsum_γ, hsum_p, ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.range n,
        |(∫ s in ((k : ℝ) * r)..(((k : ℝ) + 1) * r), f (ϕ (γ s) p)) -
          (∫ s in (γ ((k : ℝ) * r))..(γ (((k : ℝ) + 1) * r)), f (ϕ s p))| <
          (σ / 8) * r := by
      intro k hk
      have hk1 : ((k : ℝ) + 1) * r ≤ (n : ℝ) * r := by
        have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Finset.mem_range.1 hk
        nlinarith
      have hkr_le : (k : ℝ) * r ≤ ((k : ℝ) + 1) * r := by nlinarith
      have hk0 : (k : ℝ) * r ∈ Icc 0 t :=
        ⟨mul_nonneg (Nat.cast_nonneg k) hrpos.le, (hkr_le.trans hk1).trans hnr_le_t⟩
      have hk1_mem : ((k : ℝ) + 1) * r ∈ Icc 0 t := ⟨by nlinarith, hk1.trans hnr_le_t⟩
      have hsubk : Icc ((k : ℝ) * r) (((k : ℝ) + 1) * r) ⊆ Icc 0 t :=
        Icc_subset_Icc hk0.1 hk1_mem.2
      obtain ⟨sk, hsk, hInt1⟩ := exists_mem_Icc_integral_eq_mul hkr_le (hcont_γ.mono hsubk)
      have hγ_le : γ ((k : ℝ) * r) ≤ γ (((k : ℝ) + 1) * r) :=
        hγ.monotoneOn hk0 hk1_mem hkr_le
      obtain ⟨uk, huk, hInt2⟩ := exists_mem_Icc_integral_eq_mul hγ_le
        (continuous_comp_flow ϕ f p).continuousOn
      obtain ⟨sk', hsk', hγsk'⟩ := intermediate_value_Icc hkr_le (hγc.mono hsubk) huk
      rw [← hγsk'] at hInt2
      obtain ⟨hdiff_r, hγ_close_all⟩ := hγ_block k (hk1.trans hnr_le_t)
      have hf_close : |f (ϕ (γ sk) p) - f (ϕ (γ sk') p)| < c_σ :=
        hshort_f (γ sk) (γ sk') (hγ_close_all sk hsk sk' hsk')
      have hf_bound : |f (ϕ (γ sk') p)| ≤ ‖f‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (ϕ (γ sk') p)
      rw [hInt1, hInt2]
      have hr_sub : ((k : ℝ) + 1) * r - (k : ℝ) * r = r := by ring
      rw [hr_sub]
      have halg : f (ϕ (γ sk) p) * r -
            f (ϕ (γ sk') p) * (γ (((k : ℝ) + 1) * r) - γ ((k : ℝ) * r)) =
          (f (ϕ (γ sk) p) - f (ϕ (γ sk') p)) * r -
            f (ϕ (γ sk') p) * (γ (((k : ℝ) + 1) * r) - γ ((k : ℝ) * r) - r) := by ring
      rw [halg]
      have htri : |(f (ϕ (γ sk) p) - f (ϕ (γ sk') p)) * r -
            f (ϕ (γ sk') p) * (γ (((k : ℝ) + 1) * r) - γ ((k : ℝ) * r) - r)| ≤
          |f (ϕ (γ sk) p) - f (ϕ (γ sk') p)| * r +
            |f (ϕ (γ sk') p)| * |γ (((k : ℝ) + 1) * r) - γ ((k : ℝ) * r) - r| := by
        have h := abs_sub ((f (ϕ (γ sk) p) - f (ϕ (γ sk') p)) * r)
          (f (ϕ (γ sk') p) * (γ (((k : ℝ) + 1) * r) - γ ((k : ℝ) * r) - r))
        simpa [abs_mul, abs_of_pos hrpos] using h
      have h1 : |f (ϕ (γ sk) p) - f (ϕ (γ sk') p)| * r < c_σ * r :=
        mul_lt_mul_of_pos_right hf_close hrpos
      have h2 : |f (ϕ (γ sk') p)| * |γ (((k : ℝ) + 1) * r) - γ ((k : ℝ) * r) - r| ≤
          ‖f‖ * (c_σ * r) :=
        mul_le_mul hf_bound hdiff_r.le (abs_nonneg _) (norm_nonneg f)
      have hsum_eq : c_σ * r + ‖f‖ * (c_σ * r) = (σ / 8) * r := by
        simp only [c_σ]
        have hden : ‖f‖ + 1 ≠ 0 := by positivity
        field_simp [hden]; ring
      linarith
    calc |∑ k ∈ Finset.range n,
            ((∫ s in ((k : ℝ) * r)..(((k : ℝ) + 1) * r), f (ϕ (γ s) p)) -
              (∫ s in (γ ((k : ℝ) * r))..(γ (((k : ℝ) + 1) * r)), f (ϕ s p)))|
        ≤ ∑ k ∈ Finset.range n,
            |(∫ s in ((k : ℝ) * r)..(((k : ℝ) + 1) * r), f (ϕ (γ s) p)) -
              (∫ s in (γ ((k : ℝ) * r))..(γ (((k : ℝ) + 1) * r)), f (ϕ s p))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _k ∈ Finset.range n, ((σ / 8) * r) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (by omega)) hterm
      _ = (σ / 8) * ((n : ℝ) * r) := by simp; ring
      _ ≤ (σ / 8) * t := mul_le_mul_of_nonneg_left hnr_le_t (by positivity)
  have hsplit : ∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ (γ s) p) - f (ϕ s p)) =
      ((∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ (γ s) p)) -
        ∫ s in (0 : ℝ)..(γ ((n : ℝ) * r)), f (ϕ s p)) +
      ((∫ s in (0 : ℝ)..(γ ((n : ℝ) * r)), f (ϕ s p)) -
        ∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ s p)) := by
    rw [intervalIntegral.integral_sub hint_γ hint_p]; ring
  rw [hsplit]
  linarith [abs_add_le
    ((∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ (γ s) p)) -
      ∫ s in (0 : ℝ)..(γ ((n : ℝ) * r)), f (ϕ s p))
    ((∫ s in (0 : ℝ)..(γ ((n : ℝ) * r)), f (ϕ s p)) -
      ∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ s p))]

/-- Tail-plus-two-sides combination for Proposition 2.1. -/
private lemma prop_2_1_combine_sides {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (ϕ : Flow ℝ M) (f : C(M, ℝ)) {σ r t : ℝ} (hrpos : 0 < r) (hrt : r ≤ t)
    (hT_tail : 2 * ‖f‖ * r < (σ / 4) * t) {x y z : M}
    (hmain_y : |∫ s in (0 : ℝ)..(((Nat.floor (t / r) : ℕ) : ℝ) * r),
        (f (ϕ s y) - f (ϕ s x))| < (3 * σ / 8) * t)
    (hmain_z : |∫ s in (0 : ℝ)..(((Nat.floor (t / r) : ℕ) : ℝ) * r),
        (f (ϕ s z) - f (ϕ s x))| < (3 * σ / 8) * t) :
    |∫ s in (0 : ℝ)..t, (f (ϕ s y) - f (ϕ s z))| / t < σ := by
  have htpos : 0 < t := hrpos.trans_le hrt
  set n : ℕ := Nat.floor (t / r)
  have hnr_le : (n : ℝ) * r ≤ t :=
    (le_div_iff₀ hrpos).1 (Nat.floor_le (div_nonneg htpos.le hrpos.le))
  have ht_sub_nr : t - (n : ℝ) * r < r := by
    have h1 := (div_lt_iff₀ hrpos).1 (Nat.lt_floor_add_one (t / r))
    linarith
  have htail_y := abs_integral_comp_flow_sub_le ϕ f y ((n : ℝ) * r) t
  have htail_z := abs_integral_comp_flow_sub_le ϕ f z ((n : ℝ) * r) t
  have habs_tr : |t - (n : ℝ) * r| = t - (n : ℝ) * r := abs_of_nonneg (by linarith)
  rw [habs_tr] at htail_y htail_z
  have hint_yz_t : ∫ s in (0 : ℝ)..t, (f (ϕ s y) - f (ϕ s z)) =
      ((∫ s in (0 : ℝ)..t, f (ϕ s y)) - ∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ s y)) -
      ((∫ s in (0 : ℝ)..t, f (ϕ s z)) - ∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ s z)) +
      (∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s y) - f (ϕ s x))) -
      (∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s z) - f (ϕ s x))) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_comp_flow ϕ f y 0 t)
          (intervalIntegrable_comp_flow ϕ f z 0 t),
        intervalIntegral.integral_sub (intervalIntegrable_comp_flow ϕ f y 0 _)
          (intervalIntegrable_comp_flow ϕ f x 0 _),
        intervalIntegral.integral_sub (intervalIntegrable_comp_flow ϕ f z 0 _)
          (intervalIntegrable_comp_flow ϕ f x 0 _)]
    ring
  have hnum : |∫ s in (0 : ℝ)..t, (f (ϕ s y) - f (ϕ s z))| < σ * t := by
    rw [hint_yz_t]
    have htri : |_ - _ + _ - _| ≤
        |(∫ s in (0 : ℝ)..t, f (ϕ s y)) - ∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ s y)| +
        |(∫ s in (0 : ℝ)..t, f (ϕ s z)) - ∫ s in (0 : ℝ)..((n : ℝ) * r), f (ϕ s z)| +
        |∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s y) - f (ϕ s x))| +
        |∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s z) - f (ϕ s x))| :=
      (abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
    have htail_bound : ‖f‖ * (t - (n : ℝ) * r) ≤ ‖f‖ * r :=
      mul_le_mul_of_nonneg_left ht_sub_nr.le (norm_nonneg f)
    linarith
  exact (div_lt_iff₀ htpos).2 hnum

private lemma tendsto_limsup_var_div_zero
    {V : ℝ → ℝ → ℝ} {C : ℝ}
    (hnonneg : ∀ t ε, 0 ≤ V t ε)
    (hglobal : ∀ t ε, 0 < t → V t ε ≤ C * t)
    (hunif : ∀ σ > 0, ∃ ε₀ > 0, ∃ T > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ t > T, V t ε ≤ σ * t) :
    Tendsto (fun ε : ℝ ↦ limsup (fun t : ℝ ↦ ((V t ε / t : ℝ) : EReal)) atTop)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε _
    have hnonneg_ls : (0 : EReal) ≤
        limsup (fun t : ℝ ↦ ((V t ε / t : ℝ) : EReal)) atTop := by
      have hge : (fun _ : ℝ ↦ (0 : EReal)) ≤ᶠ[atTop]
          (fun t : ℝ ↦ ((V t ε / t : ℝ) : EReal)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact_mod_cast div_nonneg (hnonneg t ε) ht.le
      calc (0 : EReal) = limsup (fun _ : ℝ ↦ (0 : EReal)) atTop := by simp
        _ ≤ _ := Filter.limsup_le_limsup hge
    exact ha.trans_le hnonneg_ls
  · rcases eq_or_ne b ⊤ with rfl | hbtop
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hle : limsup (fun t : ℝ ↦ ((V t ε / t : ℝ) : EReal)) atTop ≤ (C : EReal) := by
        refine limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact_mod_cast (div_le_iff₀ ht).2 (hglobal t ε ht)
      exact hle.trans_lt (EReal.coe_lt_top _)
    · have hσ : 0 < b.toReal := EReal.toReal_pos hb hbtop
      obtain ⟨ε₀, hε₀_pos, T, -, hbound⟩ := hunif (b.toReal / 2) (half_pos hσ)
      filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
      have hle : limsup (fun t : ℝ ↦ ((V t ε / t : ℝ) : EReal)) atTop ≤
          ((b.toReal / 2 : ℝ) : EReal) := by
        refine limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ ?_
        filter_upwards [eventually_gt_atTop (max T 0)] with t ht
        have htT : T < t := (le_max_left _ _).trans_lt ht
        have ht0 : 0 < t := (le_max_right _ _).trans_lt ht
        exact_mod_cast (div_le_iff₀ ht0).2 (hbound ε ⟨hε.1, hε.2.le⟩ t htT)
      have hlt : ((b.toReal / 2 : ℝ) : EReal) < b := by
        rw [← EReal.coe_toReal hbtop (ne_of_gt (lt_of_le_of_lt (by simp) hb))]
        exact_mod_cast half_lt_self hσ
      exact hle.trans_lt hlt

end RealAndFlowHelpers

/-! ### Auxiliary Flowbox and Norm Helpers -/

section FlowboxHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma norm_le_of_mem_normalSubspace
    {X : (x : M) → TangentSpace I x} {z : M}
    {v : TangentSpace I z} (hv : v ∈ Dynamics.normalSubspace X z) (t : ℝ) :
    ‖v‖ ≤ ‖v + t • X z‖ ∧ |t| * ‖X z‖ ≤ ‖v + t • X z‖ := by
  have hpyth : ‖v + t • X z‖ ^ 2 = ‖v‖ ^ 2 + (|t| * ‖X z‖) ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, (Dynamics.mem_normalSubspace_iff X z).1 hv,
      mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs]
  constructor
  · have hsq : ‖v‖ ^ 2 ≤ ‖v + t • X z‖ ^ 2 := by linarith [sq_nonneg (|t| * ‖X z‖)]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq (norm_nonneg _)] at hrt
  · have hsq : (|t| * ‖X z‖) ^ 2 ≤ ‖v + t • X z‖ ^ 2 := by linarith [sq_nonneg ‖v‖]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (mul_nonneg (abs_nonneg t) (norm_nonneg _)),
      Real.sqrt_sq (norm_nonneg _)] at hrt

private lemma smul_mem_rescaledFlowboxDomain
    (X : (x : M) → TangentSpace I x) (x : M) {r t : ℝ} (hr : 0 ≤ r) (ht : |t| ≤ r) :
    t • X x ∈ Dynamics.rescaledFlowboxDomain X x r := by
  rw [Dynamics.mem_rescaledFlowboxDomain_iff]
  refine ⟨0, Dynamics.zero_mem_normalSubspace X x, t, ?_, ht, (zero_add _).symm⟩
  rw [norm_zero]
  exact mul_nonneg hr (norm_nonneg _)

end FlowboxHelpers

section BoundedVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [IsRiemannianManifold I M] in
private lemma rescaledFlowboxMap_add_smul_flow
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {x : M} {v : TangentSpace I x} {t : ℝ} (hx : x ∈ (singSet X)ᶜ)
    (hv : v ∈ Dynamics.normalSubspace X x) :
    Dynamics.rescaledFlowboxMap I X hX x (v + t • X x) =
      vectorFieldFlow I X hX t (TauCeti.Manifold.riemannianExp I M x v) := by
  rw [vectorFieldFlow_def]
  exact Dynamics.rescaledFlowboxMap_add_smul (I := I) (hX := hX)
    (mem_compl_singSet_iff.1 hx) hv

omit [IsRiemannianManifold I M] in
private lemma rescaledFlowboxMap_smul_flow
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {x : M} (hx : x ∈ (singSet X)ᶜ) (t : ℝ) :
    Dynamics.rescaledFlowboxMap I X hX x (t • X x) = vectorFieldFlow I X hX t x := by
  have h := rescaledFlowboxMap_add_smul_flow X hX hx (Dynamics.zero_mem_normalSubspace X x) (t := t)
  rwa [zero_add, TauCeti.Manifold.riemannianExp_zero] at h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsRiemannianManifold I M] in
private lemma exists_vectorField_norm_bound
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ M_X ≥ (0 : ℝ), ∀ y : M, ‖X y‖ ≤ M_X := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨M₀, hM₀⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (continuous_norm_vectorField hX).continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun y ↦ ?_⟩
  have h := hM₀ y (mem_univ y)
  rw [Real.norm_of_nonneg (norm_nonneg _)] at h
  exact h.trans (le_max_left _ _)

/-! ### Lemma 2.2: Uniform Rescaled Flowbox and Short-Orbit Estimate -/

/-- **Lemma 2.2** (Wen–Wen, Proposition 2.2): For a `C¹` vector field `X` on a compact
boundaryless smooth Riemannian manifold `M`, there exists `r₀ > 0` such that at every regular
point `x ∈ M \ Sing(X)`, the rescaled flowbox map `F_x(v + t X(x)) = ϕ_t (exp_x v)` is a `C¹`
embedding on `U_x(r₀ ‖X(x)‖)` with derivative bounds `[1/3, 3]`, quantitative bi-Lipschitz
distance bounds `[1/4, 4]`, and image covering `B(x, (r₀ / 4) ‖X(x)‖)`. -/
theorem lemma_2_2_flowbox
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ r₀ > 0, ∀ x ∈ (singSet X)ᶜ,
      (∃ U : Set (TangentSpace I x), IsOpen U ∧ Dynamics.rescaledFlowboxDomain X x r₀ ⊆ U ∧
        ContMDiffOn 𝓘(ℝ, TangentSpace I x) I 1 (Dynamics.rescaledFlowboxMap I X hX x) U) ∧
      Set.InjOn (Dynamics.rescaledFlowboxMap I X hX x) (Dynamics.rescaledFlowboxDomain X x r₀) ∧
      Topology.IsEmbedding
        ((Dynamics.rescaledFlowboxDomain X x r₀).domRestrict
          (Dynamics.rescaledFlowboxMap I X hX x)) ∧
      (∀ p ∈ Dynamics.rescaledFlowboxDomain X x r₀, ∀ w : TangentSpace I x,
        (1 / 3 : ℝ) * ‖w‖ ≤
          ‖mfderiv 𝓘(ℝ, TangentSpace I x) I (Dynamics.rescaledFlowboxMap I X hX x) p w‖ ∧
        ‖mfderiv 𝓘(ℝ, TangentSpace I x) I (Dynamics.rescaledFlowboxMap I X hX x) p w‖ ≤
          3 * ‖w‖) ∧
      (∀ p₁ ∈ Dynamics.rescaledFlowboxDomain X x r₀,
        ∀ p₂ ∈ Dynamics.rescaledFlowboxDomain X x r₀,
        (1 / 4 : ℝ) * ‖p₁ - p₂‖ ≤
          dist (Dynamics.rescaledFlowboxMap I X hX x p₁)
            (Dynamics.rescaledFlowboxMap I X hX x p₂) ∧
        dist (Dynamics.rescaledFlowboxMap I X hX x p₁)
            (Dynamics.rescaledFlowboxMap I X hX x p₂) ≤ 4 * ‖p₁ - p₂‖) ∧
      Metric.ball x ((r₀ / 4) * ‖X x‖) ⊆
        Dynamics.rescaledFlowboxMap I X hX x '' Dynamics.rescaledFlowboxDomain X x r₀ := by
  obtain ⟨r₀, hr₀, hfb⟩ := Dynamics.exists_uniform_rescaledFlowbox X hX
  exact ⟨r₀, hr₀, fun x hx ↦ hfb x (mem_compl_singSet_iff.1 hx)⟩

/-- Short-orbit rescaled distance corollary of Lemma 2.2: for any `η > 0`, there exists
`0 < r < η / 12` such that for every `x ∈ M \ Sing(X)` and `u₁, u₂ ∈ [-2 r, 2 r]`,
`d(ϕ_{u₁} x, ϕ_{u₂} x) < η ‖X x‖`. -/
theorem exists_short_orbit_rescaled_dist
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, r < η / 12 ∧ ∀ x ∈ (singSet X)ᶜ, ∀ u₁ ∈ Icc (-2 * r) (2 * r),
      ∀ u₂ ∈ Icc (-2 * r) (2 * r),
        dist (vectorFieldFlow I X hX u₁ x) (vectorFieldFlow I X hX u₂ x) < η * ‖X x‖ := by
  obtain ⟨r₀, hr₀, hfb⟩ := lemma_2_2_flowbox X hX
  set r : ℝ := min (r₀ / 2) (η / 17)
  have hrpos : 0 < r := lt_min (half_pos hr₀) (by positivity)
  have hr_eta : r < η / 12 := by
    have h1 : r ≤ η / 17 := min_le_right _ _
    linarith
  have h2r_le : 2 * r ≤ r₀ := by
    have h1 : r ≤ r₀ / 2 := min_le_left _ _
    linarith
  refine ⟨r, hrpos, hr_eta, fun x hx u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  have hbilip := (hfb x hx).2.2.2.2.1
  have hu₁_abs : |u₁| ≤ r₀ := abs_le.2 ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
  have hu₂_abs : |u₂| ≤ r₀ := abs_le.2 ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
  have hp₁ := smul_mem_rescaledFlowboxDomain X x hr₀.le hu₁_abs
  have hp₂ := smul_mem_rescaledFlowboxDomain X x hr₀.le hu₂_abs
  have hdist := (hbilip (u₁ • X x) hp₁ (u₂ • X x) hp₂).2
  rw [rescaledFlowboxMap_smul_flow X hX hx u₁, rescaledFlowboxMap_smul_flow X hX hx u₂,
    ← sub_smul, norm_smul, Real.norm_eq_abs] at hdist
  have hdiff : |u₁ - u₂| ≤ 4 * r :=
    abs_le.2 ⟨by linarith [hu₁.1, hu₂.2], by linarith [hu₁.2, hu₂.1]⟩
  have hXpos : 0 < ‖X x‖ := norm_pos_iff.2 (mem_compl_singSet_iff.1 hx)
  have h16r : 16 * r < η := by
    have h1 : r ≤ η / 17 := min_le_right _ _
    linarith
  calc dist (vectorFieldFlow I X hX u₁ x) (vectorFieldFlow I X hX u₂ x)
      ≤ 4 * (|u₁ - u₂| * ‖X x‖) := hdist
    _ ≤ 4 * (4 * r * ‖X x‖) := by gcongr
    _ = (16 * r) * ‖X x‖ := by ring
    _ < η * ‖X x‖ := mul_lt_mul_of_pos_right h16r hXpos

/-! ### Lemma 2.3: Control of Time Reparametrizations -/

omit [IsRiemannianManifold I M] in
/-- Flowbox coordinate representation of a nearby point `w` with `dist z w ≤ ε * ‖X z‖`. -/
private lemma exists_flowbox_coords_of_dist_le
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {r₀ ε : ℝ} (hr₀ : 0 < r₀) (hε_pos : 0 < ε) (hε_small : 4 * ε < r₀ / 4)
    (hfb : ∀ x ∈ (singSet X)ᶜ,
      (∀ p₁ ∈ Dynamics.rescaledFlowboxDomain X x r₀,
        ∀ p₂ ∈ Dynamics.rescaledFlowboxDomain X x r₀,
        (1 / 4 : ℝ) * ‖p₁ - p₂‖ ≤
          dist (Dynamics.rescaledFlowboxMap I X hX x p₁)
            (Dynamics.rescaledFlowboxMap I X hX x p₂)) ∧
      Metric.ball x ((r₀ / 4) * ‖X x‖) ⊆
        Dynamics.rescaledFlowboxMap I X hX x '' Dynamics.rescaledFlowboxDomain X x r₀)
    {z : M} (hz : z ∈ (singSet X)ᶜ) {w : M} (hd : dist z w ≤ ε * ‖X z‖) :
    ∃ v₀ ∈ Dynamics.normalSubspace X z, ∃ t₀ : ℝ,
      ‖v₀‖ ≤ r₀ * ‖X z‖ ∧ |t₀| ≤ 4 * ε ∧
      ∀ τ : ℝ, vectorFieldFlow I X hX τ w =
        Dynamics.rescaledFlowboxMap I X hX z (v₀ + (τ + t₀) • X z) := by
  have hXpos : 0 < ‖X z‖ := norm_pos_iff.2 (mem_compl_singSet_iff.1 hz)
  have hw_ball : w ∈ Metric.ball z ((r₀ / 4) * ‖X z‖) := by
    rw [Metric.mem_ball, dist_comm]
    exact hd.trans_lt (mul_lt_mul_of_pos_right (by linarith) hXpos)
  obtain ⟨p₀, hp₀_dom, hFp₀⟩ := (hfb z hz).2 hw_ball
  have hlow := (hfb z hz).1 p₀ hp₀_dom 0 (Dynamics.zero_mem_rescaledFlowboxDomain X z hr₀.le)
  rw [sub_zero, hFp₀, Dynamics.rescaledFlowboxMap_zero, dist_comm] at hlow
  have hp₀_norm : ‖p₀‖ ≤ 4 * ε * ‖X z‖ := by linarith
  obtain ⟨v₀, hv₀, t₀, hnv₀, -, rfl⟩ := (Dynamics.mem_rescaledFlowboxDomain_iff X z r₀).1 hp₀_dom
  have ht₀_mul : |t₀| * ‖X z‖ ≤ 4 * ε * ‖X z‖ :=
    (norm_le_of_mem_normalSubspace hv₀ t₀).2.trans hp₀_norm
  have ht₀ : |t₀| ≤ 4 * ε := le_of_mul_le_mul_right ht₀_mul hXpos
  refine ⟨v₀, hv₀, t₀, hnv₀, ht₀, fun τ ↦ ?_⟩
  rw [← hFp₀, rescaledFlowboxMap_add_smul_flow X hX hz hv₀,
    rescaledFlowboxMap_add_smul_flow X hX hz hv₀, ← (vectorFieldFlow I X hX).map_add]

omit [IsRiemannianManifold I M] in
/-- One-step reparametrization control for Branch A (`B_3^*`: `d(ϕ_s z, ϕ_{β s} w) ≤ ε ‖X(ϕ_s z)‖`)
on `[0, s_max]` with `0 ≤ s_max ≤ r₀ / 4`. -/
private lemma lemma_2_3_one_step_right
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {r₀ L ε : ℝ} (hr₀ : 0 < r₀) (hL : 0 < L) (hε_pos : 0 < ε)
    (hε_bound : 4 * ε * (1 + Real.exp (L * r₀)) < r₀ / 4)
    (hfb : ∀ x ∈ (singSet X)ᶜ,
      (∀ p₁ ∈ Dynamics.rescaledFlowboxDomain X x r₀,
        ∀ p₂ ∈ Dynamics.rescaledFlowboxDomain X x r₀,
        (1 / 4 : ℝ) * ‖p₁ - p₂‖ ≤
          dist (Dynamics.rescaledFlowboxMap I X hX x p₁)
            (Dynamics.rescaledFlowboxMap I X hX x p₂)) ∧
      Metric.ball x ((r₀ / 4) * ‖X x‖) ⊆
        Dynamics.rescaledFlowboxMap I X hX x '' Dynamics.rescaledFlowboxDomain X x r₀)
    (hspeed : ∀ t : ℝ, ∀ p : M,
      ‖X (vectorFieldFlow I X hX t p)‖ ≤ Real.exp (L * |t|) * ‖X p‖)
    {z : M} (hz : z ∈ (singSet X)ᶜ) (w : M) {s_max : ℝ} (hs0 : 0 ≤ s_max)
    (hs_le : s_max ≤ r₀ / 4) {β : ℝ → ℝ} (hβ : IsRep (Icc 0 s_max) β)
    (hd : ∀ s ∈ Icc 0 s_max,
      dist (vectorFieldFlow I X hX s z) (vectorFieldFlow I X hX (β s) w) ≤
        ε * ‖X (vectorFieldFlow I X hX s z)‖) :
    ∀ s ∈ Icc 0 s_max, |β s - s| ≤ 4 * ε * (1 + Real.exp (L * r₀)) := by
  have hβc : ContinuousOn β (Icc 0 s_max) := (isRep_iff.1 hβ).1
  have hβ0 : β 0 = 0 := (isRep_iff.1 hβ).2.2
  have hXpos : 0 < ‖X z‖ := norm_pos_iff.2 (mem_compl_singSet_iff.1 hz)
  have hexp_pos : 0 < Real.exp (L * r₀) := Real.exp_pos _
  have h4ε_lt : 4 * ε < r₀ / 4 := by nlinarith
  have h4εe_lt : 4 * ε * Real.exp (L * r₀) < r₀ / 4 := by nlinarith
  have hd0 : dist z w ≤ ε * ‖X z‖ := by
    have h0 := hd 0 ⟨le_rfl, hs0⟩
    rw [hβ0, Flow.map_zero_apply, Flow.map_zero_apply] at h0
    exact h0
  obtain ⟨v₀, hv₀, t₀, hnv₀, ht₀, hflow_w⟩ :=
    exists_flowbox_coords_of_dist_le X hX hr₀ hε_pos h4ε_lt hfb hz hd0
  have hstep_if : ∀ s ∈ Icc 0 s_max, |β s + t₀| ≤ r₀ →
      |β s + t₀ - s| ≤ 4 * ε * Real.exp (L * r₀) ∧ |β s + t₀| < r₀ / 2 := by
    intro s hs hβ_r₀
    have hs_abs : |s| ≤ r₀ := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
    have hp₁ : v₀ + (β s + t₀) • X z ∈ Dynamics.rescaledFlowboxDomain X z r₀ :=
      (Dynamics.mem_rescaledFlowboxDomain_iff X z r₀).2 ⟨v₀, hv₀, β s + t₀, hnv₀, hβ_r₀, rfl⟩
    have hp₂ : s • X z ∈ Dynamics.rescaledFlowboxDomain X z r₀ :=
      smul_mem_rescaledFlowboxDomain X z hr₀.le hs_abs
    have hlow := (hfb z hz).1 _ hp₁ _ hp₂
    rw [← hflow_w (β s), rescaledFlowboxMap_smul_flow X hX hz s, dist_comm,
      add_sub_assoc, ← sub_smul] at hlow
    have horth := (norm_le_of_mem_normalSubspace hv₀ (β s + t₀ - s)).2
    have hsp : ‖X (vectorFieldFlow I X hX s z)‖ ≤ Real.exp (L * r₀) * ‖X z‖ :=
      (hspeed s z).trans (by gcongr)
    have hmul : |β s + t₀ - s| * ‖X z‖ ≤ 4 * ε * Real.exp (L * r₀) * ‖X z‖ := by
      have h1 : |β s + t₀ - s| * ‖X z‖ ≤
          4 * dist (vectorFieldFlow I X hX s z) (vectorFieldFlow I X hX (β s) w) := by linarith
      have h2 := (hd s hs).trans (mul_le_mul_of_nonneg_left hsp hε_pos.le)
      linarith
    have hdiff : |β s + t₀ - s| ≤ 4 * ε * Real.exp (L * r₀) := le_of_mul_le_mul_right hmul hXpos
    refine ⟨hdiff, ?_⟩
    have htri : |β s + t₀| ≤ |β s + t₀ - s| + |s| := by
      have heq : β s + t₀ = (β s + t₀ - s) + s := by ring
      conv_lhs => rw [heq]
      exact abs_add_le _ _
    rw [abs_of_nonneg hs.1] at htri
    linarith [hs.2]
  have hall_half : ∀ s ∈ Icc 0 s_max, |β s + t₀| < r₀ / 2 := by
    intro s hs
    by_contra hge
    push Not at hge
    have hg_cont : ContinuousOn (fun u : ℝ ↦ |β u + t₀|) (Icc 0 s) :=
      ((hβc.mono (Icc_subset_Icc_right hs.2)).add continuousOn_const).abs
    have hg0 : |β 0 + t₀| < r₀ / 2 := by rw [hβ0, zero_add]; linarith
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc hs.1 hg_cont ⟨hg0.le, hge⟩
    exact lt_irrefl (r₀ / 2)
      (hgu ▸ (hstep_if u ⟨hu.1, hu.2.trans hs.2⟩ (by linarith)).2)
  intro s hs
  have h1 := (hstep_if s hs ((hall_half s hs).le.trans (by linarith))).1
  have htri : |β s - s| ≤ |β s + t₀ - s| + |t₀| := by
    have hsplit : β s - s = (β s + t₀ - s) - t₀ := by ring
    rw [hsplit]
    exact abs_sub _ _
  linarith

omit [IsRiemannianManifold I M] in
/-- One-step reparametrization control for Branch B (`B_2^*`:
`d(ϕ_{β s} z, ϕ_s w) ≤ ε ‖X(ϕ_{β s} z)‖`) on `[0, s_max]` with `0 ≤ s_max ≤ r₀ / 4`. -/
private lemma lemma_2_3_one_step_left
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {r₀ L ε : ℝ} (hr₀ : 0 < r₀) (hL : 0 < L) (hε_pos : 0 < ε)
    (hε_bound : 4 * ε * (1 + Real.exp (L * r₀)) < r₀ / 4)
    (hfb : ∀ x ∈ (singSet X)ᶜ,
      (∀ p₁ ∈ Dynamics.rescaledFlowboxDomain X x r₀,
        ∀ p₂ ∈ Dynamics.rescaledFlowboxDomain X x r₀,
        (1 / 4 : ℝ) * ‖p₁ - p₂‖ ≤
          dist (Dynamics.rescaledFlowboxMap I X hX x p₁)
            (Dynamics.rescaledFlowboxMap I X hX x p₂)) ∧
      Metric.ball x ((r₀ / 4) * ‖X x‖) ⊆
        Dynamics.rescaledFlowboxMap I X hX x '' Dynamics.rescaledFlowboxDomain X x r₀)
    (hspeed : ∀ t : ℝ, ∀ p : M,
      ‖X (vectorFieldFlow I X hX t p)‖ ≤ Real.exp (L * |t|) * ‖X p‖)
    {z : M} (hz : z ∈ (singSet X)ᶜ) (w : M) {s_max : ℝ} (hs0 : 0 ≤ s_max)
    (hs_le : s_max ≤ r₀ / 4) {β : ℝ → ℝ} (hβ : IsRep (Icc 0 s_max) β)
    (hd : ∀ s ∈ Icc 0 s_max,
      dist (vectorFieldFlow I X hX (β s) z) (vectorFieldFlow I X hX s w) ≤
        ε * ‖X (vectorFieldFlow I X hX (β s) z)‖) :
    ∀ s ∈ Icc 0 s_max, |β s - s| ≤ 4 * ε * (1 + Real.exp (L * r₀)) := by
  have hβc : ContinuousOn β (Icc 0 s_max) := (isRep_iff.1 hβ).1
  have hβ0 : β 0 = 0 := (isRep_iff.1 hβ).2.2
  have hXpos : 0 < ‖X z‖ := norm_pos_iff.2 (mem_compl_singSet_iff.1 hz)
  have hexp_pos : 0 < Real.exp (L * r₀) := Real.exp_pos _
  have h4ε_lt : 4 * ε < r₀ / 4 := by nlinarith
  have hd0 : dist z w ≤ ε * ‖X z‖ := by
    have h0 := hd 0 ⟨le_rfl, hs0⟩
    rw [hβ0, Flow.map_zero_apply, Flow.map_zero_apply] at h0
    exact h0
  obtain ⟨v₀, hv₀, t₀, hnv₀, ht₀, hflow_w⟩ :=
    exists_flowbox_coords_of_dist_le X hX hr₀ hε_pos h4ε_lt hfb hz hd0
  have hstep_if : ∀ s ∈ Icc 0 s_max, |β s| ≤ r₀ →
      |β s - s| ≤ 4 * ε * (1 + Real.exp (L * r₀)) ∧ |β s| < r₀ / 2 := by
    intro s hs hβ_r₀
    have hs_t₀ : |s + t₀| ≤ r₀ := by
      have h1 : |s + t₀| ≤ |s| + |t₀| := abs_add_le _ _
      rw [abs_of_nonneg hs.1] at h1
      linarith [hs.2]
    have hp₁ : β s • X z ∈ Dynamics.rescaledFlowboxDomain X z r₀ :=
      smul_mem_rescaledFlowboxDomain X z hr₀.le hβ_r₀
    have hp₂ : v₀ + (s + t₀) • X z ∈ Dynamics.rescaledFlowboxDomain X z r₀ :=
      (Dynamics.mem_rescaledFlowboxDomain_iff X z r₀).2 ⟨v₀, hv₀, s + t₀, hnv₀, hs_t₀, rfl⟩
    have hlow := (hfb z hz).1 _ hp₂ _ hp₁
    rw [← hflow_w s, rescaledFlowboxMap_smul_flow X hX hz (β s), dist_comm,
      add_sub_assoc, ← sub_smul] at hlow
    have horth := (norm_le_of_mem_normalSubspace hv₀ (s + t₀ - β s)).2
    have hsp : ‖X (vectorFieldFlow I X hX (β s) z)‖ ≤ Real.exp (L * r₀) * ‖X z‖ :=
      (hspeed (β s) z).trans (by gcongr)
    have hmul : |s + t₀ - β s| * ‖X z‖ ≤ 4 * ε * Real.exp (L * r₀) * ‖X z‖ := by
      have h1 : |s + t₀ - β s| * ‖X z‖ ≤
          4 * dist (vectorFieldFlow I X hX (β s) z) (vectorFieldFlow I X hX s w) := by linarith
      have h2 := (hd s hs).trans (mul_le_mul_of_nonneg_left hsp hε_pos.le)
      linarith
    have hdiff : |s + t₀ - β s| ≤ 4 * ε * Real.exp (L * r₀) := le_of_mul_le_mul_right hmul hXpos
    have hβ_sub : |β s - s| ≤ 4 * ε * (1 + Real.exp (L * r₀)) := by
      have htri : |β s - s| ≤ |t₀| + |s + t₀ - β s| := by
        have hsplit : β s - s = t₀ - (s + t₀ - β s) := by ring
        rw [hsplit]
        exact abs_sub _ _
      linarith
    refine ⟨hβ_sub, ?_⟩
    have htri : |β s| ≤ |β s - s| + |s| := by
      have heq : β s = (β s - s) + s := by ring
      conv_lhs => rw [heq]
      exact abs_add_le _ _
    rw [abs_of_nonneg hs.1] at htri
    linarith [hs.2]
  have hall_half : ∀ s ∈ Icc 0 s_max, |β s| < r₀ / 2 := by
    intro s hs
    by_contra hge
    push Not at hge
    have hg_cont : ContinuousOn (fun u : ℝ ↦ |β u|) (Icc 0 s) :=
      (hβc.mono (Icc_subset_Icc_right hs.2)).abs
    have hg0 : |β 0| < r₀ / 2 := by rw [hβ0, abs_zero]; exact half_pos hr₀
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc hs.1 hg_cont ⟨hg0.le, hge⟩
    exact lt_irrefl (r₀ / 2)
      (hgu ▸ (hstep_if u ⟨hu.1, hu.2.trans hs.2⟩ (by linarith)).2)
  intro s hs
  exact (hstep_if s hs ((hall_half s hs).le.trans (by linarith))).1

/-- **Lemma 2.3** (combined, `main.tex` lines 284–300): For any `lam > 0` and `b > 0`, there
exists `ε > 0` such that for any `x ∈ M \ Sing(X)`, `y ∈ M`, `T ≥ b`, and `α ∈ Rep([0, T])`, if
either `d(ϕ_t x, ϕ_{α t} y) ≤ ε ‖X(ϕ_t x)‖` or `d(ϕ_{α t} x, ϕ_t y) ≤ ε ‖X(ϕ_{α t} x)‖` holds for
all `t ∈ [0, T]`, then `|α t - t| ≤ lam * t` on `[b, T]` and `|α t - t| ≤ lam * b` on `[0, b]`. -/
theorem lemma_2_3_control_of_reparametrization
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {lam b : ℝ} (hlam : 0 < lam) (hb : 0 < b) :
    ∃ ε > 0, ∀ x ∈ (singSet X)ᶜ, ∀ y : M, ∀ T : ℝ, b ≤ T → ∀ α : ℝ → ℝ, IsRep (Icc 0 T) α →
      ((∀ t ∈ Icc 0 T,
          dist (vectorFieldFlow I X hX t x) (vectorFieldFlow I X hX (α t) y) ≤
            ε * ‖X (vectorFieldFlow I X hX t x)‖) ∨
        (∀ t ∈ Icc 0 T,
          dist (vectorFieldFlow I X hX (α t) x) (vectorFieldFlow I X hX t y) ≤
            ε * ‖X (vectorFieldFlow I X hX (α t) x)‖)) →
      (∀ t ∈ Icc b T, |α t - t| ≤ lam * t) ∧ (∀ t ∈ Icc 0 b, |α t - t| ≤ lam * b) := by
  obtain ⟨r₀, hr₀, hfb_full⟩ := lemma_2_2_flowbox X hX
  obtain ⟨L, hL, -, hspeed_full⟩ := Dynamics.exists_flow_lipschitz_and_speed_bound X hX
  have hfb : ∀ x ∈ (singSet X)ᶜ,
      (∀ p₁ ∈ Dynamics.rescaledFlowboxDomain X x r₀,
        ∀ p₂ ∈ Dynamics.rescaledFlowboxDomain X x r₀,
        (1 / 4 : ℝ) * ‖p₁ - p₂‖ ≤
          dist (Dynamics.rescaledFlowboxMap I X hX x p₁)
            (Dynamics.rescaledFlowboxMap I X hX x p₂)) ∧
      Metric.ball x ((r₀ / 4) * ‖X x‖) ⊆
        Dynamics.rescaledFlowboxMap I X hX x '' Dynamics.rescaledFlowboxDomain X x r₀ :=
    fun x hx ↦ ⟨fun p₁ hp₁ p₂ hp₂ ↦ ((hfb_full x hx).2.2.2.2.1 p₁ hp₁ p₂ hp₂).1,
      (hfb_full x hx).2.2.2.2.2⟩
  have hspeed : ∀ t : ℝ, ∀ p : M,
      ‖X (vectorFieldFlow I X hX t p)‖ ≤ Real.exp (L * |t|) * ‖X p‖ := by
    intro t p
    rw [vectorFieldFlow_def]
    exact (hspeed_full t p).2
  set C₁ : ℝ := 4 * (1 + Real.exp (L * r₀))
  have hC₁_pos : 0 < C₁ := by positivity
  set h : ℝ := min b (r₀ / 4)
  have hh_pos : 0 < h := lt_min hb (by positivity)
  set ε : ℝ := min (r₀ / (8 * C₁)) (lam * h / (2 * C₁))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hC₁ε_lt : 4 * ε * (1 + Real.exp (L * r₀)) < r₀ / 4 := by
    have h2 : C₁ * ε ≤ r₀ / 8 := by
      calc C₁ * ε ≤ C₁ * (r₀ / (8 * C₁)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hC₁_pos.le
        _ = r₀ / 8 := by field_simp [hC₁_pos.ne']
    have h3 : 4 * ε * (1 + Real.exp (L * r₀)) = C₁ * ε := by simp only [C₁]; ring
    linarith
  have hC₁ε_lam : 4 * ε * (1 + Real.exp (L * r₀)) ≤ lam * h / 2 := by
    have h2 : C₁ * ε ≤ lam * h / 2 := by
      calc C₁ * ε ≤ C₁ * (lam * h / (2 * C₁)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁_pos.le
        _ = lam * h / 2 := by field_simp [hC₁_pos.ne']
    have h3 : 4 * ε * (1 + Real.exp (L * r₀)) = C₁ * ε := by simp only [C₁]; ring
    linarith
  refine ⟨ε, hε_pos, fun x hx y T hbT α hα hbranch ↦ ?_⟩
  refine reparam_iterate_bound hlam hh_pos (min_le_left _ _) (by positivity) hC₁ε_lam hbT
    (isRep_iff.1 hα).2.2 ?_
  intro a ha
  set s_max : ℝ := min (T - a) h
  have hs0 : 0 ≤ s_max := le_min (by linarith [ha.2]) hh_pos.le
  have hs_le : s_max ≤ r₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hβ : IsRep (Icc 0 s_max) (fun u ↦ α (u + a) - α a) :=
    (hα.shift ha).mono (Icc_subset_Icc_right (min_le_left _ _))
  rcases hbranch with hdR | hdL
  · have hz := vectorFieldFlow_mem_compl_singSet hX hx a
    refine lemma_2_3_one_step_right X hX hr₀ hL hε_pos hC₁ε_lt hfb hspeed hz
      (vectorFieldFlow I X hX (α a) y) hs0 hs_le hβ fun u hu ↦ ?_
    rw [← (vectorFieldFlow I X hX).map_add, ← (vectorFieldFlow I X hX).map_add, sub_add_cancel]
    exact hdR (u + a) ⟨by linarith [hu.1, ha.1], by linarith [hu.2, min_le_left (T - a) h]⟩
  · have hz := vectorFieldFlow_mem_compl_singSet hX hx (α a)
    refine lemma_2_3_one_step_left X hX hr₀ hL hε_pos hC₁ε_lt hfb hspeed hz
      (vectorFieldFlow I X hX a y) hs0 hs_le hβ fun u hu ↦ ?_
    rw [← (vectorFieldFlow I X hX).map_add, sub_add_cancel, ← (vectorFieldFlow I X hX).map_add]
    exact hdL (u + a) ⟨by linarith [hu.1, ha.1], by linarith [hu.2, min_le_left (T - a) h]⟩

/-- **Lemma 2.3 (Branch A / `B_3^*`)**: Reparametrization control when `α` reparametrizes the
second point `y`, i.e., `d(ϕ_t x, ϕ_{α t} y) ≤ ε ‖X(ϕ_t x)‖` on `[0, T]`. -/
theorem lemma_2_3_control_of_reparametrization_right
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {lam b : ℝ} (hlam : 0 < lam) (hb : 0 < b) :
    ∃ ε > 0, ∀ x ∈ (singSet X)ᶜ, ∀ y : M, ∀ T : ℝ, b ≤ T → ∀ α : ℝ → ℝ, IsRep (Icc 0 T) α →
      (∀ t ∈ Icc 0 T,
        dist (vectorFieldFlow I X hX t x) (vectorFieldFlow I X hX (α t) y) ≤
          ε * ‖X (vectorFieldFlow I X hX t x)‖) →
      (∀ t ∈ Icc b T, |α t - t| ≤ lam * t) ∧ (∀ t ∈ Icc 0 b, |α t - t| ≤ lam * b) := by
  obtain ⟨ε, hε, hctrl⟩ := lemma_2_3_control_of_reparametrization X hX hlam hb
  exact ⟨ε, hε, fun x hx y T hbT α hα hd ↦ hctrl x hx y T hbT α hα (Or.inl hd)⟩

/-- **Lemma 2.3 (Branch B / `B_2^*`)**: Reparametrization control when `α` reparametrizes the
first point `x`, i.e., `d(ϕ_{α t} x, ϕ_t y) ≤ ε ‖X(ϕ_{α t} x)‖` on `[0, T]`. -/
theorem lemma_2_3_control_of_reparametrization_left
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {lam b : ℝ} (hlam : 0 < lam) (hb : 0 < b) :
    ∃ ε > 0, ∀ x ∈ (singSet X)ᶜ, ∀ y : M, ∀ T : ℝ, b ≤ T → ∀ α : ℝ → ℝ, IsRep (Icc 0 T) α →
      (∀ t ∈ Icc 0 T,
        dist (vectorFieldFlow I X hX (α t) x) (vectorFieldFlow I X hX t y) ≤
          ε * ‖X (vectorFieldFlow I X hX (α t) x)‖) →
      (∀ t ∈ Icc b T, |α t - t| ≤ lam * t) ∧ (∀ t ∈ Icc 0 b, |α t - t| ≤ lam * b) := by
  obtain ⟨ε, hε, hctrl⟩ := lemma_2_3_control_of_reparametrization X hX hlam hb
  exact ⟨ε, hε, fun x hx y T hbT α hα hd ↦ hctrl x hx y T hbT α hα (Or.inr hd)⟩

/-! ### Section 2 Claim: Subinterval Reparametrization Control -/

/-- **Section 2 Claim** (`main.tex` lines 385–406 & 513–516): Given `c > 0` and `r > 0`, there
exists `ε₀ > 0` such that for any `x ∈ M \ Sing(X)`, `y ∈ M`, `t ≥ r`, and `α ∈ Rep([0, t])`
satisfying either the `B_2^*` or `B_3^*` rescaled proximity bound at scale `ε₀`:
1. `|α s - s| < c * s` for `s ∈ [r, t]` and `|α s - s| < r` for `s ∈ [0, r]`;
2. on every subinterval `[k * r, (k + 1) * r] ⊆ [0, t]`,
   `|α ((k + 1) * r) - α (k * r) - r| < c * r` and `|α s₁ - α s₂| < 4 * r` for all
   `s₁, s₂ ∈ [k * r, (k + 1) * r]`. -/
theorem section_2_claim_reparam_interval
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ x ∈ (singSet X)ᶜ, ∀ y : M, ∀ t : ℝ, r ≤ t → ∀ α : ℝ → ℝ, IsRep (Icc 0 t) α →
      ((∀ s ∈ Icc 0 t,
          dist (vectorFieldFlow I X hX (α s) x) (vectorFieldFlow I X hX s y) ≤
            ε₀ * ‖X (vectorFieldFlow I X hX (α s) x)‖) ∨
        (∀ s ∈ Icc 0 t,
          dist (vectorFieldFlow I X hX s x) (vectorFieldFlow I X hX (α s) y) ≤
            ε₀ * ‖X (vectorFieldFlow I X hX s x)‖)) →
      (∀ s ∈ Icc r t, |α s - s| < c * s) ∧
      (∀ s ∈ Icc 0 r, |α s - s| < r) ∧
      (∀ k : ℕ, ((k : ℝ) + 1) * r ≤ t →
        |α (((k : ℝ) + 1) * r) - α ((k : ℝ) * r) - r| < c * r ∧
        ∀ s₁ ∈ Icc ((k : ℝ) * r) (((k : ℝ) + 1) * r),
          ∀ s₂ ∈ Icc ((k : ℝ) * r) (((k : ℝ) + 1) * r),
            |α s₁ - α s₂| < 4 * r) := by
  set lam : ℝ := min c 1 / 2
  have hlam_pos : 0 < lam := half_pos (lt_min hc one_pos)
  have hlam_lt_c : lam < c := by dsimp only [lam]; linarith [min_le_left c 1]
  have hlam_lt_one : lam < 1 := by dsimp only [lam]; linarith [min_le_right c 1]
  obtain ⟨ε₀, hε₀, hctrl⟩ := lemma_2_3_control_of_reparametrization X hX hlam_pos hr
  refine ⟨ε₀, hε₀, fun x hx y t hrt α hα hbranch ↦ ?_⟩
  obtain ⟨hge, hle⟩ := hctrl x hx y t hrt α hα hbranch.symm
  refine ⟨fun s hs ↦ (hge s hs).trans_lt (mul_lt_mul_of_pos_right hlam_lt_c (hr.trans_le hs.1)),
    fun s hs ↦ (hle s hs).trans_lt (by nlinarith), fun k hk ↦ ?_⟩
  set a : ℝ := (k : ℝ) * r
  have ha_mem : a ∈ Icc 0 t := ⟨mul_nonneg (Nat.cast_nonneg k) hr.le, by linarith⟩
  have hr_sub : r ≤ t - a := by linarith
  have hαbar := hα.shift ha_mem
  have hbar_ctrl : (∀ u ∈ Icc r (t - a), |α (u + a) - α a - u| ≤ lam * u) ∧
      (∀ u ∈ Icc 0 r, |α (u + a) - α a - u| ≤ lam * r) := by
    rcases hbranch with hdL | hdR
    · refine hctrl (vectorFieldFlow I X hX (α a) x)
        (vectorFieldFlow_mem_compl_singSet hX hx (α a)) (vectorFieldFlow I X hX a y)
        (t - a) hr_sub _ hαbar (Or.inr fun u hu ↦ ?_)
      rw [← (vectorFieldFlow I X hX).map_add, sub_add_cancel, ← (vectorFieldFlow I X hX).map_add]
      exact hdL (u + a) ⟨by linarith [hu.1, ha_mem.1], by linarith [hu.2]⟩
    · refine hctrl (vectorFieldFlow I X hX a x)
        (vectorFieldFlow_mem_compl_singSet hX hx a) (vectorFieldFlow I X hX (α a) y)
        (t - a) hr_sub _ hαbar (Or.inl fun u hu ↦ ?_)
      rw [← (vectorFieldFlow I X hX).map_add, ← (vectorFieldFlow I X hX).map_add, sub_add_cancel]
      exact hdR (u + a) ⟨by linarith [hu.1, ha_mem.1], by linarith [hu.2]⟩
  constructor
  · have h1 := hbar_ctrl.1 r ⟨le_rfl, hr_sub⟩
    have heq : r + a = ((k : ℝ) + 1) * r := by simp only [a]; ring
    rw [heq] at h1
    exact h1.trans_lt (mul_lt_mul_of_pos_right hlam_lt_c hr)
  · intro s₁ hs₁ s₂ hs₂
    have h1 := hbar_ctrl.2 (s₁ - a) ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
    have h2 := hbar_ctrl.2 (s₂ - a) ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
    rw [sub_add_cancel] at h1 h2
    have h1' : |α s₁ - α a - (s₁ - a)| < r := h1.trans_lt (by nlinarith)
    have h2' : |α s₂ - α a - (s₂ - a)| < r := h2.trans_lt (by nlinarith)
    have hs_diff : |s₁ - s₂| ≤ r :=
      abs_le.2 ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
    have hsplit : α s₁ - α s₂ =
        (α s₁ - α a - (s₁ - a)) + (s₁ - s₂) - (α s₂ - α a - (s₂ - a)) := by ring
    have htri : |α s₁ - α s₂| ≤
        |α s₁ - α a - (s₁ - a)| + |s₁ - s₂| + |α s₂ - α a - (s₂ - a)| := by
      rw [hsplit]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith

/-! ### Proposition 2.1: Rescaled Bounded Variation for `B_2^*` and `B_3^*` -/

/-- Shared parameter selection (`η, r, ε₀, T`) for Proposition 2.1 covering both `B_2^*` and
`B_3^*` simultaneously. -/
private lemma exists_prop_2_1_params
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (f : C(M, ℝ)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ r > 0, ∃ ε₀ > 0, ∃ T > 0, r ≤ T ∧
      (∀ t > T, 2 * ‖f‖ * r < (σ / 4) * t) ∧
      (∀ w a b : M, dist a b < ε₀ * ‖X w‖ → |f a - f b| < σ / (8 * (‖f‖ + 1))) ∧
      (∀ p : M, ∀ u₁ u₂ : ℝ, |u₁ - u₂| < 4 * r →
        |f (vectorFieldFlow I X hX u₁ p) - f (vectorFieldFlow I X hX u₂ p)| <
          σ / (8 * (‖f‖ + 1))) ∧
      (∀ x ∈ (singSet X)ᶜ, ∀ y : M, ∀ t : ℝ, r ≤ t → ∀ α : ℝ → ℝ, IsRep (Icc 0 t) α →
        ((∀ s ∈ Icc 0 t,
            dist (vectorFieldFlow I X hX (α s) x) (vectorFieldFlow I X hX s y) ≤
              ε₀ * ‖X (vectorFieldFlow I X hX (α s) x)‖) ∨
          (∀ s ∈ Icc 0 t,
            dist (vectorFieldFlow I X hX s x) (vectorFieldFlow I X hX (α s) y) ≤
              ε₀ * ‖X (vectorFieldFlow I X hX s x)‖)) →
        (∀ s ∈ Icc r t, |α s - s| < (σ / (8 * (‖f‖ + 1))) * s) ∧
        (∀ k : ℕ, ((k : ℝ) + 1) * r ≤ t →
          |α (((k : ℝ) + 1) * r) - α ((k : ℝ) * r) - r| < (σ / (8 * (‖f‖ + 1))) * r ∧
          ∀ s₁ ∈ Icc ((k : ℝ) * r) (((k : ℝ) + 1) * r),
            ∀ s₂ ∈ Icc ((k : ℝ) * r) (((k : ℝ) + 1) * r), |α s₁ - α s₂| < 4 * r)) := by
  set c_σ : ℝ := σ / (8 * (‖f‖ + 1))
  have hcσ_pos : 0 < c_σ := div_pos hσ (by positivity)
  obtain ⟨δ_f, hδf_pos, hδf⟩ :=
    Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous f.continuous)
      c_σ hcσ_pos
  obtain ⟨M_X, hMX_nonneg, hMX⟩ := exists_vectorField_norm_bound X hX
  set η : ℝ := δ_f / (M_X + 1)
  have hη_pos : 0 < η := div_pos hδf_pos (by linarith)
  have hη_f : ∀ w a b : M, dist a b < η * ‖X w‖ → |f a - f b| < c_σ := fun w a b hab ↦ by
    have hlt : dist a b < δ_f := by
      have h1 : η * ‖X w‖ ≤ η * M_X := mul_le_mul_of_nonneg_left (hMX w) hη_pos.le
      have h2 : η * M_X < δ_f := by
        simp only [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < M_X + 1)]; nlinarith
      linarith
    simpa [Real.dist_eq] using hδf hlt
  obtain ⟨r, hrpos, -, hshort_dist⟩ := exists_short_orbit_rescaled_dist X hX hη_pos
  obtain ⟨ε₁, hε₁_pos, hclaim⟩ := section_2_claim_reparam_interval X hX hcσ_pos hrpos
  refine ⟨r, hrpos, min ε₁ η, lt_min hε₁_pos hη_pos, max r (8 * ‖f‖ * r / σ + 1),
    lt_of_lt_of_le hrpos (le_max_left _ _), le_max_left _ _, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have h1 : 8 * ‖f‖ * r / σ + 1 < t := lt_of_le_of_lt (le_max_right _ _) ht
    have h3 : 8 * ‖f‖ * r < t * σ := (div_lt_iff₀ hσ).1 (by linarith)
    linarith [mul_comm t σ]
  · exact fun w a b hab ↦
      hη_f w a b (hab.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)))
  · intro p u₁ u₂ hu
    by_cases hp : p ∈ singSet X
    · have hfix := (mem_singSet_iff_forall_vectorFieldFlow_eq hX p).1 hp
      rw [hfix u₁, hfix u₂, sub_self, abs_zero]
      exact hcσ_pos
    · set t₀ : ℝ := (u₁ + u₂) / 2
      have hu_ab : -(4 * r) ≤ u₁ - u₂ ∧ u₁ - u₂ ≤ 4 * r := abs_le.1 hu.le
      have hdist := hshort_dist (vectorFieldFlow I X hX t₀ p)
        (vectorFieldFlow_mem_compl_singSet hX hp t₀)
        (u₁ - t₀) ⟨by simp only [t₀]; linarith, by simp only [t₀]; linarith⟩
        (u₂ - t₀) ⟨by simp only [t₀]; linarith, by simp only [t₀]; linarith⟩
      rw [← (vectorFieldFlow I X hX).map_add, sub_add_cancel,
        ← (vectorFieldFlow I X hX).map_add, sub_add_cancel] at hdist
      exact hη_f (vectorFieldFlow I X hX t₀ p) _ _ hdist
  · intro x hx y t hrt α hα hbranch
    obtain ⟨hge, -, hblk⟩ := hclaim x hx y t hrt α hα (hbranch.imp
      (fun hL s hs ↦
        (hL s hs).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
      (fun hR s hs ↦
        (hR s hs).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))))
    exact ⟨hge, hblk⟩

/-- Common `B_2^*` / `B_3^*` uniform estimate from the `exists_prop_2_1_params` setup. -/
private lemma prop_2_1_uniform_bound_aux
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (f : C(M, ℝ)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ ε₀ > 0, ∃ T > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ t > T, ∀ x ∈ (singSet X)ᶜ,
      (∀ y ∈ rescaledBall2 X (vectorFieldFlow I X hX) x t ε,
       ∀ z ∈ rescaledBall2 X (vectorFieldFlow I X hX) x t ε,
        |∫ s in (0 : ℝ)..t,
          (f (vectorFieldFlow I X hX s y) - f (vectorFieldFlow I X hX s z))| / t < σ) ∧
      (∀ y ∈ rescaledBall3 X (vectorFieldFlow I X hX) x t ε,
       ∀ z ∈ rescaledBall3 X (vectorFieldFlow I X hX) x t ε,
        |∫ s in (0 : ℝ)..t,
          (f (vectorFieldFlow I X hX s y) - f (vectorFieldFlow I X hX s z))| / t < σ) := by
  set ϕ := vectorFieldFlow I X hX
  set c_σ : ℝ := σ / (8 * (‖f‖ + 1))
  have hcσ_pos : 0 < c_σ := div_pos hσ (by positivity)
  have hcσ_le : c_σ ≤ σ / 8 := by
    simp only [c_σ]
    exact div_le_div_of_nonneg_left hσ.le (by positivity) (by nlinarith [norm_nonneg f])
  obtain ⟨r, hrpos, ε₀, hε₀_pos, T, hTpos, hrT, hT_tail, hprox_f, hshort_f, hclaim⟩ :=
    exists_prop_2_1_params X hX f hσ
  refine ⟨ε₀, hε₀_pos, T, hTpos, fun ε hε t ht x hx ↦ ?_⟩
  have hrt : r ≤ t := hrT.trans ht.le
  have htpos : 0 < t := hrpos.trans_le hrt
  set n : ℕ := Nat.floor (t / r)
  have hn_pos : 1 ≤ n := Nat.le_floor (by simpa using (one_le_div hrpos).2 hrt)
  have hnr_le : (n : ℝ) * r ≤ t :=
    (le_div_iff₀ hrpos).1 (Nat.floor_le (div_nonneg htpos.le hrpos.le))
  have hr_le_nr : r ≤ (n : ℝ) * r := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    nlinarith
  have hnr_pos : 0 < (n : ℝ) * r := hrpos.trans_le hr_le_nr
  have hcσ_t : c_σ * t ≤ (σ / 8) * t := mul_le_mul_of_nonneg_right hcσ_le htpos.le
  have hcont_rep : ∀ (p : M) {γ : ℝ → ℝ}, IsRep (Icc 0 t) γ →
      ContinuousOn (fun s ↦ f (ϕ (γ s) p)) (Icc 0 ((n : ℝ) * r)) := fun p _ hγ ↦
    (f.continuous.comp_continuousOn
      ((ϕ.continuous continuous_fst continuous_snd).comp_continuousOn
        ((isRep_iff.1 hγ).1.prodMk continuousOn_const))).mono (Icc_subset_Icc_right hnr_le)
  constructor
  · have hone : ∀ w ∈ rescaledBall2 X ϕ x t ε,
        |∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s w) - f (ϕ s x))| < (3 * σ / 8) * t := by
      intro w hw
      obtain ⟨α, hα, hαd⟩ := mem_rescaledBall2_iff.1 hw
      have hαd_ε₀ : ∀ s ∈ Icc 0 t, dist (ϕ (α s) x) (ϕ s w) < ε₀ * ‖X (ϕ (α s) x)‖ :=
        fun s hs ↦ (hαd s hs).trans_le (mul_le_mul_of_nonneg_right hε.2 (norm_nonneg _))
      obtain ⟨hge, hblk⟩ := hclaim x hx w t hrt α hα (Or.inl fun s hs ↦ (hαd_ε₀ s hs).le)
      have hcont_α := hcont_rep x hα
      have hpart_prox :
          |∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s w) - f (ϕ (α s) x))| < c_σ * t :=
        (abs_integral_sub_lt_of_pointwise_lt hnr_pos
          (continuous_comp_flow ϕ f w).continuousOn hcont_α fun s hs ↦
            hprox_f (ϕ (α s) x) _ _
              (dist_comm (ϕ (α s) x) (ϕ s w) ▸ hαd_ε₀ s ⟨hs.1, hs.2.trans hnr_le⟩)).trans_le
          (mul_le_mul_of_nonneg_left hnr_le hcσ_pos.le)
      have hpart_rep := abs_integral_reparam_sub_lt ϕ f hσ hrpos hrt x hα
        (hge ((n : ℝ) * r) ⟨hr_le_nr, hnr_le⟩) hblk (hshort_f x)
      have hsplit : ∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s w) - f (ϕ s x)) =
          (∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s w) - f (ϕ (α s) x))) +
          (∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ (α s) x) - f (ϕ s x))) := by
        have hint_α := hcont_α.intervalIntegrable_of_Icc (μ := volume) hnr_pos.le
        rw [intervalIntegral.integral_sub (intervalIntegrable_comp_flow ϕ f w 0 _)
              (intervalIntegrable_comp_flow ϕ f x 0 _),
          intervalIntegral.integral_sub (intervalIntegrable_comp_flow ϕ f w 0 _) hint_α,
          intervalIntegral.integral_sub hint_α (intervalIntegrable_comp_flow ϕ f x 0 _)]
        ring
      rw [hsplit]
      linarith [abs_add_le
        (∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s w) - f (ϕ (α s) x)))
        (∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ (α s) x) - f (ϕ s x)))]
    exact fun y hy z hz ↦
      prop_2_1_combine_sides ϕ f hrpos hrt (hT_tail t ht) (hone y hy) (hone z hz)
  · have hone : ∀ w ∈ rescaledBall3 X ϕ x t ε,
        |∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s w) - f (ϕ s x))| < (3 * σ / 8) * t := by
      intro w hw
      obtain ⟨β, hβ, hβd⟩ := mem_rescaledBall3_iff.1 hw
      have hβd_ε₀ : ∀ s ∈ Icc 0 t, dist (ϕ s x) (ϕ (β s) w) < ε₀ * ‖X (ϕ s x)‖ :=
        fun s hs ↦ (hβd s hs).trans_le (mul_le_mul_of_nonneg_right hε.2 (norm_nonneg _))
      obtain ⟨hge, hblk⟩ := hclaim x hx w t hrt β hβ (Or.inr fun s hs ↦ (hβd_ε₀ s hs).le)
      have hcont_β := hcont_rep w hβ
      have hpart_prox :
          |∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ (β s) w) - f (ϕ s x))| < c_σ * t :=
        (abs_integral_sub_lt_of_pointwise_lt hnr_pos
          hcont_β (continuous_comp_flow ϕ f x).continuousOn fun s hs ↦
            hprox_f (ϕ s x) _ _
              (dist_comm (ϕ s x) (ϕ (β s) w) ▸ hβd_ε₀ s ⟨hs.1, hs.2.trans hnr_le⟩)).trans_le
          (mul_le_mul_of_nonneg_left hnr_le hcσ_pos.le)
      have hpart_rep := abs_integral_reparam_sub_lt ϕ f hσ hrpos hrt w hβ
        (hge ((n : ℝ) * r) ⟨hr_le_nr, hnr_le⟩) hblk (hshort_f w)
      have hsplit : ∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ s w) - f (ϕ s x)) =
          (∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ (β s) w) - f (ϕ s x))) -
          (∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ (β s) w) - f (ϕ s w))) := by
        have hint_β := hcont_β.intervalIntegrable_of_Icc (μ := volume) hnr_pos.le
        rw [intervalIntegral.integral_sub (intervalIntegrable_comp_flow ϕ f w 0 _)
              (intervalIntegrable_comp_flow ϕ f x 0 _),
          intervalIntegral.integral_sub hint_β (intervalIntegrable_comp_flow ϕ f x 0 _),
          intervalIntegral.integral_sub hint_β (intervalIntegrable_comp_flow ϕ f w 0 _)]
        ring
      rw [hsplit]
      linarith [abs_sub
        (∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ (β s) w) - f (ϕ s x)))
        (∫ s in (0 : ℝ)..((n : ℝ) * r), (f (ϕ (β s) w) - f (ϕ s w)))]
    exact fun y hy z hz ↦
      prop_2_1_combine_sides ϕ f hrpos hrt (hT_tail t ht) (hone y hy) (hone z hz)

/-- **Proposition 2.1 (uniform bound for `B_2^*`)**: For any `f : C(M, ℝ)` and `σ > 0`, there exist
`ε₀ > 0` and `T > 0` such that `|∫_0^t (f (ϕ_s y) - f (ϕ_s z)) ds| / t < σ` for all
`0 < ε ≤ ε₀`, `t > T`, `x ∈ M \ Sing(X)`, and `y, z ∈ B_2^*(x, t, ε, X)`. -/
theorem prop_2_1_uniform_bound_ball2
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (f : C(M, ℝ)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ ε₀ > 0, ∃ T > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ t > T, ∀ x ∈ (singSet X)ᶜ,
      ∀ y ∈ rescaledBall2 X (vectorFieldFlow I X hX) x t ε,
      ∀ z ∈ rescaledBall2 X (vectorFieldFlow I X hX) x t ε,
        |∫ s in (0 : ℝ)..t,
          (f (vectorFieldFlow I X hX s y) - f (vectorFieldFlow I X hX s z))| / t < σ := by
  obtain ⟨ε₀, hε₀, T, hT, h⟩ := prop_2_1_uniform_bound_aux X hX f hσ
  exact ⟨ε₀, hε₀, T, hT, fun ε hε t ht x hx ↦ (h ε hε t ht x hx).1⟩

/-- **Proposition 2.1 (uniform bound for `B_3^*`)**: For any `f : C(M, ℝ)` and `σ > 0`, there exist
`ε₀ > 0` and `T > 0` such that `|∫_0^t (f (ϕ_s y) - f (ϕ_s z)) ds| / t < σ` for all
`0 < ε ≤ ε₀`, `t > T`, `x ∈ M \ Sing(X)`, and `y, z ∈ B_3^*(x, t, ε, X)`. -/
theorem prop_2_1_uniform_bound_ball3
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (f : C(M, ℝ)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ ε₀ > 0, ∃ T > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ t > T, ∀ x ∈ (singSet X)ᶜ,
      ∀ y ∈ rescaledBall3 X (vectorFieldFlow I X hX) x t ε,
      ∀ z ∈ rescaledBall3 X (vectorFieldFlow I X hX) x t ε,
        |∫ s in (0 : ℝ)..t,
          (f (vectorFieldFlow I X hX s y) - f (vectorFieldFlow I X hX s z))| / t < σ := by
  obtain ⟨ε₀, hε₀, T, hT, h⟩ := prop_2_1_uniform_bound_aux X hX f hσ
  exact ⟨ε₀, hε₀, T, hT, fun ε hε t ht x hx ↦ (h ε hε t ht x hx).2⟩

/-- **Proposition 2.1** (`main.tex` lines 252–256): For any continuous function `f : C(M, ℝ)`,
the rescaled variations `γ_{2, t}(f, ε)` and `γ_{3, t}(f, ε)` satisfy
`lim_{ε → 0⁺} limsup_{t → ∞} γ_{i, t}(f, ε) / t = 0` for `i = 2, 3`. -/
theorem prop_2_1_bounded_variation
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (f : C(M, ℝ)) :
    Tendsto
      (fun ε : ℝ ↦ limsup (fun t : ℝ ↦
        ((rescaledVar2 X (vectorFieldFlow I X hX) f t ε / t : ℝ) : EReal)) atTop)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto
      (fun ε : ℝ ↦ limsup (fun t : ℝ ↦
        ((rescaledVar3 X (vectorFieldFlow I X hX) f t ε / t : ℝ) : EReal)) atTop)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set ϕ := vectorFieldFlow I X hX
  have hpair_global : ∀ t : ℝ, 0 < t → ∀ y z : M,
      |∫ s in (0 : ℝ)..t, (f (ϕ s y) - f (ϕ s z))| ≤ 2 * ‖f‖ * t := by
    intro t ht y z
    rw [intervalIntegral.integral_sub (intervalIntegrable_comp_flow ϕ f y 0 t)
      (intervalIntegrable_comp_flow ϕ f z 0 t)]
    have hy' := abs_integral_comp_flow_le ϕ f y 0 t
    have hz' := abs_integral_comp_flow_le ϕ f z 0 t
    rw [sub_zero, abs_of_pos ht] at hy' hz'
    exact (abs_sub _ _).trans (by linarith)
  constructor
  · refine tendsto_limsup_var_div_zero (C := 2 * ‖f‖)
      (fun t ε ↦ rescaledVar2_nonneg X ϕ f t ε)
      (fun t ε ht ↦ rescaledVar2_le_of_forall X ϕ f t ε (2 * ‖f‖ * t) (by positivity)
        fun _ _ y _ z _ ↦ hpair_global t ht y z) fun σ hσ ↦ ?_
    obtain ⟨ε₀, hε₀, T, hT, hbound⟩ := prop_2_1_uniform_bound_ball2 X hX f hσ
    exact ⟨ε₀, hε₀, max T 0, lt_of_lt_of_le hT (le_max_left _ _), fun ε hε t ht ↦
      rescaledVar2_le_of_forall X ϕ f t ε (σ * t)
        (mul_nonneg hσ.le ((le_max_right _ _).trans_lt ht).le) fun x hx y hy z hz ↦
        ((div_lt_iff₀ ((le_max_right _ _).trans_lt ht)).1
          (hbound ε hε t ((le_max_left _ _).trans_lt ht) x hx y hy z hz)).le⟩
  · refine tendsto_limsup_var_div_zero (C := 2 * ‖f‖)
      (fun t ε ↦ rescaledVar3_nonneg X ϕ f t ε)
      (fun t ε ht ↦ rescaledVar3_le_of_forall X ϕ f t ε (2 * ‖f‖ * t) (by positivity)
        fun _ _ y _ z _ ↦ hpair_global t ht y z) fun σ hσ ↦ ?_
    obtain ⟨ε₀, hε₀, T, hT, hbound⟩ := prop_2_1_uniform_bound_ball3 X hX f hσ
    exact ⟨ε₀, hε₀, max T 0, lt_of_lt_of_le hT (le_max_left _ _), fun ε hε t ht ↦
      rescaledVar3_le_of_forall X ϕ f t ε (σ * t)
        (mul_nonneg hσ.le ((le_max_right _ _).trans_lt ht).le) fun x hx y hy z hz ↦
        ((div_lt_iff₀ ((le_max_right _ _).trans_lt ht)).1
          (hbound ε hε t ((le_max_left _ _).trans_lt ht) x hx y hy z hz)).le⟩

end BoundedVariation

end Papers.arxiv_2510_27216
