module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Dufour, Tomas Prieto-Rumeau,
   "Absorbing Markov Decision Processes: Geometric Properties and Sufficiency of Finite Mixtures
   of Deterministic Policies", arXiv:2512.17511v2, https://arxiv.org/abs/2512.17511. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17511.OccupancyGeometry

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Module

/-!
# Finite-Dimensional Probability Barycenters and Stationary Bellman System

This module establishes two building blocks for Theorem 5.6 of Dufour–Prieto-Rumeau
(`arXiv:2510.04808`), cited in Section 4 of `arXiv:2512.17511`:
1. Every Bochner integral of an a.e. `S`-valued integrable map with respect to a probability
   measure into `Fin k → ℝ` belongs to `convexHull ℝ S` itself (proved by strong induction on
   subspace `finrank` via Hahn–Banach separation), yielding a `(d + 1)`-point Carathéodory
   representation `exists_chattering_tuple_of_probability_integral`.
2. For any `Δ`-absorbing Markov decision process `M` and randomized stationary policy `φ ∈ 𝕊`,
   the multi-objective value function `V_φ : X → (Fin d → ℝ)` and one-step Bellman operator
   `F : X × A → (Fin d → ℝ)` satisfy Bellman's equation on the absorbing-finite domain
   `G = {x ∈ X : ∑_{n=0}^∞ P_φ^n(X | x) < ∞}` and integrate over `M.initial.restrict Δᶜ` to
   `ℛ(φ)` (`exists_stationary_bellman`).

## Main declarations

- `Papers.arxiv_2512_17511.exists_chattering_tuple_of_probability_integral`: Carathéodory
  barycenter representation of probability integrals in `Fin d → ℝ`.
- `Papers.arxiv_2512_17511.lintegral_absorbedStateKernel`: disintegration of `∫⁻ u dP_φ(· | x)`.
- `Papers.arxiv_2512_17511.exists_stationary_bellman`: Bellman value system for `φ ∈ 𝕊`.

## Source correspondence

- Section 4: Bellman equation and
  Carathéodory convex-hull step in the proof of Theorem 5.6 of `arXiv:2510.04808`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2512_17511

section FiniteDimBarycenter

/-- If `c₀ ∈ S ⊆ (Fin k → ℝ)` and `{z - c₀ | z ∈ S}` spans `Fin k → ℝ`, then `convexHull ℝ S` has
nonempty topological interior in `Fin k → ℝ`. -/
private lemma interior_convexHull_nonempty_of_span_top {k : ℕ} {S : Set (Fin k → ℝ)}
    {c₀ : Fin k → ℝ} (hc₀ : c₀ ∈ S)
    (hspan : Submodule.span ℝ ((fun z ↦ z - c₀) '' S) = ⊤) :
    (interior (convexHull ℝ S)).Nonempty := by
  classical
  let T : Set (Fin k → ℝ) := (fun z ↦ z - c₀) '' S
  obtain ⟨b, hb_sub, hspan_b, hli_b⟩ := exists_linearIndependent ℝ T
  have hspan_top : Submodule.span ℝ b = ⊤ := by rwa [hspan] at hspan_b
  have hfin_b : b.Finite := hli_b.finite
  let _ : Fintype b := hfin_b.fintype
  choose z hzS hz_eq using fun i : b ↦ hb_sub i.2
  let L : (b → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun u ↦ ∑ i : b, u i • (i : Fin k → ℝ)
      map_add' := fun u₁ u₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [mul_smul, Finset.smul_sum] }
  have hL_inj : Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    change ∑ i : b, u i • (i : Fin k → ℝ) = 0 at hu
    exact funext (Fintype.linearIndependent_iff.mp hli_b u hu)
  have hL_surj : Surjective L := by
    intro v
    have hv_mem : v ∈ Submodule.span ℝ (Set.range ((↑) : b → (Fin k → ℝ))) := by
      rw [Subtype.range_coe, hspan_top]
      exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
    exact hv_mem
  let e_L : (b → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) := LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩
  let e_CL : (b → ℝ) ≃L[ℝ] (Fin k → ℝ) := e_L.toContinuousLinearEquiv
  let U_open : Set (b → ℝ) := {u : b → ℝ | (∀ i : b, 0 < u i) ∧ ∑ i : b, u i < 1}
  have hU_open : IsOpen U_open := by
    have heq : U_open =
        (⋂ i ∈ (Finset.univ : Finset b), {u : b → ℝ | 0 < u i}) ∩
          {u : b → ℝ | ∑ i : b, u i < 1} := by
      ext u
      simp [U_open]
    rw [heq]
    refine (isOpen_biInter_finset fun i _ ↦
      isOpen_Ioi.preimage (continuous_apply i)).inter ?_
    have hsum_cont : Continuous (fun u : b → ℝ ↦ ∑ i : b, u i) := by
      have h_ind : ∀ s : Finset b, Continuous (fun u : b → ℝ ↦ ∑ i ∈ s, u i) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simpa using (continuous_const : Continuous fun _ : b → ℝ ↦ (0 : ℝ))
        | insert i s hi ih =>
          have hfn : (fun u : b → ℝ ↦ ∑ j ∈ insert i s, u j) =
              fun u ↦ u i + ∑ j ∈ s, u j := by
            funext u
            exact Finset.sum_insert hi
          rw [hfn]
          exact (continuous_apply i).add ih
      exact h_ind Finset.univ
    exact isOpen_Iio.preimage hsum_cont
  let u₀ : b → ℝ := fun _ ↦ 1 / ((Fintype.card b : ℝ) + 1)
  have hu₀_mem : u₀ ∈ U_open := by
    refine ⟨fun _ ↦ by dsimp [u₀]; positivity, ?_⟩
    have hpos : (0 : ℝ) < (Fintype.card b : ℝ) + 1 := by positivity
    simp only [u₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_one_div, div_lt_one hpos]
    linarith
  let V_open : Set (Fin k → ℝ) := (fun v ↦ e_CL.symm (v - c₀)) ⁻¹' U_open
  have hV_open : IsOpen V_open :=
    hU_open.preimage (e_CL.symm.continuous.comp (continuous_id.sub continuous_const))
  have hv₀_mem : c₀ + e_CL u₀ ∈ V_open := by
    simpa [V_open] using hu₀_mem
  have hV_sub : V_open ⊆ convexHull ℝ S := by
    intro v hv
    let u : b → ℝ := e_CL.symm (v - c₀)
    have huU : u ∈ U_open := hv
    have hv_eq : v = (1 - ∑ i : b, u i) • c₀ + ∑ i : b, u i • z i := by
      have heu : e_CL u = v - c₀ := e_CL.apply_symm_apply (v - c₀)
      have hL_eq : ∑ i : b, u i • (z i - c₀) = v - c₀ := by
        calc
          ∑ i : b, u i • (z i - c₀) = ∑ i : b, u i • (i : Fin k → ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ by
              have hzi : z i - c₀ = (i : Fin k → ℝ) := hz_eq i
              rw [hzi]
          _ = e_CL u := rfl
          _ = v - c₀ := heu
      have hexp : ∑ i : b, u i • (z i - c₀) =
          (∑ i : b, u i • z i) - (∑ i : b, u i) • c₀ := by
        simp [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [hexp] at hL_eq
      ext j
      have hj := congrFun hL_eq j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linarith
    let w_opt : Option b → ℝ
      | none => 1 - ∑ i : b, u i
      | some i => u i
    let p_opt : Option b → (Fin k → ℝ)
      | none => c₀
      | some i => z i
    have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option b)), 0 ≤ w_opt o := by
      rintro (_ | i) _
      · exact (sub_pos.mpr huU.2).le
      · exact (huU.1 i).le
    have hw_sum1 : ∑ o ∈ (Finset.univ : Finset (Option b)), w_opt o = 1 := by
      simp [Fintype.sum_option, w_opt]
    have hp_mem : ∀ o ∈ (Finset.univ : Finset (Option b)), p_opt o ∈ S := by
      rintro (_ | i) _
      · exact hc₀
      · exact hzS i
    have hcm := Finset.centerMass_mem_convexHull (Finset.univ : Finset (Option b))
      hw_nn (by rw [hw_sum1]; exact zero_lt_one) hp_mem
    simpa [Finset.centerMass, hw_sum1, Fintype.sum_option, w_opt, p_opt, ← hv_eq] using hcm
  exact ⟨c₀ + e_CL u₀, mem_interior.mpr ⟨V_open, hV_sub, hV_open, hv₀_mem⟩⟩

/-- Every probability-measure Bochner integral of an a.e. `S`-valued integrable map into
`Fin k → ℝ` belongs to `convexHull ℝ S` itself (no topological closure needed in finite
dimensions). -/
private lemma integral_mem_convexHull_pi :
    ∀ (k : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {S : Set (Fin k → ℝ)} {g : Ω → (Fin k → ℝ)},
      Integrable g μ → (∀ᵐ ω ∂μ, g ω ∈ S) → (∫ ω, g ω ∂μ) ∈ convexHull ℝ S := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro Ω _ μ _ S g hg_int hg_mem
    have hfin_k : Module.finrank ℝ (Fin k → ℝ) = k :=
      (Module.finrank_pi (R := ℝ)).trans (Fintype.card_fin k)
    have hproper : ∀ (c : Fin k → ℝ) (W : Submodule ℝ (Fin k → ℝ)),
        W ≠ ⊤ → (∀ᵐ ω ∂μ, g ω ∈ S ∧ g ω - c ∈ W) → (∫ ω, g ω ∂μ) ∈ convexHull ℝ S := by
      intro c W hW_ne h_aeW
      let m : ℕ := Module.finrank ℝ W
      have hm_lt : m < k := by
        have hlt := Submodule.finrank_lt hW_ne
        rwa [hfin_k] at hlt
      obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
      let proj : (Fin k → ℝ) →ₗ[ℝ] W := W.projectionOnto W' hW'
      have hfin_m : Module.finrank ℝ (Fin m → ℝ) = m :=
        (Module.finrank_pi (R := ℝ)).trans (Fintype.card_fin m)
      let e_W : W ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.ofFinrankEq W (Fin m → ℝ) hfin_m.symm
      let P_L : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ) :=
        (e_W.toLinearMap.comp proj).toContinuousLinearMap
      let S_W : Set (Fin k → ℝ) := {z ∈ S | z - c ∈ W}
      let S' : Set (Fin m → ℝ) := (fun z ↦ P_L (z - c)) '' S_W
      have hg'_int : Integrable (fun ω ↦ P_L (g ω - c)) μ :=
        P_L.integrable_comp (hg_int.sub (integrable_const c))
      have hg'_mem : ∀ᵐ ω ∂μ, P_L (g ω - c) ∈ S' := by
        filter_upwards [h_aeW] with ω hω
        exact ⟨g ω, hω, rfl⟩
      have h_ih := ih m hm_lt μ hg'_int hg'_mem
      have hint_comm : (∫ ω, P_L (g ω - c) ∂μ) = P_L ((∫ ω, g ω ∂μ) - c) := by
        have h1 : (∫ ω, P_L (g ω - c) ∂μ) = P_L (∫ ω, (g ω - c) ∂μ) :=
          P_L.integral_comp_comm (hg_int.sub (integrable_const c))
        rw [h1, integral_sub hg_int (integrable_const c), integral_const, probReal_univ, one_smul]
      rw [hint_comm] at h_ih
      have hdiff_W : (∫ ω, g ω ∂μ) - c ∈ W := by
        have hW_mem : (∫ ω, (g ω - c) ∂μ) ∈ (W : Set (Fin k → ℝ)) :=
          Convex.integral_mem W.convex W.isClosed_of_finiteDimensional
            (h_aeW.mono fun _ h ↦ h.2) (hg_int.sub (integrable_const c))
        rwa [integral_sub hg_int (integrable_const c), integral_const, probReal_univ,
          one_smul] at hW_mem
      let Q_aff : (Fin m → ℝ) →ᵃ[ℝ] (Fin k → ℝ) :=
        { toFun := fun u ↦ c + (e_W.symm u : Fin k → ℝ)
          linear := W.subtype.comp e_W.symm.toLinearMap
          map_vadd' := fun u₁ u₂ ↦ by
            simp only [vadd_eq_add, LinearMap.coe_comp, Submodule.coe_subtype,
              LinearEquiv.coe_coe, comp_apply, map_add, Submodule.coe_add]
            module }
      have hQ_img : Q_aff '' S' ⊆ S := by
        rintro _ ⟨_, ⟨z, ⟨hzS, hzcW⟩, rfl⟩, rfl⟩
        have hproj_eq : proj (z - c) = ⟨z - c, hzcW⟩ :=
          Submodule.projectionOnto_apply_left hW' ⟨z - c, hzcW⟩
        have hPl : P_L (z - c) = e_W ⟨z - c, hzcW⟩ := by
          change e_W (proj (z - c)) = _
          rw [hproj_eq]
        change c + (e_W.symm (P_L (z - c)) : Fin k → ℝ) ∈ S
        rw [hPl, LinearEquiv.symm_apply_apply]
        dsimp only
        rwa [add_sub_cancel]
      have hQ_hull : Q_aff (P_L ((∫ ω, g ω ∂μ) - c)) ∈ convexHull ℝ S := by
        have hmem_img : Q_aff (P_L ((∫ ω, g ω ∂μ) - c)) ∈ Q_aff '' convexHull ℝ S' :=
          ⟨_, h_ih, rfl⟩
        rw [AffineMap.image_convexHull] at hmem_img
        exact convexHull_mono hQ_img hmem_img
      have hQ_bar : Q_aff (P_L ((∫ ω, g ω ∂μ) - c)) = ∫ ω, g ω ∂μ := by
        have hproj_eq : proj ((∫ ω, g ω ∂μ) - c) = ⟨(∫ ω, g ω ∂μ) - c, hdiff_W⟩ :=
          Submodule.projectionOnto_apply_left hW' ⟨(∫ ω, g ω ∂μ) - c, hdiff_W⟩
        have hPl : P_L ((∫ ω, g ω ∂μ) - c) = e_W ⟨(∫ ω, g ω ∂μ) - c, hdiff_W⟩ := by
          change e_W (proj ((∫ ω, g ω ∂μ) - c)) = _
          rw [hproj_eq]
        change c + (e_W.symm (P_L ((∫ ω, g ω ∂μ) - c)) : Fin k → ℝ) = _
        rw [hPl, LinearEquiv.symm_apply_apply]
        dsimp only
        exact add_sub_cancel c _
      rwa [hQ_bar] at hQ_hull
    obtain ⟨ω₀, hω₀⟩ := hg_mem.exists
    let c₀ : Fin k → ℝ := g ω₀
    let W₀ : Submodule ℝ (Fin k → ℝ) := Submodule.span ℝ ((fun z ↦ z - c₀) '' S)
    by_cases hW₀ : W₀ = ⊤
    · have hint : (interior (convexHull ℝ S)).Nonempty :=
        interior_convexHull_nonempty_of_span_top hω₀ hW₀
      let C : Set (Fin k → ℝ) := convexHull ℝ S
      let m_bar : Fin k → ℝ := ∫ ω, g ω ∂μ
      by_cases hm_int : m_bar ∈ interior C
      · exact interior_subset hm_int
      · obtain ⟨f, u, hf_ne, hf_le, hu_le⟩ :=
          geometric_hahn_banach_of_nonempty_interior (convex_convexHull ℝ S)
            (convex_singleton m_bar) (disjoint_singleton_right.mpr hm_int)
            hint (singleton_nonempty m_bar)
        have hfm : u ≤ f m_bar := hu_le m_bar (mem_singleton m_bar)
        let h_diff : Ω → ℝ := fun ω ↦ f m_bar - f (g ω)
        have h_diff_int : Integrable h_diff μ :=
          (integrable_const (f m_bar)).sub (f.integrable_comp hg_int)
        have h_diff_nn : ∀ᵐ ω ∂μ, 0 ≤ h_diff ω := by
          filter_upwards [hg_mem] with ω hω
          have hle1 : f (g ω) ≤ u := hf_le (g ω) (subset_convexHull ℝ S hω)
          dsimp [h_diff]
          linarith
        have h_diff_zero_int : ∫ ω, h_diff ω ∂μ = 0 := by
          dsimp [h_diff]
          rw [integral_sub (integrable_const _) (f.integrable_comp hg_int),
            integral_const, probReal_univ, one_smul, f.integral_comp_comm hg_int]
          exact sub_self (f m_bar)
        have h_ae_eq : h_diff =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae h_diff_nn h_diff_int).mp h_diff_zero_int
        have h_ae_f : ∀ᵐ ω ∂μ, g ω ∈ S ∧ f (g ω) = f m_bar := by
          filter_upwards [hg_mem, h_ae_eq] with ω hωS h0
          refine ⟨hωS, ?_⟩
          change f m_bar - f (g ω) = 0 at h0
          linarith
        obtain ⟨ω₁, hω₁S, hω₁f⟩ := h_ae_f.exists
        let W₁ : Submodule ℝ (Fin k → ℝ) := LinearMap.ker f.toLinearMap
        have hW₁_ne : W₁ ≠ ⊤ := by
          intro htop
          apply hf_ne
          ext v
          have hv : v ∈ W₁ := htop ▸ Submodule.mem_top
          simpa [W₁] using hv
        refine hproper (g ω₁) W₁ hW₁_ne ?_
        filter_upwards [h_ae_f] with ω ⟨hωS, hωf⟩
        refine ⟨hωS, ?_⟩
        change f (g ω - g ω₁) = 0
        rw [map_sub, hωf, hω₁f, sub_self]
    · refine hproper c₀ W₀ hW₀ ?_
      filter_upwards [hg_mem] with ω hω
      exact ⟨hω, Submodule.subset_span ⟨g ω, hω, rfl⟩⟩

/-- Carathéodory representation of a probability integral in `Fin d → ℝ` using `d + 1` points of
`B` and simplex weights `w : Fin (d + 1) → ℝ`. -/
lemma exists_chattering_tuple_of_probability_integral
    {A : Type*} [MeasurableSpace A] {d : ℕ} (ν : Measure A) [IsProbabilityMeasure ν]
    {B : Set A} (hB1 : ν B = 1) (hB_meas : MeasurableSet B)
    {g : A → (Fin d → ℝ)} (hg_int : Integrable g ν) :
    ∃ (a_vec : Fin (d + 1) → A) (w : Fin (d + 1) → ℝ),
      IsSimplexWeight w ∧ (∀ i : Fin (d + 1), a_vec i ∈ B) ∧
      ∑ i : Fin (d + 1), w i • g (a_vec i) = ∫ a, g a ∂ν := by
  classical
  have hae_B : ∀ᵐ a ∂ν, a ∈ B := by
    rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
    exact (prob_compl_eq_zero_iff hB_meas).mpr hB1
  have hae_img : ∀ᵐ a ∂ν, g a ∈ g '' B := hae_B.mono fun a ha ↦ ⟨a, ha, rfl⟩
  have hmem_hull : (∫ a, g a ∂ν) ∈ convexHull ℝ (g '' B) :=
    integral_mem_convexHull_pi d ν hg_int hae_img
  obtain ⟨ι, hfin_ι, z, w₀, hz_sub, haff, hw₀_pos, hw₀_sum, hz_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem_hull
  let _ : Fintype ι := hfin_ι
  have hne_ι : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    simp at hw₀_sum
  have hfin_d : Module.finrank ℝ (Fin d → ℝ) = d :=
    (Module.finrank_pi (R := ℝ)).trans (Fintype.card_fin d)
  have hcard : Fintype.card ι ≤ d + 1 := by
    have hle := AffineIndependent.card_le_finrank_succ haff
    exact hle.trans (Nat.add_le_add_right ((Submodule.finrank_le _).trans_eq hfin_d) 1)
  let m := Fintype.card ι
  have hm_pos : 0 < m := Fintype.card_pos
  let eqv : Fin m ≃ ι := (Fintype.equivFin ι).symm
  choose a_raw ha_raw_B ha_raw_eq using fun i : Fin m ↦ hz_sub (mem_range_self (eqv i))
  let i₀ : Fin m := ⟨0, hm_pos⟩
  let a_vec : Fin (d + 1) → A := fun j ↦
    if h : j.1 < m then a_raw ⟨j.1, h⟩ else a_raw i₀
  let w : Fin (d + 1) → ℝ := fun j ↦
    if h : j.1 < m then w₀ (eqv ⟨j.1, h⟩) else 0
  let idxSet : Finset (Fin (d + 1)) := Finset.univ.filter (fun j : Fin (d + 1) ↦ j.1 < m)
  have hw_simplex : IsSimplexWeight w := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · dsimp [w]
      split_ifs with h
      · exact (hw₀_pos _).le
      · exact le_rfl
    · have hfilt : ∑ j : Fin (d + 1), w j = ∑ j ∈ idxSet, w j :=
        (Finset.sum_filter_of_ne fun j _ hne ↦ by
          by_contra hge
          simp [w, hge] at hne).symm
      have hsum_m : ∑ j ∈ idxSet, w j = ∑ i : Fin m, w₀ (eqv i) := by
        refine Finset.sum_bij'
          (fun (j : Fin (d + 1)) (hj : j ∈ idxSet) ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m))
          (fun (i : Fin m) _ ↦ (⟨i.1, lt_of_lt_of_le i.2 hcard⟩ : Fin (d + 1)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun _ _ ↦ Fin.ext rfl)
          (fun _ _ ↦ Fin.ext rfl)
          (fun j hj ↦ ?_)
        simp [w, (Finset.mem_filter.mp hj).2]
      rw [hfilt, hsum_m, Equiv.sum_comp eqv w₀, hw₀_sum]
  refine ⟨a_vec, w, hw_simplex, fun j ↦ ?_, ?_⟩
  · dsimp [a_vec]
    split_ifs
    · exact ha_raw_B _
    · exact ha_raw_B i₀
  · have hfilt : ∑ j : Fin (d + 1), w j • g (a_vec j) =
        ∑ j ∈ idxSet, w j • g (a_vec j) :=
      (Finset.sum_filter_of_ne fun j _ hne ↦ by
        by_contra hge
        simp [w, hge] at hne).symm
    have hsum_m : ∑ j ∈ idxSet, w j • g (a_vec j) =
        ∑ i : Fin m, w₀ (eqv i) • z (eqv i) := by
      refine Finset.sum_bij'
        (fun (j : Fin (d + 1)) (hj : j ∈ idxSet) ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m))
        (fun (i : Fin m) _ ↦ (⟨i.1, lt_of_lt_of_le i.2 hcard⟩ : Fin (d + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ ↦ Fin.ext rfl)
        (fun _ _ ↦ Fin.ext rfl)
        (fun j hj ↦ ?_)
      have hlt : j.1 < m := (Finset.mem_filter.mp hj).2
      simp only [w, a_vec, hlt, ↓reduceDIte, ha_raw_eq]
    rw [hfilt, hsum_m, Equiv.sum_comp eqv (fun idx ↦ w₀ idx • z idx), hz_comb]

end FiniteDimBarycenter

section StationaryBellmanSystem

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [CompactSpace A] {d : ℕ}

private lemma absorbedStateKernelPow_comp (M : AbsorbingMDP X A d)
    (φ : StationaryPolicy M) (r s : ℕ) :
    (absorbedStateKernelPow M φ r) ∘ₖ (absorbedStateKernelPow M φ s) =
      absorbedStateKernelPow M φ (r + s) := by
  induction r with
  | zero => simp [absorbedStateKernelPow_zero]
  | succ r' ihr =>
    rw [Nat.succ_add, absorbedStateKernelPow_succ, absorbedStateKernelPow_succ,
      Kernel.comp_assoc, ihr]

lemma lintegral_absorbedStateKernel (M : AbsorbingMDP X A d)
    (φ : StationaryPolicy M) {u : X → ℝ≥0∞} (hu : Measurable u) (x : X) :
    ∫⁻ y, u y ∂(absorbedStateKernel M φ x) =
      ∫⁻ a, (∫⁻ y in M.absorbingSetᶜ, u y ∂(M.transition (x, a))) ∂(φ.kernel x) := by
  have hdirac : absorbedStateKernel M φ x = (absorbedStateKernel M φ) ∘ₘ Measure.dirac x := by
    ext B hB
    rw [Measure.bind_apply hB (absorbedStateKernel M φ).aemeasurable,
      lintegral_dirac' _ ((absorbedStateKernel M φ).measurable_coe hB)]
  rw [hdirac, absorbedStateKernel_bind M φ (Measure.dirac x),
    ← lintegral_indicator M.measurableSet_absorbingSet.compl]
  have hu_ind : Measurable (M.absorbingSetᶜ.indicator u) :=
    hu.indicator M.measurableSet_absorbingSet.compl
  rw [Measure.lintegral_bind M.transition.aemeasurable hu_ind.aemeasurable,
    Measure.lintegral_compProd
      (Measurable.lintegral_kernel (κ := M.transition) hu_ind)]
  rw [lintegral_dirac' _
    ((Measurable.lintegral_kernel (κ := M.transition) hu_ind).lintegral_kernel_prod_right')]
  refine lintegral_congr fun a ↦ ?_
  rw [lintegral_indicator M.measurableSet_absorbingSet.compl]

private lemma integral_bind_of_bounded (μ : Measure X) [IsFiniteMeasure μ]
    (κ : Kernel X X) (hκ_le : ∀ x : X, κ x Set.univ ≤ 1)
    {g : X → ℝ} {B : ℝ} (hg_meas : Measurable g) (hB : 0 ≤ B)
    (hg_bd : ∀ x : X, |g x| ≤ B) :
    ∫ y, g y ∂(κ ∘ₘ μ) = ∫ x, (∫ y, g y ∂(κ x)) ∂μ := by
  have hfin_x : ∀ x : X, IsFiniteMeasure (κ x) := fun x ↦
    ⟨lt_of_le_of_lt (hκ_le x) ENNReal.one_lt_top⟩
  have hfin_bind : IsFiniteMeasure (κ ∘ₘ μ) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
    exact lt_of_le_of_lt ((lintegral_mono fun x ↦ hκ_le x).trans_eq (by simp))
      (measure_lt_top μ Set.univ)
  have hg_int_bind : Integrable g (κ ∘ₘ μ) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable B
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hg_bd y)
  have hg_int_x : ∀ x : X, Integrable g (κ x) := fun x ↦
    Integrable.of_bound hg_meas.aestronglyMeasurable B
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hg_bd y)
  have h_part : ∀ {u : X → ℝ≥0∞}, Measurable u → (∀ y : X, u y ≤ ENNReal.ofReal B) →
      Integrable (fun x : X ↦ (∫⁻ y, u y ∂(κ x)).toReal) μ ∧
      (∫⁻ y, u y ∂(κ ∘ₘ μ)).toReal = ∫ x, (∫⁻ y, u y ∂(κ x)).toReal ∂μ := by
    intro u hu hu_bd
    have hm : Measurable (fun x : X ↦ (∫⁻ y, u y ∂(κ x)).toReal) :=
      ENNReal.measurable_toReal.comp hu.lintegral_kernel
    have hle_x : ∀ x : X, (∫⁻ y, u y ∂(κ x)) ≤ ENNReal.ofReal B := fun x ↦
      (lintegral_mono hu_bd).trans <| by
        rw [lintegral_const]
        exact (mul_le_mul' le_rfl (hκ_le x)).trans_eq (mul_one _)
    have hint : Integrable (fun x : X ↦ (∫⁻ y, u y ∂(κ x)).toReal) μ :=
      Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal hB (hle_x x))
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
      hm.aestronglyMeasurable, Measure.lintegral_bind κ.aemeasurable hu.aemeasurable]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_toReal (lt_of_le_of_lt (hle_x x) ENNReal.ofReal_lt_top).ne]
  have hp_bd : ∀ y : X, ENNReal.ofReal (g y) ≤ ENNReal.ofReal B := fun y ↦
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hg_bd y))
  have hn_bd : ∀ y : X, ENNReal.ofReal (-g y) ≤ ENNReal.ofReal B := fun y ↦
    ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hg_bd y))
  obtain ⟨hp_int, hp_eq⟩ :=
    h_part (u := fun y ↦ ENNReal.ofReal (g y)) (ENNReal.measurable_ofReal.comp hg_meas) hp_bd
  obtain ⟨hn_int, hn_eq⟩ :=
    h_part (u := fun y ↦ ENNReal.ofReal (-g y)) (ENNReal.measurable_ofReal.comp hg_meas.neg) hn_bd
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg_int_bind, hp_eq, hn_eq,
    ← integral_sub hp_int hn_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hg_int_x x)).symm


/-- Multi-objective Bellman value function `V_φ`, remaining-step potential `h_φ`, and one-step
Bellman operator `F` associated with a randomized stationary policy `φ` of an absorbing MDP `M`. -/
lemma exists_stationary_bellman
    {M : AbsorbingMDP X A d} (hM : IsAbsorbing M) (φ : StationaryPolicy M) :
    ∃ (B_rew : ℝ) (h_φ : X → ℝ≥0∞) (G : Set X) (K_good : Set (X × A))
      (V_φ : X → (Fin d → ℝ)) (F : X × A → (Fin d → ℝ)),
      0 < B_rew ∧
      (∀ (p : X × A) (k : Fin d), |M.reward p k| ≤ B_rew) ∧
      (∀ x : X, h_φ x = ∑' n : ℕ, absorbedStateKernelPow M φ n x Set.univ) ∧
      Measurable h_φ ∧
      MeasurableSet G ∧
      (∀ {x : X}, x ∈ G → h_φ x < ⊤) ∧
      MeasurableSet K_good ∧
      (∀ {p : X × A}, p ∈ K_good →
        p ∈ M.admissible ∧ p.1 ∈ G ∧
          (∫⁻ y, h_φ y ∂(M.transition.restrict M.measurableSet_absorbingSet.compl p)) < ⊤) ∧
      (∀ k : Fin d, Measurable (fun x ↦ V_φ x k)) ∧
      (∀ {x : X}, x ∉ G → ∀ k : Fin d, V_φ x k = 0) ∧
      (∀ (x : X) (k : Fin d),
        |V_φ x k| ≤ B_rew * G.indicator (fun y ↦ (h_φ y).toReal) x) ∧
      (∀ {μ : Measure X} [IsFiniteMeasure μ], (∫⁻ x, h_φ x ∂μ) < ⊤ →
        μ Gᶜ = 0 ∧
        (∀ k : Fin d, Integrable (fun x ↦ V_φ x k) μ) ∧
        ∀ k : Fin d, |∫ x, V_φ x k ∂μ| ≤ B_rew * (∫⁻ x, h_φ x ∂μ).toReal) ∧
      (∀ k : Fin d,
        (∫ x, V_φ x k ∂(M.initial.restrict M.absorbingSetᶜ)) =
          performanceVec hM φ.toPolicy k) ∧
      Measurable F ∧
      (∀ {p : X × A}, p ∈ K_good → ∀ k : Fin d,
        Integrable (fun y ↦ V_φ y k)
          (M.transition.restrict M.measurableSet_absorbingSet.compl p) ∧
        F p k = M.reward p k +
          ∫ y, V_φ y k ∂(M.transition.restrict M.measurableSet_absorbingSet.compl p)) ∧
      (∀ {x : X}, x ∈ G →
        φ.kernel x {a : A | (x, a) ∈ K_good} = 1 ∧
        Integrable (fun a : A ↦ F (x, a)) (φ.kernel x) ∧
        (∫ a : A, F (x, a) ∂(φ.kernel x)) = V_φ x) := by
  classical
  let _ : IsFiniteMeasure (occupancyMeasure M φ.toPolicy) :=
    isFiniteMeasure_occupancyMeasure hM φ.toPolicy
  obtain ⟨B_raw, hB_raw⟩ := M.bounded_reward
  let B_rew : ℝ := max B_raw 0 + 1
  have hB_pos : 0 < B_rew := by dsimp [B_rew]; positivity
  have hrew_abs : ∀ (p : X × A) (k : Fin d), |M.reward p k| ≤ B_rew := fun p k ↦ by
    rw [← Real.norm_eq_abs]
    have h1 : ‖M.reward p k‖ ≤ B_raw := (norm_le_pi_norm (M.reward p) k).trans (hB_raw p)
    have h2 : B_raw ≤ max B_raw 0 := le_max_left _ _
    exact h1.trans (h2.trans (by dsimp [B_rew]; linarith))
  -- Step 1: One-step stationary reward `r_φ`, expected remaining steps `h_φ`, and value `V_φ`.
  let r_φ : X → (Fin d → ℝ) := fun x k ↦ ∫ a, M.reward (x, a) k ∂(φ.kernel x)
  have hr_φ_meas : ∀ k : Fin d, Measurable (fun x ↦ r_φ x k) := fun k ↦ by
    have hrk_meas : Measurable (fun p : X × A ↦ M.reward p k) :=
      (measurable_pi_apply k).comp M.measurable_reward
    have heq : (fun x ↦ r_φ x k) = fun x ↦
        (∫⁻ a, ENNReal.ofReal (M.reward (x, a) k) ∂(φ.kernel x)).toReal -
          (∫⁻ a, ENNReal.ofReal (-M.reward (x, a) k) ∂(φ.kernel x)).toReal := by
      funext x
      have hint : Integrable (fun a ↦ M.reward (x, a) k) (φ.kernel x) :=
        Integrable.of_bound (hrk_meas.comp measurable_prodMk_left).aestronglyMeasurable B_rew
          (ae_of_all _ fun a ↦ by rw [Real.norm_eq_abs]; exact hrew_abs (x, a) k)
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
    rw [heq]
    exact (ENNReal.measurable_toReal.comp
      ((ENNReal.measurable_ofReal.comp hrk_meas).lintegral_kernel_prod_right')).sub
      (ENNReal.measurable_toReal.comp
        ((ENNReal.measurable_ofReal.comp hrk_meas.neg).lintegral_kernel_prod_right'))
  have hr_φ_abs : ∀ (x : X) (k : Fin d), |r_φ x k| ≤ B_rew := fun x k ↦ by
    dsimp [r_φ]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      (∫ a, ‖M.reward (x, a) k‖ ∂(φ.kernel x)) ≤ ∫ _a, B_rew ∂(φ.kernel x) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrable_const B_rew) (ae_of_all _ fun a ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs]
        exact hrew_abs (x, a) k
      _ = B_rew := by rw [integral_const, probReal_univ, one_smul]
  let h_φ : X → ℝ≥0∞ := fun x ↦ ∑' n : ℕ, absorbedStateKernelPow M φ n x Set.univ
  have hh_φ_meas : Measurable h_φ :=
    Measurable.tsum fun n ↦ (absorbedStateKernelPow M φ n).measurable_coe MeasurableSet.univ
  let G : Set X := {x : X | h_φ x < ⊤}
  have hG_meas : MeasurableSet G := measurableSet_Iio.preimage hh_φ_meas
  let stepVal : ℕ → X → (Fin d → ℝ) := fun n x k ↦
    ∫ y, r_φ y k ∂(absorbedStateKernelPow M φ n x)
  have hstepVal_meas : ∀ (n : ℕ) (k : Fin d), Measurable (fun x ↦ stepVal n x k) := fun n k ↦ by
    have heq : (fun x ↦ stepVal n x k) = fun x ↦
        (∫⁻ y, ENNReal.ofReal (r_φ y k) ∂(absorbedStateKernelPow M φ n x)).toReal -
          (∫⁻ y, ENNReal.ofReal (-r_φ y k) ∂(absorbedStateKernelPow M φ n x)).toReal := by
      funext x
      have hint : Integrable (fun y ↦ r_φ y k) (absorbedStateKernelPow M φ n x) :=
        Integrable.of_bound (hr_φ_meas k).aestronglyMeasurable B_rew
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hr_φ_abs y k)
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
    rw [heq]
    exact (ENNReal.measurable_toReal.comp
      ((ENNReal.measurable_ofReal.comp (hr_φ_meas k)).lintegral_kernel)).sub
      (ENNReal.measurable_toReal.comp
        ((ENNReal.measurable_ofReal.comp (hr_φ_meas k).neg).lintegral_kernel))
  have hstepVal_abs : ∀ (n : ℕ) (x : X) (k : Fin d),
      |stepVal n x k| ≤ B_rew * (absorbedStateKernelPow M φ n x Set.univ).toReal := fun n x k ↦ by
    dsimp [stepVal]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      (∫ y, ‖r_φ y k‖ ∂(absorbedStateKernelPow M φ n x))
        ≤ ∫ _y, B_rew ∂(absorbedStateKernelPow M φ n x) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const B_rew) (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs]
          exact hr_φ_abs y k
      _ = B_rew * (absorbedStateKernelPow M φ n x Set.univ).toReal := by
          rw [integral_const, Measure.real_def, smul_eq_mul, mul_comm]
  have hstepVal_summable : ∀ {x : X}, x ∈ G → ∀ k : Fin d,
      Summable (fun n : ℕ ↦ stepVal n x k) ∧
        Summable (fun n : ℕ ↦ B_rew * (absorbedStateKernelPow M φ n x Set.univ).toReal) ∧
        (∑' n : ℕ, (absorbedStateKernelPow M φ n x Set.univ).toReal) = (h_φ x).toReal := by
    intro x hxG k
    have hx_ne_top : h_φ x ≠ ⊤ := hxG.ne
    have hsum_enn : Summable (fun n : ℕ ↦ (absorbedStateKernelPow M φ n x Set.univ).toReal) :=
      ENNReal.summable_toReal hx_ne_top
    have htsum_eq : (∑' n : ℕ, (absorbedStateKernelPow M φ n x Set.univ).toReal) =
        (h_φ x).toReal := (ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top _ _).symm
    have hsum_B : Summable (fun n : ℕ ↦
        B_rew * (absorbedStateKernelPow M φ n x Set.univ).toReal) := hsum_enn.mul_left B_rew
    have hsum_step : Summable (fun n : ℕ ↦ stepVal n x k) :=
      Summable.of_norm_bounded hsum_B fun n ↦ by
        rw [Real.norm_eq_abs]
        exact hstepVal_abs n x k
    exact ⟨hsum_step, hsum_B, htsum_eq⟩
  let V_φ : X → (Fin d → ℝ) := fun x k ↦
    if x ∈ G then ∑' n : ℕ, stepVal n x k else 0
  have hV_φ_meas : ∀ k : Fin d, Measurable (fun x ↦ V_φ x k) := fun k ↦ by
    have heq : (fun x ↦ V_φ x k) =
        G.indicator (fun x ↦ ∑' n : ℕ, G.indicator (fun y ↦ stepVal n y k) x) := by
      funext x
      by_cases hx : x ∈ G <;> simp [V_φ, hx]
    rw [heq]
    refine (Measurable.indicator ?_ hG_meas)
    exact Measurable.tsum fun n ↦ (hstepVal_meas n k).indicator hG_meas
  have hV_φ_abs : ∀ (x : X) (k : Fin d),
      |V_φ x k| ≤ B_rew * (G.indicator (fun y ↦ (h_φ y).toReal) x) := fun x k ↦ by
    by_cases hx : x ∈ G
    · obtain ⟨hsum_s, hsum_B, htsum_eq⟩ := hstepVal_summable hx k
      simp only [V_φ, hx, ↓reduceIte, indicator_of_mem]
      rw [← Real.norm_eq_abs]
      calc
        ‖∑' n : ℕ, stepVal n x k‖ ≤ ∑' n : ℕ, ‖stepVal n x k‖ :=
          norm_tsum_le_tsum_norm hsum_s.norm
        _ ≤ ∑' n : ℕ, B_rew * (absorbedStateKernelPow M φ n x Set.univ).toReal :=
          hsum_s.norm.tsum_le_tsum (fun n ↦ by rw [Real.norm_eq_abs]; exact hstepVal_abs n x k)
            hsum_B
        _ = B_rew * ∑' n : ℕ, (absorbedStateKernelPow M φ n x Set.univ).toReal := tsum_mul_left
        _ = B_rew * (h_φ x).toReal := by rw [htsum_eq]
    · simp [V_φ, hx]
  -- Step 2: Switched-policy lintegral formula for `∫⁻ h_φ dμ_t` and initial value identity.
  have h_lintegral_G_bound : ∀ {μ : Measure X} [IsFiniteMeasure μ],
      (∫⁻ x, h_φ x ∂μ) < ⊤ →
      μ Gᶜ = 0 ∧
        (∀ k : Fin d, Integrable (fun x ↦ V_φ x k) μ) ∧
        ∀ k : Fin d, |∫ x, V_φ x k ∂μ| ≤ B_rew * (∫⁻ x, h_φ x ∂μ).toReal := by
    intro μ _ hlt_top
    have hae_lt : ∀ᵐ x ∂μ, h_φ x < ⊤ := ae_lt_top hh_φ_meas hlt_top.ne
    have hGc0 : μ Gᶜ = 0 := by
      rwa [Filter.Eventually, MeasureTheory.mem_ae_iff] at hae_lt
    have h_ind_int : Integrable (G.indicator fun y ↦ (h_φ y).toReal) μ := by
      have hm : Measurable (G.indicator fun y ↦ (h_φ y).toReal) :=
        (ENNReal.measurable_toReal.comp hh_φ_meas).indicator hG_meas
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlt_top
      by_cases hx : x ∈ G
      · simp only [hx, indicator_of_mem, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hx.ne]
        exact le_rfl
      · simp [hx]
    have hV_int : ∀ k : Fin d, Integrable (fun x ↦ V_φ x k) μ := fun k ↦
      Integrable.mono' (h_ind_int.const_mul B_rew) (hV_φ_meas k).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hV_φ_abs x k)
    refine ⟨hGc0, hV_int, fun k ↦ ?_⟩
    rw [← Real.norm_eq_abs]
    calc
      ‖∫ x, V_φ x k ∂μ‖ ≤ ∫ x, ‖V_φ x k‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, B_rew * G.indicator (fun y ↦ (h_φ y).toReal) x ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (h_ind_int.const_mul B_rew) (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs]
        exact hV_φ_abs x k
      _ = B_rew * ∫ x, G.indicator (fun y ↦ (h_φ y).toReal) x ∂μ := integral_const_mul _ _
      _ = B_rew * (∫⁻ x, h_φ x ∂μ).toReal := by
        congr 1
        rw [integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun x ↦ indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) x)
          h_ind_int.aestronglyMeasurable]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hae_lt] with x hx
        have hxG : x ∈ G := hx
        simp [hxG, ENNReal.ofReal_toReal hx.ne]
  -- Relate `performanceVec hM φ.toPolicy` to `∫ x in Δᶜ, V_φ x k ∂M.initial`.
  have hinit_V_eq_perf : ∀ k : Fin d,
      (∫ x, V_φ x k ∂(M.initial.restrict M.absorbingSetᶜ)) =
        performanceVec hM φ.toPolicy k := by
    intro k
    obtain ⟨α_φ, hα_φ0, hα_φ_succ, hα_φ_traj⟩ := stationary_restrict_map_eq_compProd M φ
    have hα_φ_fin : ∀ t : ℕ, IsFiniteMeasure (α_φ t) := by
      intro t
      induction t with
      | zero => rw [hα_φ0]; infer_instance
      | succ r _ => rw [hα_φ_succ r]; infer_instance
    have hα_φ_pow : ∀ t : ℕ, (absorbedStateKernelPow M φ t) ∘ₘ α_φ 0 = α_φ t := by
      intro t
      induction t with
      | zero => simp [absorbedStateKernelPow_zero]
      | succ r ihr =>
        let _ : IsFiniteMeasure (α_φ r) := hα_φ_fin r
        rw [absorbedStateKernelPow_succ, ← Measure.comp_assoc, ihr, absorbedStateKernel_bind,
          hα_φ_succ r]
    have hlint0 : (∫⁻ x, h_φ x ∂(α_φ 0)) =
        ∑' n : ℕ, strategicMeasure M φ.toPolicy {ω | (n : ℕ∞) < absorbingTime M ω} := by
      dsimp [h_φ]
      rw [lintegral_tsum fun n ↦
        ((absorbedStateKernelPow M φ n).measurable_coe MeasurableSet.univ).aemeasurable]
      refine tsum_congr fun n ↦ ?_
      have hbind_univ : (∫⁻ x, absorbedStateKernelPow M φ n x Set.univ ∂(α_φ 0)) =
          ((absorbedStateKernelPow M φ n) ∘ₘ α_φ 0) Set.univ :=
        (Measure.bind_apply MeasurableSet.univ (absorbedStateKernelPow M φ n).aemeasurable).symm
      rw [hbind_univ, hα_φ_pow n]
      have htr := congrArg (fun ξ : Measure (X × A) ↦ ξ Set.univ) (hα_φ_traj n)
      rw [Measure.map_apply (measurable_pi_apply n) MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, univ_inter,
        Measure.compProd_apply MeasurableSet.univ] at htr
      simpa using htr.symm
    let _ : IsFiniteMeasure (α_φ 0) := hα_φ_fin 0
    have hlint0_lt : (∫⁻ x, h_φ x ∂(α_φ 0)) < ⊤ := hlint0.trans_lt (hM φ.toPolicy)
    obtain ⟨hα0_Gc, _, _⟩ := h_lintegral_G_bound hlint0_lt
    have hae_G0 : ∀ᵐ x ∂(α_φ 0), x ∈ G := mem_ae_iff.mpr hα0_Gc
    have hint_tsum : (∫ x, V_φ x k ∂(α_φ 0)) = ∑' n : ℕ, ∫ x, stepVal n x k ∂(α_φ 0) := by
      have hcongr : (∫ x, V_φ x k ∂(α_φ 0)) =
          ∫ x, (∑' n : ℕ, G.indicator (fun y ↦ stepVal n y k) x) ∂(α_φ 0) := by
        refine integral_congr_ae ?_
        filter_upwards [hae_G0] with x hx
        simp [V_φ, hx]
      rw [hcongr, integral_tsum]
      · refine tsum_congr fun n ↦ integral_congr_ae ?_
        filter_upwards [hae_G0] with x hx
        simp [hx]
      · exact fun n ↦ ((hstepVal_meas n k).indicator hG_meas).aestronglyMeasurable
      · have hle_lint : (∑' n : ℕ, ∫⁻ x, ‖G.indicator (fun y ↦ stepVal n y k) x‖ₑ ∂(α_φ 0)) ≤
            ENNReal.ofReal B_rew * ∫⁻ x, h_φ x ∂(α_φ 0) := by
          rw [← lintegral_tsum fun n ↦
            ((hstepVal_meas n k).indicator hG_meas).aestronglyMeasurable.eNorm]
          rw [← lintegral_const_mul _ hh_φ_meas]
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ G
          · obtain ⟨_, hsum_B, htsum_eq⟩ := hstepVal_summable hx k
            calc
              (∑' n : ℕ, ‖G.indicator (fun y ↦ stepVal n y k) x‖ₑ)
                ≤ ∑' n : ℕ, ENNReal.ofReal
                    (B_rew * (absorbedStateKernelPow M φ n x Set.univ).toReal) := by
                  refine Summable.tsum_le_tsum (fun n ↦ ?_) CompleteLattice.summable
                    CompleteLattice.summable
                  simp only [hx, indicator_of_mem, Real.eNorm_eq_ofReal_abs]
                  exact ENNReal.ofReal_le_ofReal (hstepVal_abs n x k)
              _ = ENNReal.ofReal
                    (∑' n : ℕ, B_rew * (absorbedStateKernelPow M φ n x Set.univ).toReal) :=
                  (ENNReal.ofReal_tsum_of_nonneg
                    (fun _ ↦ mul_nonneg hB_pos.le ENNReal.toReal_nonneg) hsum_B).symm
              _ = ENNReal.ofReal B_rew * h_φ x := by
                  rw [tsum_mul_left, htsum_eq, ENNReal.ofReal_mul hB_pos.le,
                    ENNReal.ofReal_toReal hx.ne]
          · simp [hx]
        exact (lt_of_le_of_lt hle_lint (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlint0_lt)).ne
    have hstep_int_eq : ∀ n : ℕ,
        (∫ x, stepVal n x k ∂(α_φ 0)) = ∫ p, M.reward p k ∂(α_φ n ⊗ₘ φ.kernel) := by
      intro n
      let _ : IsFiniteMeasure (α_φ n) := hα_φ_fin n
      have hrk_meas : Measurable (fun p : X × A ↦ M.reward p k) :=
        (measurable_pi_apply k).comp M.measurable_reward
      have hrew_int_n : Integrable (fun p : X × A ↦ M.reward p k) (α_φ n ⊗ₘ φ.kernel) :=
        Integrable.of_bound hrk_meas.aestronglyMeasurable B_rew
          (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hrew_abs p k)
      have h1 : (∫ x, stepVal n x k ∂(α_φ 0)) = ∫ y, r_φ y k ∂(α_φ n) := by
        rw [← hα_φ_pow n]
        exact (integral_bind_of_bounded (α_φ 0) (absorbedStateKernelPow M φ n)
          (fun x ↦ absorbedStateKernelPow_apply_le_one M φ n x Set.univ)
          (hr_φ_meas k) hB_pos.le (fun y ↦ hr_φ_abs y k)).symm
      rw [h1, Measure.integral_compProd hrew_int_n]
    have hperf_sum : performanceVec hM φ.toPolicy k =
        ∑' n : ℕ, ∫ p, M.reward p k ∂(α_φ n ⊗ₘ φ.kernel) := by
      have hocc_sum : occupancyMeasure M φ.toPolicy =
          Measure.sum (fun n : ℕ ↦ α_φ n ⊗ₘ φ.kernel) := by
        rw [occupancyMeasure_def]
        congr 1
        ext n : 1
        exact hα_φ_traj n
      have hrk_meas : Measurable (fun p : X × A ↦ M.reward p k) :=
        (measurable_pi_apply k).comp M.measurable_reward
      have hrk_int : Integrable (fun p : X × A ↦ M.reward p k) (occupancyMeasure M φ.toPolicy) :=
        Integrable.of_bound hrk_meas.aestronglyMeasurable B_rew
          (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hrew_abs p k)
      have hnn : (0 : SignedMeasure (X × A)) ≤ (occupancyMeasure M φ.toPolicy).toSignedMeasure :=
        signedOccupancy_nonneg (hM := hM) ⟨φ.toPolicy, rfl⟩
      rw [performanceVec_eq_rewardLinearMap hM φ.toPolicy]
      change signedIntegral (occupancyMeasure M φ.toPolicy).toSignedMeasure
        (fun p ↦ M.reward p k) = _
      rw [signedIntegral_def, toSignedMeasure_posPart_eq_measure,
        jordan_negPart_eq_zero_of_nonneg hnn, integral_zero_measure, sub_zero]
      rw [hocc_sum] at hrk_int ⊢
      exact integral_sum_measure hrk_int
    rw [← hα_φ0, hint_tsum, hperf_sum]
    exact tsum_congr hstep_int_eq
  -- Step 3: Bellman operator `F` on `K_good` and Bellman equation for `φ` on `G`.
  let Q_abs : Kernel (X × A) X := M.transition.restrict M.measurableSet_absorbingSet.compl
  let W_φ : X × A → ℝ≥0∞ := fun p ↦ ∫⁻ y, h_φ y ∂(Q_abs p)
  have hW_φ_meas : Measurable W_φ := hh_φ_meas.lintegral_kernel
  let K_good : Set (X × A) := {p ∈ M.admissible | p.1 ∈ G ∧ W_φ p < ⊤}
  have hK_good_meas : MeasurableSet K_good :=
    M.measurableSet_admissible.inter
      ((hG_meas.preimage measurable_fst).inter (measurableSet_Iio.preimage hW_φ_meas))
  let F : X × A → (Fin d → ℝ) := fun p k ↦
    if p ∈ K_good then
      M.reward p k +
        ((∫⁻ y, ENNReal.ofReal (V_φ y k) ∂(Q_abs p)).toReal -
          (∫⁻ y, ENNReal.ofReal (-V_φ y k) ∂(Q_abs p)).toReal)
    else 0
  have hF_meas : Measurable F := by
    refine Measurable.of_eval fun k ↦ Measurable.ite hK_good_meas ?_ measurable_const
    have hrk : Measurable (fun p : X × A ↦ M.reward p k) :=
      (measurable_pi_apply k).comp M.measurable_reward
    exact hrk.add
      ((ENNReal.measurable_toReal.comp
        ((ENNReal.measurable_ofReal.comp (hV_φ_meas k)).lintegral_kernel)).sub
      (ENNReal.measurable_toReal.comp
        ((ENNReal.measurable_ofReal.comp (hV_φ_meas k).neg).lintegral_kernel)))
  have hF_eq_bellman : ∀ {p : X × A}, p ∈ K_good → ∀ k : Fin d,
      Integrable (fun y ↦ V_φ y k) (Q_abs p) ∧
      F p k = M.reward p k + ∫ y, V_φ y k ∂(Q_abs p) ∧
      |F p k| ≤ B_rew * (1 + (W_φ p).toReal) := by
    intro p hp k
    have hfin_Qp : IsFiniteMeasure (Q_abs p) := by
      dsimp [Q_abs]
      rw [Kernel.restrict_apply]
      infer_instance
    obtain ⟨_, hV_int_p, hV_bd_p⟩ := h_lintegral_G_bound hp.2.2
    have hF_val : F p k = M.reward p k + ∫ y, V_φ y k ∂(Q_abs p) := by
      simp only [F, hp, ↓reduceIte]
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hV_int_p k)]
    refine ⟨hV_int_p k, hF_val, ?_⟩
    rw [hF_val]
    calc
      |M.reward p k + ∫ y, V_φ y k ∂(Q_abs p)|
        ≤ |M.reward p k| + |∫ y, V_φ y k ∂(Q_abs p)| := abs_add_le _ _
      _ ≤ B_rew + B_rew * (W_φ p).toReal := add_le_add (hrew_abs p k) (hV_bd_p k)
      _ = B_rew * (1 + (W_φ p).toReal) := by ring
  have hh_φ_bellman : ∀ x : X, h_φ x = 1 + ∫⁻ a, W_φ (x, a) ∂(φ.kernel x) := by
    intro x
    have hsplit : h_φ x = absorbedStateKernelPow M φ 0 x Set.univ +
        ∑' n : ℕ, absorbedStateKernelPow M φ (n + 1) x Set.univ :=
      tsum_eq_zero_add' CompleteLattice.summable
    have h0 : absorbedStateKernelPow M φ 0 x Set.univ = 1 := by simp [absorbedStateKernelPow_zero]
    have htail_eq : (∑' n : ℕ, absorbedStateKernelPow M φ (n + 1) x Set.univ) =
        ∫⁻ y, h_φ y ∂(absorbedStateKernel M φ x) := by
      dsimp [h_φ]
      rw [lintegral_tsum fun n ↦
        ((absorbedStateKernelPow M φ n).measurable_coe MeasurableSet.univ).aemeasurable]
      refine tsum_congr fun n ↦ ?_
      have hcomm : absorbedStateKernelPow M φ (n + 1) =
          (absorbedStateKernelPow M φ n) ∘ₖ (absorbedStateKernel M φ) := by
        have hc := (absorbedStateKernelPow_comp M φ n 1).symm
        have h1 : absorbedStateKernelPow M φ 1 = absorbedStateKernel M φ := by
          simp [absorbedStateKernelPow_succ, absorbedStateKernelPow_zero]
        rwa [h1] at hc
      rw [hcomm, Kernel.comp_apply,
        Measure.bind_apply MeasurableSet.univ (absorbedStateKernelPow M φ n).aemeasurable]
    rw [hsplit, h0, htail_eq, lintegral_absorbedStateKernel M φ hh_φ_meas x]
    rfl
  have hbellman_φ : ∀ {x : X}, x ∈ G →
      φ.kernel x {a : A | (x, a) ∈ K_good} = 1 ∧
      Integrable (fun a : A ↦ F (x, a)) (φ.kernel x) ∧
      (∫ a : A, F (x, a) ∂(φ.kernel x)) = V_φ x := by
    intro x hxG
    have hlint_W_lt : (∫⁻ a, W_φ (x, a) ∂(φ.kernel x)) < ⊤ := by
      have hlt : 1 + ∫⁻ a, W_φ (x, a) ∂(φ.kernel x) < ⊤ := by rwa [← hh_φ_bellman x]
      exact lt_of_le_of_lt le_add_self hlt
    have hae_W_lt : ∀ᵐ a ∂(φ.kernel x), W_φ (x, a) < ⊤ :=
      ae_lt_top (hW_φ_meas.comp measurable_prodMk_left) hlint_W_lt.ne
    have hadm_ae : ∀ᵐ a ∂(φ.kernel x), (x, a) ∈ M.admissible := by
      rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
      exact (prob_compl_eq_zero_iff (M.measurableSet_admissibleAt x)).mpr (φ.admissible x)
    have hae_K_good : ∀ᵐ a ∂(φ.kernel x), (x, a) ∈ K_good := by
      filter_upwards [hadm_ae, hae_W_lt] with a ha_adm ha_W
      exact ⟨ha_adm, hxG, ha_W⟩
    have hK_good_1 : φ.kernel x {a : A | (x, a) ∈ K_good} = 1 := by
      have h0 : φ.kernel x {a : A | (x, a) ∈ K_good}ᶜ = 0 := by
        rwa [Filter.Eventually, MeasureTheory.mem_ae_iff] at hae_K_good
      exact (prob_compl_eq_zero_iff (hK_good_meas.preimage measurable_prodMk_left)).mp h0
    have hW_real_int : Integrable (fun a : A ↦
        if (x, a) ∈ K_good then (W_φ (x, a)).toReal else 0) (φ.kernel x) := by
      have hm : Measurable (fun a : A ↦
          if (x, a) ∈ K_good then (W_φ (x, a)).toReal else 0) :=
        Measurable.ite (hK_good_meas.preimage measurable_prodMk_left)
          (ENNReal.measurable_toReal.comp (hW_φ_meas.comp measurable_prodMk_left))
          measurable_const
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      refine lt_of_le_of_lt (lintegral_mono fun a ↦ ?_) hlint_W_lt
      by_cases ha : (x, a) ∈ K_good
      · simp only [ha, ↓reduceIte, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal ha.2.2.ne]
        exact le_rfl
      · simp [ha]
    have hF_coord_int : ∀ k : Fin d, Integrable (fun a : A ↦ F (x, a) k) (φ.kernel x) := fun k ↦ by
      have hdom_int : Integrable (fun a : A ↦
          B_rew * (1 + if (x, a) ∈ K_good then (W_φ (x, a)).toReal else 0)) (φ.kernel x) :=
        ((integrable_const (1 : ℝ)).add hW_real_int).const_mul B_rew
      refine Integrable.mono' hdom_int
        (((measurable_pi_apply k).comp hF_meas).comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ fun a ↦ ?_)
      rw [Real.norm_eq_abs]
      by_cases ha : (x, a) ∈ K_good
      · simp only [ha, ↓reduceIte]
        exact (hF_eq_bellman ha k).2.2
      · simp only [F, ha, ↓reduceIte, abs_zero, add_zero, mul_one]
        exact hB_pos.le
    have hsum_pi : ∀ I : Finset (Fin d),
        Integrable (fun a : A ↦ ∑ j ∈ I, F (x, a) j • Pi.single j (1 : ℝ)) (φ.kernel x) ∧
        (∫ a : A, (∑ j ∈ I, F (x, a) j • Pi.single j (1 : ℝ)) ∂(φ.kernel x)) =
          ∑ j ∈ I, (∫ a : A, F (x, a) j ∂(φ.kernel x)) • Pi.single j (1 : ℝ) := by
      intro I
      induction I using Finset.induction_on with
      | empty => simp
      | insert j I hj ih =>
        have hfn : (fun a : A ↦ ∑ m ∈ insert j I, F (x, a) m • Pi.single m (1 : ℝ)) =
            fun a : A ↦ F (x, a) j • Pi.single j (1 : ℝ) +
              ∑ m ∈ I, F (x, a) m • Pi.single m (1 : ℝ) := by
          funext a
          exact Finset.sum_insert hj
        have hj_int : Integrable (fun a : A ↦ F (x, a) j • Pi.single j (1 : ℝ)) (φ.kernel x) :=
          (hF_coord_int j).smul_const (Pi.single j (1 : ℝ) : Fin d → ℝ)
        rw [hfn]
        refine ⟨hj_int.add ih.1, ?_⟩
        rw [integral_add hj_int ih.1, integral_smul_const, ih.2, Finset.sum_insert hj]
    have hF_sum_eq : (fun a : A ↦ F (x, a)) =
        fun a : A ↦ ∑ j : Fin d, F (x, a) j • Pi.single j (1 : ℝ) := by
      funext a
      ext j
      simp [Pi.single_apply]
    have hF_int : Integrable (fun a : A ↦ F (x, a)) (φ.kernel x) := by
      rw [hF_sum_eq]
      exact (hsum_pi Finset.univ).1
    refine ⟨hK_good_1, hF_int, ?_⟩
    ext k
    have hint_eval : (∫ a : A, F (x, a) ∂(φ.kernel x)) k =
        ∫ a : A, F (x, a) k ∂(φ.kernel x) := by
      rw [hF_sum_eq, (hsum_pi Finset.univ).2]
      simp [Pi.single_apply]
    rw [hint_eval]
    -- Show `∫ a, F (x, a) k ∂(φ.kernel x) = r_φ x k + ∫ y, V_φ y k ∂(absorbedStateKernel M φ x)`.
    have hlint_abs_lt : (∫⁻ y, h_φ y ∂(absorbedStateKernel M φ x)) < ⊤ := by
      rw [lintegral_absorbedStateKernel M φ hh_φ_meas x]
      exact hlint_W_lt
    let _ : IsFiniteMeasure (absorbedStateKernel M φ x) := by
      have h1 : absorbedStateKernelPow M φ 1 x Set.univ ≤ 1 :=
        absorbedStateKernelPow_apply_le_one M φ 1 x Set.univ
      simp only [absorbedStateKernelPow_succ, absorbedStateKernelPow_zero, Kernel.comp_id] at h1
      exact ⟨lt_of_le_of_lt h1 ENNReal.one_lt_top⟩
    obtain ⟨habs_Gc, hV_int_abs, _⟩ := h_lintegral_G_bound hlint_abs_lt
    have h_fub : (∫ a : A, F (x, a) k ∂(φ.kernel x)) =
        r_φ x k + ∫ y, V_φ y k ∂(absorbedStateKernel M φ x) := by
      have hcongr_F : (∫ a : A, F (x, a) k ∂(φ.kernel x)) =
          ∫ a : A, (M.reward (x, a) k +
            if (x, a) ∈ K_good then ∫ y, V_φ y k ∂(Q_abs (x, a)) else 0) ∂(φ.kernel x) := by
        refine integral_congr_ae ?_
        filter_upwards [hae_K_good] with a ha
        simp [(hF_eq_bellman ha k).2.1, ha]
      have hrk_int_x : Integrable (fun a : A ↦ M.reward (x, a) k) (φ.kernel x) :=
        Integrable.of_bound
          (((measurable_pi_apply k).comp M.measurable_reward).comp
            measurable_prodMk_left).aestronglyMeasurable
          B_rew (ae_of_all _ fun a ↦ by rw [Real.norm_eq_abs]; exact hrew_abs (x, a) k)
      have htail_int_x : Integrable (fun a : A ↦
          if (x, a) ∈ K_good then ∫ y, V_φ y k ∂(Q_abs (x, a)) else 0) (φ.kernel x) := by
        have hdom_int : Integrable (fun a : A ↦
            B_rew * (if (x, a) ∈ K_good then (W_φ (x, a)).toReal else 0)) (φ.kernel x) :=
          hW_real_int.const_mul B_rew
        have hm_t : Measurable (fun a : A ↦
            if (x, a) ∈ K_good then ∫ y, V_φ y k ∂(Q_abs (x, a)) else 0) := by
          have heq_t : (fun a : A ↦
              if (x, a) ∈ K_good then ∫ y, V_φ y k ∂(Q_abs (x, a)) else 0) =
              fun a : A ↦ if (x, a) ∈ K_good then F (x, a) k - M.reward (x, a) k else 0 := by
            funext a
            by_cases ha : (x, a) ∈ K_good
            · simp [ha, (hF_eq_bellman ha k).2.1]
            · simp [ha]
          rw [heq_t]
          exact Measurable.ite (hK_good_meas.preimage measurable_prodMk_left)
            ((((measurable_pi_apply k).comp hF_meas).comp measurable_prodMk_left).sub
              (((measurable_pi_apply k).comp M.measurable_reward).comp measurable_prodMk_left))
            measurable_const
        refine Integrable.mono' hdom_int hm_t.aestronglyMeasurable (ae_of_all _ fun a ↦ ?_)
        rw [Real.norm_eq_abs]
        by_cases ha : (x, a) ∈ K_good
        · simp only [ha, ↓reduceIte]
          exact (h_lintegral_G_bound ha.2.2).2.2 k
        · simp [ha]
      rw [hcongr_F, integral_add hrk_int_x htail_int_x]
      congr 1
      -- Identify the second integral via positive and negative parts!
      let u_pos : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (V_φ y k)
      let u_neg : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (-V_φ y k)
      have hu_pos_meas : Measurable u_pos := ENNReal.measurable_ofReal.comp (hV_φ_meas k)
      have hu_neg_meas : Measurable u_neg := ENNReal.measurable_ofReal.comp (hV_φ_meas k).neg
      have hu_le : ∀ y : X, u_pos y ≤ ENNReal.ofReal B_rew * h_φ y ∧
          u_neg y ≤ ENNReal.ofReal B_rew * h_φ y := fun y ↦ by
        by_cases hy : y ∈ G
        · have habs := hV_φ_abs y k
          simp only [hy, indicator_of_mem] at habs
          have h1 : V_φ y k ≤ B_rew * (h_φ y).toReal := (le_abs_self _).trans habs
          have h2 : -V_φ y k ≤ B_rew * (h_φ y).toReal := (neg_le_abs _).trans habs
          have hrhs : ENNReal.ofReal (B_rew * (h_φ y).toReal) =
              ENNReal.ofReal B_rew * h_φ y := by
            rw [ENNReal.ofReal_mul hB_pos.le, ENNReal.ofReal_toReal hy.ne]
          exact ⟨hrhs ▸ ENNReal.ofReal_le_ofReal h1, hrhs ▸ ENNReal.ofReal_le_ofReal h2⟩
        · simp [u_pos, u_neg, V_φ, hy]
      have hpos_lt : (∫⁻ y, u_pos y ∂(absorbedStateKernel M φ x)) < ⊤ :=
        lt_of_le_of_lt
          ((lintegral_mono fun y ↦ (hu_le y).1).trans_eq (lintegral_const_mul _ hh_φ_meas))
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlint_abs_lt)
      have hneg_lt : (∫⁻ y, u_neg y ∂(absorbedStateKernel M φ x)) < ⊤ :=
        lt_of_le_of_lt
          ((lintegral_mono fun y ↦ (hu_le y).2).trans_eq (lintegral_const_mul _ hh_φ_meas))
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlint_abs_lt)
      have hpos_int_a : Integrable (fun a : A ↦
          if (x, a) ∈ K_good then (∫⁻ y, u_pos y ∂(Q_abs (x, a))).toReal else 0) (φ.kernel x) := by
        have hm : Measurable (fun a : A ↦
            if (x, a) ∈ K_good then (∫⁻ y, u_pos y ∂(Q_abs (x, a))).toReal else 0) :=
          Measurable.ite (hK_good_meas.preimage measurable_prodMk_left)
            (ENNReal.measurable_toReal.comp
              ((hu_pos_meas.lintegral_kernel (κ := Q_abs)).comp measurable_prodMk_left))
            measurable_const
        refine ⟨hm.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_def]
        have hlt_b : (∫⁻ a, ENNReal.ofReal B_rew * W_φ (x, a) ∂(φ.kernel x)) < ⊤ := by
          rw [lintegral_const_mul _ (f := fun a ↦ W_φ (x, a))
            (hW_φ_meas.comp measurable_prodMk_left)]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlint_W_lt
        refine lt_of_le_of_lt (lintegral_mono fun a ↦ ?_) hlt_b
        by_cases ha : (x, a) ∈ K_good
        · have hle_p : (∫⁻ y, u_pos y ∂(Q_abs (x, a))) ≤ ENNReal.ofReal B_rew * W_φ (x, a) :=
            (lintegral_mono fun y ↦ (hu_le y).1).trans_eq (lintegral_const_mul _ hh_φ_meas)
          have hfin_p : (∫⁻ y, u_pos y ∂(Q_abs (x, a))) < ⊤ :=
            lt_of_le_of_lt hle_p (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha.2.2)
          simp only [ha, ↓reduceIte, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hfin_p.ne]
          exact hle_p
        · simp [ha]
      have hneg_int_a : Integrable (fun a : A ↦
          if (x, a) ∈ K_good then (∫⁻ y, u_neg y ∂(Q_abs (x, a))).toReal else 0) (φ.kernel x) := by
        have hm : Measurable (fun a : A ↦
            if (x, a) ∈ K_good then (∫⁻ y, u_neg y ∂(Q_abs (x, a))).toReal else 0) :=
          Measurable.ite (hK_good_meas.preimage measurable_prodMk_left)
            (ENNReal.measurable_toReal.comp
              ((hu_neg_meas.lintegral_kernel (κ := Q_abs)).comp measurable_prodMk_left))
            measurable_const
        refine ⟨hm.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_def]
        have hlt_b : (∫⁻ a, ENNReal.ofReal B_rew * W_φ (x, a) ∂(φ.kernel x)) < ⊤ := by
          rw [lintegral_const_mul _ (f := fun a ↦ W_φ (x, a))
            (hW_φ_meas.comp measurable_prodMk_left)]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlint_W_lt
        refine lt_of_le_of_lt (lintegral_mono fun a ↦ ?_) hlt_b
        by_cases ha : (x, a) ∈ K_good
        · have hle_p : (∫⁻ y, u_neg y ∂(Q_abs (x, a))) ≤ ENNReal.ofReal B_rew * W_φ (x, a) :=
            (lintegral_mono fun y ↦ (hu_le y).2).trans_eq (lintegral_const_mul _ hh_φ_meas)
          have hfin_p : (∫⁻ y, u_neg y ∂(Q_abs (x, a))) < ⊤ :=
            lt_of_le_of_lt hle_p (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha.2.2)
          simp only [ha, ↓reduceIte, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hfin_p.ne]
          exact hle_p
        · simp [ha]
      have hsplit_pn : (fun a : A ↦
          if (x, a) ∈ K_good then ∫ y, V_φ y k ∂(Q_abs (x, a)) else 0) =
          fun a : A ↦
            (if (x, a) ∈ K_good then (∫⁻ y, u_pos y ∂(Q_abs (x, a))).toReal else 0) -
            (if (x, a) ∈ K_good then (∫⁻ y, u_neg y ∂(Q_abs (x, a))).toReal else 0) := by
        funext a
        by_cases ha : (x, a) ∈ K_good
        · simp only [ha, ↓reduceIte]
          exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hF_eq_bellman ha k).1
        · simp [ha]
      have hcalc_pn : ∀ {u : X → ℝ≥0∞} (hu_m : Measurable u),
          (∀ y : X, u y ≤ ENNReal.ofReal B_rew * h_φ y) →
          Integrable (fun a : A ↦
            if (x, a) ∈ K_good then (∫⁻ y, u y ∂(Q_abs (x, a))).toReal else 0) (φ.kernel x) →
          (∫ a : A, (if (x, a) ∈ K_good then (∫⁻ y, u y ∂(Q_abs (x, a))).toReal else 0)
            ∂(φ.kernel x)) = (∫⁻ y, u y ∂(absorbedStateKernel M φ x)).toReal := by
        intro u hu_m hu_bd hu_int_a
        have hnn_a : (0 : A → ℝ) ≤ᵐ[φ.kernel x]
            (fun a : A ↦ if (x, a) ∈ K_good then (∫⁻ y, u y ∂(Q_abs (x, a))).toReal else 0) :=
          ae_of_all _ fun a ↦ by
            dsimp only [Pi.zero_apply]
            split_ifs
            · exact ENNReal.toReal_nonneg
            · exact le_rfl
        rw [integral_eq_lintegral_of_nonneg_ae hnn_a hu_int_a.aestronglyMeasurable]
        congr 1
        rw [lintegral_absorbedStateKernel M φ hu_m x]
        refine lintegral_congr_ae ?_
        filter_upwards [hae_K_good] with a ha
        have hfin_u : (∫⁻ y, u y ∂(Q_abs (x, a))) < ⊤ :=
          lt_of_le_of_lt
            ((lintegral_mono hu_bd).trans_eq (lintegral_const_mul _ hh_φ_meas))
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha.2.2)
        simp only [ha, ↓reduceIte, ENNReal.ofReal_toReal hfin_u.ne]
        simp [Q_abs, Kernel.restrict_apply]
      rw [hsplit_pn, integral_sub hpos_int_a hneg_int_a,
        hcalc_pn hu_pos_meas (fun y ↦ (hu_le y).1) hpos_int_a,
        hcalc_pn hu_neg_meas (fun y ↦ (hu_le y).2) hneg_int_a,
        ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hV_int_abs k)]
    -- Now show `r_φ x k + ∫ y, V_φ y k ∂(absorbedStateKernel M φ x) = V_φ x k`.
    have hae_G_abs : ∀ᵐ y ∂(absorbedStateKernel M φ x), y ∈ G :=
      mem_ae_iff.mpr habs_Gc
    have hint_abs_tsum : (∫ y, V_φ y k ∂(absorbedStateKernel M φ x)) =
        ∑' n : ℕ, stepVal (n + 1) x k := by
      have hcongr_v : (∫ y, V_φ y k ∂(absorbedStateKernel M φ x)) =
          ∫ y, (∑' n : ℕ, G.indicator (fun z ↦ stepVal n z k) y) ∂(absorbedStateKernel M φ x) := by
        refine integral_congr_ae ?_
        filter_upwards [hae_G_abs] with y hy
        simp [V_φ, hy]
      rw [hcongr_v, integral_tsum]
      · refine tsum_congr fun n ↦ ?_
        have hrm_ind : (∫ y, G.indicator (fun z ↦ stepVal n z k) y ∂(absorbedStateKernel M φ x)) =
            ∫ y, stepVal n y k ∂(absorbedStateKernel M φ x) := by
          refine integral_congr_ae ?_
          filter_upwards [hae_G_abs] with y hy
          simp [hy]
        rw [hrm_ind]
        have hcomm : absorbedStateKernelPow M φ (n + 1) =
            (absorbedStateKernelPow M φ n) ∘ₖ (absorbedStateKernel M φ) := by
          have hc := (absorbedStateKernelPow_comp M φ n 1).symm
          have h1 : absorbedStateKernelPow M φ 1 = absorbedStateKernel M φ := by
            simp [absorbedStateKernelPow_succ, absorbedStateKernelPow_zero]
          rwa [h1] at hc
        dsimp [stepVal]
        rw [hcomm, Kernel.comp_apply]
        exact (integral_bind_of_bounded (absorbedStateKernel M φ x) (absorbedStateKernelPow M φ n)
          (fun y ↦ absorbedStateKernelPow_apply_le_one M φ n y Set.univ)
          (hr_φ_meas k) hB_pos.le (fun z ↦ hr_φ_abs z k)).symm
      · exact fun n ↦ ((hstepVal_meas n k).indicator hG_meas).aestronglyMeasurable
      · have hle_l : (∑' n : ℕ, ∫⁻ y, ‖G.indicator (fun z ↦ stepVal n z k) y‖ₑ
            ∂(absorbedStateKernel M φ x)) ≤
            ENNReal.ofReal B_rew * ∫⁻ y, h_φ y ∂(absorbedStateKernel M φ x) := by
          rw [← lintegral_tsum fun n ↦
            ((hstepVal_meas n k).indicator hG_meas).aestronglyMeasurable.eNorm,
            ← lintegral_const_mul _ hh_φ_meas]
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ G
          · obtain ⟨_, hsum_B, htsum_eq⟩ := hstepVal_summable hy k
            calc
              (∑' n : ℕ, ‖G.indicator (fun z ↦ stepVal n z k) y‖ₑ)
                ≤ ∑' n : ℕ, ENNReal.ofReal
                    (B_rew * (absorbedStateKernelPow M φ n y Set.univ).toReal) := by
                  refine Summable.tsum_le_tsum (fun n ↦ ?_) CompleteLattice.summable
                    CompleteLattice.summable
                  simp only [hy, indicator_of_mem, Real.eNorm_eq_ofReal_abs]
                  exact ENNReal.ofReal_le_ofReal (hstepVal_abs n y k)
              _ = ENNReal.ofReal
                    (∑' n : ℕ, B_rew * (absorbedStateKernelPow M φ n y Set.univ).toReal) :=
                  (ENNReal.ofReal_tsum_of_nonneg
                    (fun _ ↦ mul_nonneg hB_pos.le ENNReal.toReal_nonneg) hsum_B).symm
              _ = ENNReal.ofReal B_rew * h_φ y := by
                  rw [tsum_mul_left, htsum_eq, ENNReal.ofReal_mul hB_pos.le,
                    ENNReal.ofReal_toReal hy.ne]
          · simp [hy]
        exact (lt_of_le_of_lt hle_l (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlint_abs_lt)).ne
    have hstep0 : stepVal 0 x k = r_φ x k := by
      dsimp [stepVal]
      rw [absorbedStateKernelPow_zero, Kernel.id_apply]
      have hint_d : Integrable (fun y ↦ r_φ y k) (Measure.dirac x) :=
        Integrable.of_bound (hr_φ_meas k).aestronglyMeasurable B_rew
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hr_φ_abs y k)
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint_d,
        lintegral_dirac' x (f := fun a ↦ ENNReal.ofReal (r_φ a k))
          (ENNReal.measurable_ofReal.comp (hr_φ_meas k)),
        lintegral_dirac' x (f := fun a ↦ ENNReal.ofReal (-r_φ a k))
          (ENNReal.measurable_ofReal.comp (hr_φ_meas k).neg)]
      rcases le_total 0 (r_φ x k) with hge | hle
      · have hneg : -r_φ x k ≤ 0 := by linarith
        rw [ENNReal.toReal_ofReal hge, ENNReal.ofReal_eq_zero.mpr hneg, ENNReal.toReal_zero,
          sub_zero]
      · have hpos : 0 ≤ -r_φ x k := by linarith
        rw [ENNReal.ofReal_eq_zero.mpr hle, ENNReal.toReal_zero, ENNReal.toReal_ofReal hpos,
          zero_sub, neg_neg]
    obtain ⟨hsum_s, _, _⟩ := hstepVal_summable hxG k
    have htsum_split : V_φ x k = stepVal 0 x k + ∑' n : ℕ, stepVal (n + 1) x k := by
      simp only [V_φ, hxG, ↓reduceIte]
      exact hsum_s.tsum_eq_zero_add
    rw [h_fub, hint_abs_tsum, ← hstep0, ← htsum_split]
  refine ⟨B_rew, h_φ, G, K_good, V_φ, F, hB_pos, hrew_abs, fun _ ↦ rfl, hh_φ_meas, hG_meas,
    fun hx ↦ hx, hK_good_meas, fun hp ↦ hp, hV_φ_meas,
    fun hx k ↦ by simp [V_φ, hx], hV_φ_abs, fun hlt ↦ h_lintegral_G_bound hlt,
    hinit_V_eq_perf, hF_meas,
    fun hp k ↦ ⟨(hF_eq_bellman hp k).1, (hF_eq_bellman hp k).2.1⟩,
    fun hx ↦ hbellman_φ hx⟩

end StationaryBellmanSystem

end Papers.arxiv_2512_17511
