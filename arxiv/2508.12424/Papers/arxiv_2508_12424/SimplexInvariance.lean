module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nolbert Morales and Edward A. Turner, "Generalized Quasispecies Model with Time Delays and Periodic
Fluctuations in Replication", arXiv:2508.12424 (arXiv:2508.12424v1),
https://arxiv.org/abs/2508.12424. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_12424/README.md. -/

public import Papers.arxiv_2508_12424.Model

import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Forward Simplex Invariance for Locally Lipschitz Rates

Formalization of the locally Lipschitz forward simplex invariance theory in Section 2
(`\label{sec:model}`) of Nolbert Morales and Edward A. Turner, *Generalized Quasispecies Model with
Time Delays and Periodic Fluctuations in Replication* (`arXiv:2508.12424v1`):

- Forward invariance of the canonical standard probability simplex
  `Set.range fun s : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑s.weights` for unclamped locally
  Lipschitz nonlinearities `ψ` (`stdSimplex_invariant_of_locallyLipschitz`, `\label{vari_inva}`),
  its specialization to periodic delays via `maxDelay`
  (`stdSimplex_invariant_of_periodic_locallyLipschitz`), and the linear and logistic corollaries
  (`stdSimplex_invariant_linear`, `stdSimplex_invariant_logistic`).

Periodic positive solution invariance (`\label{SolPe}`), concrete witnesses, and counterexamples
for unrestricted initial history are separated into
`Papers.arxiv_2508_12424.PeriodicSimplexWitnesses`.
-/

public section

namespace Papers.arxiv_2508_12424

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Forward simplex invariance for locally Lipschitz nonlinearities -/

private lemma rowStochastic_le_one {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M ∈ Matrix.rowStochastic ℝ m) (i j : m) : M i j ≤ 1 :=
  (Finset.single_le_sum (f := fun k ↦ M i k) (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hM)
    (Finset.mem_univ j)).trans_eq (Matrix.sum_row_of_mem_rowStochastic hM i)

private lemma lower_bound_psi_on_Ioo {ψ : ℝ → ℝ} {δ L S u : ℝ} (hL : 0 ≤ L)
    (hpsi_nonneg : ∀ v ∈ Icc 0 1, 0 ≤ ψ v)
    (hpsi_left : ∀ v ∈ Ioo (-δ) 0, -(L * (-v)) ≤ ψ v)
    (hpsi_right : ∀ v ∈ Ioo 1 (1 + δ), -(L * (v - 1)) ≤ ψ v)
    (hu : u ∈ Ioo (-δ) (1 + δ)) (hS : 0 ≤ S) (hleft : -u ≤ S) (hright : u - 1 ≤ S) :
    -(L * S) ≤ ψ u := by
  rcases lt_or_ge u 0 with hu0 | hu0
  · exact (neg_le_neg (mul_le_mul_of_nonneg_left hleft hL)).trans (hpsi_left u ⟨hu.1, hu0⟩)
  · rcases le_or_gt u 1 with hu1 | hu1
    · exact (neg_nonpos.mpr (mul_nonneg hL hS)).trans (hpsi_nonneg u ⟨hu0, hu1⟩)
    · exact (neg_le_neg (mul_le_mul_of_nonneg_left hright hL)).trans (hpsi_right u ⟨hu1, hu.2⟩)

private lemma continuousOn_outflowPhi_of_mem_Ioo {n : ℕ} {f τ : Fin (n + 1) → ℝ → ℝ}
    {ψ : ℝ → ℝ} {x : Fin (n + 1) → ℝ → ℝ} {a b c δ : ℝ}
    (hf : ∀ j, ContinuousOn (f j) (Icc a b)) (hτ : ∀ j, ContinuousOn (τ j) (Icc a b))
    (hx : ∀ j, ContinuousOn (x j) (Icc c b)) (hψ : ContinuousOn ψ (Ioo (-δ) (1 + δ)))
    (hmap : ∀ j, ∀ s ∈ Icc a b, s - τ j s ∈ Icc c b)
    (hIoo : ∀ j, ∀ r ∈ Icc c b, x j r ∈ Ioo (-δ) (1 + δ)) :
    ContinuousOn (outflowPhi n f τ ψ x) (Icc a b) := by
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ (hf j).mul ?_
  refine hψ.comp ((hx j).comp (continuousOn_id.sub (hτ j)) (hmap j)) ?_
  intro s hs
  exact hIoo j _ (hmap j s hs)

private lemma integratingFactor_Icc_spec {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    ∃ E : ℝ → ℝ, E a = 1 ∧ Continuous E ∧ (∀ s, 0 < E s) ∧
      ∀ s ∈ Icc a b, HasDerivWithinAt E (g s * E s) (Icc a b) s := by
  let g' : ℝ → ℝ := fun r ↦ g (projIcc a b hab r)
  have hg' : Continuous g' :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  let E : ℝ → ℝ := fun s ↦ Real.exp (∫ r in a..s, g' r)
  refine ⟨E, by simp [E], Real.continuous_exp.comp
    (intervalIntegral.continuous_primitive (fun u v ↦ hg'.intervalIntegrable u v) a),
    fun _ ↦ Real.exp_pos _, fun s hs ↦ ?_⟩
  refine ((hg'.integral_hasStrictDerivAt a s).hasDerivAt.exp.hasDerivWithinAt
    (s := Icc a b)).congr_deriv ?_
  simp only [E, g', projIcc_of_mem hab hs, mul_comm]

private lemma delayed_psi_lower_bound_on_step {n : ℕ}
    {τ : Fin (n + 1) → ℝ → ℝ} {ψ : ℝ → ℝ} {x : Fin (n + 1) → ℝ → ℝ}
    {t₀ γ δ L tStar η η' MS : ℝ}
    (hL : 0 ≤ L) (ht₀_tStar : t₀ ≤ tStar) (hη'_le : η' ≤ η) (hMS_nn : 0 ≤ MS)
    (htau_bounds : ∀ t ∈ Ici t₀, ∀ j, 0 ≤ τ j t ∧ τ j t ≤ γ)
    (hpsi_nonneg : ∀ u ∈ Icc 0 1, 0 ≤ ψ u)
    (hpsi_left : ∀ u ∈ Ioo (-δ) 0, -(L * (-u)) ≤ ψ u)
    (hpsi_right : ∀ u ∈ Ioo 1 (1 + δ), -(L * (u - 1)) ≤ ψ u)
    (hx_hist : ∀ s ∈ Icc (t₀ - γ) t₀, ∀ i, x i s ∈ Icc 0 1)
    (htStar_mem : ∀ s ∈ Icc t₀ tStar, ∀ i, x i s ∈ Icc 0 1)
    (h_Ioo : ∀ j, ∀ s ∈ Icc (t₀ - γ) (tStar + η), x j s ∈ Ioo (-δ) (1 + δ))
    (hsum_eq : ∀ s ∈ Icc t₀ (tStar + η), ∑ i, x i s = 1)
    (hS_bound : ∀ r ∈ Icc tStar (tStar + η'), ∑ i, max 0 (-x i r) ≤ MS) :
    ∀ s ∈ Icc tStar (tStar + η'), ∀ j, -(L * MS) ≤ ψ (x j (s - τ j s)) := by
  intro s hs j
  have hs_ici : s ∈ Ici t₀ := by simp only [mem_Ici]; linarith [hs.1]
  have hτs := htau_bounds s hs_ici j
  have hr_in : s - τ j s ∈ Icc (t₀ - γ) (tStar + η) :=
    ⟨by linarith [hs.1, hτs.2], by linarith [hs.2, hτs.1]⟩
  rcases le_or_gt (s - τ j s) tStar with hle | hgt
  · have hur : x j (s - τ j s) ∈ Icc 0 1 := by
      rcases le_or_gt (s - τ j s) t₀ with hle₀ | hgt₀
      · exact hx_hist _ ⟨hr_in.1, hle₀⟩ j
      · exact htStar_mem _ ⟨hgt₀.le, hle⟩ j
    exact (neg_nonpos.mpr (mul_nonneg hL hMS_nn)).trans (hpsi_nonneg _ hur)
  · let r' : ℝ := s - τ j s
    have hr'_mem : r' ∈ Icc tStar (tStar + η') := ⟨hgt.le, by linarith [hs.2, hτs.1]⟩
    have hSr : ∑ i, max 0 (-x i r') ≤ MS := hS_bound r' hr'_mem
    have hleft : -(x j r') ≤ MS :=
      (le_max_right 0 (-x j r')).trans
        ((Finset.single_le_sum (fun i _ ↦ le_max_left (0 : ℝ) (-x i r'))
          (Finset.mem_univ j)).trans hSr)
    have hsum_r' : ∑ i, x i r' = 1 :=
      hsum_eq r' ⟨by linarith [hr'_mem.1], by linarith [hr'_mem.2]⟩
    have hright : x j r' - 1 ≤ MS := by
      have hid : x j r' - 1 = ∑ i ∈ Finset.univ.erase j, (-x i r') := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ x i r') (Finset.mem_univ j)
        rw [hsum_r'] at hsplit
        simp only [Finset.sum_neg_distrib]
        linarith
      rw [hid]
      refine (Finset.sum_le_sum fun i _ ↦ le_max_right (0 : ℝ) (-x i r')).trans ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
        fun _ _ _ ↦ le_max_left _ _).trans hSr
    exact lower_bound_psi_on_Ioo hL hpsi_nonneg hpsi_left hpsi_right (h_Ioo j r' hr_in) hMS_nn
      hleft hright

private lemma neg_coord_le_on_small_step {n : ℕ}
    {f τ : Fin (n + 1) → ℝ → ℝ} {Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {ψ : ℝ → ℝ} {x : Fin (n + 1) → ℝ → ℝ} {E : ℝ → ℝ}
    {t₀ γ L tStar η η' mE ME Mf MS : ℝ}
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (ht₀_tStar : t₀ ≤ tStar) (hη'_pos : 0 < η') (hη'_le : η' ≤ η)
    (hmE_pos : 0 < mE) (hMf_nn : 0 ≤ Mf) (hMS_nn : 0 ≤ MS)
    (hf_nn : ∀ t ∈ Ici t₀, ∀ j, 0 ≤ f j t)
    (hQ : ∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin (n + 1)))
    (hx_cont : ∀ i, ContinuousOn (x i) (Ici (t₀ - γ)))
    (hx_sol : IsQuasispeciesSolOn n f τ Q ψ x (Ici t₀))
    (htStar_mem : ∀ s ∈ Icc t₀ tStar, ∀ i, x i s ∈ Icc 0 1)
    (hE_cont : Continuous E) (hE_pos : ∀ s, 0 < E s)
    (hE_deriv : ∀ s ∈ Icc tStar (tStar + η),
      HasDerivWithinAt E (outflowPhi n f τ ψ x s * E s) (Icc tStar (tStar + η)) s)
    (hE_min : ∀ s ∈ Icc tStar (tStar + η), mE ≤ E s)
    (hE_max : ∀ s ∈ Icc tStar (tStar + η), E s ≤ ME)
    (hf_max : ∀ s ∈ Icc tStar (tStar + η), ∑ j, f j s ≤ Mf)
    (hpsi_lb : ∀ s ∈ Icc tStar (tStar + η'), ∀ j, -(L * MS) ≤ ψ (x j (s - τ j s))) :
    ∀ t ∈ Icc tStar (tStar + η'), ∀ i, -x i t ≤ (ME * Mf * L * MS * η') / mE := by
  intro t ht i
  let C : ℝ := ME * Mf * L * MS
  have hC_nn : 0 ≤ C := by
    have hME_nn : 0 ≤ ME :=
      (hE_pos tStar).le.trans (hE_max tStar (left_mem_Icc.mpr (by linarith)))
    exact mul_nonneg (mul_nonneg (mul_nonneg hME_nn hMf_nn) hL) hMS_nn
  have h_sub_Icc : Icc tStar (tStar + η') ⊆ Icc tStar (tStar + η) :=
    Icc_subset_Icc_right (by linarith)
  have hIcc_sub : Icc tStar (tStar + η) ⊆ Icc t₀ (tStar + η) := Icc_subset_Icc_left ht₀_tStar
  let gi : ℝ → ℝ := fun s ↦ E s * x i s + C * s
  have hgi_cont : ContinuousOn gi (Icc tStar (tStar + η')) :=
    (hE_cont.continuousOn.mono h_sub_Icc).mul
      ((hx_cont i).mono fun s hs ↦ by simp only [mem_Ici]; linarith [hs.1]) |>.add
      (continuousOn_const.mul continuousOn_id)
  have hgi_deriv : ∀ s ∈ Icc tStar (tStar + η'),
      HasDerivWithinAt gi (E s * ∑ j, f j s * Q s j i * ψ (x j (s - τ j s)) + C)
        (Icc tStar (tStar + η')) s := by
    intro s hs
    have hEx_d : HasDerivWithinAt (fun s ↦ E s * x i s)
        ((outflowPhi n f τ ψ x s * E s) * x i s + E s * quasispeciesRhs n f τ Q ψ x s i)
        (Icc tStar (tStar + η')) s :=
      ((hE_deriv s (h_sub_Icc hs)).mono h_sub_Icc).mul
        ((hx_sol s (hIcc_sub (h_sub_Icc hs)).1 i).mono
          (h_sub_Icc.trans (hIcc_sub.trans Icc_subset_Ici_self)))
    have hC_d : HasDerivWithinAt (fun s ↦ C * s) C (Icc tStar (tStar + η')) s := by
      simpa only [id_eq, mul_one] using
        (hasDerivWithinAt_id s (Icc tStar (tStar + η'))).const_mul C
    refine (hEx_d.add hC_d).congr_deriv ?_
    rw [quasispeciesRhs_apply]
    ring
  have hgi_mono : MonotoneOn gi (Icc tStar (tStar + η')) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hgi_cont
      (fun s hs ↦ (hgi_deriv s (interior_subset hs)).mono interior_subset) fun s hs ↦ ?_
    have hs_mem : s ∈ Icc tStar (tStar + η') := interior_subset hs
    have hs_η : s ∈ Icc tStar (tStar + η) := h_sub_Icc hs_mem
    have hs_ici : s ∈ Ici t₀ := (hIcc_sub hs_η).1
    have hsum_term : -(Mf * L * MS) ≤ ∑ j, f j s * Q s j i * ψ (x j (s - τ j s)) := by
      calc -(Mf * L * MS)
          = -(Mf * (L * MS)) := by ring
        _ ≤ -(∑ j, f j s * (L * MS)) := by
            rw [← Finset.sum_mul]
            exact neg_le_neg (mul_le_mul_of_nonneg_right (hf_max s hs_η) (mul_nonneg hL hMS_nn))
        _ = ∑ j, -(f j s * (L * MS)) := by rw [Finset.sum_neg_distrib]
        _ ≤ ∑ j, f j s * Q s j i * ψ (x j (s - τ j s)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hf_j : 0 ≤ f j s := hf_nn s hs_ici j
            have h1 : f j s * Q s j i * (-(L * MS)) ≤ f j s * Q s j i * ψ (x j (s - τ j s)) :=
              mul_le_mul_of_nonneg_left (hpsi_lb s hs_mem j)
                (mul_nonneg hf_j (Matrix.nonneg_of_mem_rowStochastic (hQ s)))
            have h2 : -(f j s * (L * MS)) ≤ -(f j s * Q s j i * (L * MS)) := by
              rw [neg_le_neg_iff]
              exact mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_right hf_j (rowStochastic_le_one (hQ s) j i))
                (mul_nonneg hL hMS_nn)
            linarith
    have h1 : -(E s * (Mf * L * MS)) ≤ E s * ∑ j, f j s * Q s j i * ψ (x j (s - τ j s)) := by
      simpa only [mul_neg] using mul_le_mul_of_nonneg_left hsum_term (hE_pos s).le
    have h2 : -(ME * (Mf * L * MS)) ≤ -(E s * (Mf * L * MS)) :=
      neg_le_neg (mul_le_mul_of_nonneg_right (hE_max s hs_η)
        (mul_nonneg (mul_nonneg hMf_nn hL) hMS_nn))
    linarith [show -C ≤ E s * ∑ j, f j s * Q s j i * ψ (x j (s - τ j s)) by
      simpa only [C, mul_assoc] using h2.trans h1]
  have hmono := hgi_mono (left_mem_Icc.mpr (by linarith [hη'_pos])) ht ht.1
  have hEx_lb : -(C * η') ≤ E t * x i t := by
    have htStar_nn : 0 ≤ E tStar * x i tStar :=
      mul_nonneg (hE_pos tStar).le (htStar_mem tStar ⟨ht₀_tStar, le_rfl⟩ i).1
    have hCt : C * (t - tStar) ≤ C * η' :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) hC_nn
    dsimp only [gi] at hmono
    linarith
  have hEt_ge : mE ≤ E t := hE_min t (h_sub_Icc ht)
  rcases le_or_gt (-x i t) 0 with hneg | hneg
  · exact hneg.trans (div_nonneg (mul_nonneg hC_nn hη'_pos.le) hmE_pos.le)
  · rw [le_div_iff₀ hmE_pos]
    calc -x i t * mE ≤ -x i t * E t := mul_le_mul_of_nonneg_left hEt_ge hneg.le
      _ = -(E t * x i t) := by ring
      _ ≤ C * η' := by linarith

private lemma small_step_Icc_of_locallyLipschitz {n : ℕ}
    {f τ : Fin (n + 1) → ℝ → ℝ} {Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {ψ : ℝ → ℝ} {x : Fin (n + 1) → ℝ → ℝ} {t₀ γ δ L tStar η : ℝ}
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (ht₀_tStar : t₀ ≤ tStar) (hη_pos : 0 < η)
    (hf_nn : ∀ t ∈ Ici t₀, ∀ j, 0 ≤ f j t)
    (hf_cont : ∀ j, ContinuousOn (f j) (Ici t₀))
    (htau_bounds : ∀ t ∈ Ici t₀, ∀ j, 0 ≤ τ j t ∧ τ j t ≤ γ)
    (hQ : ∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin (n + 1)))
    (hpsi_nonneg : ∀ u ∈ Icc 0 1, 0 ≤ ψ u)
    (hpsi_left : ∀ u ∈ Ioo (-δ) 0, -(L * (-u)) ≤ ψ u)
    (hpsi_right : ∀ u ∈ Ioo 1 (1 + δ), -(L * (u - 1)) ≤ ψ u)
    (hx_cont : ∀ i, ContinuousOn (x i) (Ici (t₀ - γ)))
    (hx_sol : IsQuasispeciesSolOn n f τ Q ψ x (Ici t₀))
    (hx_hist : ∀ s ∈ Icc (t₀ - γ) t₀, ∀ i, x i s ∈ Icc 0 1)
    (htStar_mem : ∀ s ∈ Icc t₀ tStar, ∀ i, x i s ∈ Icc 0 1)
    (h_Ioo : ∀ j, ∀ s ∈ Icc (t₀ - γ) (tStar + η), x j s ∈ Ioo (-δ) (1 + δ))
    (hphi_cont : ContinuousOn (outflowPhi n f τ ψ x) (Icc t₀ (tStar + η)))
    (hsum_eq : ∀ s ∈ Icc t₀ (tStar + η), ∑ i, x i s = 1) :
    ∃ η' > 0, η' ≤ η ∧ ∀ t ∈ Icc tStar (tStar + η'), ∀ i, x i t ∈ Icc 0 1 := by
  have hIcc_sub : Icc tStar (tStar + η) ⊆ Icc t₀ (tStar + η) := Icc_subset_Icc_left ht₀_tStar
  obtain ⟨E, _, hE_cont, hE_pos, hE_deriv⟩ :=
    integratingFactor_Icc_spec (by linarith : tStar ≤ tStar + η) (hphi_cont.mono hIcc_sub)
  have hne_η : (Icc tStar (tStar + η)).Nonempty := ⟨tStar, left_mem_Icc.mpr (by linarith)⟩
  obtain ⟨tEm, _, hE_min⟩ := isCompact_Icc.exists_isMinOn hne_η hE_cont.continuousOn
  obtain ⟨tEM, _, hE_max⟩ := isCompact_Icc.exists_isMaxOn hne_η hE_cont.continuousOn
  let mE : ℝ := E tEm
  let ME : ℝ := E tEM
  have hmE_pos : 0 < mE := hE_pos tEm
  have hME_pos : 0 < ME := hE_pos tEM
  have hf_sum_cont : ContinuousOn (fun s ↦ ∑ j, f j s) (Icc tStar (tStar + η)) :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      (hf_cont j).mono (hIcc_sub.trans Icc_subset_Ici_self)
  obtain ⟨tfM, htfM, hf_max⟩ := isCompact_Icc.exists_isMaxOn hne_η hf_sum_cont
  let Mf : ℝ := ∑ j, f j tfM
  have hMf_nn : 0 ≤ Mf := Finset.sum_nonneg fun j _ ↦ hf_nn tfM (hIcc_sub htfM).1 j
  let η' : ℝ := min η (mE / (2 * (((n + 1 : ℝ) * ME * Mf * L) + 1)))
  have hη'_pos : 0 < η' := lt_min hη_pos (div_pos hmE_pos (by positivity))
  have hη'_le : η' ≤ η := min_le_left _ _
  have h_sub_Icc : Icc tStar (tStar + η') ⊆ Icc tStar (tStar + η) :=
    Icc_subset_Icc_right (by linarith)
  let S : ℝ → ℝ := fun s ↦ ∑ i, max 0 (-x i s)
  have hS_cont : ContinuousOn S (Icc tStar (tStar + η')) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      ContinuousOn.sup continuousOn_const ((hx_cont i).mono fun s hs ↦ by
        simp only [mem_Ici]; linarith [hs.1]).neg
  obtain ⟨tm, htm, hS_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨tStar, left_mem_Icc.mpr (by linarith)⟩ hS_cont
  let MS : ℝ := S tm
  have hMS_nn : 0 ≤ MS := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  have hpsi_lb := delayed_psi_lower_bound_on_step hL ht₀_tStar hη'_le hMS_nn htau_bounds
    hpsi_nonneg hpsi_left hpsi_right hx_hist htStar_mem h_Ioo hsum_eq fun r hr ↦ hS_max hr
  have hneg_x_le := neg_coord_le_on_small_step hγ hL ht₀_tStar hη'_pos hη'_le hmE_pos hMf_nn
    hMS_nn hf_nn hQ hx_cont hx_sol htStar_mem hE_cont hE_pos hE_deriv
    (fun _ hs ↦ hE_min hs) (fun _ hs ↦ hE_max hs) (fun _ hs ↦ hf_max hs) hpsi_lb
  have hS_half : ∀ t ∈ Icc tStar (tStar + η'), S t ≤ (1 / 2 : ℝ) * MS := fun t ht ↦ by
    have hterm : ∀ i : Fin (n + 1), max 0 (-x i t) ≤ (ME * Mf * L * MS * η') / mE := fun i ↦
      max_le (div_nonneg (by positivity) hmE_pos.le) (hneg_x_le t ht i)
    calc S t ≤ ∑ _i : Fin (n + 1), (ME * Mf * L * MS * η') / mE :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n + 1 : ℝ) * (ME * Mf * L * η' / mE) * MS := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
      _ ≤ (1 / 2 : ℝ) * MS := by
          refine mul_le_mul_of_nonneg_right ?_ hMS_nn
          have hη'_bound : η' ≤ mE / (2 * (((n + 1 : ℝ) * ME * Mf * L) + 1)) := min_le_right _ _
          have hden_pos : 0 < ((n + 1 : ℝ) * ME * Mf * L) + 1 := by positivity
          have h1 : (n + 1 : ℝ) * ME * Mf * L * η' ≤
              ((n + 1 : ℝ) * ME * Mf * L) * (mE / (2 * (((n + 1 : ℝ) * ME * Mf * L) + 1))) :=
            mul_le_mul_of_nonneg_left hη'_bound (by positivity)
          have h2 : ((n + 1 : ℝ) * ME * Mf * L) *
              (mE / (2 * (((n + 1 : ℝ) * ME * Mf * L) + 1))) ≤ (1 / 2 : ℝ) * mE := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
          rw [mul_div_assoc', div_le_iff₀ hmE_pos]
          linarith
  have hMS_zero : MS = 0 := le_antisymm (by linarith [hS_half tm htm]) hMS_nn
  refine ⟨η', hη'_pos, hη'_le, fun t ht i ↦ ?_⟩
  have hSt0 : S t = 0 := le_antisymm ((hS_half t ht).trans_eq (by rw [hMS_zero, mul_zero]))
    (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
  have hxi_all_nn : ∀ j, 0 ≤ x j t := fun j ↦ by
    have hj : max 0 (-x j t) = 0 := le_antisymm
      ((Finset.single_le_sum (fun k _ ↦ le_max_left (0 : ℝ) (-x k t))
        (Finset.mem_univ j)).trans_eq hSt0)
      (le_max_left _ _)
    linarith [le_max_right (0 : ℝ) (-x j t), hj]
  have hsum_t : ∑ j, x j t = 1 := hsum_eq t (hIcc_sub (h_sub_Icc ht))
  exact ⟨hxi_all_nn i, (Finset.single_le_sum (fun j _ ↦ hxi_all_nn j)
    (Finset.mem_univ i)).trans_eq hsum_t⟩

private lemma stdSimplex_invariant_locallyLipschitz_Icc {n : ℕ}
    {f τ : Fin (n + 1) → ℝ → ℝ} {Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {ψ : ℝ → ℝ} {x : Fin (n + 1) → ℝ → ℝ} {t₀ γ δ L T : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L) (ht₀T : t₀ ≤ T)
    (hf_nn : ∀ t ∈ Ici t₀, ∀ j, 0 ≤ f j t)
    (hf_cont : ∀ j, ContinuousOn (f j) (Ici t₀))
    (htau_cont : ∀ j, ContinuousOn (τ j) (Ici t₀))
    (htau_bounds : ∀ t ∈ Ici t₀, ∀ j, 0 ≤ τ j t ∧ τ j t ≤ γ)
    (hQ : ∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin (n + 1)))
    (hpsi_cont : ContinuousOn ψ (Ioo (-δ) (1 + δ)))
    (hpsi_nonneg : ∀ u ∈ Icc 0 1, 0 ≤ ψ u)
    (hpsi_left : ∀ u ∈ Ioo (-δ) 0, -(L * (-u)) ≤ ψ u)
    (hpsi_right : ∀ u ∈ Ioo 1 (1 + δ), -(L * (u - 1)) ≤ ψ u)
    (hx_cont : ∀ i, ContinuousOn (x i) (Ici (t₀ - γ)))
    (hx_sol : IsQuasispeciesSolOn n f τ Q ψ x (Ici t₀))
    (hx_hist : ∀ s ∈ Icc (t₀ - γ) t₀, ∀ i, x i s ∈ Icc 0 1)
    (hx₀ : (fun i ↦ x i t₀) ∈
      Set.range fun s : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑s.weights) :
    ∀ t ∈ Icc t₀ T, ∀ i, x i t ∈ Icc 0 1 := by
  obtain ⟨hx₀_nn, hx₀_sum⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx₀
  have hx₀_Icc : ∀ i, x i t₀ ∈ Icc 0 1 := fun i ↦
    ⟨hx₀_nn i, (Finset.single_le_sum (fun j _ ↦ hx₀_nn j) (Finset.mem_univ i)).trans_eq hx₀_sum⟩
  have hγ : 0 ≤ γ := by
    have h0 := htau_bounds t₀ self_mem_Ici 0
    linarith [h0.1, h0.2]
  let K : Set ℝ := {t ∈ Icc t₀ T | ∀ s ∈ Icc t₀ t, ∀ i, x i s ∈ Icc 0 1}
  have ht₀K : t₀ ∈ K := ⟨⟨le_rfl, ht₀T⟩, fun s hs i ↦ by
    rw [le_antisymm hs.2 hs.1]
    exact hx₀_Icc i⟩
  have hKbdd : BddAbove K := ⟨T, fun _ ht ↦ ht.1.2⟩
  let tStar : ℝ := sSup K
  have ht₀_tStar : t₀ ≤ tStar := le_csSup hKbdd ht₀K
  have htStar_T : tStar ≤ T := csSup_le ⟨t₀, ht₀K⟩ fun _ ht ↦ ht.1.2
  have hIco_mem : ∀ s ∈ Ico t₀ tStar, ∀ i, x i s ∈ Icc 0 1 := fun s hs i ↦ by
    obtain ⟨t, htK, hst⟩ := (lt_csSup_iff hKbdd ⟨t₀, ht₀K⟩).mp hs.2
    exact htK.2 s ⟨hs.1, hst.le⟩ i
  have htStar_Icc : ∀ i, x i tStar ∈ Icc 0 1 := fun i ↦ by
    rcases ht₀_tStar.eq_or_lt with h_eq | h_lt
    · rw [← h_eq]
      exact hx₀_Icc i
    · have hcontAt : ContinuousAt (x i) tStar :=
        (hx_cont i).continuousAt (Ici_mem_nhds (by linarith))
      exact isClosed_Icc.mem_of_tendsto (hcontAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem (Ico_mem_nhdsLT h_lt) fun s hs ↦ hIco_mem s hs i)
  have htStar_K : tStar ∈ K := ⟨⟨ht₀_tStar, htStar_T⟩, fun s hs i ↦ by
    rcases hs.2.lt_or_eq with hlt | rfl
    · exact hIco_mem s ⟨hs.1, hlt⟩ i
    · exact htStar_Icc i⟩
  by_contra hnot
  have htStar_lt : tStar < T := by
    rcases htStar_T.eq_or_lt with heq | hlt
    · exfalso
      apply hnot
      intro t ht i
      exact htStar_K.2 t ⟨ht.1, ht.2.trans_eq heq.symm⟩ i
    · exact hlt
  have hball_j : ∀ j, ∃ r > 0, ∀ s ∈ Ici (t₀ - γ), |s - tStar| < r →
      x j s ∈ Ioo (-δ) (1 + δ) := fun j ↦ by
    let εj : ℝ := min (x j tStar - (-δ)) ((1 + δ) - x j tStar)
    have hεj : 0 < εj := lt_min (by linarith [(htStar_Icc j).1]) (by linarith [(htStar_Icc j).2])
    have htStar_ici : tStar ∈ Ici (t₀ - γ) := by simp only [mem_Ici]; linarith
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.continuousWithinAt_iff.mp (hx_cont j tStar htStar_ici) εj hεj
    refine ⟨r, hr_pos, fun s hs_ici hs_dist ↦ ?_⟩
    have hdx : |x j s - x j tStar| < εj := by
      simpa only [Real.dist_eq] using hr_sub hs_ici (by simpa only [Real.dist_eq] using hs_dist)
    have hdx' := abs_sub_lt_iff.mp hdx
    exact ⟨by linarith [min_le_left (x j tStar - (-δ)) ((1 + δ) - x j tStar)],
      by linarith [min_le_right (x j tStar - (-δ)) ((1 + δ) - x j tStar)]⟩
  choose r hr_pos hr_sub using hball_j
  let rMin : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  have hrMin_pos : 0 < rMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hr_pos j
  let η : ℝ := min (rMin / 2) (T - tStar)
  have hη_pos : 0 < η := lt_min (half_pos hrMin_pos) (sub_pos.mpr htStar_lt)
  have htStar_η_T : tStar + η ≤ T := by linarith [min_le_right (rMin / 2) (T - tStar)]
  have h_Ioo : ∀ j, ∀ s ∈ Icc (t₀ - γ) (tStar + η), x j s ∈ Ioo (-δ) (1 + δ) := fun j s hs ↦ by
    rcases le_or_gt s tStar with hle | hgt
    · rcases le_or_gt s t₀ with hle₀ | hgt₀
      · have hs_in := hx_hist s ⟨hs.1, hle₀⟩ j
        exact ⟨by linarith [hs_in.1], by linarith [hs_in.2]⟩
      · have hs_in := htStar_K.2 s ⟨hgt₀.le, hle⟩ j
        exact ⟨by linarith [hs_in.1], by linarith [hs_in.2]⟩
    · refine hr_sub j s (by simp only [mem_Ici]; exact hs.1) ?_
      have hrle : η ≤ r j / 2 :=
        (min_le_left _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le r (Finset.mem_univ j))
          (by norm_num))
      rw [abs_of_pos (sub_pos.mpr hgt)]
      linarith [hs.2, hr_pos j]
  have hphi_cont : ContinuousOn (outflowPhi n f τ ψ x) (Icc t₀ (tStar + η)) := by
    refine continuousOn_outflowPhi_of_mem_Ioo
      (fun j ↦ (hf_cont j).mono Icc_subset_Ici_self)
      (fun j ↦ (htau_cont j).mono Icc_subset_Ici_self)
      (fun j ↦ (hx_cont j).mono Icc_subset_Ici_self) hpsi_cont
      (fun j s hs ↦ ?_) h_Ioo
    have hτs := htau_bounds s hs.1 j
    exact ⟨by linarith [hs.1, hτs.2], by linarith [hs.2, hτs.1]⟩
  have hsum_eq : ∀ s ∈ Icc t₀ (tStar + η), ∑ i, x i s = 1 :=
    sum_eq_one_on_of_isQuasispeciesSolOn ordConnected_Icc ⟨le_rfl, by linarith⟩ hQ hphi_cont
      (hx_sol.mono Icc_subset_Ici_self) hx₀_sum
  obtain ⟨η', hη'_pos, hη'_le, h_all_Icc⟩ :=
    small_step_Icc_of_locallyLipschitz hγ hL ht₀_tStar hη_pos hf_nn hf_cont htau_bounds hQ
      hpsi_nonneg hpsi_left hpsi_right hx_cont hx_sol hx_hist htStar_K.2 h_Ioo hphi_cont hsum_eq
  have hnewK : tStar + η' ∈ K := by
    refine ⟨⟨by linarith, by linarith⟩, fun s hs i ↦ ?_⟩
    rcases le_or_gt s tStar with hle | hgt
    · exact htStar_K.2 s ⟨hs.1, hle⟩ i
    · exact h_all_Icc s ⟨hgt.le, hs.2⟩ i
  have hle_sup := le_csSup hKbdd hnewK
  linarith

/-- Forward simplex invariance (`\label{vari_inva}`) for unclamped nonlinearities `ψ` that are
nonnegative on `[0, 1]` and satisfy one-sided linear lower bounds near `0` and `1`: if `x` is
continuous on `[t₀ - γ, ∞)`, solves the delayed quasispecies system on `[t₀, ∞)` with history in
`[0, 1]^{n+1}` on `[t₀ - γ, t₀]`, `0 ≤ τ ≤ γ`, `0 ≤ f`, `Q` is row-stochastic, and
`x(t₀) ∈ Σ_{n+1}`, then `x(t) ∈ Σ_{n+1}` for all `t ∈ [t₀, ∞)`. -/
theorem stdSimplex_invariant_of_locallyLipschitz {n : ℕ}
    {f τ : Fin (n + 1) → ℝ → ℝ} {Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {ψ : ℝ → ℝ} {x : Fin (n + 1) → ℝ → ℝ} {t₀ γ δ L : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L)
    (hf_nn : ∀ t ∈ Ici t₀, ∀ j, 0 ≤ f j t)
    (hf_cont : ∀ j, ContinuousOn (f j) (Ici t₀))
    (htau_cont : ∀ j, ContinuousOn (τ j) (Ici t₀))
    (htau_bounds : ∀ t ∈ Ici t₀, ∀ j, 0 ≤ τ j t ∧ τ j t ≤ γ)
    (hQ : ∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin (n + 1)))
    (hpsi_cont : ContinuousOn ψ (Ioo (-δ) (1 + δ)))
    (hpsi_nonneg : ∀ u ∈ Icc 0 1, 0 ≤ ψ u)
    (hpsi_left : ∀ u ∈ Ioo (-δ) 0, -(L * (-u)) ≤ ψ u)
    (hpsi_right : ∀ u ∈ Ioo 1 (1 + δ), -(L * (u - 1)) ≤ ψ u)
    (hx_cont : ∀ i, ContinuousOn (x i) (Ici (t₀ - γ)))
    (hx_sol : IsQuasispeciesSolOn n f τ Q ψ x (Ici t₀))
    (hx_hist : ∀ s ∈ Icc (t₀ - γ) t₀, ∀ i, x i s ∈ Icc 0 1)
    (hx₀ : (fun i ↦ x i t₀) ∈
      Set.range fun s : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑s.weights) :
    ∀ t ∈ Ici t₀,
      (fun i ↦ x i t) ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑s.weights := by
  have h_all_Icc : ∀ t ∈ Ici t₀, ∀ i, x i t ∈ Icc 0 1 := fun t ht i ↦
    stdSimplex_invariant_locallyLipschitz_Icc hδ hL ht hf_nn hf_cont htau_cont htau_bounds hQ
      hpsi_cont hpsi_nonneg hpsi_left hpsi_right hx_cont hx_sol hx_hist hx₀ t ⟨ht, le_rfl⟩ i
  have h_del_Ioo : ∀ j, ∀ s ∈ Ici t₀, x j (s - τ j s) ∈ Ioo (-δ) (1 + δ) := fun j s hs ↦ by
    have hτs := htau_bounds s hs j
    have hr_in : x j (s - τ j s) ∈ Icc 0 1 := by
      rcases le_or_gt (s - τ j s) t₀ with hle | hgt
      · exact hx_hist _ ⟨by linarith [hs.out, hτs.2], hle⟩ j
      · exact h_all_Icc _ hgt.le j
    exact ⟨by linarith [hr_in.1], by linarith [hr_in.2]⟩
  have hphi_cont : ContinuousOn (outflowPhi n f τ ψ x) (Ici t₀) := by
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ (hf_cont j).mul ?_
    refine hpsi_cont.comp ((hx_cont j).comp (continuousOn_id.sub (htau_cont j)) fun s hs ↦ ?_)
      (h_del_Ioo j)
    have hτs := htau_bounds s hs j
    simp only [mem_Ici]
    linarith [hs.out, hτs.2]
  exact stdSimplex_invariant_of_mem_Icc hQ hphi_cont hx_sol h_all_Icc hx₀

/-- Maximum delay `γ_n = max_{0 ≤ j ≤ n} sup_{t ∈ [0, T]} τ_j(t)` over a period `[0, T]`. -/
noncomputable def maxDelay (n : ℕ) (T : ℝ) (τ : Fin (n + 1) → ℝ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ sSup (τ j '' Icc 0 T)

/-- Definitional unfolding of `Papers.arxiv_2508_12424.maxDelay`. -/
theorem maxDelay_def (n : ℕ) (T : ℝ) (τ : Fin (n + 1) → ℝ → ℝ) :
    maxDelay n T τ = Finset.univ.sup' Finset.univ_nonempty fun j ↦ sSup (τ j '' Icc 0 T) := by
  rfl

private lemma periodic_mem_Icc_of_Icc {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg_per : Function.Periodic g T) (t : ℝ) :
    ∃ r ∈ Icc 0 T, g t = g r := by
  let r : ℝ := Int.fract (t / T) * T
  refine ⟨r, mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T t hT), ?_⟩
  conv_lhs => rw [← Int.fract_div_mul_self_add_zsmul_eq T t hT.ne']
  exact hg_per.zsmul ⌊t / T⌋ r

/-- Any continuous `T`-periodic delay function (`0 < T`) is bounded above everywhere on `ℝ` by
`maxDelay n T τ`. -/
theorem le_maxDelay_of_periodic {n : ℕ} {T : ℝ} {τ : Fin (n + 1) → ℝ → ℝ}
    (hT : 0 < T) (htau_cont : ∀ j, Continuous (τ j))
    (htau_per : ∀ j, Function.Periodic (τ j) T) (j : Fin (n + 1)) (t : ℝ) :
    τ j t ≤ maxDelay n T τ := by
  obtain ⟨r, hr, htr⟩ := periodic_mem_Icc_of_Icc hT (htau_per j) t
  rw [htr]
  have hbnd : τ j r ≤ sSup (τ j '' Icc 0 T) :=
    le_csSup (isCompact_Icc.image (htau_cont j)).bddAbove (mem_image_of_mem (τ j) hr)
  exact hbnd.trans (Finset.le_sup' (fun k ↦ sSup (τ k '' Icc 0 T)) (Finset.mem_univ j))

/-- Forward simplex invariance for locally Lipschitz nonlinearities and continuous `T`-periodic
nonnegative delays, using `γ = maxDelay n T τ`. -/
theorem stdSimplex_invariant_of_periodic_locallyLipschitz {n : ℕ}
    {f τ : Fin (n + 1) → ℝ → ℝ} {Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {ψ : ℝ → ℝ} {x : Fin (n + 1) → ℝ → ℝ} {t₀ T δ L : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hf_nn : ∀ t ∈ Ici t₀, ∀ j, 0 ≤ f j t)
    (hf_cont : ∀ j, ContinuousOn (f j) (Ici t₀))
    (htau_nn : ∀ t j, 0 ≤ τ j t)
    (htau_cont : ∀ j, Continuous (τ j))
    (htau_per : ∀ j, Function.Periodic (τ j) T)
    (hQ : ∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin (n + 1)))
    (hpsi_cont : ContinuousOn ψ (Ioo (-δ) (1 + δ)))
    (hpsi_nonneg : ∀ u ∈ Icc 0 1, 0 ≤ ψ u)
    (hpsi_left : ∀ u ∈ Ioo (-δ) 0, -(L * (-u)) ≤ ψ u)
    (hpsi_right : ∀ u ∈ Ioo 1 (1 + δ), -(L * (u - 1)) ≤ ψ u)
    (hx_cont : ∀ i, ContinuousOn (x i) (Ici (t₀ - maxDelay n T τ)))
    (hx_sol : IsQuasispeciesSolOn n f τ Q ψ x (Ici t₀))
    (hx_hist : ∀ s ∈ Icc (t₀ - maxDelay n T τ) t₀, ∀ i, x i s ∈ Icc 0 1)
    (hx₀ : (fun i ↦ x i t₀) ∈
      Set.range fun s : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑s.weights) :
    ∀ t ∈ Ici t₀,
      (fun i ↦ x i t) ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑s.weights :=
  stdSimplex_invariant_of_locallyLipschitz hδ hL hf_nn hf_cont
    (fun j ↦ (htau_cont j).continuousOn)
    (fun t _ j ↦ ⟨htau_nn t j, le_maxDelay_of_periodic hT htau_cont htau_per j t⟩)
    hQ hpsi_cont hpsi_nonneg hpsi_left hpsi_right hx_cont hx_sol hx_hist hx₀

/-- Specialization of `stdSimplex_invariant_of_locallyLipschitz` to the classical linear
replication rate `ψ(u) = u`. -/
theorem stdSimplex_invariant_linear {n : ℕ}
    {f τ : Fin (n + 1) → ℝ → ℝ} {Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {x : Fin (n + 1) → ℝ → ℝ} {t₀ γ : ℝ}
    (hf_nn : ∀ t ∈ Ici t₀, ∀ j, 0 ≤ f j t)
    (hf_cont : ∀ j, ContinuousOn (f j) (Ici t₀))
    (htau_cont : ∀ j, ContinuousOn (τ j) (Ici t₀))
    (htau_bounds : ∀ t ∈ Ici t₀, ∀ j, 0 ≤ τ j t ∧ τ j t ≤ γ)
    (hQ : ∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin (n + 1)))
    (hx_cont : ∀ i, ContinuousOn (x i) (Ici (t₀ - γ)))
    (hx_sol : IsQuasispeciesSolOn n f τ Q id x (Ici t₀))
    (hx_hist : ∀ s ∈ Icc (t₀ - γ) t₀, ∀ i, x i s ∈ Icc 0 1)
    (hx₀ : (fun i ↦ x i t₀) ∈
      Set.range fun s : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑s.weights) :
    ∀ t ∈ Ici t₀,
      (fun i ↦ x i t) ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑s.weights :=
  stdSimplex_invariant_of_locallyLipschitz (δ := 1) (L := 1) zero_lt_one zero_le_one hf_nn
    hf_cont htau_cont htau_bounds hQ continuousOn_id (fun _ hu ↦ hu.1)
    (fun u _ ↦ by simp) (fun u hu ↦ by dsimp only [id_eq]; linarith [hu.1])
    hx_cont hx_sol hx_hist hx₀

/-- Specialization of `stdSimplex_invariant_of_locallyLipschitz` to the logistic replication
rate `ψ(u) = u * (1 - u)`. -/
theorem stdSimplex_invariant_logistic {n : ℕ}
    {f τ : Fin (n + 1) → ℝ → ℝ} {Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {x : Fin (n + 1) → ℝ → ℝ} {t₀ γ : ℝ}
    (hf_nn : ∀ t ∈ Ici t₀, ∀ j, 0 ≤ f j t)
    (hf_cont : ∀ j, ContinuousOn (f j) (Ici t₀))
    (htau_cont : ∀ j, ContinuousOn (τ j) (Ici t₀))
    (htau_bounds : ∀ t ∈ Ici t₀, ∀ j, 0 ≤ τ j t ∧ τ j t ≤ γ)
    (hQ : ∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin (n + 1)))
    (hx_cont : ∀ i, ContinuousOn (x i) (Ici (t₀ - γ)))
    (hx_sol : IsQuasispeciesSolOn n f τ Q (fun u ↦ u * (1 - u)) x (Ici t₀))
    (hx_hist : ∀ s ∈ Icc (t₀ - γ) t₀, ∀ i, x i s ∈ Icc 0 1)
    (hx₀ : (fun i ↦ x i t₀) ∈
      Set.range fun s : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑s.weights) :
    ∀ t ∈ Ici t₀,
      (fun i ↦ x i t) ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑s.weights :=
  stdSimplex_invariant_of_locallyLipschitz (δ := 1) (L := 2) zero_lt_one (by norm_num) hf_nn
    hf_cont htau_cont htau_bounds hQ
    (by fun_prop : Continuous fun u : ℝ ↦ u * (1 - u)).continuousOn
    (fun _ hu ↦ mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
    (fun u hu ↦ by nlinarith [hu.1, hu.2])
    (fun u hu ↦ by nlinarith [hu.1, hu.2])
    hx_cont hx_sol hx_hist hx₀

end Papers.arxiv_2508_12424
