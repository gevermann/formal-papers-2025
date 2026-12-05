module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenzi Odani, "Repeated Eigenvalues Imply
   Nodes? A Problem of Planar Differential Equations", arXiv:2503.04109,
   https://arxiv.org/abs/2503.04109v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04109.Definitions
public import Papers.arxiv_2503_04109.DistinctNodeFocus
public import Papers.arxiv_2503_04109.NormalForms

import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Analysis.ODE.PlanarEquilibrium
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.LyapunovPerron.VectorField

/-!
# Poincaré's Saddle Criterion, Full `C¹` Distinct-Eigenvalue Theorem, and Linear Systems

Formalization of the saddle case (`theorem_1_ii`), the full distinct-eigenvalue `C¹` Poincaré
criterion (`theorem_1`), and the linear repeated-eigenvalue classification
(`linear_poincare_criterion`) from Section 1 of Kenzi Odani's preprint *"Repeated Eigenvalues Imply
Nodes? A Problem of Planar Differential Equations"* (`arXiv:2503.04109v1`). All results are proved
under standard Lean axioms.

## Main declarations

* `theorem_1_ii`: real opposite-sign distinct eigenvalues yield a saddle (`IsSaddle`).
* `theorem_1`: full `C¹` Poincaré criterion for distinct eigenvalues (`lam₁ ≠ lam₂`).
* `linear_repeated_real_attractingNode`, `linear_repeated_real_repellingNode`,
  `linear_repeated_real_node`, `linear_poincare_criterion`: linear repeated-eigenvalue
  classification.

## Source correspondence

- `main.tex` (`arXiv:2503.04109v1`, Section 1, lines 205–233, and
  Section 2, lines 270–278).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Set Topology WithLp
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_04109

/-! ### 4. Theorem 1(ii): Distinct Real Eigenvalues of Opposite Sign -/

private lemma exp_smul_diag_apply {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {v : ℝ × ℝ} {μ : ℝ}
    (hv : A v = μ • v) (t : ℝ) :
    NormedSpace.exp (t • A) v = Real.exp (t * μ) • v := by
  have hpow : ∀ k : ℕ, ((t • A) ^ k) v = ((t * μ) ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', show ((t • A) * (t • A) ^ k) v = (t • A) (((t • A) ^ k) v) from rfl,
        ih, map_smul, smul_apply, hv, smul_smul, smul_smul, pow_succ']
      ring_nf
  have hsum_real : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (t * μ) ^ k)) (Real.exp (t * μ)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * μ)
  have hsum_ev := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).map
    (ContinuousLinearMap.apply ℝ (ℝ × ℝ) v) (ContinuousLinearMap.apply ℝ (ℝ × ℝ) v).continuous
  refine hsum_ev.unique ?_
  convert hsum_real.smul_const v using 1
  funext k; dsimp; rw [smul_apply, hpow k, smul_smul]

private lemma stable_branch_of_diag_saddle {G : (ℝ × ℝ) → (ℝ × ℝ)} {W : Set (ℝ × ℝ)}
    {l₁ l₂ : ℝ} (hW : IsOpen W) (h0W : (0 : ℝ × ℝ) ∈ W) (hG_c1 : ContDiffOn ℝ 1 G W)
    (hG0 : G 0 = 0) (hG' : HasFDerivAt G (ODE.prodMatrixCLM !![l₁, 0; 0, l₂]) 0)
    (hl₁ : l₁ < 0) (hl₂ : 0 < l₂) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ y : ℝ → ℝ × ℝ,
      (∀ t ≥ 0, y t ∈ W) ∧
      (∀ t ≥ 0, HasDerivWithinAt y (G (y t)) (Ici 0) t) ∧
      (∀ t ≥ 0, y t ≠ 0 ∧ G (y t) ≠ 0) ∧
      (∀ t ≥ 0, 0 < σ * (y t).1) ∧
      Filter.Tendsto y Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun t ↦ |(y t).1|⁻¹ • y t) Filter.atTop (𝓝 (σ, 0)) := by
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ODE.prodMatrixCLM !![l₁, 0; 0, l₂]
  let Q : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
  have hQ : IsIdempotentElem Q :=
    ContinuousLinearMap.ext fun p ↦ Prod.ext (by simp [Q]) (by simp [Q])
  have hAQ : Commute A Q := by
    rw [commute_iff_eq]; refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_ <;> simp [A, Q]
  let α : ℝ≥0 := ⟨min (-l₁) l₂, (lt_min (neg_pos.mpr hl₁) hl₂).le⟩
  have hα_pos : 0 < α := lt_min (neg_pos.mpr hl₁) hl₂
  have hs : ∀ t : ℝ, 0 ≤ t → ∀ v : ℝ × ℝ, ‖NormedSpace.exp (t • A) (Q v)‖ ≤
      (1 : ℝ≥0) * Real.exp (-(α : ℝ) * t) * ‖v‖ := fun t ht v ↦ by
    rw [show Q v = (v.1, 0) by simp [Q],
      exp_smul_diag_apply (show A (v.1, 0) = l₁ • (v.1, 0) by simp [A]) t, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, NNReal.coe_one, one_mul]
    have hnorm_v1 : ‖(v.1, (0 : ℝ))‖ ≤ ‖v‖ := by
      change max |v.1| |(0 : ℝ)| ≤ max |v.1| |v.2|
      rw [abs_zero]; exact max_le (le_max_left _ _) ((abs_nonneg _).trans (le_max_right _ _))
    exact mul_le_mul (Real.exp_le_exp.mpr (by have : (α : ℝ) ≤ -l₁ := min_le_left _ _; nlinarith))
      hnorm_v1 (norm_nonneg _) (Real.exp_pos _).le
  have hu : ∀ t : ℝ, t ≤ 0 → ∀ v : ℝ × ℝ, ‖NormedSpace.exp (t • A) (v - Q v)‖ ≤
      (1 : ℝ≥0) * Real.exp ((α : ℝ) * t) * ‖v‖ := fun t ht v ↦ by
    rw [show v - Q v = (0, v.2) by ext <;> simp [Q],
      exp_smul_diag_apply (show A (0, v.2) = l₂ • (0, v.2) by simp [A]) t, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, NNReal.coe_one, one_mul]
    have hnorm_v2 : ‖((0 : ℝ), v.2)‖ ≤ ‖v‖ := by
      change max |(0 : ℝ)| |v.2| ≤ max |v.1| |v.2|
      rw [abs_zero]; exact max_le ((abs_nonneg _).trans (le_max_left _ _)) (le_max_right _ _)
    exact mul_le_mul (Real.exp_le_exp.mpr (by have : (α : ℝ) ≤ l₂ := min_le_right _ _; nlinarith))
      hnorm_v2 (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨rₛ, hrₛ, ρₛ, hρₛ, gₛ, _, _, hgₛ_zero, hgₛ_fderiv, _, hQgₛ, hgₛ_Q, hsetₛ, htendₛ⟩ :=
    ContinuousLinearMap.exists_localStableGraph_of_contDiffAt A Q hs hu hα_pos hQ hAQ
      le_rfl ((hG_c1 0 h0W).contDiffAt (hW.mem_nhds h0W)) hG0 hG'
  obtain ⟨RW, hRW, hRW_sub⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds h0W)
  obtain ⟨Rrem, hRrem, hRrem_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hG'.isLittleO) (show 0 < -l₁ / 4 by linarith))
  obtain ⟨Rgs, hRgs, hRgs_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hgₛ_fderiv.isLittleO) (show 0 < (1 / 2 : ℝ) by norm_num))
  let r_s : ℝ := min (rₛ / 2) (min ρₛ (min (RW / 2) (min (Rrem / 2) (Rgs / 2))))
  have hr_s : 0 < r_s := lt_min (half_pos hrₛ)
    (lt_min hρₛ (lt_min (half_pos hRW) (lt_min (half_pos hRrem) (half_pos hRgs))))
  have hrs_rho : r_s ≤ ρₛ := (min_le_right _ _).trans (min_le_left _ _)
  have hrs_RW : r_s < RW := ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))).trans_lt (half_lt_self hRW)
  have hrs_Rrem : r_s < Rrem := ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))).trans_lt (half_lt_self hRrem)
  have hrs_Rgs : r_s < Rgs := ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))).trans_lt (half_lt_self hRgs)
  let δₛ : ℝ := r_s / 2
  have hδₛ : 0 < δₛ := half_pos hr_s
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let u₀ : ℝ × ℝ := (σ * δₛ, 0)
  have hu₀_norm : ‖u₀‖ = δₛ := by
    change max |σ * δₛ| |(0 : ℝ)| = δₛ
    rw [abs_mul, hσ_abs, one_mul, abs_of_pos hδₛ, abs_zero, max_eq_left hδₛ.le]
  have hz₀_mem : u₀ + gₛ u₀ ∈
      {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ G (0 + w)) (Ici 0) ∧
        y 0 = z ∧ MapsTo y (Ici 0) (Metric.closedBall 0 rₛ)) ∧ ‖Q z‖ ≤ ρₛ} := by
    rw [hsetₛ]
    exact ⟨u₀, ⟨⟨u₀, by ext <;> simp [Q, u₀]⟩, by
      rw [Metric.mem_closedBall, dist_zero_right, hu₀_norm]
      exact (half_le_self hr_s.le).trans hrs_rho⟩, rfl⟩
  obtain ⟨⟨y, hy_curve, hy_0, hy_maps⟩, _⟩ := hz₀_mem
  have hy_curve' : IsIntegralCurveOn y (fun _ w ↦ G w) (Ici 0) := by
    simpa only [zero_add] using hy_curve
  have hy_cont : ContinuousOn y (Ici 0) := fun t ht ↦ (hy_curve' t ht).continuousWithinAt
  have hgs_bd : ∀ z : ℝ × ℝ, ‖z‖ < Rgs → ‖gₛ z‖ ≤ (1 / 2) * ‖z‖ := fun z hz ↦ by
    simpa only [hgₛ_zero, zero_apply, sub_zero] using
      hRgs_ball (y := z) (by simpa [dist_zero_right] using hz)
  have hG_rem_bd : ∀ z : ℝ × ℝ, ‖z‖ < Rrem → ‖G z - A z‖ ≤ (-l₁ / 4) * ‖z‖ := fun z hz ↦ by
    simpa only [hG0, sub_zero, A] using hRrem_ball (y := z) (by simpa [dist_zero_right] using hz)
  have hy0_fst : (y 0).1 = σ * δₛ := by
    have hgs_fst : (gₛ u₀).1 = 0 := by have := congrArg Prod.fst (hQgₛ u₀); simpa [Q] using this
    rw [hy_0]; simp [u₀, hgs_fst]
  have hy0_norm : ‖y 0‖ = δₛ := by
    have hgs0_bd := hgs_bd u₀ (by rw [hu₀_norm]; exact (half_le_self hr_s.le).trans_lt hrs_Rgs)
    rw [hu₀_norm] at hgs0_bd
    have h2 : |(y 0).2| ≤ (1 / 2) * δₛ := by
      rw [show (y 0).2 = (gₛ u₀).2 by rw [hy_0]; simp [u₀]]; exact (le_max_right _ _).trans hgs0_bd
    change max |(y 0).1| |(y 0).2| = δₛ
    rw [hy0_fst, abs_mul, hσ_abs, one_mul, abs_of_pos hδₛ]; exact max_eq_left (by linarith)
  have hQu_norm_le : ∀ z : ℝ × ℝ, ‖Q z‖ ≤ ‖z‖ := fun z ↦ by
    change max |z.1| |(0 : ℝ)| ≤ max |z.1| |z.2|
    rw [abs_zero]; exact max_le (le_max_left _ _) ((abs_nonneg _).trans (le_max_right _ _))
  have hQu_norm_val : ∀ z : ℝ × ℝ, ‖Q z‖ = |z.1| := fun z ↦ by
    rw [show Q z = (z.1, 0) from Prod.ext rfl rfl]
    change max |z.1| |(0 : ℝ)| = |z.1|; rw [abs_zero, max_eq_left (abs_nonneg _)]
  have hshift_graph : ∀ u ≥ 0, ‖y u‖ ≤ r_s →
      y u = Q (y u) + gₛ (Q (y u)) ∧ |(y u).2| ≤ (1 / 2) * |(y u).1| ∧ ‖y u‖ = |(y u).1| := by
    intro u hu hyu_le
    have hcurve_u : IsIntegralCurveOn (fun s ↦ y (u + s)) (fun _ w ↦ G (0 + w)) (Ici 0) :=
      fun s hs ↦ by
        have hmaps : MapsTo (fun τ : ℝ ↦ τ + u) (Ici 0) (Ici 0) := fun _ hτ ↦ add_nonneg hτ hu
        simpa only [Function.comp_def, smul_eq_mul, one_smul, zero_add, add_comm u] using
          (hy_curve' (s + u) (hmaps hs)).scomp s
            ((hasDerivAt_id' s).add_const u).hasDerivWithinAt hmaps
    have hmem : y u ∈ {z : ℝ × ℝ | (∃ y₀ : ℝ → ℝ × ℝ,
        IsIntegralCurveOn y₀ (fun _ w ↦ G (0 + w)) (Ici 0) ∧
          y₀ 0 = z ∧ MapsTo y₀ (Ici 0) (Metric.closedBall 0 rₛ)) ∧ ‖Q z‖ ≤ ρₛ} :=
      ⟨⟨fun s ↦ y (u + s), hcurve_u, by simp, fun s hs ↦ hy_maps (add_nonneg hu hs)⟩,
        (hQu_norm_le (y u)).trans (hyu_le.trans hrs_rho)⟩
    rw [hsetₛ] at hmem
    rcases hmem with ⟨z, ⟨⟨w, hw⟩, _⟩, hz_eq⟩
    have hQz : Q z = z := by rw [← hw]; exact ContinuousLinearMap.ext_iff.mp hQ.eq w
    have hgraph_eq : y u = Q (y u) + gₛ (Q (y u)) := by
      rw [show Q (y u) = z by rw [← hz_eq, map_add, hQz, hQgₛ z, add_zero]]; exact hz_eq.symm
    have hgs_yu := hgs_bd (Q (y u)) (((hQu_norm_le (y u)).trans hyu_le).trans_lt hrs_Rgs)
    rw [hQu_norm_val] at hgs_yu
    have hyu2 : |(y u).2| ≤ (1 / 2) * |(y u).1| := by
      have hyu_snd : (y u).2 = (gₛ (Q (y u))).2 := by
        have h2 := congrArg Prod.snd hgraph_eq; simpa [Q] using h2
      rw [hyu_snd]; exact (le_max_right _ _).trans hgs_yu
    have hyu_norm : ‖y u‖ = |(y u).1| := by
      change max |(y u).1| |(y u).2| = |(y u).1|
      exact max_eq_left (by linarith [abs_nonneg (y u).1])
    exact ⟨hgraph_eq, hyu2, hyu_norm⟩
  have hy_trap : ∀ t ≥ 0, ‖y t‖ < r_s := fun t ht ↦ by
    by_contra hnot; push Not at hnot
    obtain ⟨T, hT, hT_eq, hlt_before⟩ := exists_first_ge_of_continuousOn ht
      ((hy_cont.mono Icc_subset_Ici_self).norm)
      (by rw [hy0_norm]; exact half_lt_self hr_s) hnot
    have hle_Icc : ∀ u ∈ Icc 0 T, ‖y u‖ ≤ r_s := fun u hu ↦
      hu.2.eq_or_lt.elim (fun h ↦ h ▸ hT_eq.le) fun hlt ↦ (hlt_before u ⟨hu.1, hlt⟩).le
    have hy1_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (V := fun u ↦ (y u).1 ^ 2) (V' := fun u ↦ 2 * (y u).1 * (G (y u)).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.comp_continuousOn
        (hy_cont.mono Icc_subset_Ici_self) |>.fun_pow 2)
      (fun u hu ↦ by
        have hdu : HasDerivWithinAt (fun s ↦ (y s).1) (G (y u)).1 (Ici u) u :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
            ((hy_curve' u hu.1).mono (Ici_subset_Ici.mpr hu.1))
        exact (hdu.fun_pow 2).congr_deriv (by simp only [Nat.add_one_sub_one, pow_one]; ring))
      (fun u hu ↦ by
        have hu_le := hle_Icc u (Ico_subset_Icc_self hu)
        obtain ⟨_, _, hyu_norm⟩ := hshift_graph u hu.1 hu_le
        have hrem1 : |(G (y u)).1 - l₁ * (y u).1| ≤ (-l₁ / 4) * |(y u).1| := by
          rw [← (by simp [A] : (A (y u)).1 = l₁ * (y u).1), ← hyu_norm]
          exact (le_max_left _ _).trans (hG_rem_bd (y u) (hu_le.trans_lt hrs_Rrem))
        have hprod : |(y u).1 * ((G (y u)).1 - l₁ * (y u).1)| ≤ (-l₁ / 4) * (y u).1 ^ 2 := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left hrem1 (abs_nonneg _)).trans_eq (by rw [← sq_abs]; ring)
        have h1 := (abs_le.mp hprod).2
        have hdec : 2 * (y u).1 * (G (y u)).1 ≤ (3 / 2) * l₁ * (y u).1 ^ 2 := by
          rw [show (G (y u)).1 = l₁ * (y u).1 + ((G (y u)).1 - l₁ * (y u).1) by ring]; linarith
        simpa using hdec.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))
      ⟨hT.1.le, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, sub_zero] at hy1_le
    obtain ⟨_, _, hT_norm⟩ := hshift_graph T hT.1.le hT_eq.le
    have hyT1_sq : (y T).1 ^ 2 ≤ δₛ ^ 2 := by
      calc (y T).1 ^ 2 ≤ (y 0).1 ^ 2 := hy1_le
        _ = (σ * σ) * δₛ ^ 2 := by rw [hy0_fst]; ring
        _ = δₛ ^ 2 := by rw [hσ_sq, one_mul]
    have hT_le_delta : |(y T).1| ≤ δₛ := by
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq hδₛ.le] using Real.sqrt_le_sqrt hyT1_sq
    have hδ_eq : δₛ = r_s / 2 := rfl
    linarith [hT_norm, hT_eq, hδ_eq]
  have hy_W : ∀ t ≥ 0, y t ∈ W := fun t ht ↦
    hRW_sub (by rw [Metric.mem_ball, dist_zero_right]; exact (hy_trap t ht).trans hrs_RW)
  have hy_graph_all : ∀ t ≥ 0,
      y t = Q (y t) + gₛ (Q (y t)) ∧ |(y t).2| ≤ (1 / 2) * |(y t).1| ∧ ‖y t‖ = |(y t).1| :=
    fun t ht ↦ hshift_graph t ht (hy_trap t ht).le
  have hy_ne : ∀ t ≥ 0, y t ≠ 0 :=
    ne_zero_of_isGlobalForwardODESol_of_locallyLipschitzOn h0W hG0
      (locallyLipschitzOn_of_contDiffOn hW hG_c1) ⟨rfl, hy_W, hy_curve'⟩
      (fun h0 ↦ by rw [h0, norm_zero] at hy0_norm; linarith)
  have hy1_ne : ∀ t ≥ 0, (y t).1 ≠ 0 := fun t ht h0 ↦ by
    have hnorm := (hy_graph_all t ht).2.2; rw [h0, abs_zero, norm_eq_zero] at hnorm
    exact hy_ne t ht hnorm
  have hG_ne : ∀ t ≥ 0, G (y t) ≠ 0 := fun t ht h0 ↦ by
    have h1 : |(G (y t)).1 - l₁ * (y t).1| ≤ (-l₁ / 4) * |(y t).1| := by
      rw [← (by simp [A] : (A (y t)).1 = l₁ * (y t).1), ← (hy_graph_all t ht).2.2]
      exact (le_max_left _ _).trans (hG_rem_bd (y t) ((hy_trap t ht).trans hrs_Rrem))
    rw [h0, Prod.fst_zero, zero_sub, abs_neg, abs_mul, abs_of_neg hl₁] at h1
    nlinarith [abs_pos.mpr (hy1_ne t ht)]
  have hy_sign : ∀ t ≥ 0, 0 < σ * (y t).1 := fun t ht ↦ by
    have hcont_f : ContinuousOn (fun s ↦ σ * (y s).1) (Ici 0) :=
      continuousOn_const.mul ((ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.comp_continuousOn hy_cont)
    have h0_pos : 0 < σ * (y 0).1 := by
      rw [hy0_fst, ← mul_assoc, hσ_sq, one_mul]; exact hδₛ
    by_contra hle; push Not at hle
    rcases (isPreconnected_Ici.image _ hcont_f).Icc_subset
        (Set.mem_image_of_mem _ ht) (Set.mem_image_of_mem _ (le_rfl : (0 : ℝ) ∈ Ici 0))
        ⟨hle, h0_pos.le⟩ with ⟨s, hs, hseq⟩
    rcases mul_eq_zero.mp hseq with hσ0 | hy0'
    · rcases hσ with rfl | rfl <;> norm_num at hσ0
    · exact hy1_ne s hs hy0'
  have hy_tend : Filter.Tendsto y Filter.atTop (𝓝 0) :=
    htendₛ y hy_curve fun t ht ↦ Metric.ball_subset_closedBall <| by
      rw [Metric.mem_ball, dist_zero_right]
      exact (hy_trap t ht).trans_le ((min_le_left _ _).trans_lt (half_lt_self hrₛ)).le
  have hy2_ratio : Filter.Tendsto (fun t ↦ (y t).2 / |(y t).1|) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
      ((Asymptotics.isLittleO_iff.mp hgₛ_fderiv.isLittleO) (half_pos hε))
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hy_tend ρ hρ
    refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
    have htn : 0 ≤ t := (le_max_right T₀ 0).trans ht
    have hQu_dist : dist (Q (y t)) 0 < ρ := by
      have hyt := hT₀ t ((le_max_left T₀ 0).trans ht)
      rw [dist_zero_right] at hyt ⊢; exact (hQu_norm_le (y t)).trans_lt hyt
    have hgs_bd' : ‖gₛ (Q (y t))‖ ≤ (ε / 2) * |(y t).1| := by
      have h1 := hρ_ball (y := Q (y t)) hQu_dist
      simp only [hgₛ_zero, zero_apply, sub_zero, hQu_norm_val] at h1; exact h1
    have hy2_abs : |(y t).2| ≤ (ε / 2) * |(y t).1| := by
      have hyu_snd : (y t).2 = (gₛ (Q (y t))).2 := by
        have h2 := congrArg Prod.snd (hy_graph_all t htn).1; simpa [Q] using h2
      rw [hyu_snd]; exact (le_max_right _ _).trans hgs_bd'
    rw [Real.dist_eq, sub_zero, abs_div, abs_abs]
    exact (div_le_iff₀ (abs_pos.mpr (hy1_ne t htn))).mpr hy2_abs |>.trans_lt (half_lt_self hε)
  have hunit_tend :
      Filter.Tendsto (fun t ↦ |(y t).1|⁻¹ • y t) Filter.atTop (𝓝 (σ, 0)) := by
    have h1 : Filter.Tendsto (fun t ↦ |(y t).1|⁻¹ * (y t).1) Filter.atTop (𝓝 σ) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      have hpos := hy_sign t ht
      rcases hσ with rfl | rfl
      · rw [one_mul] at hpos; rw [abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
      · have hneg : (y t).1 < 0 := by linarith
        rw [abs_of_neg hneg]; field_simp [hneg.ne]
    exact h1.prodMk_nhds (hy2_ratio.congr fun t ↦ by simp [smul_eq_mul, div_eq_inv_mul])
  exact ⟨y, hy_W, hy_curve', fun t ht ↦ ⟨hy_ne t ht, hG_ne t ht⟩, hy_sign, hy_tend, hunit_tend⟩

private lemma isSaddle_of_diag_opposite {g : E2 → E2} {V : Set E2} {l₁ l₂ : ℝ}
    (hV : IsOpen V) (h0V : (0 : E2) ∈ V) (hg_c1 : ContDiffOn ℝ 1 g V)
    (hg0 : g 0 = 0) (hg' : HasFDerivAt g (Matrix.toEuclideanCLM (𝕜 := ℝ) !![l₁, 0; 0, l₂]) 0)
    (hl₁ : l₁ < 0) (hl₂ : 0 < l₂) :
    IsSaddle g V 0 := by
  let W : Set (ℝ × ℝ) := e2EquivProd.symm ⁻¹' V
  let G : (ℝ × ℝ) → (ℝ × ℝ) := fun z ↦ e2EquivProd (g (e2EquivProd.symm z))
  have hW : IsOpen W := e2EquivProd.symm.continuous.isOpen_preimage V hV
  have h0W : (0 : ℝ × ℝ) ∈ W := by change e2EquivProd.symm 0 ∈ V; rw [map_zero]; exact h0V
  have hG_c1 : ContDiffOn ℝ 1 G W := (e2EquivProd : E2 →L[ℝ] (ℝ × ℝ)).contDiff.comp_contDiffOn
    (hg_c1.comp (e2EquivProd.symm : (ℝ × ℝ) →L[ℝ] E2).contDiff.contDiffOn (Set.mapsTo_preimage _ V))
  have hG0 : G 0 = 0 := by
    change e2EquivProd (g (e2EquivProd.symm 0)) = 0; rw [map_zero, hg0, map_zero]
  have hG' : HasFDerivAt G (ODE.prodMatrixCLM !![l₁, 0; 0, l₂]) 0 := by
    have hclm : ODE.prodMatrixCLM !![l₁, 0; 0, l₂] =
        (e2EquivProd : E2 →L[ℝ] (ℝ × ℝ)).comp
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) !![l₁, 0; 0, l₂]).comp
            (e2EquivProd.symm : (ℝ × ℝ) →L[ℝ] E2)) := by
      refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_ <;> · simp; ring
    have hg'_pt : HasFDerivAt g (Matrix.toEuclideanCLM (𝕜 := ℝ) !![l₁, 0; 0, l₂])
        (e2EquivProd.symm 0) := by rw [map_zero]; exact hg'
    rw [hclm]
    exact e2EquivProd.hasFDerivAt.comp 0 (hg'_pt.comp 0 e2EquivProd.symm.hasFDerivAt)
  obtain ⟨yIn₀, hyIn₀_W, hyIn₀_d, hyIn₀_ne, hyIn₀_sgn, hyIn₀_tend, hyIn₀_unit⟩ :=
    stable_branch_of_diag_saddle hW h0W hG_c1 hG0 hG' hl₁ hl₂ 1 (Or.inl rfl)
  obtain ⟨yIn₁, hyIn₁_W, hyIn₁_d, hyIn₁_ne, hyIn₁_sgn, hyIn₁_tend, hyIn₁_unit⟩ :=
    stable_branch_of_diag_saddle hW h0W hG_c1 hG0 hG' hl₁ hl₂ (-1) (Or.inr rfl)
  let swap : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  let W' : Set (ℝ × ℝ) := swap ⁻¹' W
  let H : (ℝ × ℝ) → (ℝ × ℝ) := fun z ↦ swap ((-G) (swap z))
  have hW' : IsOpen W' := swap.continuous.isOpen_preimage W hW
  have h0W' : (0 : ℝ × ℝ) ∈ W' := by simpa [W'] using h0W
  have hH_c1 : ContDiffOn ℝ 1 H W' := (swap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).contDiff.comp_contDiffOn
    (hG_c1.neg.comp (swap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).contDiff.contDiffOn (Set.mapsTo_preimage _ W))
  have hH0 : H 0 = 0 := by simp [H, hG0]
  have hH' : HasFDerivAt H (ODE.prodMatrixCLM !![-l₂, 0; 0, -l₁]) 0 := by
    have hclm : ODE.prodMatrixCLM !![-l₂, 0; 0, -l₁] =
        (swap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
          ((-ODE.prodMatrixCLM !![l₁, 0; 0, l₂]).comp (swap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) := by
      refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_ <;> simp [swap]
    rw [hclm]
    exact swap.hasFDerivAt.comp 0
      ((by simpa using hG'.neg : HasFDerivAt (-G) (-ODE.prodMatrixCLM !![l₁, 0; 0, l₂])
        (swap 0)).comp 0 swap.hasFDerivAt)
  obtain ⟨yOut₀, hyOut₀_W, hyOut₀_d, hyOut₀_ne, hyOut₀_sgn, hyOut₀_tend, hyOut₀_unit⟩ :=
    stable_branch_of_diag_saddle hW' h0W' hH_c1 hH0 hH' (neg_lt_zero.mpr hl₂)
      (neg_pos.mpr hl₁) 1 (Or.inl rfl)
  obtain ⟨yOut₁, hyOut₁_W, hyOut₁_d, hyOut₁_ne, hyOut₁_sgn, hyOut₁_tend, hyOut₁_unit⟩ :=
    stable_branch_of_diag_saddle hW' h0W' hH_c1 hH0 hH' (neg_lt_zero.mpr hl₂)
      (neg_pos.mpr hl₁) (-1) (Or.inr rfl)
  let Fout : (ℝ × ℝ) ≃L[ℝ] E2 := swap.trans e2EquivProd.symm
  have hexp_unit : ∀ (a b θ : ℝ), a ^ 2 + b ^ 2 = 1 →
      (⟨a, b⟩ : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) →
      e2EquivComplex (unitDir (e2EquivProd.symm (a, b))) = Complex.exp ((θ : ℂ) * Complex.I) := by
    intro a b θ hab hexp
    have hsq : ‖e2EquivProd.symm (a, b)‖ ^ 2 = 1 := by rw [norm_sq_e2]; simpa using hab
    have hnorm : ‖e2EquivProd.symm (a, b)‖ = 1 := by
      nlinarith [norm_nonneg (e2EquivProd.symm (a, b))]
    rw [unitDir_def, hnorm, inv_one, one_smul, ← hexp]; apply Complex.ext <;> simp
  have hexp0 := hexp_unit 1 0 0 (by norm_num) (Complex.ext (by simp) (by simp))
  have hexp_half := hexp_unit 0 1 (Real.pi / 2) (by norm_num) (by
    rw [Complex.exp_mul_I]; apply Complex.ext <;> simp)
  have hexp_pi := hexp_unit (-1) 0 Real.pi (by norm_num) (Complex.ext (by simp) (by simp))
  have hexp_three_half := hexp_unit 0 (-1) (3 * Real.pi / 2) (by norm_num) (by
    rw [show ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_mul_I]; apply Complex.ext <;> simp)
  have hpack : ∀ {F : (ℝ × ℝ) ≃L[ℝ] E2} {G' : (ℝ × ℝ) → (ℝ × ℝ)} {vf : E2 → E2}
      {y : ℝ → ℝ × ℝ} {u₀ : ℝ × ℝ} {σ θ : ℝ},
      (∀ z, F (G' z) = vf (F z)) → (∀ w, g w = 0 → vf w = 0) → (∀ t ≥ 0, F (y t) ∈ V) →
      (∀ t ≥ 0, HasDerivWithinAt y (G' (y t)) (Ici 0) t) →
      (∀ t ≥ 0, y t ≠ 0 ∧ G' (y t) ≠ 0) → (∀ t ≥ 0, 0 < σ * (y t).1) →
      Filter.Tendsto y Filter.atTop (𝓝 0) →
      Filter.Tendsto (fun t ↦ |(y t).1|⁻¹ • y t) Filter.atTop (𝓝 u₀) → u₀ ≠ 0 →
      e2EquivComplex (unitDir (F u₀)) = Complex.exp ((θ : ℂ) * Complex.I) →
      ODE.IsGlobalForwardODESol vf V (F (y 0)) (fun t ↦ F (y t)) ∧
      (∀ t ≥ 0, F (y t) ≠ 0 ∧ g (F (y t)) ≠ 0) ∧
      Filter.Tendsto (fun t ↦ F (y t)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir (F (y t) - 0)))
        Filter.atTop (𝓝 (Complex.exp ((θ : ℂ) * Complex.I))) := by
    intro F G' vf y u₀ σ θ hconj hvf0 hyV hyd hyne hsgn hyt hyu hu₀ hexp
    have hsol : ODE.IsGlobalForwardODESol vf V (F (y 0)) (fun t ↦ F (y t)) :=
      ⟨rfl, hyV, fun t ht ↦ by
        simpa [Function.comp_def, hconj] using F.hasFDerivAt.comp_hasDerivWithinAt t (hyd t ht)⟩
    have hne : ∀ t ≥ 0, F (y t) ≠ 0 ∧ g (F (y t)) ≠ 0 := fun t ht ↦
      ⟨fun h0 ↦ (hyne t ht).1 (F.map_eq_zero_iff.mp h0), fun hg0' ↦ (hyne t ht).2 <|
        F.map_eq_zero_iff.mp (by rw [hconj, hvf0 _ hg0'])⟩
    have htend : Filter.Tendsto (fun t ↦ F (y t)) Filter.atTop (𝓝 0) := by
      have h1 := (F.continuous.tendsto 0).comp hyt; rwa [map_zero] at h1
    have hpos : ∀ t ≥ 0, 0 < |(y t).1| := fun t ht ↦
      abs_pos.mpr fun h0 ↦ by have := hsgn t ht; rw [h0, mul_zero] at this; linarith
    have hdiv : Filter.Tendsto (fun t ↦ |(y t).1|⁻¹ • F (y t)) Filter.atTop (𝓝 (F u₀)) :=
      ((F.continuous.tendsto u₀).comp hyu).congr fun t ↦ by simp [map_smul]
    have hdir : Filter.Tendsto (fun t ↦ e2EquivComplex (unitDir (F (y t) - 0)))
        Filter.atTop (𝓝 (Complex.exp ((θ : ℂ) * Complex.I))) := by
      have hc := (e2EquivComplex.continuous.tendsto _).comp (tendsto_unitDir_of_tendsto_div
        (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht; exact hpos t ht)
        hdiv (fun h ↦ hu₀ (F.map_eq_zero_iff.mp h)))
      rw [hexp] at hc; simpa only [sub_zero, Function.comp_def] using hc
    exact ⟨hsol, hne, htend, hdir⟩
  have hconj_out : ∀ z, Fout (H z) = (-g) (Fout z) := fun z ↦ by
    change e2EquivProd.symm (swap (swap ((-G) (swap z)))) = (-g) (e2EquivProd.symm (swap z))
    rw [show swap (swap ((-G) (swap z))) = (-G) (swap z) from rfl, Pi.neg_apply]
    dsimp only [G]; rw [map_neg, e2EquivProd.symm_apply_apply]; rfl
  have hIn₀ := hpack (F := e2EquivProd.symm) (G' := G) (vf := g)
    (fun z ↦ e2EquivProd.symm_apply_apply _) (fun _ h ↦ h)
    hyIn₀_W hyIn₀_d hyIn₀_ne hyIn₀_sgn hyIn₀_tend hyIn₀_unit (by norm_num) hexp0
  have hIn₁ := hpack (F := e2EquivProd.symm) (G' := G) (vf := g)
    (fun z ↦ e2EquivProd.symm_apply_apply _) (fun _ h ↦ h)
    hyIn₁_W hyIn₁_d hyIn₁_ne hyIn₁_sgn hyIn₁_tend hyIn₁_unit (by norm_num) hexp_pi
  have hOut₀ := hpack (F := Fout) (G' := H) (vf := -g) hconj_out (fun w h ↦ by simp [h])
    hyOut₀_W hyOut₀_d hyOut₀_ne hyOut₀_sgn hyOut₀_tend hyOut₀_unit (by norm_num) hexp_half
  have hOut₁ := hpack (F := Fout) (G' := H) (vf := -g) hconj_out (fun w h ↦ by simp [h])
    hyOut₁_W hyOut₁_d hyOut₁_ne hyOut₁_sgn hyOut₁_tend hyOut₁_unit (by norm_num) hexp_three_half
  exact ⟨h0V, hg0, fun t ↦ e2EquivProd.symm (yIn₀ t), fun t ↦ e2EquivProd.symm (yIn₁ t),
    fun t ↦ Fout (yOut₀ t), fun t ↦ Fout (yOut₁ t), 0, Real.pi / 2, Real.pi, 3 * Real.pi / 2,
    by positivity, by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    hIn₀.1, hIn₁.1, hOut₀.1, hOut₁.1, hIn₀.2.1, hIn₁.2.1, hOut₀.2.1, hOut₁.2.1,
    hIn₀.2.2.1, hIn₁.2.2.1, hOut₀.2.2.1, hOut₁.2.2.1,
    hIn₀.2.2.2, hOut₀.2.2.2, hIn₁.2.2.2, hOut₁.2.2.2⟩

/-- **Poincaré's criterion (real opposite-sign eigenvalues)**: for a `C¹` planar system at an
equilibrium `p` whose Jacobian has distinct real eigenvalues of opposite signs, `p` is a saddle. -/
theorem theorem_1_ii {f : E2 → E2} {U : Set E2} {p : E2} {lam₁ lam₂ : ℂ}
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ 1 f U) (hfp : IsEquilibrium f p)
    (heig : HasEigenvalues (jacobianMatrix f p) lam₁ lam₂) (hne : lam₁ ≠ lam₂) :
    HasRealOppositeSignEigs lam₁ lam₂ → IsSaddle f U p := by
  have aux : ∀ (μ₁ μ₂ : ℂ), HasEigenvalues (jacobianMatrix f p) μ₁ μ₂ → μ₁ ≠ μ₂ →
      μ₁.im = 0 → μ₂.im = 0 → μ₁.re < 0 → 0 < μ₂.re → IsSaddle f U p := by
    intro μ₁ μ₂ heig' hne' h1im' h2im' hl₁ hl₂
    obtain ⟨P, hP, hconj⟩ := exists_conj_diagonal_of_hasEigenvalues_real_ne
      (jacobianMatrix f p) heig' h1im' h2im' hne'
    obtain ⟨hV, h0V, hg_c1, hg0, hg'⟩ :=
      conj_prep hU hp hf hfp P !![μ₁.re, 0; 0, μ₂.re] hP hconj
    rw [← isSaddle_conj_iff (Matrix.toEuclideanCLE P hP)]
    exact isSaddle_of_diag_opposite hV h0V hg_c1 hg0 hg' hl₁ hl₂
  rintro ⟨h1im, h2im, ⟨hl₁, hl₂⟩ | ⟨hl₁, hl₂⟩⟩
  · exact aux lam₁ lam₂ heig hne h1im h2im hl₁ hl₂
  · exact aux lam₂ lam₁ ⟨by rw [add_comm]; exact heig.1, by rw [mul_comm]; exact heig.2⟩
      hne.symm h2im h1im hl₂ hl₁

/-- **Poincaré's criterion for `C¹` planar systems**: at an equilibrium `p` whose Jacobian
eigenvalues `lam₁, lam₂` are distinct, real same-sign eigenvalues yield a node, real opposite-sign
eigenvalues yield a saddle, and non-real eigenvalues with nonzero real part yield a focus. -/
theorem theorem_1 {f : E2 → E2} {U : Set E2} {p : E2} {lam₁ lam₂ : ℂ}
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ 1 f U) (hfp : IsEquilibrium f p)
    (heig : HasEigenvalues (jacobianMatrix f p) lam₁ lam₂) (hne : lam₁ ≠ lam₂) :
    (HasRealSameSignEigs lam₁ lam₂ → IsNode f U p) ∧
    (HasRealOppositeSignEigs lam₁ lam₂ → IsSaddle f U p) ∧
    (HasNonRealNonzeroReEigs lam₁ lam₂ → IsFocus f U p) :=
  ⟨theorem_1_i hU hp hf hfp heig hne,
   theorem_1_ii hU hp hf hfp heig hne,
   theorem_1_iii hU hp hf hfp heig⟩

/-! ### 5. Linear Systems and the Repeated-Eigenvalue Remark -/

private lemma isAttractingNode_scalar_neg {l : ℝ} (hl : l < 0) :
    IsAttractingNode (Matrix.toEuclideanCLM (𝕜 := ℝ) (l • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      Set.univ 0 := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := l • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let L : E2 →L[ℝ] E2 := Matrix.toEuclideanCLM (𝕜 := ℝ) D
  have hL_apply : ∀ v : E2, L v = l • v := fun v ↦ by ext i; fin_cases i <;> simp [L, D]
  have hinner : ∀ v : E2, inner ℝ v (L v) ≤ -(-l) * ‖v‖ ^ 2 := fun v ↦ by
    rw [hL_apply v, real_inner_smul_right, real_inner_self_eq_norm_sq]; linarith
  have hattr : IsAttractingEquilibrium L Set.univ 0 :=
    isAttractingEquilibrium_of_inner_le isOpen_univ (Set.mem_univ 0) L.contDiff.contDiffOn
      (map_zero L) L.hasFDerivAt (neg_pos.mpr hl) hinner
  refine ⟨hattr, 1, zero_lt_one, Set.subset_univ _, fun x₀ _ hx₀_ne x hx ↦ ?_⟩
  let y : ℝ → E2 := fun t ↦ Real.exp (l * t) • x₀
  have hy_sol : ODE.IsGlobalForwardODESol L Set.univ x₀ y := by
    refine ⟨by simp [y], fun _ _ ↦ Set.mem_univ _, fun t _ ↦ ?_⟩
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (l * s)) (l * Real.exp (l * t)) t :=
      ((hasDerivAt_id' t).const_mul l).exp.congr_deriv (by simp [mul_comm])
    have hsmul := hexp.smul_const x₀
    rw [show L (y t) = (l * Real.exp (l * t)) • x₀ by rw [hL_apply (y t), smul_smul]]
    exact hsmul.hasDerivWithinAt
  have heq : EqOn x y (Ici 0) := ODE.eqOn_Ici_of_locallyLipschitzOn
    (locallyLipschitzOn_of_contDiffOn isOpen_univ L.contDiff.contDiffOn) hx hy_sol
  refine ⟨unitDir (-x₀), norm_unitDir (neg_ne_zero.mpr hx₀_ne), tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  rw [heq ht, hL_apply (y t), smul_smul, show l * Real.exp (l * t) = -((-l) * Real.exp (l * t)) by
    ring, neg_smul, ← smul_neg]
  exact (unitDir_smul_pos (mul_pos (neg_pos.mpr hl) (Real.exp_pos _)) (-x₀)).symm

private lemma isAttractingNode_jordan_neg {l : ℝ} (hl : l < 0) :
    IsAttractingNode (Matrix.toEuclideanCLM (𝕜 := ℝ) !![l, 0; -l, l]) Set.univ 0 := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![l, 0; -l, l]
  let L : E2 →L[ℝ] E2 := Matrix.toEuclideanCLM (𝕜 := ℝ) D
  have hinner : ∀ v : E2, inner ℝ v (L v) ≤ -(-l / 2) * ‖v‖ ^ 2 := fun v ↦ by
    rw [inner_e2_eq, Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply,
      norm_sq_e2]
    simp only [Fin.sum_univ_two, Fin.isValue, D, Matrix.of_apply, cons_val_zero, cons_val_one,
      cons_val_fin_one]
    have hsq : l * (v 0 - v 1) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hl.le (sq_nonneg _)
    nlinarith
  have hattr : IsAttractingEquilibrium L Set.univ 0 :=
    isAttractingEquilibrium_of_inner_le isOpen_univ (Set.mem_univ 0) L.contDiff.contDiffOn
      (map_zero L) L.hasFDerivAt (half_pos (neg_pos.mpr hl)) hinner
  refine ⟨hattr, 1, zero_lt_one, Set.subset_univ _, fun x₀ _ hx₀_ne x hx ↦ ?_⟩
  let y₀ : ℝ := x₀ 0; let y₁ : ℝ := x₀ 1
  let z : ℝ → E2 := fun t ↦
    e2EquivProd.symm (Real.exp (l * t) * y₀, Real.exp (l * t) * (y₁ - l * t * y₀))
  have hz_sol : ODE.IsGlobalForwardODESol L Set.univ x₀ z := by
    refine ⟨by ext i; fin_cases i <;> simp [z, y₀, y₁], fun _ _ ↦ Set.mem_univ _, fun t _ ↦ ?_⟩
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (l * s)) (l * Real.exp (l * t)) t :=
      (((hasDerivAt_id' t).const_mul l).exp).congr_deriv (by simp [mul_comm])
    have hd_lin : HasDerivAt (fun s : ℝ ↦ y₁ - l * s * y₀) (-(l * y₀)) t :=
      ((hasDerivAt_const t y₁).sub (by simpa using (((hasDerivAt_id' t).const_mul l).mul_const
        y₀))).congr_deriv (by ring)
    have hdz := (e2EquivProd.symm : (ℝ × ℝ) →L[ℝ] E2).hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hexp.mul_const y₀) (hexp.mul hd_lin))
    have hLzt : L (z t) = e2EquivProd.symm
        (l * Real.exp (l * t) * y₀,
          (l * Real.exp (l * t)) * (y₁ - l * t * y₀) + Real.exp (l * t) * (-(l * y₀))) := by
      ext i; fin_cases i <;> · simp [L, D, z]; ring
    rw [hLzt]; exact hdz.hasDerivWithinAt
  have heq : EqOn x z (Ici 0) := ODE.eqOn_Ici_of_locallyLipschitzOn
    (locallyLipschitzOn_of_contDiffOn isOpen_univ L.contDiff.contDiffOn) hx hz_sol
  by_cases hy0 : y₀ = 0
  · refine ⟨unitDir (-x₀), norm_unitDir (neg_ne_zero.mpr hx₀_ne), tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    have hLz : L (z t) = (-l * Real.exp (l * t)) • (-x₀) := by
      ext i; fin_cases i
      · simp [L, D, z, hy0, y₀, y₁]
      · simp [L, D, z, hy0, y₀, y₁]; ring
    rw [heq ht, hLz]
    exact (unitDir_smul_pos (mul_pos (neg_pos.mpr hl) (Real.exp_pos _)) (-x₀)).symm
  · let u : E2 := e2EquivProd.symm (0, -(y₀ / |y₀|))
    have hu_sq : ‖u‖ ^ 2 = 1 := by
      rw [norm_sq_e2]; simp [u, div_pow, sq_abs, div_self (sq_pos_of_ne_zero hy0).ne']
    have hu_ne : u ≠ 0 := by
      rw [← norm_ne_zero_iff]; intro h0; rw [h0] at hu_sq; norm_num at hu_sq
    refine ⟨unitDir u, norm_unitDir hu_ne, ?_⟩
    let r : ℝ → ℝ := fun t ↦ l ^ 2 * t * Real.exp (l * t) * |y₀|
    have hr_pos : ∀ᶠ t in Filter.atTop, 0 < r t := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have := sq_pos_of_ne_zero hl.ne; have := abs_pos.mpr hy0; positivity
    have hdiv_tend : Filter.Tendsto (fun t ↦ (r t)⁻¹ • L (x t)) Filter.atTop (𝓝 u) := by
      have h0 : Filter.Tendsto (fun t : ℝ ↦ (y₀ / (l * |y₀|)) * t⁻¹) Filter.atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_const_nhds (x := y₀ / (l * |y₀|))).mul tendsto_inv_atTop_zero
      have h1 : Filter.Tendsto (fun t : ℝ ↦ ((y₁ - y₀) / (l * |y₀|)) * t⁻¹ - y₀ / |y₀|)
          Filter.atTop (𝓝 (-(y₀ / |y₀|))) := by
        simpa only [mul_zero, zero_sub] using
          ((tendsto_const_nhds (x := (y₁ - y₀) / (l * |y₀|))).mul tendsto_inv_atTop_zero).sub
            (tendsto_const_nhds (x := y₀ / |y₀|))
      refine ((e2EquivProd.symm.continuous.tendsto _).comp (h0.prodMk_nhds h1)).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      rw [heq ht.le]; ext i; fin_cases i
      · simp [L, D, z, r]; field_simp [hl.ne, ht.ne', (abs_pos.mpr hy0).ne']
      · simp [L, D, z, r]; field_simp [hl.ne, ht.ne', (abs_pos.mpr hy0).ne']; ring
    exact tendsto_unitDir_of_tendsto_div hr_pos hdiv_tend hu_ne

/-- **Linear repeated-eigenvalue attracting node**: a planar linear system `dx/dt = A x` with a
repeated negative real eigenvalue `l < 0` has an attracting node at the origin `0`. -/
theorem linear_repeated_real_attractingNode {A : Matrix (Fin 2) (Fin 2) ℝ} {l : ℝ}
    (hl : l < 0) (heig : HasEigenvalues A l l) :
    IsAttractingNode (Matrix.toEuclideanCLM (𝕜 := ℝ) A) Set.univ 0 := by
  rcases exists_conj_jordan_of_repeated_real A heig hl.ne with rfl | ⟨P, hP, hconj⟩
  · exact isAttractingNode_scalar_neg hl
  · let Pe : E2 ≃L[ℝ] E2 := Matrix.toEuclideanCLE P hP
    rw [← isAttractingNode_conj_iff Pe]
    have hconj_fn : (fun y : E2 ↦ Pe.symm (Matrix.toEuclideanCLM (𝕜 := ℝ) A (0 + Pe y))) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (P⁻¹ * A * P) := by
      ext y i
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, zero_add] using
        congrFun (congrArg (fun (T : E2 →L[ℝ] E2) ↦ (T y : Fin 2 → ℝ))
          (toEuclideanCLE_conj_toEuclideanCLM (J := A) hP)) i
    rw [hconj_fn, hconj]
    simpa only [Set.preimage_univ] using isAttractingNode_jordan_neg hl

/-- **Linear repeated-eigenvalue repelling node**: a planar linear system `dx/dt = A x` with a
repeated positive real eigenvalue `0 < l` has a repelling node at the origin `0`. -/
theorem linear_repeated_real_repellingNode {A : Matrix (Fin 2) (Fin 2) ℝ} {l : ℝ}
    (hl : 0 < l) (heig : HasEigenvalues A l l) :
    IsRepellingNode (Matrix.toEuclideanCLM (𝕜 := ℝ) A) Set.univ 0 := by
  have hneg : -(Matrix.toEuclideanCLM (𝕜 := ℝ) A : E2 → E2) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (-A) := by ext v i; simp
  rw [isRepellingNode_iff, hneg]
  exact linear_repeated_real_attractingNode (neg_lt_zero.mpr hl)
    (by simpa [Complex.ofReal_neg] using hasEigenvalues_neg heig)

/-- **Linear repeated-eigenvalue node**: a planar linear system `dx/dt = A x` with a repeated
nonzero real eigenvalue `l ≠ 0` has a node at `0`. -/
theorem linear_repeated_real_node {A : Matrix (Fin 2) (Fin 2) ℝ} {l : ℝ}
    (hl : l ≠ 0) (heig : HasEigenvalues A l l) :
    IsNode (Matrix.toEuclideanCLM (𝕜 := ℝ) A) Set.univ 0 :=
  (lt_or_gt_of_ne hl).elim (fun h ↦ Or.inl (linear_repeated_real_attractingNode h heig))
    fun h ↦ Or.inr (linear_repeated_real_repellingNode h heig)

/-- **Poincaré's criterion for planar linear systems**: for any planar linear system `dx/dt = A x`
without assuming distinctness `lam₁ ≠ lam₂`, the origin `0` is a node under `HasRealSameSignEigs`,
a saddle under `HasRealOppositeSignEigs`, and a focus under `HasNonRealNonzeroReEigs`. -/
theorem linear_poincare_criterion {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℂ}
    (heig : HasEigenvalues A lam₁ lam₂) :
    (HasRealSameSignEigs lam₁ lam₂ → IsNode (Matrix.toEuclideanCLM (𝕜 := ℝ) A) Set.univ 0) ∧
    (HasRealOppositeSignEigs lam₁ lam₂ → IsSaddle (Matrix.toEuclideanCLM (𝕜 := ℝ) A) Set.univ 0) ∧
    (HasNonRealNonzeroReEigs lam₁ lam₂ →
      IsFocus (Matrix.toEuclideanCLM (𝕜 := ℝ) A) Set.univ 0) := by
  let L : E2 →L[ℝ] E2 := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hjac : jacobianMatrix L 0 = A := by
    rw [jacobianMatrix_def, L.hasFDerivAt.fderiv]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply A
  have heig' : HasEigenvalues (jacobianMatrix L 0) lam₁ lam₂ := by rw [hjac]; exact heig
  by_cases hne : lam₁ ≠ lam₂
  · exact theorem_1 isOpen_univ (Set.mem_univ 0) L.contDiff.contDiffOn (map_zero L) heig' hne
  · push Not at hne; subst hne
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨him, _, hsign⟩
      have hl_ne : lam₁.re ≠ 0 := by rcases hsign with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      exact linear_repeated_real_node hl_ne
        (by simpa [← (Complex.ext rfl him : lam₁ = (lam₁.re : ℂ))] using heig)
    · rintro ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> linarith
    · rintro ⟨him, _, _, _⟩
      exact absurd (by simpa using congrArg Complex.im heig.1 : lam₁.im + lam₁.im = 0)
        fun h ↦ him (by linarith)


end Papers.arxiv_2503_04109

end
