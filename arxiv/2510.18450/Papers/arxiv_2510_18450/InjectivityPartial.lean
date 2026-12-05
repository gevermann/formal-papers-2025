module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sombuddha Bhattacharyya, Tuhin Mondal,
   Suman Kumar Sahoo, "The Momentum Light Ray Transform", arXiv:2510.18450v1,
   https://arxiv.org/abs/2510.18450v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18450.InjectivityPartial.TimeMoments

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Partial-Sphere Kernel and Injectivity of the MLRT (`n ≥ 3`)

This module establishes the partial-sphere kernel characterization `mlrtSphere_partial_ker`
(`Theorem \ref{thm_partsph}` of `arXiv:2510.18450`) for all tensor ranks `m ≥ 0`, spatial
dimensions `n ≥ 3`, and speeds `c > 0`, together with explicit specializations for `m = 0, 1, 2`
and a counterexample (`step2_decomp_literal_coeff_false`) to the literal Step 2 scalar factor
`(n - 1/c^2)^{-1}` at `main_mlrt_final.tex:723`.

To repair the `k = m - 1` moment gap in Step 3 of the source proof (`main_mlrt_final.tex:752-766`),
the proof combines `InjectivityPartial.TimeMoments` (time-moment strong induction, great-circle
trigonometric-polynomial continuation on `𝕊^{n-1} ∩ ξ^⊥`), hyperplane Paley–Wiener analytic
continuation on `orthogonalHyperplane ω`, and spherical injectivity of `spatialMRT` under
standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace Topology

section Helpers

private lemma abs_gt_notMem_Icc_p {S s : ℝ} (hs : s ∉ Icc (-S) S) : S < |s| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with h | h <;> [exact lt_abs.mpr (Or.inr (by linarith)); exact lt_abs.mpr (Or.inl h)]

private lemma lightDir_time_space_eq_p {n : ℕ} (t : ℝ) (x : SpaceVec n) :
    lightDir t x = t • EuclideanSpace.single 0 (1 : ℝ) + lightDirLinearCLM n x := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp

private lemma continuous_lightDir_line_p {n : ℕ} (x : SpaceVec n) :
    Continuous (fun t : ℝ ↦ lightDir t x) := by
  simp_rw [lightDir_time_space_eq_p]
  exact (continuous_id.smul continuous_const).add continuous_const

private noncomputable def symProdDeltaPowCLM_p (n : ℕ) :
    ∀ (q m : ℕ), ((SpaceVec n) [×m]→L[ℝ] ℂ) →L[ℂ] ((SpaceVec n) [×(m + 2 * q)]→L[ℝ] ℂ)
  | 0, _ => ContinuousLinearMap.id ℂ _
  | q + 1, m => (symProdCLM (m + 2 * q) (euclideanDelta n)).comp (symProdDeltaPowCLM_p n q m)

private lemma symProdDeltaPowCLM_p_apply (n : ℕ) :
    ∀ (q m : ℕ) (u : (SpaceVec n) [×m]→L[ℝ] ℂ),
      symProdDeltaPowCLM_p n q m u = symProdDeltaPow n q u
  | 0, _, _ => by simp [symProdDeltaPowCLM_p]
  | q + 1, m, u => by
    rw [symProdDeltaPowCLM_p, ContinuousLinearMap.comp_apply, symProdCLM_apply,
      symProdDeltaPowCLM_p_apply n q m u, symProdDeltaPow_succ, symProdDelta_def]

private lemma spatialMRT_neg_dir_p {n l k : ℕ}
    {g : SpaceVec n → (SpaceVec n) [×l]→L[ℝ] ℂ} (x w : SpaceVec n) :
    spatialMRT l k g x (-w) = (-1 : ℂ) ^ (k + l) * spatialMRT l k g x w := by
  rw [spatialMRT_apply, spatialMRT_apply]
  have hneg : (fun s : ℝ ↦ (s : ℂ) ^ k * g (x + s • (-w)) (fun _ ↦ -w)) = fun s : ℝ ↦
      (-1 : ℂ) ^ (k + l) * (((-s : ℝ) : ℂ) ^ k * g (x + (-s) • w) (fun _ ↦ w)) := by
    ext s
    have hsmul : g (x + s • (-w)) (fun _ ↦ -w) = (-1 : ℂ) ^ l * g (x + (-s) • w) (fun _ ↦ w) := by
      rw [smul_neg, ← neg_smul, show (fun _ : Fin l ↦ -w) = fun _ ↦ (-1 : ℝ) • w from by
          ext; simp, (g _).map_smul_univ, Finset.prod_const, Finset.card_fin, Complex.real_smul]
      norm_cast
    rw [hsmul, show (s : ℂ) ^ k = (-1 : ℂ) ^ k * ((-s : ℝ) : ℂ) ^ k from by
      rw [← mul_pow]; simp, pow_add]; ring
  rw [hneg, integral_const_mul,
    integral_neg_eq_self (fun a : ℝ ↦ (a : ℂ) ^ k * g (x + a • w) (fun _ ↦ w))]

private lemma one_add_neg_one_pow_p (e : ℕ) :
    (1 : ℂ) + (-1 : ℂ) ^ e = if e % 2 = 0 then 2 else 0 := by
  split_ifs with h
  · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h; rw [pow_mul, neg_one_sq, one_pow]; norm_num
  · rw [show e = 2 * (e / 2) + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow, pow_one,
      one_mul]; norm_num

private noncomputable def orthogonalHyperplaneNegEquiv {n : ℕ} (ω : SpaceVec n) :
    ↥(orthogonalHyperplane (-ω)) ≃ₗᵢ[ℝ] ↥(orthogonalHyperplane ω) where
  toFun y := ⟨y.1, (mem_orthogonalHyperplane_iff ω y.1).mpr
    (by simpa [inner_neg_right] using (mem_orthogonalHyperplane_iff (-ω) y.1).mp y.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y.1, (mem_orthogonalHyperplane_iff (-ω) y.1).mpr
    (by simpa [inner_neg_right] using (mem_orthogonalHyperplane_iff ω y.1).mp y.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

private lemma hasCompactSupport_spatialMRT_subspace {n l k : ℕ}
    {g : SpaceVec n → (SpaceVec n) [×l]→L[ℝ] ℂ} (hg : IsSmoothCompactSpatialTensor n l g)
    (S : Submodule ℝ (SpaceVec n)) (w : SpaceVec n) (horth : ∀ z : ↥S, ⟪z.1, w⟫_ℝ = 0) :
    HasCompactSupport (fun y : ↥S ↦ spatialMRT l k g y.1 w) := by
  obtain ⟨R, hR⟩ := hg.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : SpaceVec n)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ↥S) R) fun z hz ↦ ?_
  rw [Function.mem_support] at hz; rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt; rw [not_le] at hlt
  have hz_norm : R < ‖z.1‖ := hlt
  have hg0 : ∀ s : ℝ, g (z.1 + s • w) = 0 := fun s ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ by
    have hb := hR hm; rw [Metric.mem_closedBall, dist_zero_right] at hb
    have hsq : ‖z.1 + s • w‖ ^ 2 = ‖z.1‖ ^ 2 + ‖s • w‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, horth z, mul_zero, mul_zero, add_zero]
    nlinarith [sq_nonneg ‖s • w‖, norm_nonneg (z.1 + s • w), norm_nonneg z.1]
  exact hz (by simp [spatialMRT_apply, hg0])

end Helpers

section PartialSphereKernel

private lemma timeMoment_parity_sum_eq_zero_partial {n m r : ℕ} (hn : 3 ≤ n) {c δ : ℝ}
    (hδ : 0 < δ) {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1)
    {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ} (hA : IsSmoothCompactSymTensor n m A)
    (hmk : ∀ k ≤ m, ∀ (tx : Spacetime n), ∀ ω ∈ sphereBall ω₀ δ, mlrt c m k A tx ω = 0)
    (ih : ∀ q < r, ∀ y : SpaceVec n, timeMomentTensor q A y = 0)
    {d : ℕ} (hd1 : d ≤ 1) (hdm : d ≤ m) (y : SpaceVec n) :
    (∑ j : Fin ((m - d) / 2 + 1),
      (((Nat.choose m ((m - d) - 2 * j.1) : ℝ) * c ^ (2 * j.1 + d) : ℝ) : ℂ) •
        (symProdDeltaPow n j.1 (spacetimeToSpatialSlice ((m - d) - 2 * j.1) (by omega)
          (timeMomentTensor r A y))).domDomCongr
          (finCongr (by omega : (m - d) - 2 * j.1 + 2 * j.1 = m - d))) = 0 := by
  let B := timeMomentTensor r A
  have hB_cd := contDiff_timeMomentTensor r hA
  have hB_cpt := hasCompactSupport_timeMomentTensor r hA
  have hB_sym := timeMomentTensor_mem_symmetricTensorSpace r hA
  let g : (l : ℕ) → l ≤ m → SpaceVec n → (SpaceVec n) [×l]→L[ℝ] ℂ :=
    fun l hl z ↦ spacetimeToSpatialSlice l hl (B z)
  have hg_sp : ∀ (l : ℕ) (hl : l ≤ m), IsSmoothCompactSpatialTensor n l (g l hl) := fun l hl ↦ by
    rw [show g l hl = fun z ↦ spacetimeToSpatialSliceCLM n m l hl (B z) from by ext z v; simp [g]]
    exact ⟨((spacetimeToSpatialSliceCLM n m l hl).restrictScalars ℝ).contDiff.comp hB_cd,
      hB_cpt.comp_left (spacetimeToSpatialSliceCLM n m l hl).map_zero, fun z ↦ by
        rw [spacetimeToSpatialSliceCLM_apply]
        exact spacetimeToSpatialSlice_mem_symmetricTensorSpace hl (hB_sym z)⟩
  let a : Fin ((m - d) / 2 + 1) → ℝ :=
    fun j ↦ (Nat.choose m ((m - d) - 2 * j.1) : ℝ) * c ^ (2 * j.1 + d)
  let L : ((Spacetime n) [×m]→L[ℝ] ℂ) →L[ℂ] ((SpaceVec n) [×(m - d)]→L[ℝ] ℂ) :=
    ∑ j : Fin ((m - d) / 2 + 1), (a j : ℂ) •
      ((domDomCongrCLM (finCongr (by omega : (m - d) - 2 * j.1 + 2 * j.1 = m - d))).comp
        ((symProdDeltaPowCLM_p n j.1 ((m - d) - 2 * j.1)).comp
          (spacetimeToSpatialSliceCLM n m ((m - d) - 2 * j.1) (by omega))))
  let G : SpaceVec n → (SpaceVec n) [×(m - d)]→L[ℝ] ℂ := fun z ↦ L (B z)
  have hG_sp : IsSmoothCompactSpatialTensor n (m - d) G :=
    ⟨(L.restrictScalars ℝ).contDiff.comp hB_cd, hB_cpt.comp_left L.map_zero, fun z ↦ by
      dsimp only [G, L]; rw [sum_apply]
      refine Submodule.sum_mem _ fun j _ ↦ by
        rw [smul_apply]; refine Submodule.smul_mem _ _ ?_
        simp only [ContinuousLinearMap.comp_apply, spacetimeToSpatialSliceCLM_apply,
          symProdDeltaPowCLM_p_apply, domDomCongrCLM_apply]
        exact domDomCongr_mem_symmetricTensorSpace _ (symProdDeltaPow_mem_symmetricTensorSpace n
          j.1 (spacetimeToSpatialSlice_mem_symmetricTensorSpace (by omega) (hB_sym z)))⟩
  have hG_eval : ∀ (z w : SpaceVec n), ‖w‖ = 1 →
      G z (fun _ ↦ w) = ∑ j : Fin ((m - d) / 2 + 1), (a j : ℂ) *
        g ((m - d) - 2 * j.1) (by omega) z (fun _ ↦ w) := fun z w hw ↦ by
    simp only [G, L, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      spacetimeToSpatialSliceCLM_apply, symProdDeltaPowCLM_p_apply, domDomCongrCLM_apply,
      smul_eq_mul, ContinuousMultilinearMap.domDomCongr_apply]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg ((a j : ℂ) * ·)
      (symProdDeltaPow_apply_of_norm_one j.1 (g ((m - d) - 2 * j.1) (by omega) z) hw)
  have hpart : ∀ (k : ℕ) (hk : k ≤ m) (x : SpaceVec n), ∀ ω ∈ sphereBall ω₀ δ,
      (∑ l : Fin (m + 1), ((Nat.choose m l.1 : ℝ) * c ^ (m - l.1) : ℂ) *
        spatialMRT l.1 k (fun z ↦ spacetimeToSpatialSlice l.1 (Nat.le_of_lt_succ l.isLt) (B z))
          x ω) = 0 := by
    intro k hk x ω hω
    have hω_ne : ω ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [((mem_sphereBall_iff ω₀ δ ω).mp hω).1]; exact one_ne_zero)
    have hpt : (fun s : ℝ ↦ (s : ℂ) ^ k * B (x + s • ω) (fun _ ↦ lightDir c ω)) =
        fun s : ℝ ↦ ∑ l : Fin (m + 1), ((Nat.choose m l.1 : ℝ) * c ^ (m - l.1) : ℂ) *
          ((s : ℂ) ^ k * g l.1 (Nat.le_of_lt_succ l.isLt) (x + s • ω) (fun _ ↦ ω)) := by
      ext s; rw [apply_lightDir_eq_sum_spacetimeToSpatialSlice (hB_sym _) c ω, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; dsimp only [g]; push_cast; ring
    have hint := integral_finsetSum (Finset.univ : Finset (Fin (m + 1))) fun l _ ↦
      (integrable_spatialMRT_integrand k (hg_sp l.1 (Nat.le_of_lt_succ l.isLt)) x
        hω_ne).const_mul ((Nat.choose m l.1 : ℝ) * c ^ (m - l.1) : ℂ)
    have hsum_eq : (∑ l : Fin (m + 1), ((Nat.choose m l.1 : ℝ) * c ^ (m - l.1) : ℂ) *
          spatialMRT l.1 k (fun z ↦ g l.1 (Nat.le_of_lt_succ l.isLt) z) x ω) =
        ∫ s : ℝ, (s : ℂ) ^ k * B (x + s • ω) (fun _ ↦ lightDir c ω) := by
      rw [hpt, hint]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_const_mul, ← spatialMRT_apply]
    exact hsum_eq.trans (timeMoment_orth_vanish_partial hA hmk r ih hk x hω)
  have hcircle : ∀ (k : ℕ) (hk : k ≤ m) {ξ : SpaceVec n} (hξ : ξ ∈ partialConeVecs ω₀ δ)
      {ω : SpaceVec n} (hω : ‖ω‖ = 1) (hξω : ⟪ξ, ω⟫_ℝ = 0),
      spatialMomentFourier c k B ξ ω = 0 := fun k _ ξ hξ ω hω hξω ↦
    spatialMomentFourier_eq_zero_of_sphere_orth hn c k hB_cd hB_cpt hB_sym (hpart k (by omega))
      hξ hω hξω
  have hG_mrt : ∀ (k : ℕ) (hk : k ≤ m - d) (ω : SpaceVec n) (hω : ‖ω‖ = 1)
      (y' : ↥(orthogonalHyperplane ω)), spatialMRT (m - d) k G y'.1 ω = 0 := by
    intro k hk ω hω y'
    have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
    have hω_neg : ‖-ω‖ = 1 := by simpa using hω
    let E := ↥(orthogonalHyperplane ω)
    let h : E → ℂ := fun z ↦ spatialMRT (m - d) k G z.1 ω
    have hh_cont : Continuous h :=
      (contDiff_spatialMRT_space k hG_sp hω_ne).continuous.comp continuous_subtype_val
    have hh_cpt : HasCompactSupport h :=
      hasCompactSupport_spatialMRT_subspace hG_sp (orthogonalHyperplane ω) ω
        fun z ↦ (mem_orthogonalHyperplane_iff ω z.1).mp z.2
    let U : Set E := { ξ : E | ξ.1 ∈ partialConeVecs ω₀ δ }
    have hU_open : IsOpen U := (isOpen_partialConeVecs ω₀ δ).preimage continuous_subtype_val
    have hU_ne : U.Nonempty := nonempty_inter_orthogonalHyperplane_partialConeVecs hn hδ hω₀ ω
    have hU_zero : ∀ ξ ∈ U, unnormFourier h ξ = 0 := fun ξ hξ ↦ by
      have hξω : ⟪ξ.1, ω⟫_ℝ = 0 := (mem_orthogonalHyperplane_iff ω ξ.1).mp ξ.2
      have hξω_neg : ⟪ξ.1, -ω⟫_ℝ = 0 := by simp [inner_neg_right, hξω]
      have hcomb : spatialMomentFourier c k B ξ.1 ω +
          (-1 : ℂ) ^ (d + k + m) * spatialMomentFourier c k B ξ.1 (-ω) = 0 := by
        rw [hcircle k (by omega) hξ hω hξω, hcircle k (by omega) hξ hω_neg hξω_neg, mul_zero,
          add_zero]
      rw [spatialMomentFourier_eq_orthogonalHyperplane c k hB_cd hB_cpt hB_sym ξ.1 hω hξω,
        spatialMomentFourier_eq_orthogonalHyperplane c k hB_cd hB_cpt hB_sym ξ.1 hω_neg
          hξω_neg] at hcomb
      let term : SpaceVec n → E → Fin (m + 1) → ℂ := fun w z l ↦
        ((Nat.choose m l.1 : ℝ) * c ^ (m - l.1) : ℂ) *
          (Complex.exp (-Complex.I * (⟪z.1, ξ.1⟫_ℝ : ℂ)) *
            spatialMRT l.1 k (g l.1 (Nat.le_of_lt_succ l.isLt)) z.1 w)
      have hterm_int : ∀ (w : SpaceVec n), w ≠ 0 → (∀ z : E, ⟪z.1, w⟫_ℝ = 0) →
          ∀ l : Fin (m + 1), Integrable (fun z : E ↦ term w z l) volume := fun w hw horth l ↦ by
        have hcont : Continuous (fun z : E ↦ Complex.exp (-Complex.I * (⟪z.1, ξ.1⟫_ℝ : ℂ)) *
            spatialMRT l.1 k (g l.1 (Nat.le_of_lt_succ l.isLt)) z.1 w) :=
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_subtype_val.inner continuous_const)))).mul
              ((contDiff_spatialMRT_space k (hg_sp l.1 (Nat.le_of_lt_succ l.isLt))
                hw).continuous.comp continuous_subtype_val)
        have hcpt : HasCompactSupport (fun z : E ↦
            Complex.exp (-Complex.I * (⟪z.1, ξ.1⟫_ℝ : ℂ)) *
              spatialMRT l.1 k (g l.1 (Nat.le_of_lt_succ l.isLt)) z.1 w) :=
          (hasCompactSupport_spatialMRT_subspace (k := k)
            (hg_sp l.1 (Nat.le_of_lt_succ l.isLt)) (orthogonalHyperplane ω) w horth).mul_left
        exact (hcont.integrable_of_hasCompactSupport hcpt).const_mul _
      let Ψ : SpaceVec n → E → ℂ := fun w z ↦ ∑ l : Fin (m + 1), term w z l
      have hΨ_int : ∀ (w : SpaceVec n), w ≠ 0 → (∀ z : E, ⟪z.1, w⟫_ℝ = 0) →
          Integrable (Ψ w) volume := fun w hw horth ↦
        integrable_finsetSum _ fun l _ ↦ hterm_int w hw horth l
      have hΨ_pos : (∫ z : E, Complex.exp (-Complex.I * (⟪z.1, ξ.1⟫_ℝ : ℂ)) *
            ∑ l : Fin (m + 1), ((Nat.choose m l.1 : ℝ) * c ^ (m - l.1) : ℂ) *
              spatialMRT l.1 k (fun x ↦ g l.1 (Nat.le_of_lt_succ l.isLt) x) z.1 ω) =
          ∫ z : E, Ψ ω z := by
        congr 1 with z; dsimp only [Ψ, term]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      let eNeg := orthogonalHyperplaneNegEquiv ω
      have hmp : MeasurePreserving (eNeg.toHomeomorph.toMeasurableEquiv) volume volume :=
        eNeg.measurePreserving
      have hΨ_neg : (-1 : ℂ) ^ (d + k + m) *
            (∫ z : ↥(orthogonalHyperplane (-ω)), Complex.exp (-Complex.I * (⟪z.1, ξ.1⟫_ℝ : ℂ)) *
              ∑ l : Fin (m + 1), ((Nat.choose m l.1 : ℝ) * c ^ (m - l.1) : ℂ) *
                spatialMRT l.1 k (fun x ↦ g l.1 (Nat.le_of_lt_succ l.isLt) x) z.1 (-ω)) =
          ∫ z : E, (-1 : ℂ) ^ (d + k + m) * Ψ (-ω) z := by
        rw [← integral_const_mul, ← hmp.integral_comp'
          (fun z : E ↦ (-1 : ℂ) ^ (d + k + m) * Ψ (-ω) z)]
        congr 1 with z
        have he : ((eNeg.toHomeomorph.toMeasurableEquiv z : E) : SpaceVec n) = z.1 := rfl
        dsimp only [Ψ, term]; rw [he]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      have hpt_add : ∀ z : E, Ψ ω z + (-1 : ℂ) ^ (d + k + m) * Ψ (-ω) z =
          2 * (Complex.exp (-Complex.I * (⟪z.1, ξ.1⟫_ℝ : ℂ)) * h z) := fun z ↦ by
        have hterm_add : ∀ l : Fin (m + 1), term ω z l + (-1 : ℂ) ^ (d + k + m) * term (-ω) z l =
            if (m - l.1 + d) % 2 = 0 then 2 * term ω z l else 0 := fun l ↦ by
          have hneg : term (-ω) z l = (-1 : ℂ) ^ (k + l.1) * term ω z l := by
            dsimp only [term]; rw [spatialMRT_neg_dir_p]; ring
          have hpow : (-1 : ℂ) ^ (d + k + m) * (-1 : ℂ) ^ (k + l.1) =
              (-1 : ℂ) ^ (m - l.1 + d) := by
            rw [← pow_add, show d + k + m + (k + l.1) = 2 * (k + l.1) + (m - l.1 + d) by omega,
              pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
          rw [hneg, ← mul_assoc, hpow,
            show term ω z l + (-1 : ℂ) ^ (m - l.1 + d) * term ω z l =
              (1 + (-1 : ℂ) ^ (m - l.1 + d)) * term ω z l from by ring,
            one_add_neg_one_pow_p]
          split_ifs <;> ring
        have hh_eq : h z = ∑ j : Fin ((m - d) / 2 + 1), (a j : ℂ) *
            spatialMRT ((m - d) - 2 * j.1) k (fun x ↦ g ((m - d) - 2 * j.1) (by omega) x)
              z.1 ω := by
          have hptG : (fun s : ℝ ↦ (s : ℂ) ^ k * G (z.1 + s • ω) (fun _ ↦ ω)) = fun s : ℝ ↦
              ∑ j : Fin ((m - d) / 2 + 1), (a j : ℂ) *
                ((s : ℂ) ^ k * g ((m - d) - 2 * j.1) (by omega) (z.1 + s • ω) (fun _ ↦ ω)) := by
            ext s; rw [hG_eval _ ω hω, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
          dsimp only [h]; rw [spatialMRT_apply, hptG, integral_finsetSum _ fun j _ ↦
            (integrable_spatialMRT_integrand k (hg_sp _ _) z.1 hω_ne).const_mul _]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, spatialMRT_apply]
        dsimp only [Ψ]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        simp_rw [hterm_add, ← Finset.sum_filter]
        rw [hh_eq, Finset.mul_sum, Finset.mul_sum]
        refine (Finset.sum_bij
          (fun j _ ↦ (⟨(m - d) - 2 * j.1, by omega⟩ : Fin (m + 1))) (fun j _ ↦ by simp; omega)
          (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun l hl ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            exact ⟨⟨((m - d) - l.1) / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun j _ ↦ by
            dsimp only [term, a]; push_cast
            rw [show m - ((m - d) - 2 * j.1) = 2 * j.1 + d by omega]; ring)).symm
      have hω_orth : ∀ z : E, ⟪z.1, ω⟫_ℝ = 0 :=
        fun z ↦ (mem_orthogonalHyperplane_iff ω z.1).mp z.2
      have hneg_orth : ∀ z : E, ⟪z.1, -ω⟫_ℝ = 0 := fun z ↦ by simp [inner_neg_right, hω_orth z]
      rw [hΨ_pos, hΨ_neg, ← integral_add (hΨ_int ω hω_ne hω_orth)
        ((hΨ_int (-ω) (neg_ne_zero.mpr hω_ne) hneg_orth).const_mul _)] at hcomb
      simp_rw [hpt_add, integral_const_mul] at hcomb
      rw [unnormFourier_apply]
      have hsub : (∫ z : E, Complex.exp (-Complex.I * (⟪z, ξ⟫_ℝ : ℂ)) • h z) =
          ∫ z : E, Complex.exp (-Complex.I * (⟪z.1, ξ.1⟫_ℝ : ℂ)) * h z := by
        congr 1 with z
      rw [hsub]
      exact (mul_eq_zero.mp hcomb).resolve_left (by norm_num)
    exact eq_zero_of_continuous_of_unnormFourier_eqOn_open hh_cont hh_cpt hU_open hU_ne hU_zero y'
  have hG0 : ∀ z : SpaceVec n, G z = 0 := by
    refine spatialMRT_inj_sphere (by omega : 2 ≤ n) hG_sp fun x ω hw ↦ ?_
    have hω_norm : ‖ω‖ = 1 := by simpa using hw
    have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; exact one_ne_zero)
    let s₀ : ℝ := ⟪x, ω⟫_ℝ
    let y' : ↥(orthogonalHyperplane ω) :=
      ⟨x - s₀ • ω, sub_inner_smul_mem_orthogonalHyperplane ω hω_norm x⟩
    have hx_eq : x = y'.1 + s₀ • ω := by dsimp only [y']; abel
    have hshift : spatialMRT (m - d) (m - d) G (y'.1 + s₀ • ω) ω =
        ∫ u : ℝ, ((u - s₀ : ℝ) : ℂ) ^ (m - d) * G (y'.1 + u • ω) (fun _ ↦ ω) := by
      rw [spatialMRT_apply]
      have hadd := integral_add_right_eq_self (μ := volume)
        (fun s : ℝ ↦ ((s - s₀ : ℝ) : ℂ) ^ (m - d) * G (y'.1 + s • ω) (fun _ ↦ ω)) s₀
      simp only [add_sub_cancel_right] at hadd; rw [← hadd]
      congr 1 with s; rw [add_assoc, ← add_smul, add_comm s₀ s]
    have hbin : (fun u : ℝ ↦ ((u - s₀ : ℝ) : ℂ) ^ (m - d) * G (y'.1 + u • ω) (fun _ ↦ ω)) =
        fun u : ℝ ↦ ∑ j ∈ Finset.range (m - d + 1),
          (((-(s₀ : ℂ)) ^ (m - d - j) * (Nat.choose (m - d) j : ℂ)) *
            ((u : ℂ) ^ j * G (y'.1 + u • ω) (fun _ ↦ ω))) := by
      ext u; rw [Complex.ofReal_sub, sub_eq_add_neg, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hx_eq, hshift, hbin, integral_finsetSum _ fun j _ ↦
      (integrable_spatialMRT_integrand j hG_sp y'.1 hω_ne).const_mul _]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [integral_const_mul, ← spatialMRT_apply,
      hG_mrt j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) ω hω_norm y', mul_zero]
  simpa only [G, L, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    spacetimeToSpatialSliceCLM_apply, symProdDeltaPowCLM_p_apply, domDomCongrCLM_apply] using hG0 y

/-- Trace-free partial-sphere injectivity for `3 ≤ n` and `0 < c`, `0 < δ`, `‖ω₀‖ = 1`:
if `JOpSub n c hm (A tx) = 0` (when `2 ≤ m`) and `mlrt c m m A tx ω = 0` for all `tx` and
`ω ∈ sphereBall ω₀ δ`, then `A tx = 0` for all `tx`. -/
theorem mlrtSphere_partial_ker_of_JOp_eq_zero {n m : ℕ} (hn : 3 ≤ n) {c δ : ℝ} (hc : 0 < c)
    (hδ : 0 < δ) {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1)
    {A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ} (hA : IsSmoothCompactSymTensor n m A)
    (hJA : ∀ hm : 2 ≤ m, ∀ tx : Spacetime n, JOpSub n c hm (A tx) = 0)
    (hzero : ∀ (tx : Spacetime n), ∀ ω ∈ sphereBall ω₀ δ, mlrt c m m A tx ω = 0)
    (tx : Spacetime n) : A tx = 0 := by
  have hmk : ∀ k ≤ m, ∀ (y : Spacetime n), ∀ ω ∈ sphereBall ω₀ δ, mlrt c m k A y ω = 0 :=
    fun k hk y ω hω ↦ mlrt_eq_zero_of_top_moment_eq_zero hc m hA ω (fun z ↦ hzero z ω hω) k hk y
  have htm0 : ∀ (r : ℕ) (y : SpaceVec n), timeMomentTensor r A y = 0 := by
    intro r; induction r using Nat.strong_induction_on with
    | ind r ih =>
      let B := timeMomentTensor r A
      have hB_sym := timeMomentTensor_mem_symmetricTensorSpace r hA
      intro y; refine eq_zero_of_forall_spacetimeToSpatialSlice_eq_zero (hB_sym y) fun l hl ↦ ?_
      have hsum_d := fun (d : ℕ) (hd1 : d ≤ 1) (hdm : d ≤ m) ↦
        timeMoment_parity_sum_eq_zero_partial hn hδ hω₀ hA hmk ih hd1 hdm y
      by_cases hm2 : 2 ≤ m
      · have hJB := JOpSub_timeMomentTensor c hm2 r hA (hJA hm2) y
        let aD : ℕ → ℕ → ℝ := fun d j ↦ (Nat.choose m ((m - d) - 2 * j) : ℝ) * c ^ (2 * j + d)
        have ha_pos : ∀ (d : ℕ) (hdm : d ≤ m) (j : Fin ((m - d) / 2 + 1)), 0 < aD d j.1 :=
          fun d hdm j ↦ mul_pos (by exact_mod_cast Nat.choose_pos (by omega)) (pow_pos hc _)
        have hkill := fun (d : ℕ) (hd1 : d ≤ 1) (hdm : d ≤ m) ↦
          spacetimeToSpatialSlice_eq_zero_of_sum_symProdDeltaPow_eq_zero hm2 (by omega : m - d ≤ m)
            hc.ne' (hB_sym y) hJB (fun j ↦ aD d j.1) (fun j ↦ (ha_pos d hdm j).le)
            (hsum_d d hd1 hdm)
        by_cases hmod : (m - l) % 2 = 0
        · let j : Fin ((m - 0) / 2 + 1) := ⟨(m - l) / 2, by omega⟩
          have hle : l = (m - 0) - 2 * j.1 := by dsimp only [j]; omega
          rw [← spacetimeToSpatialSlice_domDomCongr (by omega) hl hle (B y),
            hkill 0 (by omega) (by omega) j (ha_pos 0 (by omega) j), ← domDomCongrCLM_apply,
            map_zero]
        · let j : Fin ((m - 1) / 2 + 1) := ⟨((m - 1) - l) / 2, by omega⟩
          have hle : l = (m - 1) - 2 * j.1 := by dsimp only [j]; omega
          rw [← spacetimeToSpatialSlice_domDomCongr (by omega) hl hle (B y),
            hkill 1 le_rfl (by omega) j (ha_pos 1 (by omega) j), ← domDomCongrCLM_apply, map_zero]
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : m ≤ 1) with rfl | rfl
        · obtain rfl : l = 0 := by omega
          ext v; simpa [ContinuousMultilinearMap.domDomCongr_apply] using
            congrArg (fun T : SpaceVec n [×0]→L[ℝ] ℂ ↦ T v) (hsum_d 0 (by omega) le_rfl)
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with rfl | rfl
          · ext v; have hv := congrArg (fun T : SpaceVec n [×0]→L[ℝ] ℂ ↦ T v)
              (hsum_d 1 le_rfl le_rfl)
            simp [ContinuousMultilinearMap.domDomCongr_apply] at hv
            simpa [B] using hv.resolve_left hc.ne'
          · ext v; simpa [ContinuousMultilinearMap.domDomCongr_apply] using
              congrArg (fun T : SpaceVec n [×1]→L[ℝ] ℂ ↦ T v) (hsum_d 0 (by omega) (by omega))
  let x := spatialPart tx; let h : ℝ → (Spacetime n) [×m]→L[ℝ] ℂ := fun t ↦ A (lightDir t x)
  obtain ⟨R, _, hvanT, _⟩ := exists_time_and_space_cutoff hA
  have hh_cont : Continuous h := hA.contDiff.continuous.comp (continuous_lightDir_line_p x)
  have hh_cpt : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun t ht ↦
      by_contra fun hnot ↦ ht (by simp [h, hvanT x t (abs_gt_notMem_Icc_p hnot)])
  have hh_int : Integrable h volume := hh_cont.integrable_of_hasCompactSupport hh_cpt
  have hjet : ∀ k : ℕ, iteratedDeriv k (unnormFourier h) 0 = 0 := fun k ↦ by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_unnormFourier hh_int hh_cpt k 0 (fun _ ↦ 1),
      show (fun t : ℝ ↦ ((-Complex.I) ^ k * ∏ _ : Fin k, (⟪t, (1 : ℝ)⟫_ℝ : ℂ)) •
          Complex.exp (-Complex.I * (⟪t, (0 : ℝ)⟫_ℝ : ℂ)) • h t) =
        fun t : ℝ ↦ (-Complex.I) ^ k • ((t : ℂ) ^ k • A (lightDir t x)) from
        funext fun t ↦ by simp [h, Finset.prod_const, smul_smul],
      integral_smul, ← timeMomentTensor_apply, htm0 k x, smul_zero]
  rw [spacetime_eq_lightDir tx]
  exact eq_zero_of_continuous_of_unnormFourier_eq_zero hh_cont hh_int
    (unnormFourier_real_eq_zero_of_iteratedDeriv_zero_eq_zero hh_int
      (Filter.Eventually.of_forall fun t ht ↦ hvanT x t (abs_gt_notMem_Icc_p ht)) hjet) (tx 0)

/-- Partial-sphere kernel characterization of the spherical Momentum Light Ray Transform
(`Theorem \ref{thm_partsph}`): for `3 ≤ n`, `0 < c`, `0 < δ`, `‖ω₀‖ = 1`, and
`IsSmoothCompactSymTensor n m f`, `mlrt c m m f` vanishes identically on
`Spacetime n × sphereBall ω₀ δ` iff `f = 0` when `m < 2`, and iff
`f = symProdSub hm (minkowskiTensor n (1 / c)) u` for some smooth compactly supported symmetric
`(m - 2)`-tensor field `u` when `2 ≤ m`. -/
theorem mlrtSphere_partial_ker {n m : ℕ} (hn : 3 ≤ n) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n m f) :
    (∀ (tx : Spacetime n), ∀ ω ∈ sphereBall ω₀ δ, mlrt c m m f tx ω = 0) ↔
      (m < 2 → ∀ tx : Spacetime n, f tx = 0) ∧
        (∀ hm : 2 ≤ m, ∃ u : Spacetime n → (Spacetime n) [×(m - 2)]→L[ℝ] ℂ,
          IsSmoothCompactSymTensor n (m - 2) u ∧
            ∀ tx : Spacetime n, f tx = symProdSub hm (minkowskiTensor n (1 / c)) (u tx)) := by
  constructor
  · intro hzero
    by_cases hm : 2 ≤ m
    · obtain ⟨A, u, hA, hu, hf_dec, hJA, _⟩ := hf.decompose hm hc.ne'
      have hA0 : ∀ (tx : Spacetime n), ∀ ω ∈ sphereBall ω₀ δ, mlrt c m m A tx ω = 0 :=
        fun tx ω hω ↦ by
        have hω_sph : ω ∈ Metric.sphere (0 : SpaceVec n) 1 := by
          simpa using ((mem_sphereBall_iff ω₀ δ ω).mp hω).1
        have hpt : ∀ y, f y (fun _ ↦ lightDir c ω) = A y (fun _ ↦ lightDir c ω) := fun y ↦ by
          rw [hf_dec y, add_apply, symProdSub_apply, symProd_apply]
          simp only [Function.comp_apply, minkowskiTensor_inv_lightDir_eq_zero hc.ne' hω_sph,
            mul_zero, Finset.sum_const_zero, add_zero]
        simpa [mlrt_apply, hpt] using hzero tx ω hω
      have hA_eq0 := mlrtSphere_partial_ker_of_JOp_eq_zero hn hc hδ hω₀ hA (fun _ ↦ hJA) hA0
      exact ⟨fun hm' ↦ by omega, fun _ ↦ ⟨u, hu, fun tx ↦ by simpa [hA_eq0 tx] using hf_dec tx⟩⟩
    · exact ⟨fun _ ↦ mlrtSphere_partial_ker_of_JOp_eq_zero hn hc hδ hω₀ hf
        (fun hm' ↦ absurd hm' hm) hzero, fun hm' ↦ absurd hm' hm⟩
  · rintro ⟨h_lt, h_ge⟩ tx ω hω
    by_cases hm : 2 ≤ m
    · obtain ⟨u, _, hu⟩ := h_ge hm
      rw [show f = fun y ↦ symProdSub hm (minkowskiTensor n (1 / c)) (u y) from funext hu]
      have hω_sph : ω ∈ Metric.sphere (0 : SpaceVec n) 1 := by
        simpa using ((mem_sphereBall_iff ω₀ δ ω).mp hω).1
      simpa [mlrtSphere_apply] using mlrtSphere_symProdSub_minkowski_eq_zero hc.ne' hm u m tx
        ⟨ω, hω_sph⟩
    · simp [mlrt_apply, h_lt (Nat.lt_of_not_le hm)]

/-- Partial-sphere injectivity specialization for scalar (`0`-tensor) fields (`Step 1` of
`Theorem \ref{thm_partsph}`). -/
theorem mlrtSphere_partial_inj_zero {n : ℕ} (hn : 3 ≤ n) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1)
    {f : Spacetime n → (Spacetime n) [×0]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n 0 f)
    (hzero : ∀ (tx : Spacetime n), ∀ ω ∈ sphereBall ω₀ δ, mlrt c 0 0 f tx ω = 0)
    (tx : Spacetime n) : f tx = 0 :=
  ((mlrtSphere_partial_ker hn hc hδ hω₀ hf).mp hzero).1 (by omega) tx

/-- Partial-sphere injectivity specialization for vector (`1`-tensor) fields (`Step 1` of
`Theorem \ref{thm_partsph}`). -/
theorem mlrtSphere_partial_inj_one {n : ℕ} (hn : 3 ≤ n) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1)
    {f : Spacetime n → (Spacetime n) [×1]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n 1 f)
    (hzero : ∀ (tx : Spacetime n), ∀ ω ∈ sphereBall ω₀ δ, mlrt c 1 1 f tx ω = 0)
    (tx : Spacetime n) : f tx = 0 :=
  ((mlrtSphere_partial_ker hn hc hδ hω₀ hf).mp hzero).1 (by omega) tx

/-- Partial-sphere trace-free injectivity specialization for symmetric `2`-tensor fields
(`Step 2` of `Theorem \ref{thm_partsph}`). -/
theorem mlrtSphere_partial_inj_two {n : ℕ} (hn : 3 ≤ n) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1)
    {f : Spacetime n → (Spacetime n) [×2]→L[ℝ] ℂ} (hf : IsSmoothCompactSymTensor n 2 f)
    (hJ : ∀ tx : Spacetime n, JOpSub n c le_rfl (f tx) = 0)
    (hzero : ∀ (tx : Spacetime n), ∀ ω ∈ sphereBall ω₀ δ, mlrt c 2 2 f tx ω = 0)
    (tx : Spacetime n) : f tx = 0 :=
  mlrtSphere_partial_ker_of_JOp_eq_zero hn hc hδ hω₀ hf (fun _ ↦ hJ) hzero tx

end PartialSphereKernel

section Counterexamples

/-- Counterexample showing that the literal Step 2 coefficient `(n - 1 / c^2)^{-1}` at
`main_mlrt_final.tex:723` fails to make `A^{(2)} = f^{(2)} - i_{g_{1/c}} f^{(0)}` trace-free
for `n = 3, c = 1` (the exact normalization is `(n + 1)^{-1}`). -/
theorem step2_decomp_literal_coeff_false :
    ∃ T ∈ SymmetricTensorSpace (Spacetime 3) 2,
      let f₀ := ((3 - 1 / (1 : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) • JOpSub 3 1 le_rfl T
      JOpSub 3 1 le_rfl (T - symProdSub le_rfl (minkowskiTensor 3 (1 / 1)) f₀) ≠ 0 := by
  let u₀ : (Spacetime 3) [×0]→L[ℝ] ℂ :=
    ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ Spacetime 3) (1 : ℂ)
  let T : (Spacetime 3) [×2]→L[ℝ] ℂ := symProd (minkowskiTensor 3 (1 / 1)) u₀
  have hT : T ∈ SymmetricTensorSpace (Spacetime 3) 2 := symProd_mem_symmetricTensorSpace _ u₀
  refine ⟨T, hT, ?_⟩
  intro f₀ h0
  have hJ_T : JOpSub 3 1 le_rfl T = ((4 : ℝ) : ℂ) • u₀ := by
    have hu₀ : u₀ ∈ SymmetricTensorSpace (Spacetime 3) 0 := by
      rw [mem_symmetricTensorSpace_iff]; intro σ _; simp [Subsingleton.elim σ 1]
    have hcomm :=
      JOp_symProd_minkowski_zero_one (n := 3) (m' := 0) (hm' := by omega) one_ne_zero hu₀
    rw [JOpSub_add_two]; change JOp 3 1 0 (symProd (minkowskiTensor 3 (1 / 1)) u₀) = _
    rw [hcomm]; exact congrArg (· • u₀) (by norm_num)
  have hJf₀ : JOpSub 3 1 le_rfl (symProdSub le_rfl (minkowskiTensor 3 (1 / 1)) f₀) =
      ((4 : ℝ) : ℂ) • f₀ := by
    have hf₀ : f₀ ∈ SymmetricTensorSpace (Spacetime 3) 0 := by
      rw [mem_symmetricTensorSpace_iff]; intro σ _; simp [Subsingleton.elim σ 1]
    have hcomm :=
      JOp_symProd_minkowski_zero_one (n := 3) (m' := 0) (hm' := by omega) one_ne_zero hf₀
    rw [JOpSub_symProdSub]; change JOp 3 1 0 (symProd (minkowskiTensor 3 (1 / 1)) f₀) = _
    rw [hcomm]; exact congrArg (· • f₀) (by norm_num)
  rw [← JOpSubCLM_apply, map_sub, JOpSubCLM_apply, JOpSubCLM_apply, hJ_T, hJf₀] at h0
  have hval := congrArg (fun S : (Spacetime 3) [×0]→L[ℝ] ℂ ↦ S ![]) h0
  have hf₀_val : f₀ ![] = (2 : ℂ) := by
    dsimp only [f₀]; rw [smul_apply, hJ_T, smul_apply]; simp [u₀]; norm_num
  simp [u₀, hf₀_val] at hval
  norm_num at hval

end Counterexamples

end Papers.arxiv_2510_18450
