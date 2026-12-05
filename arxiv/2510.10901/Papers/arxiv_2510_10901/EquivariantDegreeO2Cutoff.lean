module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ghanem, "A Symmetric-Key Cryptosystem
   Based on the Burnside Ring of a Compact Lie Group", arXiv:2510.10901 (v1),
   https://arxiv.org/abs/2510.10901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_10901/README.md.
-/

public import Papers.arxiv_2510_10901.EquivariantDegreeO2Base

import PaperLib.Dynamics.FixedPoints.BorsukParity
import PaperLib.Dynamics.FixedPoints.RegularApproximation
import Papers.arxiv_2510_10901.Z2BrouwerParity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Dihedral Cutoff Stabilization and $\mathbb{Z}/2\mathbb{Z}$ Fixed-Point Brouwer Parities

This module establishes the cutoff stabilization lemma
(`exists_cutoff_fixedSubmodule_dihedral_eq_top`) and the $\mathbb{Z}/2\mathbb{Z}$ fixed-point
Brouwer parity congruences (`two_dvd_fixedBrouwerDegreeO2_SO2_sub_top`,
`two_dvd_fixedBrouwerDegreeO2_dihedral_sub_double`,
`two_dvd_fixedBrouwerDegreeO2_dihedral_sub_top`).
-/

@[expose] public section

namespace Papers.arxiv_2510_10901

open Complex Metric Real
open scoped Pointwise

/-! ### Finite-dimensional cutoff stabilization on dihedral fixed subspaces -/

/-- **Cutoff Lemma**: in any finite-dimensional continuous $O(2)$-representation $V$, there is
$K \in \mathbb{N}$ such that $V^{D_k} = V^{O(2)}$ for all $k > K$. -/
theorem exists_cutoff_fixedSubmodule_dihedral_eq_top {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V] :
    ∃ K : ℕ, ∀ k : ℕ+, K < (k : ℕ) →
      Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 k) V =
        Dynamics.fixedSubmodule ℝ (⊤ : Subgroup O2) V := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · refine ⟨0, fun k _ ↦ ?_⟩
    ext v
    simp [Subsingleton.elim v 0]
  · let F : ℝ × V → V := fun p ↦ rotHom (Circle.exp p.1) • p.2 - p.2
    have hF_cont : Continuous F :=
      (((continuous_rotHom.comp Circle.exp.continuous).comp continuous_fst).smul
        continuous_snd).sub continuous_snd
    let U : Set (ℝ × V) := F ⁻¹' Metric.ball 0 (1 / 4)
    have hU_open : IsOpen U := Metric.isOpen_ball.preimage hF_cont
    have hU_sub : ({(0 : ℝ)} ×ˢ Metric.sphere (0 : V) 1) ⊆ U := by
      rintro ⟨t, v⟩ ⟨ht, _⟩
      rw [Set.mem_singleton_iff] at ht
      subst ht
      simp [U, F]
    obtain ⟨u, w, hu_open, _, h0u, hw_sub, huw⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : V) 1) hU_open hU_sub
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hu_open 0 (h0u rfl)
    let h : ℝ := r / 2
    have hh_pos : 0 < h := half_pos hr_pos
    have htube : ∀ s ∈ Set.Icc (0 : ℝ) h, ∀ v ∈ Metric.sphere (0 : V) 1,
        ‖rotHom (Circle.exp s) • v - v‖ < 1 / 4 := by
      intro s hs v hv
      have hs_ball : s ∈ Metric.ball (0 : ℝ) r := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hs.1]
        exact hs.2.trans_lt (half_lt_self hr_pos)
      have hmem : (s, v) ∈ U := huw ⟨hr_ball hs_ball, hw_sub hv⟩
      simpa [U, F, Metric.mem_ball, dist_zero_right] using hmem
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * π / h)
    refine ⟨K, fun k hk ↦ ?_⟩
    refine le_antisymm ?_ (fun v hv g hg ↦ hv g (Subgroup.mem_top g))
    intro v hv
    let δ : ℝ := 2 * π / (k : ℝ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
    have hδ_pos : 0 < δ := div_pos (mul_pos two_pos pi_pos) hk_pos
    have hδ_le : δ ≤ h := by
      have hK_lt : 2 * π / h < (k : ℝ) := hK.trans (Nat.cast_lt.mpr hk)
      exact (div_le_iff₀ hk_pos).mpr (((div_lt_iff₀ hh_pos).mp hK_lt).le.trans_eq (mul_comm _ _))
    have hint : ∀ w : V, IntervalIntegrable
        (fun s : ℝ ↦ rotHom (Circle.exp s) • w) MeasureTheory.volume 0 δ := fun w ↦
      (continuous_smul.comp ((continuous_rotHom.comp Circle.exp.continuous).prodMk
        continuous_const)).intervalIntegrable 0 δ
    let avgOp : V →ₗ[ℝ] V :=
      { toFun := fun w ↦ δ⁻¹ • ∫ s in (0 : ℝ)..δ, rotHom (Circle.exp s) • w
        map_add' := fun w₁ w₂ ↦ by
          simp only [smul_add]
          rw [intervalIntegral.integral_add (hint w₁) (hint w₂), smul_add]
        map_smul' := fun c w ↦ by
          simp only [RingHom.id_apply, smul_comm _ c]
          rw [intervalIntegral.integral_smul, smul_comm] }
    have havg_inj : Function.Injective avgOp := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      by_contra hw0
      let u₀ : V := ‖w‖⁻¹ • w
      have hu₀_norm : ‖u₀‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
      have hu₀_sph : u₀ ∈ Metric.sphere (0 : V) 1 := mem_sphere_zero_iff_norm.mpr hu₀_norm
      have hu₀_avg : avgOp u₀ = 0 := by simp [u₀, map_smul, hw]
      have hconst : δ⁻¹ • ∫ _ in (0 : ℝ)..δ, u₀ = u₀ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hδ_pos.ne',
          one_smul]
      have hsub : avgOp u₀ - u₀ =
          δ⁻¹ • ∫ s in (0 : ℝ)..δ, (rotHom (Circle.exp s) • u₀ - u₀) := by
        dsimp only [avgOp, LinearMap.coe_mk, AddHom.coe_mk]
        nth_rw 2 [← hconst]
        rw [← smul_sub,
          ← intervalIntegral.integral_sub (hint u₀) intervalIntegrable_const]
      have hbound : ‖avgOp u₀ - u₀‖ ≤ 1 / 4 := by
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
        have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun s : ℝ ↦ rotHom (Circle.exp s) • u₀ - u₀) (a := (0 : ℝ)) (b := δ) (C := 1 / 4)
          (fun s hs ↦ by
            rw [Set.uIoc_of_le hδ_pos.le] at hs
            exact (htube s ⟨hs.1.le, hs.2.trans hδ_le⟩ u₀ hu₀_sph).le)
        rw [sub_zero, abs_of_pos hδ_pos] at hint_le
        calc
          δ⁻¹ * ‖∫ s in (0 : ℝ)..δ, (rotHom (Circle.exp s) • u₀ - u₀)‖
              ≤ δ⁻¹ * ((1 / 4 : ℝ) * δ) :=
                mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hδ_pos.le)
          _ = 1 / 4 := by field_simp [hδ_pos.ne']
      rw [hu₀_avg, zero_sub, norm_neg, hu₀_norm] at hbound
      norm_num at hbound
    rw [Dynamics.mem_fixedSubmodule_iff] at hv ⊢
    have hper : Function.Periodic (fun s : ℝ ↦ rotHom (Circle.exp s) • v) δ := by
      intro s
      have hgen : rotHom (Circle.exp δ) ∈ dihedralSubgroupO2 k :=
        rotHom_mem_dihedralSubgroupO2_iff.mpr (by
          change circleGen k ^ (k : ℕ) = 1
          rw [← orderOf_dvd_iff_pow_eq_one, orderOf_circleGen])
      calc
        rotHom (Circle.exp (s + δ)) • v
            = (rotHom (Circle.exp s) * rotHom (Circle.exp δ)) • v := by
              rw [Circle.exp_add, map_mul]
        _ = rotHom (Circle.exp s) • (rotHom (Circle.exp δ) • v) := mul_smul _ _ v
        _ = rotHom (Circle.exp s) • v := by rw [hv _ hgen]
    have hrot_fix : ∀ t : ℝ, rotHom (Circle.exp t) • v = v := by
      intro t
      apply havg_inj
      have hshift :
          (fun s : ℝ ↦ rotHom (Circle.exp s) • (rotHom (Circle.exp t) • v)) =
            fun s : ℝ ↦ rotHom (Circle.exp (s + t)) • v := by
        ext s
        rw [← mul_smul, ← map_mul, ← Circle.exp_add]
      change δ⁻¹ • ∫ s in (0 : ℝ)..δ, rotHom (Circle.exp s) • (rotHom (Circle.exp t) • v) =
        δ⁻¹ • ∫ s in (0 : ℝ)..δ, rotHom (Circle.exp s) • v
      rw [hshift, intervalIntegral.integral_comp_add_right
        (fun s : ℝ ↦ rotHom (Circle.exp s) • v) t, zero_add, add_comm δ t,
        hper.intervalIntegral_add_eq t 0, zero_add]
    intro g _
    rcases o2_eq_rotHom_or_rotHom_mul_kappa g with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact hrot_fix t
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [mul_smul, hv kappa (kappa_mem_dihedralSubgroupO2 k), hrot_fix t]

/-- Equal fixed-point submodules have equal fixed-point Brouwer degrees. -/
theorem fixedBrouwerDegreeO2_eq_of_fixedSubmodule_eq {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    {H₁ H₂ : Subgroup O2}
    (heq : Dynamics.fixedSubmodule ℝ H₁ V = Dynamics.fixedSubmodule ℝ H₂ V)
    {f : V → V} (hf : MulAction.IsEquivariant O2 f) (Ω : Set V) :
    fixedBrouwerDegreeO2 hf Ω H₁ = fixedBrouwerDegreeO2 hf Ω H₂ := by
  let Φ : Dynamics.fixedSubmodule ℝ H₁ V ≃L[ℝ] Dynamics.fixedSubmodule ℝ H₂ V :=
    LinearIsometryEquiv.toContinuousLinearEquiv
      { toFun := fun y ↦ ⟨y.1, heq ▸ y.2⟩
        invFun := fun y ↦ ⟨y.1, heq.symm ▸ y.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        norm_map' := fun _ ↦ rfl }
  have himg : Φ '' fixedSliceO2 Ω H₁ = fixedSliceO2 Ω H₂ := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨Φ.symm y, hy, Φ.apply_symm_apply y⟩⟩
  have hmap : Φ ∘ fixedRestrictionO2 hf H₁ ∘ Φ.symm = fixedRestrictionO2 hf H₂ := by
    ext y
    rfl
  have hconj := TauCeti.brouwerDegree_conj_continuousLinearEquiv Φ
    (fixedRestrictionO2 hf H₁) (fixedSliceO2 Ω H₁) 0
  rw [himg, hmap, map_zero] at hconj
  exact hconj.symm

/-- Beyond a cutoff $K$, `fixedBrouwerDegreeO2 hf Ω (dihedralSubgroupO2 k)` stabilizes at
`fixedBrouwerDegreeO2 hf Ω ⊤`. -/
theorem fixedBrouwerDegreeO2_dihedral_eq_top_of_cutoff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    {K : ℕ} (hK : ∀ k : ℕ+, K < (k : ℕ) →
      Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 k) V =
        Dynamics.fixedSubmodule ℝ (⊤ : Subgroup O2) V)
    {f : V → V} (hf : MulAction.IsEquivariant O2 f) (Ω : Set V)
    {k : ℕ+} (hk : K < (k : ℕ)) :
    fixedBrouwerDegreeO2 hf Ω (dihedralSubgroupO2 k) = fixedBrouwerDegreeO2 hf Ω ⊤ :=
  fixedBrouwerDegreeO2_eq_of_fixedSubmodule_eq (hK k hk) hf Ω

/-! ### $\mathbb{Z}/2\mathbb{Z}$ Brouwer parity lemmas for `SO2`/`O2` and `D_k`/`D_{2k}` -/

private lemma fixedBrouwerDegreeO2_mod_two_of_involution {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    {f : V → V} {Ω : Set V} (hadm : Dynamics.IsAdmissibleGPair O2 f Ω)
    {H₁ H₂ : Subgroup O2} {a : O2} (ha_norm : ∀ h ∈ H₁, a⁻¹ * h * a ∈ H₁)
    (ha_sq : a * a ∈ H₁) (ha_sub : H₁ ≤ H₂) (ha_mem : a ∈ H₂)
    (ha_gen : ∀ v : V, (∀ h ∈ H₁, h • v = v) → a • v = v → ∀ h ∈ H₂, h • v = v) :
    (2 : ℤ) ∣
      (fixedBrouwerDegreeO2 hadm.isEquivariant Ω H₁ -
        fixedBrouwerDegreeO2 hadm.isEquivariant Ω H₂) := by
  let E := Dynamics.fixedSubmodule ℝ H₁ V
  have ha_pres : ∀ y : E, a • y.1 ∈ E := fun y ↦
    Dynamics.mem_fixedSubmodule_iff.mpr fun h hh ↦ by
      calc
        h • (a • y.1) = a • ((a⁻¹ * h * a) • y.1) := by
          rw [mul_smul, mul_smul, ← mul_smul a a⁻¹ _, mul_inv_cancel, one_smul]
        _ = a • y.1 := by rw [(Dynamics.mem_fixedSubmodule_iff.mp y.2) _ (ha_norm h hh)]
  let T : E →ₗ[ℝ] E :=
    { toFun := fun y ↦ ⟨a • y.1, ha_pres y⟩
      map_add' := fun u v ↦ Subtype.ext (smul_add a u.1 v.1)
      map_smul' := fun r v ↦ Subtype.ext (smul_comm a r v.1) }
  have hT_inv : ∀ y : E, T (T y) = y := fun y ↦ Subtype.ext <| by
    change a • (a • y.1) = y.1
    rw [← mul_smul]
    exact (Dynamics.mem_fixedSubmodule_iff.mp y.2) (a * a) ha_sq
  let U : Set E := fixedSliceO2 Ω H₁
  have hU_open : IsOpen U := Dynamics.isOpen_fixedSubmoduleDomain hadm.isOpen
  have hU_bdd : Bornology.IsBounded U := Dynamics.isBounded_fixedSubmoduleDomain hadm.isBounded
  have hU_inv : ∀ y ∈ U, T y ∈ U := fun y hy ↦
    (PaperLib.MulAction.isInvariantSet_iff.mp hadm.isInvariant) a hy
  let g : E → E := fixedRestrictionO2 hadm.isEquivariant H₁
  have hadmE := hadm.isAdmissiblePair_restrictFixedSubmodule H₁
  have hg_cont : ContinuousOn g (closure U) := hadmE.continuousOn
  have hg_eq : ∀ y : E, g (T y) = T (g y) := fun y ↦
    Subtype.ext ((MulAction.isEquivariant_iff.mp hadm.isEquivariant) a y.1)
  have hg_fr : (0 : E) ∉ g '' frontier U := hadmE.notMem_image_frontier
  have hdvd := tauCeti_brouwerDegree_mod_two_of_linear_involution hT_inv hU_open hU_bdd hU_inv
    hg_cont hg_eq hg_fr
  dsimp only at hdvd
  let EPlus := LinearMap.ker (T - LinearMap.id)
  let UPlus : Set EPlus := {y : EPlus | (y : E) ∈ U}
  let gPlus : EPlus → EPlus := fun y ↦ ⟨g y.1, LinearMap.mem_ker.mpr (sub_eq_zero.mpr (by
    simpa [← hg_eq] using congrArg g (sub_eq_zero.mp (LinearMap.mem_ker.mp y.2))))⟩
  let Φ : EPlus ≃L[ℝ] Dynamics.fixedSubmodule ℝ H₂ V :=
    { toFun := fun u ↦ ⟨u.1.1, Dynamics.mem_fixedSubmodule_iff.mpr <|
        ha_gen u.1.1 (Dynamics.mem_fixedSubmodule_iff.mp u.1.2)
          (congrArg Subtype.val (sub_eq_zero.mp (LinearMap.mem_ker.mp u.2)))⟩
      invFun := fun v ↦
        ⟨⟨v.1, Dynamics.mem_fixedSubmodule_iff.mpr fun h hh ↦
            (Dynamics.mem_fixedSubmodule_iff.mp v.2) h (ha_sub hh)⟩,
          LinearMap.mem_ker.mpr (sub_eq_zero.mpr (Subtype.ext <|
            (Dynamics.mem_fixedSubmodule_iff.mp v.2) a ha_mem))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have himg : Φ '' UPlus = fixedSliceO2 Ω H₂ := by
    ext v
    exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ hu, fun hv ↦ ⟨Φ.symm v, hv, Φ.apply_symm_apply v⟩⟩
  have hmap : Φ ∘ gPlus ∘ Φ.symm = fixedRestrictionO2 hadm.isEquivariant H₂ := by
    ext v
    rfl
  have hconj := TauCeti.brouwerDegree_conj_continuousLinearEquiv Φ gPlus UPlus 0
  rw [himg, hmap, map_zero] at hconj
  rw [fixedBrouwerDegreeO2_def, fixedBrouwerDegreeO2_def, hconj]
  exact hdvd

/-- $\mathbb{Z}/2\mathbb{Z}$ parity between `SO2` and `O2` fixed-point Brouwer degrees. -/
theorem two_dvd_fixedBrouwerDegreeO2_SO2_sub_top {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    {f : V → V} {Ω : Set V} (hadm : Dynamics.IsAdmissibleGPair O2 f Ω) :
    (2 : ℤ) ∣
      (fixedBrouwerDegreeO2 hadm.isEquivariant Ω SO2 -
        fixedBrouwerDegreeO2 hadm.isEquivariant Ω ⊤) := by
  refine fixedBrouwerDegreeO2_mod_two_of_involution hadm (a := kappa)
    (fun h hh ↦ by simpa [kappa_inv, mul_assoc] using SO2_normal.conj_mem h hh kappa)
    (by rw [kappa_mul_self]; exact SO2.one_mem) (fun _ _ ↦ Subgroup.mem_top _)
    (Subgroup.mem_top _) fun v hvSO2 hvkap g _ ↦ ?_
  rcases o2_eq_rotHom_or_rotHom_mul_kappa g with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact hvSO2 _ (rotHom_mem_SO2 z)
  · rw [mul_smul, hvkap, hvSO2 _ (rotHom_mem_SO2 z)]

/-- $\mathbb{Z}/2\mathbb{Z}$ parity between `dihedralSubgroupO2 k` and `dihedralSubgroupO2 (2 * k)`
fixed-point Brouwer degrees. -/
theorem two_dvd_fixedBrouwerDegreeO2_dihedral_sub_double {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    {f : V → V} {Ω : Set V} (hadm : Dynamics.IsAdmissibleGPair O2 f Ω) (k : ℕ+) :
    (2 : ℤ) ∣
      (fixedBrouwerDegreeO2 hadm.isEquivariant Ω (dihedralSubgroupO2 k) -
        fixedBrouwerDegreeO2 hadm.isEquivariant Ω (dihedralSubgroupO2 (2 * k))) := by
  let a : O2 := rotHom (circleGen (2 * k))
  have ha_2k : a ∈ dihedralSubgroupO2 (2 * k) :=
    rotHom_mem_dihedralSubgroupO2_iff.mpr (by rw [← orderOf_dvd_iff_pow_eq_one, orderOf_circleGen])
  have ha_norm : ∀ h ∈ dihedralSubgroupO2 k, a⁻¹ * h * a ∈ dihedralSubgroupO2 k := by
    intro h hh
    have han : a⁻¹ ∈ Subgroup.normalizer (dihedralSubgroupO2 k : Set O2) :=
      Subgroup.inv_mem _ (by rw [normalizer_dihedralSubgroupO2]; exact ha_2k)
    simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp han h).mp hh
  have ha_sq : a * a ∈ dihedralSubgroupO2 k := by
    rw [show a * a = rotHom (circleGen (2 * k) ^ 2) by simp [a, sq],
      rotHom_mem_dihedralSubgroupO2_iff, ← pow_mul,
      show 2 * (k : ℕ) = ((2 * k : ℕ+) : ℕ) from rfl,
      ← orderOf_dvd_iff_pow_eq_one, orderOf_circleGen]
  have ha_sub : dihedralSubgroupO2 k ≤ dihedralSubgroupO2 (2 * k) := by
    rintro g ⟨z, hz, rfl | rfl⟩
    · exact rotHom_mem_dihedralSubgroupO2_iff.mpr
        (by rw [PNat.mul_coe, PNat.val_ofNat, mul_comm, pow_mul, hz, one_pow])
    · exact rotHom_mul_kappa_mem_dihedralSubgroupO2_iff.mpr
        (by rw [PNat.mul_coe, PNat.val_ofNat, mul_comm, pow_mul, hz, one_pow])
  refine fixedBrouwerDegreeO2_mod_two_of_involution hadm ha_norm ha_sq ha_sub ha_2k
    fun v hvDk hva g hg ↦ ?_
  have ha_stab : a ∈ MulAction.stabilizer O2 v := hva
  have hkap_stab : kappa ∈ MulAction.stabilizer O2 v := hvDk kappa (kappa_mem_dihedralSubgroupO2 k)
  have hrot_stab : ∀ z : Circle, z ∈ circleRootsSubgroup (2 * k) →
      rotHom z ∈ MulAction.stabilizer O2 v := by
    intro z hz
    rw [circleRootsSubgroup_eq_zpowers, Subgroup.mem_zpowers_iff] at hz
    rcases hz with ⟨n, rfl⟩
    change rotHom (circleGen (2 * k) ^ n) • v = v
    rw [map_zpow]
    exact (MulAction.stabilizer O2 v).zpow_mem ha_stab n
  rcases mem_dihedralSubgroupO2_iff.mp hg with ⟨z, hz, rfl | rfl⟩
  · exact hrot_stab z hz
  · exact (MulAction.stabilizer O2 v).mul_mem (hrot_stab z hz) hkap_stab

/-- $\mathbb{Z}/2\mathbb{Z}$ parity between `dihedralSubgroupO2 k` and `⊤` fixed-point Brouwer
degrees via cutoff induction. -/
theorem two_dvd_fixedBrouwerDegreeO2_dihedral_sub_top {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    {f : V → V} {Ω : Set V} (hadm : Dynamics.IsAdmissibleGPair O2 f Ω) (k : ℕ+) :
    (2 : ℤ) ∣
      (fixedBrouwerDegreeO2 hadm.isEquivariant Ω (dihedralSubgroupO2 k) -
        fixedBrouwerDegreeO2 hadm.isEquivariant Ω ⊤) := by
  obtain ⟨K, hK⟩ := exists_cutoff_fixedSubmodule_dihedral_eq_top (V := V)
  let pow2 : ℕ → ℕ+ := fun n ↦ ⟨2 ^ n, pow_pos two_pos n⟩
  have hpow : ∀ n : ℕ, ∀ m : ℕ+, (2 : ℤ) ∣
      (fixedBrouwerDegreeO2 hadm.isEquivariant Ω (dihedralSubgroupO2 m) -
        fixedBrouwerDegreeO2 hadm.isEquivariant Ω (dihedralSubgroupO2 (pow2 n * m))) := by
    intro n
    induction n with
    | zero =>
      intro m
      have h1 : pow2 0 * m = m := PNat.coe_injective (by simp [pow2])
      rw [h1, sub_self]
      exact dvd_zero 2
    | succ n ih =>
      intro m
      have hmul : pow2 (n + 1) * m = 2 * (pow2 n * m) := by
        apply PNat.coe_injective
        change 2 ^ (n + 1) * (m : ℕ) = 2 * (2 ^ n * (m : ℕ))
        rw [pow_succ']
        ring
      rw [hmul, ← sub_add_sub_cancel
        (fixedBrouwerDegreeO2 hadm.isEquivariant Ω (dihedralSubgroupO2 m))
        (fixedBrouwerDegreeO2 hadm.isEquivariant Ω (dihedralSubgroupO2 (pow2 n * m)))
        (fixedBrouwerDegreeO2 hadm.isEquivariant Ω (dihedralSubgroupO2 (2 * (pow2 n * m))))]
      exact dvd_add (ih m) (two_dvd_fixedBrouwerDegreeO2_dihedral_sub_double hadm _)
  let n : ℕ := K + 1
  let m : ℕ+ := pow2 n * k
  have hm_gt : K < (m : ℕ) := by
    have hk1 : 1 ≤ (k : ℕ) := k.pos
    have h2K : K < 2 ^ n := Nat.lt_trans Nat.lt_two_pow_self
      (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self K))
    calc
      K < 2 ^ n := h2K
      _ = 2 ^ n * 1 := (mul_one _).symm
      _ ≤ 2 ^ n * (k : ℕ) := Nat.mul_le_mul_left _ hk1
      _ = (m : ℕ) := rfl
  have heq := fixedBrouwerDegreeO2_dihedral_eq_top_of_cutoff hK hadm.isEquivariant Ω hm_gt
  simpa [m, heq] using hpow n k

end Papers.arxiv_2510_10901
