module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Baskov, "Isomorphic Loday functors of
   non-homeomorphic spaces", arXiv:2512.17618 (v1), https://arxiv.org/abs/2512.17618. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17618.CylinderMobiusCharts

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Topological Boundary Classification and Non-Homeomorphism of Cylinder and Möbius Strip

This module proves under standard Lean axioms that the cylinder `cylinder` and the Möbius strip
`mobiusStrip` (defined in `CylinderMobius.lean`, with boundary invariance and automorphisms in
`CylinderMobiusCharts.lean`) have disconnected vs. connected boundaries and therefore are not
homeomorphic, and consequently that `C(cylinder, ℂ)` and `C(mobiusStrip, ℂ)` are isomorphic
neither as rings nor as unital or non-unital `ℂ`-algebras.

## Main statements

- `mem_boundaryPoints_cylinder_iff`, `mem_boundaryPoints_mobiusStrip_iff`: exact boundary
  characterizations for `cylinder` and `mobiusStrip`.
- `not_isPreconnected_boundaryPoints_cylinder`, `isPreconnected_boundaryPoints_mobiusStrip`: the
  boundary of `cylinder` is disconnected while the boundary of `mobiusStrip` is connected.
- `isEmpty_homeomorph_cylinder_mobiusStrip`, `isEmpty_ringEquiv_cylinder_mobiusStrip`,
  `isEmpty_algEquiv_cylinder_mobiusStrip`, `isEmpty_nonUnitalAlgEquiv_cylinder_mobiusStrip`:
  `cylinder` and `mobiusStrip` are not homeomorphic and their rings and `ℂ`-algebras of continuous
  functions are not isomorphic.

Verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17618

open scoped unitInterval

/-! ### Local charts, boundary points, and interior points -/

section LocalCharts

private lemma openChart_isOpen {Q : Type*} [TopologicalSpace Q]
    (π : unitInterval × unitInterval → Q)
    (r : (unitInterval × unitInterval) → (unitInterval × unitInterval) → Prop)
    (hπ : Topology.IsQuotientMap π)
    (hπ_eq : ∀ p q, π p = π q ↔ r p q)
    (hr_int : ∀ p q, r p q → (0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1) → p = q)
    {S : Set (ℝ × ℝ)}
    (hS_sub : S ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hW_open : IsOpen {p : unitInterval × unitInterval | ((p.1 : ℝ), (p.2 : ℝ)) ∈ S}) :
    IsOpen (π '' {p : unitInterval × unitInterval | ((p.1 : ℝ), (p.2 : ℝ)) ∈ S}) := by
  let W : Set (unitInterval × unitInterval) := {p | ((p.1 : ℝ), (p.2 : ℝ)) ∈ S}
  have hpre : π ⁻¹' (π '' W) = W := by
    ext p
    refine ⟨fun ⟨q, hq, hqp⟩ ↦ ?_, fun hp ↦ ⟨p, hp, rfl⟩⟩
    have hq_int : 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < 1 := (hS_sub hq).1
    have hqp_eq : q = p := hr_int q p ((hπ_eq q p).mp hqp) hq_int
    rwa [← hqp_eq]
  rw [← hπ.isOpen_preimage, hpre]
  exact hW_open

private noncomputable def openChartHomeomorph {Q : Type*} [TopologicalSpace Q]
    (π : unitInterval × unitInterval → Q)
    (r : (unitInterval × unitInterval) → (unitInterval × unitInterval) → Prop)
    (hπ : Topology.IsQuotientMap π)
    (hπ_eq : ∀ p q, π p = π q ↔ r p q)
    (hr_int : ∀ p q, r p q → (0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1) → p = q)
    {S : Set (ℝ × ℝ)}
    (hS_sub : S ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hW_open : IsOpen {p : unitInterval × unitInterval | ((p.1 : ℝ), (p.2 : ℝ)) ∈ S}) :
    S ≃ₜ (π '' {p : unitInterval × unitInterval | ((p.1 : ℝ), (p.2 : ℝ)) ∈ S}) := by
  let W : Set (unitInterval × unitInterval) := {p | ((p.1 : ℝ), (p.2 : ℝ)) ∈ S}
  let V : Set Q := π '' W
  have hV_open : IsOpen V := openChart_isOpen π r hπ hπ_eq hr_int hS_sub hW_open
  have hpre : π ⁻¹' V = W := by
    ext p
    refine ⟨fun ⟨q, hq, hqp⟩ ↦ ?_, fun hp ↦ ⟨p, hp, rfl⟩⟩
    have hqp_eq : q = p := hr_int q p ((hπ_eq q p).mp hqp) (hS_sub hq).1
    rwa [← hqp_eq]
  let e₁ : S ≃ₜ {p : unitInterval × unitInterval // p ∈ π ⁻¹' V} :=
    { toFun := fun ⟨xy, hxy⟩ ↦
        ⟨(⟨xy.1, (hS_sub hxy).1.1.le, (hS_sub hxy).1.2.le⟩, ⟨xy.2, (hS_sub hxy).2⟩), by
          rw [hpre]; exact hxy⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨((p.1 : ℝ), (p.2 : ℝ)), by rw [hpre] at hp; exact hp⟩
      left_inv := fun ⟨xy, hxy⟩ ↦ Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
        · exact Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
        · exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val) }
  have hbij : Function.Bijective (V.restrictPreimage π) := by
    refine ⟨fun p₁ p₂ hp ↦ ?_, fun ⟨z, q, hq, hqz⟩ ↦ ?_⟩
    · have hp1 : p₁.1 ∈ W := by rw [← hpre]; exact p₁.2
      have heq : p₁.1 = p₂.1 :=
        hr_int p₁.1 p₂.1 ((hπ_eq p₁.1 p₂.1).mp (congrArg Subtype.val hp)) (hS_sub hp1).1
      exact Subtype.ext heq
    · refine ⟨⟨q, by rw [hpre]; exact hq⟩, Subtype.ext hqz⟩
  let eqv := Equiv.ofBijective (V.restrictPreimage π) hbij
  have hq : Topology.IsQuotientMap (V.restrictPreimage π) :=
    hπ.restrictPreimage_isOpen hV_open
  let e₂ : {p : unitInterval × unitInterval // p ∈ π ⁻¹' V} ≃ₜ V :=
    { toEquiv := eqv
      continuous_toFun := hq.continuous
      continuous_invFun := by
        change Continuous (⇑eqv.symm)
        rw [hq.continuous_iff]
        have hcomp : (⇑eqv.symm ∘ V.restrictPreimage π) = id := funext fun p ↦ eqv.left_inv p
        rw [hcomp]
        exact continuous_id }
  exact e₁.trans e₂

private lemma openChartHomeomorph_apply {Q : Type*} [TopologicalSpace Q]
    (π : unitInterval × unitInterval → Q)
    (r : (unitInterval × unitInterval) → (unitInterval × unitInterval) → Prop)
    (hπ : Topology.IsQuotientMap π)
    (hπ_eq : ∀ p q, π p = π q ↔ r p q)
    (hr_int : ∀ p q, r p q → (0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1) → p = q)
    {S : Set (ℝ × ℝ)}
    (hS_sub : S ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hW_open : IsOpen {p : unitInterval × unitInterval | ((p.1 : ℝ), (p.2 : ℝ)) ∈ S})
    (xy : S) :
    (openChartHomeomorph π r hπ hπ_eq hr_int hS_sub hW_open xy : Q) =
      π (⟨xy.1.1, (hS_sub xy.2).1.1.le, (hS_sub xy.2).1.2.le⟩,
        ⟨xy.1.2, (hS_sub xy.2).2⟩) :=
  rfl

private lemma cylinderRel_int (p q : unitInterval × unitInterval)
    (hpq : cylinderRel p q) (hp : 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1) : p = q := by
  rw [cylinderRel_iff] at hpq
  rcases hpq with rfl | ⟨hp0, _⟩ | ⟨hp1, _⟩
  · rfl
  · exfalso; simp [hp0] at hp
  · exfalso; simp [hp1] at hp

private lemma mobiusRel_int (p q : unitInterval × unitInterval)
    (hpq : mobiusRel p q) (hp : 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1) : p = q := by
  rw [mobiusRel_iff] at hpq
  rcases hpq with rfl | ⟨hp0, _⟩ | ⟨hp1, _⟩
  · rfl
  · exfalso; simp [hp0] at hp
  · exfalso; simp [hp1] at hp

private lemma isPuncturedLocallyContractible_of_bottom_interior {Q : Type*} [TopologicalSpace Q]
    (π : unitInterval × unitInterval → Q)
    (r : (unitInterval × unitInterval) → (unitInterval × unitInterval) → Prop)
    (hπ : Topology.IsQuotientMap π)
    (hπ_eq : ∀ p q, π p = π q ↔ r p q)
    (hr_int : ∀ p q, r p q → (0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1) → p = q)
    {x₀ : unitInterval} (hx₀0 : 0 < (x₀ : ℝ)) (hx₀1 : (x₀ : ℝ) < 1) :
    IsPuncturedLocallyContractible Q (π (x₀, 0)) := by
  rw [IsPuncturedLocallyContractible_iff]
  intro U hU hmem
  let p₀ : unitInterval × unitInterval := (x₀, 0)
  have hp₀_nhds : π ⁻¹' U ∈ nhds p₀ := (hU.preimage hπ.continuous).mem_nhds hmem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hp₀_nhds
  let δ : ℝ := min (ε / 2) (min (x₀ : ℝ) (min (1 - (x₀ : ℝ)) 1))
  have hδ_pos : 0 < δ := by
    simp only [δ, lt_min_iff]
    exact ⟨by positivity, hx₀0, by linarith, by norm_num⟩
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le_x₀ : δ ≤ (x₀ : ℝ) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_one_sub : δ ≤ 1 - (x₀ : ℝ) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_le_one : δ ≤ 1 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  let S : Set (ℝ × ℝ) := Set.Ioo ((x₀ : ℝ) - δ) ((x₀ : ℝ) + δ) ×ˢ Set.Ico 0 δ
  have hS_sub : S ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨hv1, by linarith⟩⟩
  have hW_eq :
      {p : unitInterval × unitInterval | ((p.1 : ℝ), (p.2 : ℝ)) ∈ S} =
        {p : unitInterval × unitInterval |
          ((p.1 : ℝ), (p.2 : ℝ)) ∈ Set.Ioo ((x₀ : ℝ) - δ) ((x₀ : ℝ) + δ) ×ˢ Set.Iio δ} := by
    ext p
    simp [S, p.2.2.1]
  have hW_open : IsOpen {p : unitInterval × unitInterval | ((p.1 : ℝ), (p.2 : ℝ)) ∈ S} := by
    rw [hW_eq]
    refine (isOpen_Ioo.prod isOpen_Iio).preimage ?_
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  let V : Set Q := π '' {p : unitInterval × unitInterval | ((p.1 : ℝ), (p.2 : ℝ)) ∈ S}
  have hV_open : IsOpen V := openChart_isOpen π r hπ hπ_eq hr_int hS_sub hW_open
  have hs₀ : ((x₀ : ℝ), (0 : ℝ)) ∈ S :=
    ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hδ_pos⟩⟩
  have hqV : π (x₀, 0) ∈ V := ⟨(x₀, 0), hs₀, rfl⟩
  have hVU : V ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · have hdx : |(p.1 : ℝ) - (x₀ : ℝ)| < δ :=
        abs_sub_lt_iff.mpr ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
      rw [Subtype.dist_eq, Real.dist_eq]
      exact lt_trans hdx hδ_lt_ε
    · have hdy : |(p.2 : ℝ) - 0| < δ := by
        rw [sub_zero, abs_of_nonneg p.2.2.1]
        exact hp.2.2
      rw [Subtype.dist_eq, Real.dist_eq]
      simpa [p₀, Set.Icc.coe_zero] using lt_trans hdy hδ_lt_ε
  let e : S ≃ₜ V := openChartHomeomorph π r hπ hπ_eq hr_int hS_sub hW_open
  let s₀ : S := ⟨((x₀ : ℝ), 0), hs₀⟩
  have hes₀ : e s₀ = ⟨π (x₀, 0), hqV⟩ := by
    apply Subtype.ext
    rw [openChartHomeomorph_apply]
    rfl
  let T : Set (ℝ × ℝ) := S \ {((x₀ : ℝ), (0 : ℝ))}
  let φ : T ≃ₜ {z : Q // z ∈ V ∧ z ≠ π (x₀, 0)} :=
    { toFun := fun w ↦
        ⟨(e ⟨w.1, w.2.1⟩ : Q), (e ⟨w.1, w.2.1⟩).2, fun h ↦ w.2.2 <| by
          have hew : e ⟨w.1, w.2.1⟩ = e s₀ := Subtype.ext (h.trans (congrArg Subtype.val hes₀).symm)
          exact congrArg Subtype.val (e.injective hew)⟩
      invFun := fun z ↦
        ⟨(e.symm ⟨z.1, z.2.1⟩ : ℝ × ℝ), (e.symm ⟨z.1, z.2.1⟩).2, fun h ↦ z.2.2 <| by
          have hez : e.symm ⟨z.1, z.2.1⟩ = s₀ := Subtype.ext h
          have hz' : (⟨z.1, z.2.1⟩ : V) = e s₀ := (e.symm_apply_eq).mp hez
          exact congrArg Subtype.val (hz'.trans hes₀)⟩
      left_inv := fun w ↦ Subtype.ext (by simp [e.symm_apply_apply])
      right_inv := fun z ↦ Subtype.ext (by simp [e.apply_symm_apply])
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.comp (e.continuous.comp ?_)) _
        exact Continuous.subtype_mk continuous_subtype_val _
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.comp (e.symm.continuous.comp ?_)) _
        exact Continuous.subtype_mk continuous_subtype_val _ }
  have hstar : StarConvex ℝ ((x₀ : ℝ), δ / 2) T := by
    have hS_conv : Convex ℝ S := (convex_Ioo _ _).prod (convex_Ico _ _)
    have hcS : ((x₀ : ℝ), δ / 2) ∈ S :=
      ⟨⟨by linarith, by linarith⟩, ⟨by positivity, by linarith⟩⟩
    intro y hy a b ha hb hab
    refine ⟨hS_conv.starConvex hcS hy.1 ha hb hab, fun heq ↦ hy.2 ?_⟩
    have hy2 := congrArg Prod.snd heq
    simp only [smul_eq_mul, Prod.smul_snd, Prod.snd_add] at hy2
    have hterm1 : 0 ≤ a * (δ / 2) := mul_nonneg ha (by positivity)
    have hterm2 : 0 ≤ b * y.2 := mul_nonneg hb hy.1.2.1
    have h1 : a * (δ / 2) = 0 := by linarith
    have h2 : b * y.2 = 0 := by linarith
    have ha0 : a = 0 := (mul_eq_zero.mp h1).resolve_right (by positivity)
    have hb1 : b = 1 := by linarith
    have hy20 : y.2 = 0 := by simpa [hb1] using h2
    have hy1 := congrArg Prod.fst heq
    simp only [ha0, hb1, zero_smul, one_smul, zero_add] at hy1
    exact Prod.ext hy1 hy20
  have hT_ne : T.Nonempty :=
    ⟨((x₀ : ℝ), δ / 2), ⟨⟨by linarith, by linarith⟩, ⟨by positivity, by linarith⟩⟩, by
      intro h
      have := congrArg Prod.snd h
      linarith⟩
  have hT_contr : ContractibleSpace T := hstar.contractibleSpace hT_ne
  exact ⟨V, hV_open, hqV, hVU, φ.symm.contractibleSpace⟩

private noncomputable def circleFromComplex (c : ℂ) (hc : c ≠ 0) : Circle :=
  ⟨((‖c‖⁻¹ : ℝ) : ℂ) * c, mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg c)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]⟩

private lemma circleFromComplex_smul {ρ : ℝ} (hρ : 0 < ρ) (z : Circle) :
    circleFromComplex ((ρ : ℂ) * (z : ℂ))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') z.coe_ne_zero) = z := by
  apply Circle.ext
  have hnorm : ‖(ρ : ℂ) * (z : ℂ)‖ = ρ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, z.norm_coe, mul_one]
  change ((‖(ρ : ℂ) * (z : ℂ)‖⁻¹ : ℝ) : ℂ) * ((ρ : ℂ) * (z : ℂ)) = (z : ℂ)
  rw [hnorm, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne'),
    one_mul]

private lemma not_isPuncturedLocallyContractible_of_interior {Q : Type*} [TopologicalSpace Q]
    (π : unitInterval × unitInterval → Q)
    (r : (unitInterval × unitInterval) → (unitInterval × unitInterval) → Prop)
    (hπ : Topology.IsQuotientMap π)
    (hπ_eq : ∀ p q, π p = π q ↔ r p q)
    (hr_int : ∀ p q, r p q → (0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1) → p = q)
    {x₀ y₀ : unitInterval} (hx₀0 : 0 < (x₀ : ℝ)) (hx₀1 : (x₀ : ℝ) < 1)
    (hy₀0 : 0 < (y₀ : ℝ)) (hy₀1 : (y₀ : ℝ) < 1) :
    ¬ IsPuncturedLocallyContractible Q (π (x₀, y₀)) := by
  intro hloc
  let S₀ : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  have hS₀_sub : S₀ ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.prod_mono le_rfl Set.Ioo_subset_Icc_self
  have hW₀_open : IsOpen {p : unitInterval × unitInterval | ((p.1 : ℝ), (p.2 : ℝ)) ∈ S₀} := by
    refine (isOpen_Ioo.prod isOpen_Ioo).preimage ?_
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  let U : Set Q := π '' {p : unitInterval × unitInterval | ((p.1 : ℝ), (p.2 : ℝ)) ∈ S₀}
  have hU_open : IsOpen U := openChart_isOpen π r hπ hπ_eq hr_int hS₀_sub hW₀_open
  have hs₀_mem : ((x₀ : ℝ), (y₀ : ℝ)) ∈ S₀ := ⟨⟨hx₀0, hx₀1⟩, ⟨hy₀0, hy₀1⟩⟩
  have hqU : π (x₀, y₀) ∈ U := ⟨(x₀, y₀), hs₀_mem, rfl⟩
  obtain ⟨V, hV_open, hqV, hVU, hV_contr⟩ :=
    (IsPuncturedLocallyContractible_iff _ _).mp hloc U hU_open hqU
  let e₀ : S₀ ≃ₜ U := openChartHomeomorph π r hπ hπ_eq hr_int hS₀_sub hW₀_open
  let s₀ : S₀ := ⟨((x₀ : ℝ), (y₀ : ℝ)), hs₀_mem⟩
  have hes₀ : e₀ s₀ = ⟨π (x₀, y₀), hqU⟩ := by
    apply Subtype.ext
    rw [openChartHomeomorph_apply]
  let V₀ : Set S₀ := {w : S₀ | (e₀ w : Q) ∈ V}
  have hV₀_open : IsOpen V₀ :=
    (hV_open.preimage continuous_subtype_val).preimage e₀.continuous
  have hs₀V : s₀ ∈ V₀ := by simpa [V₀, hes₀] using hqV
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hV₀_open s₀ hs₀V
  let mxy : ℝ := min (min (x₀ : ℝ) (1 - (x₀ : ℝ))) (min (y₀ : ℝ) (1 - (y₀ : ℝ)))
  let ρ : ℝ := min (r₀ / 2) (mxy / 2)
  have hmxy_pos : 0 < mxy := by
    simp only [mxy, lt_min_iff]
    exact ⟨⟨hx₀0, by linarith⟩, ⟨hy₀0, by linarith⟩⟩
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_lt_r₀ : ρ < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρ_mxy : ρ ≤ mxy / 2 := min_le_right _ _
  have hmxy1 : mxy ≤ min (x₀ : ℝ) (1 - (x₀ : ℝ)) := min_le_left _ _
  have hmxy2 : mxy ≤ min (y₀ : ℝ) (1 - (y₀ : ℝ)) := min_le_right _ _
  have hρ_x₀ : ρ ≤ (x₀ : ℝ) / 2 := by
    have h := le_trans hmxy1 (min_le_left _ _)
    linarith
  have hρ_1x₀ : ρ ≤ (1 - (x₀ : ℝ)) / 2 := by
    have h := le_trans hmxy1 (min_le_right _ _)
    linarith
  have hρ_y₀ : ρ ≤ (y₀ : ℝ) / 2 := by
    have h := le_trans hmxy2 (min_le_left _ _)
    linarith
  have hρ_1y₀ : ρ ≤ (1 - (y₀ : ℝ)) / 2 := by
    have h := le_trans hmxy2 (min_le_right _ _)
    linarith
  let ptCircle (z : Circle) : S₀ :=
    ⟨((x₀ : ℝ) + ρ * (z : ℂ).re, (y₀ : ℝ) + ρ * (z : ℂ).im), by
      have hre : |(z : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm z).trans_eq z.norm_coe
      have him : |(z : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm z).trans_eq z.norm_coe
      rcases abs_le.mp hre with ⟨hre1, hre2⟩
      rcases abs_le.mp him with ⟨him1, him2⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith⟩
  have hptCircle_ball : ∀ z : Circle, ptCircle z ∈ Metric.ball s₀ r₀ := by
    intro z
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, max_lt_iff]
    have hre : |(z : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm z).trans_eq z.norm_coe
    have him : |(z : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm z).trans_eq z.norm_coe
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq]
      change |((x₀ : ℝ) + ρ * (z : ℂ).re) - (x₀ : ℝ)| < r₀
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ_pos]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hρ_pos.le hre) hρ_lt_r₀
    · rw [Real.dist_eq]
      change |((y₀ : ℝ) + ρ * (z : ℂ).im) - (y₀ : ℝ)| < r₀
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ_pos]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hρ_pos.le him) hρ_lt_r₀
  have hptCircle_ne : ∀ z : Circle, (e₀ (ptCircle z) : Q) ≠ π (x₀, y₀) := by
    intro z hz
    have hez : e₀ (ptCircle z) = e₀ s₀ := Subtype.ext (hz.trans (congrArg Subtype.val hes₀).symm)
    have hpz := e₀.injective hez
    have hre : ρ * (z : ℂ).re = 0 := by
      have := congrArg (fun w : S₀ ↦ w.1.1) hpz
      dsimp [ptCircle, s₀] at this
      linarith
    have him : ρ * (z : ℂ).im = 0 := by
      have := congrArg (fun w : S₀ ↦ w.1.2) hpz
      dsimp [ptCircle, s₀] at this
      linarith
    have hre0 : (z : ℂ).re = 0 := (mul_eq_zero.mp hre).resolve_left hρ_pos.ne'
    have him0 : (z : ℂ).im = 0 := (mul_eq_zero.mp him).resolve_left hρ_pos.ne'
    exact z.coe_ne_zero (Complex.ext hre0 him0)
  let hCircle : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let f₁ : C(AddCircle (1 : ℝ), {w : Q // w ∈ V ∧ w ≠ π (x₀, y₀)}) :=
    { toFun := fun t ↦
        ⟨(e₀ (ptCircle (hCircle t)) : Q), hball (hptCircle_ball (hCircle t)),
          hptCircle_ne (hCircle t)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.comp (e₀.continuous.comp ?_)) _
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact continuous_const.add (continuous_const.mul
            (Complex.continuous_re.comp (continuous_subtype_val.comp hCircle.continuous)))
        · exact continuous_const.add (continuous_const.mul
            (Complex.continuous_im.comp (continuous_subtype_val.comp hCircle.continuous))) }
  let disp (w : {w : Q // w ∈ V ∧ w ≠ π (x₀, y₀)}) : ℂ :=
    let p := e₀.symm ⟨w.1, hVU w.2.1⟩
    ((p.1.1 - (x₀ : ℝ) : ℝ) : ℂ) + ((p.1.2 - (y₀ : ℝ) : ℝ) : ℂ) * Complex.I
  have hdisp_ne : ∀ w : {w : Q // w ∈ V ∧ w ≠ π (x₀, y₀)}, disp w ≠ 0 := by
    intro w h0
    have hre : (e₀.symm ⟨w.1, hVU w.2.1⟩).1.1 = (x₀ : ℝ) := by
      have := congrArg Complex.re h0
      simp only [disp, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, Complex.zero_re] at this
      linarith
    have him : (e₀.symm ⟨w.1, hVU w.2.1⟩).1.2 = (y₀ : ℝ) := by
      have := congrArg Complex.im h0
      simp only [disp, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
        mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add,
        Complex.zero_im] at this
      linarith
    have hs : e₀.symm ⟨w.1, hVU w.2.1⟩ = s₀ := Subtype.ext (Prod.ext hre him)
    have hwe : (⟨w.1, hVU w.2.1⟩ : U) = e₀ s₀ := (e₀.symm_apply_eq).mp hs
    exact w.2.2 (congrArg Subtype.val (hwe.trans hes₀))
  have hdisp_cont : Continuous disp := by
    let gU : {w : Q // w ∈ V ∧ w ≠ π (x₀, y₀)} → S₀ :=
      fun w ↦ e₀.symm ⟨w.1, hVU w.2.1⟩
    have hgU : Continuous gU :=
      e₀.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
    refine Continuous.add ?_ (Continuous.mul ?_ continuous_const)
    · exact Complex.continuous_ofReal.comp
        ((continuous_fst.comp (continuous_subtype_val.comp hgU)).sub continuous_const)
    · exact Complex.continuous_ofReal.comp
        ((continuous_snd.comp (continuous_subtype_val.comp hgU)).sub continuous_const)
  let retCircle (w : {w : Q // w ∈ V ∧ w ≠ π (x₀, y₀)}) : Circle :=
    circleFromComplex (disp w) (hdisp_ne w)
  have hretCircle_cont : Continuous retCircle := by
    refine Continuous.subtype_mk (Continuous.mul ?_ hdisp_cont) _
    exact Complex.continuous_ofReal.comp
      ((continuous_norm.comp hdisp_cont).inv₀ fun w ↦ norm_ne_zero_iff.mpr (hdisp_ne w))
  let f₂ : C({w : Q // w ∈ V ∧ w ≠ π (x₀, y₀)}, AddCircle (1 : ℝ)) :=
    ⟨fun w ↦ hCircle.symm (retCircle w), hCircle.symm.continuous.comp hretCircle_cont⟩
  have hf₂₁ : ∀ t : AddCircle (1 : ℝ), f₂ (f₁ t) = t := by
    intro t
    have hdisp_val : disp (f₁ t) = (ρ : ℂ) * ((hCircle t : Circle) : ℂ) := by
      have hp : e₀.symm ⟨(f₁ t).1, hVU (f₁ t).2.1⟩ = ptCircle (hCircle t) := by
        change e₀.symm (e₀ (ptCircle (hCircle t))) = ptCircle (hCircle t)
        exact e₀.symm_apply_apply _
      dsimp only [disp]
      rw [hp]
      apply Complex.ext
      · simp [ptCircle]
      · simp [ptCircle]
    have hret : retCircle (f₁ t) = hCircle t := by
      dsimp only [retCircle]
      have h1 : circleFromComplex (disp (f₁ t)) (hdisp_ne (f₁ t)) =
          circleFromComplex ((ρ : ℂ) * ((hCircle t : Circle) : ℂ))
            (mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ_pos.ne') (hCircle t).coe_ne_zero) := by
        congr 1
      rw [h1, circleFromComplex_smul hρ_pos]
    change hCircle.symm (retCircle (f₁ t)) = t
    rw [hret, hCircle.symm_apply_apply]
  have : SimplyConnectedSpace {w : Q // w ∈ V ∧ w ≠ π (x₀, y₀)} :=
    SimplyConnectedSpace.ofContractible _
  let γ₀ : Path (0 : AddCircle (1 : ℝ)) 0 := AddCircle.zsmulLoop 1 0 1
  have hhom :
      (Path.Homotopic.Quotient.mk γ₀).map f₁ = (Path.Homotopic.Quotient.refl 0).map f₁ :=
    Subsingleton.elim _ _
  have hhom₂ := congrArg (fun q ↦ q.map f₂) hhom
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp] at hhom₂
  have hf20 : (f₂.comp f₁) (0 : AddCircle (1 : ℝ)) = 0 := hf₂₁ 0
  have hcast := congrArg (fun q ↦ q.cast hf20.symm hf20.symm) hhom₂
  have hp₁ : (γ₀.map (f₂.comp f₁).continuous).cast hf20.symm hf20.symm = γ₀ := by
    ext t
    exact hf₂₁ (γ₀ t)
  have hp₂ :
      ((Path.refl (0 : AddCircle (1 : ℝ))).map (f₂.comp f₁).continuous).cast hf20.symm hf20.symm =
        Path.refl (0 : AddCircle (1 : ℝ)) := by
    ext t
    exact hf20
  have hq_eq : Path.Homotopic.Quotient.mk γ₀ = Path.Homotopic.Quotient.refl 0 := by
    have hcast' :
        Path.Homotopic.Quotient.mk ((γ₀.map (f₂.comp f₁).continuous).cast hf20.symm hf20.symm) =
          Path.Homotopic.Quotient.mk
            (((Path.refl (0 : AddCircle (1 : ℝ))).map (f₂.comp f₁).continuous).cast
              hf20.symm hf20.symm) :=
      hcast
    simpa [hp₁, hp₂] using hcast'
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hfg :
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₀) :
        FundamentalGroup (AddCircle (1 : ℝ)) 0) = 1 := by
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₀) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.refl 0)
    rw [hq_eq]
  have hw := congrArg (AddCircle.windingNumber (p := (1 : ℝ)) (x := (0 : ℝ))) hfg
  have hw1 : AddCircle.windingNumber (p := (1 : ℝ)) (x := (0 : ℝ))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₀)) = 1 := by
    simpa [γ₀] using AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 1
  have hw0 : AddCircle.windingNumber (p := (1 : ℝ)) (x := (0 : ℝ)) 1 = 0 := by
    simp [AddCircle.windingNumber]
  omega

private lemma isPuncturedLocallyContractible_cylinderMk_zero (x : unitInterval) :
    IsPuncturedLocallyContractible cylinder (cylinderMk (x, 0)) := by
  rcases eq_or_lt_of_le x.2.1 with hx0 | hx0
  · have hx : x = 0 := Subtype.ext hx0.symm
    rw [hx]
    refine (IsPuncturedLocallyContractible.congr cylinderShift (cylinderMk (0, 0))).mp ?_
    rw [cylinderShift_zero]
    exact isPuncturedLocallyContractible_of_bottom_interior cylinderMk cylinderRel
      isQuotientMap_cylinderMk cylinderMk_eq_iff cylinderRel_int (by norm_num) (by norm_num)
  · rcases eq_or_lt_of_le x.2.2 with hx1 | hx1
    · have hx : x = 1 := Subtype.ext hx1
      rw [hx, ← cylinderMk_zero_eq_one]
      refine (IsPuncturedLocallyContractible.congr cylinderShift (cylinderMk (0, 0))).mp ?_
      rw [cylinderShift_zero]
      exact isPuncturedLocallyContractible_of_bottom_interior cylinderMk cylinderRel
        isQuotientMap_cylinderMk cylinderMk_eq_iff cylinderRel_int (by norm_num) (by norm_num)
    · exact isPuncturedLocallyContractible_of_bottom_interior cylinderMk cylinderRel
        isQuotientMap_cylinderMk cylinderMk_eq_iff cylinderRel_int hx0 hx1

private lemma isPuncturedLocallyContractible_mobiusMk_zero (x : unitInterval) :
    IsPuncturedLocallyContractible mobiusStrip (mobiusMk (x, 0)) := by
  rcases eq_or_lt_of_le x.2.1 with hx0 | hx0
  · have hx : x = 0 := Subtype.ext hx0.symm
    rw [hx]
    refine (IsPuncturedLocallyContractible.congr mobiusShift (mobiusMk (0, 0))).mp ?_
    rw [mobiusShift_zero]
    exact isPuncturedLocallyContractible_of_bottom_interior mobiusMk mobiusRel
      isQuotientMap_mobiusMk mobiusMk_eq_iff mobiusRel_int (by norm_num) (by norm_num)
  · rcases eq_or_lt_of_le x.2.2 with hx1 | hx1
    · have hx : x = 1 := Subtype.ext hx1
      rw [hx, ← unitInterval.symm_one, ← mobiusMk_zero_eq_one]
      refine (IsPuncturedLocallyContractible.congr mobiusFlip (mobiusMk (0, 1))).mp ?_
      rw [mobiusFlip_mk, unitInterval.symm_one]
      refine (IsPuncturedLocallyContractible.congr mobiusShift (mobiusMk (0, 0))).mp ?_
      rw [mobiusShift_zero]
      exact isPuncturedLocallyContractible_of_bottom_interior mobiusMk mobiusRel
        isQuotientMap_mobiusMk mobiusMk_eq_iff mobiusRel_int (by norm_num) (by norm_num)
    · exact isPuncturedLocallyContractible_of_bottom_interior mobiusMk mobiusRel
        isQuotientMap_mobiusMk mobiusMk_eq_iff mobiusRel_int hx0 hx1

/-- Exact characterization of the boundary points of `cylinder`: points with vertical coordinate
`y = 0` or `y = 1`. -/
theorem mem_boundaryPoints_cylinder_iff (c : cylinder) :
    c ∈ boundaryPoints cylinder ↔ cylinder_y_coord c = 0 ∨ cylinder_y_coord c = 1 := by
  induction c using cylinder_ind with | h p =>
  rcases p with ⟨x, y⟩
  simp only [mem_boundaryPoints_iff, cylinder_y_coord_mk]
  constructor
  · intro h
    by_contra hy
    push Not at hy
    have hy0 : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1 fun h0 ↦ hy.1 (Subtype.ext h0.symm)
    have hy1 : (y : ℝ) < 1 := lt_of_le_of_ne y.2.2 fun h1 ↦ hy.2 (Subtype.ext h1)
    rcases eq_or_lt_of_le x.2.1 with hx0 | hx0
    · have hx : x = 0 := Subtype.ext hx0.symm
      rw [hx] at h
      have hs := (IsPuncturedLocallyContractible.congr cylinderShift (cylinderMk (0, y))).mpr h
      rw [cylinderShift_zero] at hs
      exact not_isPuncturedLocallyContractible_of_interior cylinderMk cylinderRel
        isQuotientMap_cylinderMk cylinderMk_eq_iff cylinderRel_int
        (by norm_num) (by norm_num) hy0 hy1 hs
    · rcases eq_or_lt_of_le x.2.2 with hx1 | hx1
      · have hx : x = 1 := Subtype.ext hx1
        rw [hx, ← cylinderMk_zero_eq_one] at h
        have hs := (IsPuncturedLocallyContractible.congr cylinderShift (cylinderMk (0, y))).mpr h
        rw [cylinderShift_zero] at hs
        exact not_isPuncturedLocallyContractible_of_interior cylinderMk cylinderRel
          isQuotientMap_cylinderMk cylinderMk_eq_iff cylinderRel_int
          (by norm_num) (by norm_num) hy0 hy1 hs
      · exact not_isPuncturedLocallyContractible_of_interior cylinderMk cylinderRel
          isQuotientMap_cylinderMk cylinderMk_eq_iff cylinderRel_int hx0 hx1 hy0 hy1 h
  · rintro (rfl | rfl)
    · exact isPuncturedLocallyContractible_cylinderMk_zero x
    · refine (IsPuncturedLocallyContractible.congr cylinderFlip (cylinderMk (x, 1))).mp ?_
      rw [cylinderFlip_mk, unitInterval.symm_one]
      exact isPuncturedLocallyContractible_cylinderMk_zero x

/-- Exact characterization of the boundary points of `mobiusStrip`: images of `[0, 1] × {0, 1}`. -/
theorem mem_boundaryPoints_mobiusStrip_iff (m : mobiusStrip) :
    m ∈ boundaryPoints mobiusStrip ↔
      ∃ x : unitInterval, m = mobiusMk (x, 0) ∨ m = mobiusMk (x, 1) := by
  induction m using mobius_ind with | h p =>
  rcases p with ⟨x, y⟩
  simp only [mem_boundaryPoints_iff]
  constructor
  · intro h
    by_contra hy
    push Not at hy
    have hy0 : 0 < (y : ℝ) :=
      lt_of_le_of_ne y.2.1 fun h0 ↦
        (hy x).1 (by have hy' : y = 0 := Subtype.ext h0.symm; rw [hy'])
    have hy1 : (y : ℝ) < 1 :=
      lt_of_le_of_ne y.2.2 fun h1 ↦
        (hy x).2 (by have hy' : y = 1 := Subtype.ext h1; rw [hy'])
    rcases eq_or_lt_of_le x.2.1 with hx0 | hx0
    · have hx : x = 0 := Subtype.ext hx0.symm
      rw [hx] at h
      have hs := (IsPuncturedLocallyContractible.congr mobiusShift (mobiusMk (0, y))).mpr h
      rw [mobiusShift_zero] at hs
      exact not_isPuncturedLocallyContractible_of_interior mobiusMk mobiusRel
        isQuotientMap_mobiusMk mobiusMk_eq_iff mobiusRel_int
        (by norm_num) (by norm_num) hy0 hy1 hs
    · rcases eq_or_lt_of_le x.2.2 with hx1 | hx1
      · have hx : x = 1 := Subtype.ext hx1
        rw [hx] at h
        have hs := (IsPuncturedLocallyContractible.congr mobiusShift (mobiusMk (1, y))).mpr h
        rw [mobiusShift_one] at hs
        have hsy0 : 0 < (unitInterval.symm y : ℝ) := by
          rw [unitInterval.coe_symm_eq]; linarith
        have hsy1 : (unitInterval.symm y : ℝ) < 1 := by
          rw [unitInterval.coe_symm_eq]; linarith
        exact not_isPuncturedLocallyContractible_of_interior mobiusMk mobiusRel
          isQuotientMap_mobiusMk mobiusMk_eq_iff mobiusRel_int
          (by norm_num) (by norm_num) hsy0 hsy1 hs
      · exact not_isPuncturedLocallyContractible_of_interior mobiusMk mobiusRel
          isQuotientMap_mobiusMk mobiusMk_eq_iff mobiusRel_int hx0 hx1 hy0 hy1 h
  · rintro ⟨x', hm | hm⟩ <;> rw [hm]
    · exact isPuncturedLocallyContractible_mobiusMk_zero x'
    · refine (IsPuncturedLocallyContractible.congr mobiusFlip (mobiusMk (x', 1))).mp ?_
      rw [mobiusFlip_mk, unitInterval.symm_one]
      exact isPuncturedLocallyContractible_mobiusMk_zero x'

end LocalCharts

/-! ### Connectedness of boundaries and non-homeomorphism theorems -/

section MainTheorems

/-- The boundary of `cylinder` is disconnected (its two components are separated by `y < 1/2`
and `y > 1/2`). -/
theorem not_isPreconnected_boundaryPoints_cylinder :
    ¬ IsPreconnected (boundaryPoints cylinder) := by
  intro hpc
  let u : Set cylinder := (fun c ↦ (cylinder_y_coord c : ℝ)) ⁻¹' Set.Iio (1 / 2)
  let v : Set cylinder := (fun c ↦ (cylinder_y_coord c : ℝ)) ⁻¹' Set.Ioi (1 / 2)
  have hu : IsOpen u :=
    isOpen_Iio.preimage (continuous_subtype_val.comp continuous_cylinder_y_coord)
  have hv : IsOpen v :=
    isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_cylinder_y_coord)
  have huv : boundaryPoints cylinder ⊆ u ∪ v := by
    intro c hc
    rcases (mem_boundaryPoints_cylinder_iff c).mp hc with h0 | h1
    · left; simp [u, h0]
    · right; simp [v, h1]; norm_num
  have hnu : (boundaryPoints cylinder ∩ u).Nonempty :=
    ⟨cylinderMk (0, 0), (mem_boundaryPoints_cylinder_iff _).mpr (Or.inl (cylinder_y_coord_mk _)),
      by simp [u]⟩
  have hnv : (boundaryPoints cylinder ∩ v).Nonempty :=
    ⟨cylinderMk (0, 1), (mem_boundaryPoints_cylinder_iff _).mpr (Or.inr (cylinder_y_coord_mk _)),
      by simp [v]; norm_num⟩
  obtain ⟨c, -, hcu, hcv⟩ := hpc u v hu hv huv hnu hnv
  have hc1 : (cylinder_y_coord c : ℝ) < 1 / 2 := hcu
  have hc2 : 1 / 2 < (cylinder_y_coord c : ℝ) := hcv
  linarith

/-- The boundary of `mobiusStrip` is connected (it is the continuous image of `[0, 2]`). -/
theorem isPreconnected_boundaryPoints_mobiusStrip :
    IsPreconnected (boundaryPoints mobiusStrip) := by
  let γ : ℝ → mobiusStrip := fun t ↦
    if t ≤ 1 then mobiusMk (clampUnit t, 0) else mobiusMk (clampUnit (t - 1), 1)
  have hγ_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = mobiusMk (clampUnit t, 0) :=
    fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
  have hγ_ge : ∀ t ∈ Set.Icc (1 : ℝ) 2, γ t = mobiusMk (clampUnit (t - 1), 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht1
    · simp only [γ, le_rfl, ↓reduceIte, sub_self]
      have h1 : clampUnit 1 = 1 := Subtype.ext (clampUnit_coe_of_mem zero_le_one le_rfl)
      have h0 : clampUnit 0 = 0 := Subtype.ext (clampUnit_coe_of_mem le_rfl zero_le_one)
      rw [h1, h0]
      exact (mobiusMk_eq_iff _ _).mpr
        ((mobiusRel_iff _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl, by simp⟩)))
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ht1)
  have hcont : ContinuousOn γ (Set.Icc 0 2) := by
    have hunion : Set.Icc (0 : ℝ) 1 ∪ Set.Icc 1 2 = Set.Icc 0 2 :=
      Set.Icc_union_Icc_eq_Icc zero_le_one (by norm_num)
    rw [← hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine ContinuousOn.congr (f := fun t ↦ mobiusMk (clampUnit t, 0)) ?_ hγ_le
      fun_prop
    · refine ContinuousOn.congr (f := fun t ↦ mobiusMk (clampUnit (t - 1), 1)) ?_ hγ_ge
      fun_prop
  have himg : γ '' Set.Icc 0 2 = boundaryPoints mobiusStrip := by
    ext m
    refine ⟨?_, fun hm ↦ ?_⟩
    · rintro ⟨t, _, rfl⟩
      rw [mem_boundaryPoints_mobiusStrip_iff]
      by_cases ht : t ≤ 1
      · exact ⟨clampUnit t, Or.inl (ite_eq_left_iff.mpr fun h ↦ absurd ht h)⟩
      · exact ⟨clampUnit (t - 1), Or.inr (ite_eq_right_iff.mpr fun h ↦ absurd h ht)⟩
    · obtain ⟨x, hx | hx⟩ := (mem_boundaryPoints_mobiusStrip_iff m).mp hm
      · refine ⟨(x : ℝ), ⟨x.2.1, le_trans x.2.2 (by norm_num)⟩, ?_⟩
        rw [hγ_le (x : ℝ) x.2, hx]
        congr 2
        exact Subtype.ext (clampUnit_coe_of_mem x.2.1 x.2.2)
      · rcases eq_or_lt_of_le x.2.1 with hx0 | hx0
        · refine ⟨1, ⟨zero_le_one, by norm_num⟩, ?_⟩
          rw [hγ_ge 1 ⟨le_rfl, by norm_num⟩, hx]
          have h0 : x = 0 := Subtype.ext hx0.symm
          have hc0 : clampUnit (1 - 1) = 0 := Subtype.ext (by
            simp only [sub_self]
            exact clampUnit_coe_of_mem le_rfl zero_le_one)
          rw [h0, hc0]
        · refine ⟨(x : ℝ) + 1, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩, ?_⟩
          rw [hγ_ge ((x : ℝ) + 1) ⟨by linarith, by linarith [x.2.2]⟩, hx]
          congr 2
          exact Subtype.ext (by simp [clampUnit_coe_of_mem x.2.1 x.2.2])
  rw [← himg]
  exact isPreconnected_Icc.image γ hcont

/-- There is no homeomorphism between `cylinder` and `mobiusStrip`. -/
theorem isEmpty_homeomorph_cylinder_mobiusStrip : IsEmpty (cylinder ≃ₜ mobiusStrip) := by
  refine ⟨fun e ↦ not_isPreconnected_boundaryPoints_cylinder ?_⟩
  have h1 : IsPreconnected (e '' boundaryPoints cylinder) := by
    rw [image_boundaryPoints e]
    exact isPreconnected_boundaryPoints_mobiusStrip
  have h2 : e.symm '' (e '' boundaryPoints cylinder) = boundaryPoints cylinder := by
    ext c
    simp
  rw [← h2]
  exact h1.image e.symm e.symm.continuous.continuousOn

/-- `cylinder` and `mobiusStrip` are not homeomorphic. -/
theorem not_nonempty_homeomorph_cylinder_mobiusStrip : ¬ Nonempty (cylinder ≃ₜ mobiusStrip) :=
  not_nonempty_iff.mpr isEmpty_homeomorph_cylinder_mobiusStrip

/-- There is no ring isomorphism between `C(cylinder, ℂ)` and `C(mobiusStrip, ℂ)`. -/
theorem isEmpty_ringEquiv_cylinder_mobiusStrip :
    IsEmpty (C(cylinder, ℂ) ≃+* C(mobiusStrip, ℂ)) :=
  ⟨fun e ↦ isEmpty_homeomorph_cylinder_mobiusStrip.false (ContinuousMap.homeomorphOfRingEquiv e)⟩

/-- There is no unital `ℂ`-algebra isomorphism between `C(cylinder, ℂ)` and
`C(mobiusStrip, ℂ)`. -/
theorem isEmpty_algEquiv_cylinder_mobiusStrip :
    IsEmpty (C(cylinder, ℂ) ≃ₐ[ℂ] C(mobiusStrip, ℂ)) :=
  ⟨fun e ↦ isEmpty_homeomorph_cylinder_mobiusStrip.false (homeomorphOfAlgEquiv e).symm⟩

/-- There is no non-unital `ℂ`-algebra isomorphism between `C(cylinder, ℂ)` and
`C(mobiusStrip, ℂ)`. -/
theorem isEmpty_nonUnitalAlgEquiv_cylinder_mobiusStrip :
    IsEmpty (C(cylinder, ℂ) ≃ₙₐ[ℂ] C(mobiusStrip, ℂ)) :=
  ⟨fun e ↦ isEmpty_homeomorph_cylinder_mobiusStrip.false (homeomorphOfNonUnitalAlgEquiv e).symm⟩

end MainTheorems

end Papers.arxiv_2512_17618
