module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21227.ContractionFixedPoint

/-!
# Subinterval Restriction and Uniqueness of Characteristic Fixed Points

Time-slice restrictions `sliceFn` and `restrictCharSpace`, propagation of fixed-point equations
to subintervals (`compatibleInitTriple_slice_of_isFixedPt`, `charOpRaw_fixedPt_restrict`), and
global uniqueness on arbitrary intervals `[τ₀, τ₁]` by subinterval splitting
(`eq_of_subinterval_charFixedPt`, `fixedPoint_unique`), formalized from Appendix B of
`Expanding_rod.tex`.

## Main declarations

- `sliceFn`, `restrictCharSpace`: spatial trace at fixed time `c` and strip restriction to
  `[a, b] ⊆ [τ₀, τ₁]`.
- `compatibleInitTriple_slice_of_isFixedPt`, `charOpRaw_fixedPt_restrict`: compatibility of
  intermediate slices and subinterval fixed-point property.
- `eq_of_isFixedPt_charOpRaw_of_small`, `eq_of_subinterval_charFixedPt`, `fixedPoint_unique`:
  small-step and subinterval-splitting uniqueness for `charOpRaw` and `charOp`.

## Source correspondence

- `Expanding_rod.tex`, Appendix B (`\label{appendixB}`): uniqueness of characteristic fixed
  points by subinterval splitting.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Topology

/-! ### 1. Time Slices and Subinterval Restrictions -/

/-- Continuous trace of `φ : C(compactStrip τ₀ τ₁, ℝ)` at time `c`. -/
def sliceFn {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (φ : C(compactStrip τ₀ τ₁, ℝ)) (c y : ℝ) : ℝ :=
  stripExt hτ φ (c, y)

theorem sliceFn_def {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (φ : C(compactStrip τ₀ τ₁, ℝ)) (c y : ℝ) :
    sliceFn hτ φ c y = stripExt hτ φ (c, y) := by rfl

/-- Continuity of the time slice `sliceFn hτ φ c` on `rodInterval = [0, 1]`. -/
theorem continuousOn_sliceFn {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (φ : C(compactStrip τ₀ τ₁, ℝ))
    (c : ℝ) : ContinuousOn (sliceFn hτ φ c) rodInterval :=
  ((continuous_stripExt hτ φ).comp (continuous_const.prodMk continuous_id)).continuousOn

/-- Spatial `L^∞` bound `rodSupNorm (sliceFn hτ φ c) ≤ ‖φ‖`. -/
theorem rodSupNorm_sliceFn_le {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (φ : C(compactStrip τ₀ τ₁, ℝ))
    (c : ℝ) : rodSupNorm (sliceFn hτ φ c) ≤ ‖φ‖ :=
  (rodSupNorm_le_iff (continuousOn_sliceFn hτ φ c)).mpr fun y _ ↦ abs_stripExt_le hτ φ (c, y)

/-- Restriction of `z : LocalCharSpace τ₀ τ₁` to `compactStrip a b ⊆ compactStrip τ₀ τ₁`. -/
def restrictCharSpace {τ₀ τ₁ a b : ℝ} (hτa : τ₀ ≤ a) (hbτ : b ≤ τ₁)
    (z : LocalCharSpace τ₀ τ₁) : LocalCharSpace a b :=
  WithLp.toLp 1 fun i ↦ (z i).comp
    ⟨fun p ↦ ⟨p.1, compactStrip_subset hτa hbτ p.2⟩, continuous_subtype_val.subtype_mk _⟩

@[simp] theorem restrictCharSpace_apply {τ₀ τ₁ a b : ℝ} (hτa : τ₀ ≤ a) (hbτ : b ≤ τ₁)
    (z : LocalCharSpace τ₀ τ₁) (i : Fin 3) (p : compactStrip a b) :
    restrictCharSpace hτa hbτ z i p = z i ⟨p.1, compactStrip_subset hτa hbτ p.2⟩ := by rfl

/-- Contractive norm bound `‖restrictCharSpace hτa hbτ z‖ ≤ ‖z‖`. -/
theorem norm_restrictCharSpace_le {τ₀ τ₁ a b : ℝ} (hτa : τ₀ ≤ a) (hbτ : b ≤ τ₁)
    (z : LocalCharSpace τ₀ τ₁) : ‖restrictCharSpace hτa hbτ z‖ ≤ ‖z‖ := by
  have hc : ∀ i : Fin 3, ‖restrictCharSpace hτa hbτ z i‖ ≤ ‖z i‖ := fun i ↦
    (ContinuousMap.norm_le _ (norm_nonneg (z i))).mpr fun p ↦ (z i).norm_coe_le_norm _
  rw [norm_localCharSpace, norm_localCharSpace]
  exact add_le_add (add_le_add (hc 0) (hc 1)) (hc 2)

/-! ### 2. Compatibility and Fixed-Point Restriction to Subintervals -/

/-- The time-`a` slice `(z 0 (a, ·), z 1 (a, ·), z 2 (a, ·))` of any fixed point `z` of
`charOpRaw` satisfies `CompatibleInitTriple bc`. -/
theorem compatibleInitTriple_slice_of_isFixedPt (bc : BdryCondition) {u₀ v₀ w₀ : ℝ → ℝ}
    (hinit : CompatibleInitTriple bc u₀ v₀ w₀) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) {z : LocalCharSpace τ₀ τ₁}
    (hz : IsFixedPt (charOpRaw bc hinit hτ hsmall hK) z) {a : ℝ} (ha0 : τ₀ ≤ a) (ha1 : a ≤ τ₁) :
    CompatibleInitTriple bc (sliceFn hτ (z 0) a) (sliceFn hτ (z 1) a)
      (sliceFn hτ (z 2) a) := by
  refine ⟨continuousOn_sliceFn hτ (z 0) a, continuousOn_sliceFn hτ (z 1) a,
    continuousOn_sliceFn hτ (z 2) a, ?_⟩
  have hm0 := mem_compactStrip_const_zero ⟨ha0, ha1⟩
  have hm1 := mem_compactStrip_const_one ⟨ha0, ha1⟩
  have hzp : ∀ (i : Fin 3) (q : compactStrip τ₀ τ₁),
      z i q = charOpRaw bc hinit hτ hsmall hK z i q := fun i q ↦
    congrArg (fun f : LocalCharSpace τ₀ τ₁ ↦ f i q) hz.eq.symm
  have hvw0 : ∀ {s : ℝ} (hs : s ∈ Set.Icc τ₀ a),
      z 2 ⟨(s, 0), mem_compactStrip_const_zero ⟨hs.1, hs.2.trans ha1⟩⟩ =
        bdryTerm bc (z 0 ⟨(s, 0), mem_compactStrip_const_zero ⟨hs.1, hs.2.trans ha1⟩⟩)
          (z 1 ⟨(s, 0), mem_compactStrip_const_zero ⟨hs.1, hs.2.trans ha1⟩⟩) := fun {s} hs ↦ by
    let ps : compactStrip τ₀ τ₁ := ⟨(s, 0), mem_compactStrip_const_zero ⟨hs.1, hs.2.trans ha1⟩⟩
    have h0 := hzp 0 ps; rw [charOpRaw_apply_u] at h0
    have h1 := hzp 1 ps
    rw [charOpRaw_apply_v_le bc hinit hτ hsmall hK z (by dsimp [ps]; linarith [hs.2.trans ha1])]
      at h1
    have h2 := hzp 2 ps
    rw [charOpRaw_apply_w_ge bc hinit hτ hsmall hK z (by dsimp [ps]; linarith [hs.1])] at h2
    have huL : uLeft u₀ hτ (z 1) (z 2) ps = z 0 ps := by
      rw [uLeft_eq_of_ge u₀ hτ (z 1) (z 2) (by dsimp [ps]; linarith [hs.1]), h0]
      dsimp [ps]; simp only [sub_zero]
    have hvL : vLeft v₀ K hτ (z 0) ps = z 1 ps := by
      rw [vLeft_eq_of_ge v₀ K hτ hsmall (z 0) (by dsimp [ps]; linarith [hs.1]), h1]
      dsimp [ps]; simp only [sub_zero, zero_add]
    rw [h2, huL, hvL]; dsimp [ps]; simp only [sub_zero, intervalIntegral.integral_same, sub_zero]
  have hvw1 : ∀ {s : ℝ} (hs : s ∈ Set.Icc τ₀ a),
      z 1 ⟨(s, 1), mem_compactStrip_const_one ⟨hs.1, hs.2.trans ha1⟩⟩ =
        bdryTerm bc (z 0 ⟨(s, 1), mem_compactStrip_const_one ⟨hs.1, hs.2.trans ha1⟩⟩)
          (z 2 ⟨(s, 1), mem_compactStrip_const_one ⟨hs.1, hs.2.trans ha1⟩⟩) := fun {s} hs ↦ by
    let ps : compactStrip τ₀ τ₁ := ⟨(s, 1), mem_compactStrip_const_one ⟨hs.1, hs.2.trans ha1⟩⟩
    have h0 := hzp 0 ps; rw [charOpRaw_apply_u] at h0
    have h1 := hzp 1 ps
    rw [charOpRaw_apply_v_ge bc hinit hτ hsmall hK z (by dsimp [ps]; linarith [hs.1])] at h1
    have h2 := hzp 2 ps
    rw [charOpRaw_apply_w_le bc hinit hτ hsmall hK z (by dsimp [ps]; linarith [hs.2.trans ha1])]
      at h2
    have huR : uRight u₀ hτ (z 1) (z 2) ps = z 0 ps := by
      rw [uRight_eq_of_ge u₀ hτ (z 1) (z 2) (by dsimp [ps]; linarith [hs.1]), h0]
      dsimp [ps]; simp only [add_sub_cancel_right]
    have hwR : wRight w₀ K hτ (z 0) ps = z 2 ps := by
      rw [wRight_eq_of_ge w₀ K hτ hsmall (z 0) (by dsimp [ps]; linarith [hs.1]), h2]
      dsimp [ps]; simp only [show (2 : ℝ) - s - 1 = 1 - s by ring, add_sub_cancel_right]
    rw [h1, huR, hwR]; dsimp [ps]
    simp only [add_sub_cancel_right, intervalIntegral.integral_same, sub_zero]
  have hw0_eq := hvw0 ⟨ha0, le_rfl⟩; have hv1_eq := hvw1 ⟨ha0, le_rfl⟩
  simp only [sliceFn_def, stripExt_eq_apply hτ _ hm0, stripExt_eq_apply hτ _ hm1]
  cases bc with
  | dirichlet =>
    simp only [bdryTerm_dirichlet] at hw0_eq hv1_eq
    have hz_end : ∀ {y₀ : ℝ} (hy₀ : y₀ ∈ rodInterval) (huy : u₀ y₀ = 0)
        (hsum : ∀ s ∈ Set.Icc τ₀ a, stripExt hτ (z 1) (s, y₀) + stripExt hτ (z 2) (s, y₀) = 0),
        z 0 ⟨(a, y₀), mem_compactStrip_iff.mpr ⟨⟨ha0, ha1⟩, hy₀⟩⟩ = 0 := by
      intro y₀ hy₀ huy hsum
      have hpu := hzp 0 ⟨(a, y₀), mem_compactStrip_iff.mpr ⟨⟨ha0, ha1⟩, hy₀⟩⟩
      rw [charOpRaw_apply_u] at hpu; dsimp at hpu
      have hint0 : ∫ s in τ₀..a,
          (stripExt hτ (z 1) (s, y₀) + stripExt hτ (z 2) (s, y₀)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
          (fun s hs ↦ hsum s (Set.uIcc_of_le ha0 ▸ hs)), intervalIntegral.integral_zero]
      rw [hpu, hint0, huy]; ring
    have hz00 := hz_end zero_mem_rodInterval hinit.bdry.1 fun s hs ↦ by
      have hsm := mem_compactStrip_const_zero ⟨hs.1, hs.2.trans ha1⟩
      have hrel := hvw0 hs; simp only [bdryTerm_dirichlet] at hrel
      rw [stripExt_eq_apply hτ _ hsm, stripExt_eq_apply hτ _ hsm]; linarith
    have hz01 := hz_end one_mem_rodInterval hinit.bdry.2.1 fun s hs ↦ by
      have hsm := mem_compactStrip_const_one ⟨hs.1, hs.2.trans ha1⟩
      have hrel := hvw1 hs; simp only [bdryTerm_dirichlet] at hrel
      rw [stripExt_eq_apply hτ _ hsm, stripExt_eq_apply hτ _ hsm]; linarith
    exact ⟨hz00, hz01, by linarith, by linarith⟩
  | robin σ => simp only [bdryTerm_robin] at hw0_eq hv1_eq; exact ⟨by linarith, by linarith⟩

private theorem kern_integral_congr {τ₀ τ₁ a b : ℝ} (hτa : τ₀ ≤ a) (hab : a ≤ b) (hbτ : b ≤ τ₁)
    (hτ : τ₀ ≤ τ₁) (K : ℝ × ℝ → ℝ) (z : LocalCharSpace τ₀ τ₁) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (γ : ℝ → ℝ) (hmem : ∀ s ∈ Set.Icc c₁ c₂, (s, γ s) ∈ compactStrip a b) :
    ∫ s in c₁..c₂, kernExt K hab (restrictCharSpace hτa hbτ z 0) (s, γ s) =
      ∫ s in c₁..c₂, kernExt K hτ (z 0) (s, γ s) := by
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hab_m := hmem s (Set.uIcc_of_le hc ▸ hs)
  have hsub := compactStrip_subset hτa hbτ hab_m
  simp only [kernExt_def, stripClamp_coe_eq_self hab hab_m, stripClamp_coe_eq_self hτ hsub,
    stripExt_eq_apply hab _ hab_m, stripExt_eq_apply hτ _ hsub, restrictCharSpace_apply]

private theorem kern_integral_add {τ₀ τ₁ a b : ℝ} (hτa : τ₀ ≤ a) (hab : a ≤ b) (hbτ : b ≤ τ₁)
    (hτ : τ₀ ≤ τ₁) {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (z : LocalCharSpace τ₀ τ₁) {γ : ℝ → ℝ} (hγ : Continuous γ) {c₁ c₂ : ℝ} (hc : a ≤ c₂)
    (hmem : ∀ s ∈ Set.Icc a c₂, (s, γ s) ∈ compactStrip a b) :
    (∫ s in c₁..a, kernExt K hτ (z 0) (s, γ s)) +
      (∫ s in a..c₂, kernExt K hab (restrictCharSpace hτa hbτ z 0) (s, γ s)) =
      ∫ s in c₁..c₂, kernExt K hτ (z 0) (s, γ s) := by
  rw [kern_integral_congr hτa hab hbτ hτ K z hc γ hmem]
  have hcur : Continuous fun s : ℝ ↦ (s, γ s) := continuous_id.prodMk hγ
  exact intervalIntegral.integral_add_adjacent_intervals
    (((continuous_kernExt hτ hK (z 0)).comp hcur).intervalIntegrable c₁ a)
    (((continuous_kernExt hτ hK (z 0)).comp hcur).intervalIntegrable a c₂)

/-- Restriction of any fixed point `z` of `charOpRaw` on `[τ₀, τ₁]` to a subinterval
`[a, b] ⊆ [τ₀, τ₁]` is a fixed point of `charOpRaw` with the time-`a` slice initial triple. -/
theorem charOpRaw_fixedPt_restrict (bc : BdryCondition) {u₀ v₀ w₀ : ℝ → ℝ}
    (hinit : CompatibleInitTriple bc u₀ v₀ w₀) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ a b : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) {z : LocalCharSpace τ₀ τ₁}
    (hz : IsFixedPt (charOpRaw bc hinit hτ hsmall hK) z)
    (hτa : τ₀ ≤ a) (hab : a ≤ b) (hbτ : b ≤ τ₁) :
    IsFixedPt (charOpRaw bc (compatibleInitTriple_slice_of_isFixedPt bc hinit hτ hsmall hK hz
        hτa (hab.trans hbτ)) hab (by linarith) (hK.mono (compactStrip_subset hτa hbτ)))
      (restrictCharSpace hτa hbτ z) := by
  have hsub : ∀ ⦃q : ℝ × ℝ⦄, q ∈ compactStrip a b → q ∈ compactStrip τ₀ τ₁ :=
    fun ⦃_⦄ hq ↦ compactStrip_subset hτa hbτ hq
  have hKab := hK.mono (compactStrip_subset hτa hbτ); have hsab : b - a < 1 / 2 := by linarith
  have hinita := compatibleInitTriple_slice_of_isFixedPt bc hinit hτ hsmall hK hz hτa
    (hab.trans hbτ)
  have hz_eq : ∀ i q, z i q = charOpRaw bc hinit hτ hsmall hK z i q :=
    fun i q ↦ congrArg (fun f : LocalCharSpace τ₀ τ₁ ↦ f i q) hz.eq.symm
  have half_add : ∀ {y c : ℝ} (hy : y ∈ rodInterval) (hca : a ≤ c) (hcb : c ≤ b),
      (sliceFn hτ (z 0) a y + (1 / 2) * ∫ s in a..c,
        (stripExt hab (restrictCharSpace hτa hbτ z 1) (s, y) +
          stripExt hab (restrictCharSpace hτa hbτ z 2) (s, y))) =
      u₀ y + (1 / 2) * ∫ s in τ₀..c, (stripExt hτ (z 1) (s, y) + stripExt hτ (z 2) (s, y)) := by
    intro y c hy hca hcb
    have hma : (a, y) ∈ compactStrip τ₀ τ₁ := mem_compactStrip_iff.mpr ⟨⟨hτa, hab.trans hbτ⟩, hy⟩
    have hzu := hz_eq 0 ⟨(a, y), hma⟩; rw [charOpRaw_apply_u] at hzu
    rw [sliceFn_def, stripExt_eq_apply hτ _ hma, hzu]; dsimp only
    have hcongr : ∫ s in a..c, (stripExt hab (restrictCharSpace hτa hbτ z 1) (s, y) +
        stripExt hab (restrictCharSpace hτa hbτ z 2) (s, y)) =
        ∫ s in a..c, (stripExt hτ (z 1) (s, y) + stripExt hτ (z 2) (s, y)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hsI := Set.uIcc_of_le hca ▸ hs
      have hmab : (s, y) ∈ compactStrip a b :=
        mem_compactStrip_iff.mpr ⟨⟨hsI.1, hsI.2.trans hcb⟩, hy⟩
      simp only [stripExt_eq_apply hab _ hmab, stripExt_eq_apply hτ _ (hsub hmab),
        restrictCharSpace_apply]
    have hline : Continuous (fun s : ℝ ↦ (s, y)) := continuous_id.prodMk continuous_const
    have hfc : Continuous fun s : ℝ ↦ stripExt hτ (z 1) (s, y) + stripExt hτ (z 2) (s, y) :=
      ((continuous_stripExt hτ (z 1)).comp hline).add ((continuous_stripExt hτ (z 2)).comp hline)
    rw [hcongr, show ∀ p q r : ℝ, (p + 1 / 2 * q) + 1 / 2 * r = p + 1 / 2 * (q + r) by
      intro p q r; ring, intervalIntegral.integral_add_adjacent_intervals
        (hfc.intervalIntegrable τ₀ a) (hfc.intervalIntegrable a c)]
  ext i p; have hp := mem_compactStrip_iff.mp p.2
  fin_cases i <;> dsimp
  · rw [charOpRaw_apply_u, restrictCharSpace_apply, hz_eq 0 ⟨p.1, hsub p.2⟩, charOpRaw_apply_u]
    exact half_add hp.2 hp.1.1 hp.1.2
  · by_cases hle : p.1.1 + p.1.2 ≤ 1 + a
    · rw [charOpRaw_apply_v_le bc hinita hab hsab hKab _ hle, restrictCharSpace_apply]
      have hma : (a, p.1.2 + p.1.1 - a) ∈ compactStrip τ₀ τ₁ :=
        mem_compactStrip_iff.mpr ⟨⟨hτa, hab.trans hbτ⟩, mem_rodInterval_plus_init p.2 hle⟩
      rw [sliceFn_def, stripExt_eq_apply hτ _ hma, hz_eq 1 ⟨(a, p.1.2 + p.1.1 - a), hma⟩]
      have hγ : Continuous fun s : ℝ ↦ p.1.2 + p.1.1 - s := continuous_const.sub continuous_id
      by_cases hle0 : p.1.1 + p.1.2 ≤ 1 + τ₀
      · rw [charOpRaw_apply_v_le bc hinit hτ hsmall hK z (p := ⟨(a, p.1.2 + p.1.1 - a), hma⟩)
            (by dsimp; linarith), hz_eq 1 ⟨p.1, hsub p.2⟩,
          charOpRaw_apply_v_le bc hinit hτ hsmall hK z hle0]
        have hcomb := kern_integral_add hτa hab hbτ hτ hK z hγ (c₁ := τ₀) hp.1.1
          fun s hs ↦ mem_compactStrip_plus_init p.2 hle hs
        simp only [kernExt_def] at hcomb ⊢
        dsimp at *; simp only [show p.1.2 + p.1.1 - a + a = p.1.2 + p.1.1 by ring] at *; linarith
      · have hge0 : 1 + τ₀ ≤ p.1.1 + p.1.2 := le_of_not_ge hle0
        rw [charOpRaw_apply_v_ge bc hinit hτ hsmall hK z (p := ⟨(a, p.1.2 + p.1.1 - a), hma⟩)
            (by dsimp; linarith), hz_eq 1 ⟨p.1, hsub p.2⟩,
          charOpRaw_apply_v_ge bc hinit hτ hsmall hK z hge0]
        have hcomb := kern_integral_add hτa hab hbτ hτ hK z hγ (c₁ := p.1.1 + p.1.2 - 1) hp.1.1
          fun s hs ↦ mem_compactStrip_plus_init p.2 hle hs
        simp only [kernExt_def] at hcomb ⊢
        simp only [uRight_def, wRight_def]
        dsimp at *
        simp only [show a + (p.1.2 + p.1.1 - a) - 1 = p.1.1 + p.1.2 - 1 by ring,
          show 2 - a - (p.1.2 + p.1.1 - a) = 2 - p.1.1 - p.1.2 by ring,
          show p.1.2 + p.1.1 - a + a = p.1.2 + p.1.1 by ring] at *; linarith
    · have hge : 1 + a ≤ p.1.1 + p.1.2 := le_of_not_ge hle
      have hge0 : 1 + τ₀ ≤ p.1.1 + p.1.2 := by linarith
      rw [charOpRaw_apply_v_ge bc hinita hab hsab hKab _ hge, restrictCharSpace_apply,
        hz_eq 1 ⟨p.1, hsub p.2⟩, charOpRaw_apply_v_ge bc hinit hτ hsmall hK z hge0]
      have huR : uRight (sliceFn hτ (z 0) a) hab (restrictCharSpace hτa hbτ z 1)
          (restrictCharSpace hτa hbτ z 2) p = uRight u₀ hτ (z 1) (z 2) ⟨p.1, hsub p.2⟩ := by
        rw [uRight_eq_of_ge _ hab _ _ hge, uRight_eq_of_ge u₀ hτ _ _ hge0]
        exact half_add one_mem_rodInterval (by linarith)
          (by linarith [hp.1.2, (mem_rodInterval_iff.mp hp.2).2])
      have hwR : wRight (sliceFn hτ (z 2) a) K hab (restrictCharSpace hτa hbτ z 0) p =
          wRight w₀ K hτ (z 0) ⟨p.1, hsub p.2⟩ := by
        rw [wRight_eq_of_ge _ K hab hsab _ hge, wRight_eq_of_ge w₀ K hτ hsmall (z 0) hge0]
        have hma : (a, 2 - p.1.1 - p.1.2 + a) ∈ compactStrip τ₀ τ₁ :=
          mem_compactStrip_iff.mpr ⟨⟨hτa, hab.trans hbτ⟩, mem_rodInterval_wRight p.2 hge hsab⟩
        rw [sliceFn_def, stripExt_eq_apply hτ _ hma, hz_eq 2 ⟨(a, 2 - p.1.1 - p.1.2 + a), hma⟩,
          charOpRaw_apply_w_le bc hinit hτ hsmall hK z (p := ⟨(a, 2 - p.1.1 - p.1.2 + a), hma⟩)
            (by dsimp; linarith [hp.1.2, (mem_rodInterval_iff.mp hp.2).2, hbτ, hsmall])]
        have hcomb := kern_integral_add hτa hab hbτ hτ hK z (c₁ := τ₀) (c₂ := p.1.1 + p.1.2 - 1)
          (continuous_const.add continuous_id : Continuous fun s ↦ 2 - p.1.1 - p.1.2 + s)
          (by linarith) fun s hs ↦ mem_compactStrip_wRight p.2 hge hsab hs
        simp only [kernExt_def] at hcomb ⊢
        dsimp at *; simp only [show 2 - p.1.1 - p.1.2 + a - a = 2 - p.1.1 - p.1.2 by ring] at *
        linarith
      have hc := kern_integral_congr hτa hab hbτ hτ K z
        (by linarith [(mem_rodInterval_iff.mp hp.2).2]) (fun s ↦ p.1.2 + p.1.1 - s)
        fun s hs ↦ mem_compactStrip_plus_bdry p.2 hge hs
      simp only [kernExt_def] at hc
      rw [huR, hwR, hc]
  · by_cases hle : p.1.1 - p.1.2 ≤ a
    · rw [charOpRaw_apply_w_le bc hinita hab hsab hKab _ hle, restrictCharSpace_apply]
      have hma : (a, p.1.2 - p.1.1 + a) ∈ compactStrip τ₀ τ₁ :=
        mem_compactStrip_iff.mpr ⟨⟨hτa, hab.trans hbτ⟩, mem_rodInterval_minus_init p.2 hle⟩
      rw [sliceFn_def, stripExt_eq_apply hτ _ hma, hz_eq 2 ⟨(a, p.1.2 - p.1.1 + a), hma⟩]
      have hγ : Continuous fun s : ℝ ↦ p.1.2 - p.1.1 + s := continuous_const.add continuous_id
      by_cases hle0 : p.1.1 - p.1.2 ≤ τ₀
      · rw [charOpRaw_apply_w_le bc hinit hτ hsmall hK z (p := ⟨(a, p.1.2 - p.1.1 + a), hma⟩)
            (by dsimp; linarith), hz_eq 2 ⟨p.1, hsub p.2⟩,
          charOpRaw_apply_w_le bc hinit hτ hsmall hK z hle0]
        have hcomb := kern_integral_add hτa hab hbτ hτ hK z hγ (c₁ := τ₀) hp.1.1
          fun s hs ↦ mem_compactStrip_minus_init p.2 hle hs
        simp only [kernExt_def] at hcomb ⊢
        dsimp at *; simp only [show p.1.2 - p.1.1 + a - a = p.1.2 - p.1.1 by ring] at *; linarith
      · have hge0 : τ₀ ≤ p.1.1 - p.1.2 := le_of_not_ge hle0
        rw [charOpRaw_apply_w_ge bc hinit hτ hsmall hK z (p := ⟨(a, p.1.2 - p.1.1 + a), hma⟩)
            (by dsimp; linarith), hz_eq 2 ⟨p.1, hsub p.2⟩,
          charOpRaw_apply_w_ge bc hinit hτ hsmall hK z hge0]
        have hcomb := kern_integral_add hτa hab hbτ hτ hK z hγ (c₁ := p.1.1 - p.1.2) hp.1.1
          fun s hs ↦ mem_compactStrip_minus_init p.2 hle hs
        simp only [kernExt_def] at hcomb ⊢
        simp only [uLeft_def, vLeft_def]
        dsimp at *
        simp only [show a - (p.1.2 - p.1.1 + a) = p.1.1 - p.1.2 by ring,
          show p.1.2 - p.1.1 + a - a = p.1.2 - p.1.1 by ring] at *; linarith
    · have hge : a ≤ p.1.1 - p.1.2 := le_of_not_ge hle
      have hge0 : τ₀ ≤ p.1.1 - p.1.2 := hτa.trans hge
      rw [charOpRaw_apply_w_ge bc hinita hab hsab hKab _ hge, restrictCharSpace_apply,
        hz_eq 2 ⟨p.1, hsub p.2⟩, charOpRaw_apply_w_ge bc hinit hτ hsmall hK z hge0]
      have huL : uLeft (sliceFn hτ (z 0) a) hab (restrictCharSpace hτa hbτ z 1)
          (restrictCharSpace hτa hbτ z 2) p = uLeft u₀ hτ (z 1) (z 2) ⟨p.1, hsub p.2⟩ := by
        rw [uLeft_eq_of_ge _ hab _ _ hge, uLeft_eq_of_ge u₀ hτ _ _ hge0]
        exact half_add zero_mem_rodInterval hge
          (by linarith [hp.1.2, (mem_rodInterval_iff.mp hp.2).1])
      have hvL : vLeft (sliceFn hτ (z 1) a) K hab (restrictCharSpace hτa hbτ z 0) p =
          vLeft v₀ K hτ (z 0) ⟨p.1, hsub p.2⟩ := by
        rw [vLeft_eq_of_ge _ K hab hsab _ hge, vLeft_eq_of_ge v₀ K hτ hsmall (z 0) hge0]
        have hma : (a, p.1.1 - p.1.2 - a) ∈ compactStrip τ₀ τ₁ :=
          mem_compactStrip_iff.mpr ⟨⟨hτa, hab.trans hbτ⟩, mem_rodInterval_vLeft p.2 hge hsab⟩
        rw [sliceFn_def, stripExt_eq_apply hτ _ hma, hz_eq 1 ⟨(a, p.1.1 - p.1.2 - a), hma⟩,
          charOpRaw_apply_v_le bc hinit hτ hsmall hK z (p := ⟨(a, p.1.1 - p.1.2 - a), hma⟩)
            (by dsimp; linarith [hp.1.2, (mem_rodInterval_iff.mp hp.2).1, hbτ, hsmall])]
        have hcomb := kern_integral_add hτa hab hbτ hτ hK z (c₁ := τ₀) (c₂ := p.1.1 - p.1.2)
          (continuous_const.sub continuous_id : Continuous fun s ↦ p.1.1 - p.1.2 - s)
          hge fun s hs ↦ mem_compactStrip_vLeft p.2 hge hsab hs
        simp only [kernExt_def] at hcomb ⊢
        dsimp at *; simp only [show p.1.1 - p.1.2 - a + a = p.1.1 - p.1.2 by ring] at *; linarith
      have hc := kern_integral_congr hτa hab hbτ hτ K z
        (by linarith [(mem_rodInterval_iff.mp hp.2).1]) (fun s ↦ p.1.2 - p.1.1 + s)
        fun s hs ↦ mem_compactStrip_minus_bdry p.2 hge hs
      simp only [kernExt_def] at hc
      rw [huL, hvL, hc]

/-! ### 3. Uniqueness by Subinterval Splitting -/

private theorem charOpRaw_congr_init (bc : BdryCondition) {u₁ v₁ w₁ u₂ v₂ w₂ : ℝ → ℝ}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂)
    (h₁ : CompatibleInitTriple bc u₁ v₁ w₁) (h₂ : CompatibleInitTriple bc u₂ v₂ w₂)
    {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) :
    charOpRaw bc h₁ hτ hsmall hK = charOpRaw bc h₂ hτ hsmall hK := by
  subst hu; subst hv; subst hw; rfl

/-- Two fixed points of `charOpRaw` with the same initial triple agree on `[a, b]` whenever
`contractionConst bc K R₀ a b * (b - a) < 1`. -/
theorem eq_of_isFixedPt_charOpRaw_of_small (bc : BdryCondition) {u₀ v₀ w₀ : ℝ → ℝ}
    (hinit : CompatibleInitTriple bc u₀ v₀ w₀) {K : ℝ × ℝ → ℝ} {a b R R₀ : ℝ}
    (hab : a ≤ b) (hsmall : b - a < 1 / 2) (hK : ContinuousOn K (compactStrip a b))
    (hR0 : rodSupNorm u₀ + R * (b - a) ≤ R₀) (hRR0 : R ≤ R₀)
    (hm : contractionConst bc K R₀ a b * (b - a) < 1) {z₁ z₂ : LocalCharSpace a b}
    (hz₁_ball : z₁ ∈ Metric.closedBall 0 R) (hz₂_ball : z₂ ∈ Metric.closedBall 0 R)
    (hz₁ : IsFixedPt (charOpRaw bc hinit hab hsmall hK) z₁)
    (hz₂ : IsFixedPt (charOpRaw bc hinit hab hsmall hK) z₂) : z₁ = z₂ := by
  have hdist : dist z₁ z₂ ≤ contractionConst bc K R₀ a b * (b - a) * dist z₁ z₂ := by
    conv_lhs => rw [← hz₁.eq, ← hz₂.eq]
    exact dist_charOpRaw_le_aux bc hinit hab hsmall hK hR0 hRR0 hz₁_ball hz₂_ball
  refine dist_eq_zero.mp ?_; by_contra hne
  have hpos : 0 < dist z₁ z₂ := lt_of_le_of_ne dist_nonneg (Ne.symm hne); nlinarith

/-- Uniqueness by subinterval splitting on any `compactStrip τ₀ τ₁`. -/
theorem eq_of_subinterval_charFixedPt (bc : BdryCondition) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hK : ContinuousOn K (compactStrip τ₀ τ₁)) {z₁ z₂ : LocalCharSpace τ₀ τ₁}
    (h0 : ∀ (i : Fin 3) {y : ℝ} (hy : y ∈ rodInterval),
      z₁ i ⟨(τ₀, y), mem_compactStrip_iff.mpr ⟨⟨le_rfl, hτ⟩, hy⟩⟩ =
      z₂ i ⟨(τ₀, y), mem_compactStrip_iff.mpr ⟨⟨le_rfl, hτ⟩, hy⟩⟩)
    (hsub : ∀ {a b : ℝ} (hτa : τ₀ ≤ a) (hab : a ≤ b) (hbτ : b ≤ τ₁) (hs : b - a < 1 / 2),
      ∃ hinit₁ : CompatibleInitTriple bc (sliceFn hτ (z₁ 0) a) (sliceFn hτ (z₁ 1) a)
          (sliceFn hτ (z₁ 2) a),
      ∃ hinit₂ : CompatibleInitTriple bc (sliceFn hτ (z₂ 0) a) (sliceFn hτ (z₂ 1) a)
          (sliceFn hτ (z₂ 2) a),
        IsFixedPt (charOpRaw bc hinit₁ hab hs (hK.mono (compactStrip_subset hτa hbτ)))
          (restrictCharSpace hτa hbτ z₁) ∧
        IsFixedPt (charOpRaw bc hinit₂ hab hs (hK.mono (compactStrip_subset hτa hbτ)))
          (restrictCharSpace hτa hbτ z₂)) : z₁ = z₂ := by
  set R := max ‖z₁‖ ‖z₂‖
  have hR1 : ‖z₁‖ ≤ R := le_max_left _ _; have hR2 : ‖z₂‖ ≤ R := le_max_right _ _
  have hR0_nn : 0 ≤ R := le_trans (norm_nonneg z₁) hR1
  set R₀ := R + R * (1 / 2); have hRR0 : R ≤ R₀ := by dsimp [R₀]; linarith
  set M := contractionConst bc K R₀ τ₀ τ₁
  let N : ℕ := Nat.floor (max (M * (τ₁ - τ₀)) (2 * (τ₁ - τ₀))) + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hN_gt : max (M * (τ₁ - τ₀)) (2 * (τ₁ - τ₀)) < N := by
    have := Nat.lt_floor_add_one (max (M * (τ₁ - τ₀)) (2 * (τ₁ - τ₀))); simpa [N] using this
  have hM_small : M * ((τ₁ - τ₀) / N) < 1 := by
    rw [mul_div_assoc', div_lt_one hN_pos]; exact lt_of_le_of_lt (le_max_left _ _) hN_gt
  let t : ℕ → ℝ := fun k ↦ τ₀ + (k : ℝ) * ((τ₁ - τ₀) / N)
  have ht0 : t 0 = τ₀ := by simp [t]
  have htN : t N = τ₁ := by
    simp only [t]; have hne : (N : ℝ) ≠ 0 := hN_pos.ne'; field_simp [hne]; ring
  have ht_mono : ∀ {k l : ℕ}, k ≤ l → t k ≤ t l := fun hkl ↦ by
    simp only [t]; have := div_nonneg (sub_nonneg.mpr hτ) hN_pos.le; gcongr
  have hclaim : ∀ k : ℕ, k ≤ N → ∀ (i : Fin 3) (p : compactStrip τ₀ τ₁),
      p.1.1 ≤ t k → z₁ i p = z₂ i p := by
    intro k hk; induction k with
    | zero =>
      intro i p hp; rw [ht0] at hp
      have hpeq : p = ⟨(τ₀, p.1.2), mem_compactStrip_iff.mpr ⟨⟨le_rfl, hτ⟩,
          (mem_compactStrip_iff.mp p.2).2⟩⟩ := by
        ext <;> [exact le_antisymm hp (mem_compactStrip_iff.mp p.2).1.1; rfl]
      rw [hpeq]; exact h0 i (mem_compactStrip_iff.mp p.2).2
    | succ k ih =>
      have ihk := ih (Nat.le_of_succ_le hk); set a := t k; set b := t (k + 1)
      have hτa : τ₀ ≤ a := ht0 ▸ ht_mono (Nat.zero_le k)
      have hab : a ≤ b := ht_mono (Nat.le_succ k); have hbτ : b ≤ τ₁ := htN ▸ ht_mono hk
      have hba_eq : b - a = (τ₁ - τ₀) / N := by simp only [a, b, t, Nat.cast_succ]; ring
      have hs : b - a < 1 / 2 := by
        rw [hba_eq, div_lt_iff₀ hN_pos]; linarith [lt_of_le_of_lt (le_max_right _ _) hN_gt]
      rcases hsub hτa hab hbτ hs with ⟨hinit₁, hinit₂, hfix₁, hfix₂⟩
      have hslice : ∀ i : Fin 3, sliceFn hτ (z₁ i) a = sliceFn hτ (z₂ i) a := fun i ↦ by
        ext y
        have hm : (a, clampIcc 0 1 y) ∈ compactStrip τ₀ τ₁ :=
          mem_compactStrip_iff.mpr ⟨⟨hτa, hab.trans hbτ⟩, clampIcc_mem_rodInterval y⟩
        have hcl : stripClamp τ₀ τ₁ hτ (a, y) = ⟨(a, clampIcc 0 1 y), hm⟩ := by
          ext <;> simp [stripClamp_coe, clampIcc_eq_self ⟨hτa, hab.trans hbτ⟩]
        simp only [sliceFn_def, stripExt_def, hcl]; exact ihk i ⟨(a, clampIcc 0 1 y), hm⟩ le_rfl
      have hz₂' : IsFixedPt (charOpRaw bc hinit₁ hab hs (hK.mono (compactStrip_subset hτa hbτ)))
          (restrictCharSpace hτa hbτ z₂) := by
        rw [charOpRaw_congr_init bc (hslice 0) (hslice 1) (hslice 2) hinit₁ hinit₂]; exact hfix₂
      have hR_ab : rodSupNorm (sliceFn hτ (z₁ 0) a) + R * (b - a) ≤ R₀ := by
        have hz₁0 : ‖z₁ 0‖ ≤ ‖z₁‖ := by
          rw [norm_localCharSpace z₁]; linarith [norm_nonneg (z₁ 1), norm_nonneg (z₁ 2)]
        have := (rodSupNorm_sliceFn_le hτ (z₁ 0) a).trans (hz₁0.trans hR1); dsimp [R₀]; nlinarith
      have hK_ab : contractionConst bc K R₀ a b * (b - a) < 1 := by
        have hM_le : contractionConst bc K R₀ a b ≤ M := by
          simp only [M, contractionConst_def]
          exact max_le_max (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (stripSupNorm_mono hτa hab hbτ hK) (by norm_num : (0 : ℝ) ≤ 8))
            (Real.exp_pos _).le) le_rfl
        have hprod := mul_le_mul_of_nonneg_right hM_le (sub_nonneg.mpr hab)
        rw [hba_eq] at hprod ⊢; exact lt_of_le_of_lt hprod hM_small
      have hres_eq := eq_of_isFixedPt_charOpRaw_of_small bc hinit₁ hab hs
        (hK.mono (compactStrip_subset hτa hbτ)) hR_ab hRR0 hK_ab
        (by rw [Metric.mem_closedBall, dist_zero_right]
            exact (norm_restrictCharSpace_le hτa hbτ z₁).trans hR1)
        (by rw [Metric.mem_closedBall, dist_zero_right]
            exact (norm_restrictCharSpace_le hτa hbτ z₂).trans hR2) hfix₁ hz₂'
      intro i p hp; by_cases hpa : p.1.1 ≤ a
      · exact ihk i p hpa
      · have hpmem : p.1 ∈ compactStrip a b :=
          mem_compactStrip_iff.mpr ⟨⟨le_of_not_ge hpa, hp⟩, (mem_compactStrip_iff.mp p.2).2⟩
        simpa [restrictCharSpace_apply] using
          congrArg (fun f : LocalCharSpace a b ↦ f i ⟨p.1, hpmem⟩) hres_eq
  ext i p; exact hclaim N le_rfl i p (le_trans (mem_compactStrip_iff.mp p.2).1.2 htN.ge)

/-- Any two fixed points of `charOp` on `compactStrip τ₀ τ₁` coincide. -/
theorem fixedPoint_unique (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    {z₁ z₂ : LocalCharSpace τ₀ τ₁}
    (hz₁ : IsFixedPt (charOp bc f g hτ hsmall hK hinit) z₁)
    (hz₂ : IsFixedPt (charOp bc f g hτ hsmall hK hinit) z₂) : z₁ = z₂ := by
  rw [charOp_def] at hz₁ hz₂
  have h0 : ∀ (i : Fin 3) {y : ℝ} (hy : y ∈ rodInterval),
      z₁ i ⟨(τ₀, y), mem_compactStrip_iff.mpr ⟨⟨le_rfl, hτ⟩, hy⟩⟩ =
      z₂ i ⟨(τ₀, y), mem_compactStrip_iff.mpr ⟨⟨le_rfl, hτ⟩, hy⟩⟩ := by
    intro i y hy
    let p₀ : compactStrip τ₀ τ₁ := ⟨(τ₀, y), mem_compactStrip_iff.mpr ⟨⟨le_rfl, hτ⟩, hy⟩⟩
    have e1 := congrArg (fun φ : LocalCharSpace τ₀ τ₁ ↦ φ i p₀) hz₁.eq.symm
    have e2 := congrArg (fun φ : LocalCharSpace τ₀ τ₁ ↦ φ i p₀) hz₂.eq.symm
    fin_cases i <;> dsimp at e1 e2 ⊢
    · rw [e1, e2, charOpRaw_apply_u, charOpRaw_apply_u]
      simp only [p₀, intervalIntegral.integral_same]
    · have hy1 : p₀.1.1 + p₀.1.2 ≤ 1 + τ₀ := by
        change τ₀ + y ≤ 1 + τ₀; linarith [(mem_rodInterval_iff.mp hy).2]
      rw [e1, e2, charOpRaw_apply_v_le bc hinit.compatibleInitTriple hτ hsmall hK z₁ hy1,
        charOpRaw_apply_v_le bc hinit.compatibleInitTriple hτ hsmall hK z₂ hy1]
      simp only [p₀, intervalIntegral.integral_same]
    · have hy0 : p₀.1.1 - p₀.1.2 ≤ τ₀ := by
        change τ₀ - y ≤ τ₀; linarith [(mem_rodInterval_iff.mp hy).1]
      rw [e1, e2, charOpRaw_apply_w_le bc hinit.compatibleInitTriple hτ hsmall hK z₁ hy0,
        charOpRaw_apply_w_le bc hinit.compatibleInitTriple hτ hsmall hK z₂ hy0]
      simp only [p₀, intervalIntegral.integral_same]
  refine eq_of_subinterval_charFixedPt bc hτ hK h0 fun hτa hab hbτ hs ↦
    ⟨compatibleInitTriple_slice_of_isFixedPt bc hinit.compatibleInitTriple hτ hsmall hK hz₁ hτa
        (hab.trans hbτ),
      compatibleInitTriple_slice_of_isFixedPt bc hinit.compatibleInitTriple hτ hsmall hK hz₂ hτa
        (hab.trans hbτ),
      charOpRaw_fixedPt_restrict bc hinit.compatibleInitTriple hτ hsmall hK hz₁ hτa hab hbτ,
      charOpRaw_fixedPt_restrict bc hinit.compatibleInitTriple hτ hsmall hK hz₂ hτa hab hbτ⟩

end Papers.arxiv_2507_21227
