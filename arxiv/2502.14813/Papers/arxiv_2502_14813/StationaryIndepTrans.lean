module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14813.StationaryIndepBasic

/-!
# Stationary Independence Relations: Monotonicity, Transitivity, and $\mathbb{H}_\delta$

Completes Section 5 (*Stationary independence relations*) of Katrin Tent,
*On universal-homogeneous hyperbolic graphs and spaces and their isometry groups*
(`arXiv:2502.14813`), and specializes all results directly to the universal rational-distance
$\delta$-hyperbolic space $\mathbb{H}_\delta$ (`universalHyperbolicSpace δ hδ`):
1. **Monotonicity and transitivity (`\label{prop:SIR}` (2))**:
   `markedStationaryIndep_base_mono_right`, `markedStationaryIndep_trans_right`,
   `markedStationaryIndep_union_right_iff`, and their specializations `stationaryIndep_mono_right`,
   `stationaryIndep_base_mono_right`, `stationaryIndep_trans_right`,
   `stationaryIndep_union_right_iff`.
2. **Bundled local stationary independence (`IsLocalSIR`)**:
   `isLocalSIR_markedStationaryIndep` and `isLocalSIR_stationaryIndep`.
3. **Specialization to $\mathbb{H}_\delta$ (`universalHyperbolicSpace δ hδ`)**:
   `markedClosureH`, `markedClosureH_mem_distinguished`, `isDeltaClosed_markedClosureH`,
   `finite_markedClosureH`, `markedClosureH_eq_deltaClosure`, `markedMetricIsoOfIsometryEquivH`,
   `StationaryIndepH`, `stationaryIndepH_iff_dist_eq`, `isLocalSIR_stationaryIndepH`, and
   non-vacuity witnesses `exists_nontrivial_stationaryIndepH` and `exists_not_stationaryIndepH`.

## Main declarations

- `stationaryIndep_mono_right`, `stationaryIndep_base_mono_right`,
  `stationaryIndep_trans_right`, `stationaryIndep_union_right_iff`
- `IsLocalSIR`, `isLocalSIR_def`, `isLocalSIR_iff`, `isLocalSIR_stationaryIndep`
- `markedClosureH`, `markedClosureH_mem_distinguished`, `isDeltaClosed_markedClosureH`,
  `finite_markedClosureH`, `markedClosureH_eq_deltaClosure`, `markedMetricIsoOfIsometryEquivH`
- `StationaryIndepH`, `stationaryIndepH_iff_dist_eq`, `StationaryIndepH.map_isometryEquiv`,
  `stationaryIndepH_union_right_iff`, `stationaryIndepH_comm`, `exists_stationaryIndepH`,
  `StationaryIndepH.iso_union`, `isLocalSIR_stationaryIndepH`
- `exists_nontrivial_stationaryIndepH`, `exists_not_stationaryIndepH`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{prop:SIR}`, specialization of `\label{cor: marked closure}` and `\label{def:SIR}` to
  $\mathbb{H}_\delta$.

## Formalization Notes

None.
-/

public section

open Function Metric Set

namespace Papers.arxiv_2502_14813

universe u

/-! ### Base Monotonicity, Transitivity, and `IsLocalSIR` for `MarkedStationaryIndep` -/

section MarkedStationaryIndepTrans

private lemma dist_eq_gate_trans {X : Type*} [MetricSpace X] {A B : Set X}
    (hA : Metric.IsGated A) (hB : Metric.IsGated B) (hAB : A ⊆ B)
    {x : X} {y : X}
    (hxA : dist x y =
      dist x (Metric.gate A hA x) + dist (Metric.gate A hA x) (Metric.gate A hA y) +
        dist (Metric.gate A hA y) y) :
    dist x y =
      dist x (Metric.gate B hB x) + dist (Metric.gate B hB x) y := by
  have hx_gB := Metric.dist_eq_dist_gate_add B hB x (hAB (Metric.gate_mem A hA x))
  have h1 := dist_triangle (Metric.gate B hB x) (Metric.gate A hA x) y
  have h2 := Metric.dist_eq_dist_gate_add A hA y (Metric.gate_mem A hA x)
  rw [dist_comm y (Metric.gate A hA y), dist_comm (Metric.gate A hA y) (Metric.gate A hA x),
    dist_comm y (Metric.gate A hA x)] at h2
  have hlow := dist_triangle x (Metric.gate B hB x) y
  linarith

private lemma stationaryIndep_base_mono_dist {X : Type*} [MetricSpace X] {A B : Set X}
    (hA : Metric.IsGated A) (hB : Metric.IsGated B) (hAB : A ⊆ B)
    {x y : X}
    (hxy : dist x y =
      dist x (Metric.gate A hA x) + dist (Metric.gate A hA x) (Metric.gate A hA y) +
        dist (Metric.gate A hA y) y)
    (hxg : dist x (Metric.gate A hA y) =
      dist x (Metric.gate A hA x) + dist (Metric.gate A hA x) (Metric.gate A hA y)) :
    dist x y =
      dist x (Metric.gate B hB x) + dist (Metric.gate B hB x) (Metric.gate B hB y) +
        dist (Metric.gate B hB y) y := by
  let g := Metric.gate B hB x
  let h := Metric.gate B hB y
  let gy := Metric.gate A hA y
  have hgyB : gy ∈ B := hAB (Metric.gate_mem A hA y)
  have hxg_eq : dist x gy = dist x g + dist g gy :=
    dist_eq_gate_trans hA hB hAB
      (by rw [Metric.gate_of_mem hA (Metric.gate_mem A hA y), dist_self, add_zero]; exact hxg)
  have hgy_h : dist gy y = dist gy h + dist h y := by
    have h1 := Metric.dist_eq_dist_gate_add B hB y hgyB
    rw [dist_comm y gy, dist_comm y h, dist_comm h gy] at h1
    linarith
  have hx_h_up : dist x y ≤ dist x g + dist g h + dist h y := by
    have h1 := dist_triangle x g y
    have h2 := dist_triangle g h y
    linarith
  have hlow : dist x g + dist g h + dist h y ≤ dist x y := by
    have h1 : dist x gy ≤ dist x h + dist h gy := dist_triangle x h gy
    have h4 : dist g y ≤ dist g gy + dist gy y := dist_triangle g gy y
    have h5 : dist g y = dist g h + dist h y := by
      have hy_g := Metric.dist_eq_dist_gate_add B hB y (Metric.gate_mem B hB x)
      rw [dist_comm y g, dist_comm y h, dist_comm h g] at hy_g
      linarith
    linarith
  linarith

/-- Base monotonicity of `MarkedStationaryIndep` (`\label{prop:SIR}` (2)):
$\mathrm{Ind}(A, B, C \cup D) \implies \mathrm{Ind}(A, B \cup C, D)$. -/
theorem markedStationaryIndep_base_mono_right {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S)
    (hmem : ∀ {S : Set M}, S.Finite → S.Nonempty → markedClosure M S ∈ M.distinguished)
    {A B C D : Set M} (hInd : MarkedStationaryIndep hdc A B (C ∪ D)) :
    MarkedStationaryIndep hdc A (B ∪ C) D := by
  have hInd₀ := hInd
  have hIndC := markedStationaryIndep_mono_right hdc hmem hInd
  rcases hInd with ⟨hAfin, hBfin, hBne, hCDfin, -⟩
  have hCfin : C.Finite := hCDfin.subset Set.subset_union_left
  have hDfin : D.Finite := hCDfin.subset Set.subset_union_right
  have hBCne : (B ∪ C).Nonempty := hBne.mono Set.subset_union_left
  have hBCfin : (B ∪ C).Finite := hBfin.union hCfin
  have hB := hmem hBfin hBne
  have hBC := hmem hBCfin hBCne
  have hB_dc := hdc _ hB
  have hBC_dc := hdc _ hBC
  have hABC_eq : markedClosure M (A ∪ (B ∪ C)) = markedClosure M (A ∪ B ∪ C) := by
    rw [Set.union_assoc]
  have hBCD_eq : markedClosure M ((B ∪ C) ∪ D) = markedClosure M (B ∪ (C ∪ D)) := by
    rw [Set.union_assoc]
  have hABCD_eq : markedClosure M (A ∪ (B ∪ C) ∪ D) = markedClosure M (A ∪ B ∪ (C ∪ D)) := by
    have hset : A ∪ (B ∪ C) ∪ D = A ∪ B ∪ (C ∪ D) := by ext z; simp only [Set.mem_union]; tauto
    rw [hset]
  have hUnion₀ := ((markedStationaryIndep_iff_dist_eq hdc hmem).mp hInd₀).2.2.2.2.1
  have hUnionC := ((markedStationaryIndep_iff_dist_eq hdc hmem).mp hIndC).2.2.2.2.1
  have hDist₀ := (((markedStationaryIndep_iff_dist_eq hdc hmem).mp hInd₀).2.2.2.2.2 hB_dc).1
  have hMark₀ := (((markedStationaryIndep_iff_dist_eq hdc hmem).mp hInd₀).2.2.2.2.2 hB_dc).2
  have hUnion : markedClosure M (A ∪ (B ∪ C) ∪ D) =
      markedClosure M (A ∪ (B ∪ C)) ∪ markedClosure M ((B ∪ C) ∪ D) := by
    rw [hABCD_eq, hUnion₀, hABC_eq, hUnionC, hBCD_eq]
    ext z; simp only [Set.mem_union]; constructor
    · rintro (hz | hz)
      · exact Or.inl (Or.inl hz)
      · exact Or.inr hz
    · rintro ((hz | hz) | hz)
      · exact Or.inl hz
      · exact Or.inr (markedClosure_mono (Set.union_subset_union_right B Set.subset_union_left) hz)
      · exact Or.inr hz
  have hDist_pair : ∀ x ∈ markedClosure M (A ∪ (B ∪ C)),
      ∀ y ∈ markedClosure M ((B ∪ C) ∪ D),
      dist x y =
        dist x (Metric.gate (markedClosure M (B ∪ C)) hBC_dc.isGated x) +
        dist (Metric.gate (markedClosure M (B ∪ C)) hBC_dc.isGated x)
             (Metric.gate (markedClosure M (B ∪ C)) hBC_dc.isGated y) +
        dist (Metric.gate (markedClosure M (B ∪ C)) hBC_dc.isGated y) y := by
    intro x hx y hy
    rw [hABC_eq, hUnionC] at hx
    rw [hBCD_eq] at hy
    rcases hx with hxAB | hxBC
    · have hxy0 := hDist₀ x hxAB y hy
      have hgyB : Metric.gate (markedClosure M B) hB_dc.isGated y ∈ markedClosure M B :=
        Metric.gate_mem _ hB_dc.isGated y
      have hxg0 := hDist₀ x hxAB (Metric.gate (markedClosure M B) hB_dc.isGated y)
        (markedClosure_mono Set.subset_union_left hgyB)
      rw [Metric.gate_of_mem hB_dc.isGated hgyB, dist_self, add_zero] at hxg0
      exact stationaryIndep_base_mono_dist hB_dc.isGated hBC_dc.isGated
        (markedClosure_mono Set.subset_union_left) hxy0 hxg0
    · have hdx := Metric.dist_eq_dist_gate_add (markedClosure M (B ∪ C)) hBC_dc.isGated y hxBC
      have hgx : Metric.gate (markedClosure M (B ∪ C)) hBC_dc.isGated x = x :=
        Metric.gate_of_mem hBC_dc.isGated hxBC
      rw [hgx, dist_self, zero_add]
      rw [dist_comm y x, dist_comm y _, dist_comm _ x] at hdx
      linarith
  rw [markedStationaryIndep_iff_dist_eq hdc hmem]
  refine ⟨hAfin, hBCfin, hBCne, hDfin, hUnion, fun hBC_dc' ↦ ⟨hDist_pair, ?_⟩⟩
  intro hBC' hABC' hBCD' S
  rcases hInd₀ with ⟨_, _, _, _, hB₀, hAB₀, hBCD₀, hABCD₀, Φ, hΦL, hΦR⟩
  let eL := markedClosureAmalgamInl hdc hBC' hABC' hBCD'
  let eR := markedClosureAmalgamInr hdc hBC' hABC' hBCD'
  let g := markedClosureAmalgamGlue hdc hBC' hABC' hBCD'
  have hSub_univ : ∀ w : markedClosureAmalgam hdc hBC' hABC' hBCD',
      g w ∈ markedClosure M (A ∪ B ∪ (C ∪ D)) := fun w ↦ by
    have hw : g w ∈ markedClosure M (A ∪ (B ∪ C) ∪ D) := by
      rw [hUnion, ← markedClosureAmalgamGlue_range hdc hBC' hABC' hBCD']
      exact ⟨w, rfl⟩
    rwa [hABCD_eq] at hw
  let f : markedClosureAmalgam hdc hBC' hABC' hBCD' →
      M.restrict (markedClosure M (A ∪ B ∪ (C ∪ D))) hABCD₀ :=
    fun w ↦ ⟨g w, hSub_univ w⟩
  have hf_inl : ∀ x, (f (eL x)).1 = x.1 :=
    markedClosureAmalgamGlue_inl hdc hBC' hABC' hBCD'
  have hf_inr : ∀ y, (f (eR y)).1 = y.1 :=
    markedClosureAmalgamGlue_inr hdc hBC' hABC' hBCD'
  have hf_isom : Isometry f := Isometry.of_dist_eq fun p q ↦ by
    rcases markedClosureAmalgam_union_eq_univ hdc hBC' hABC' hBCD' p with ⟨x₁, rfl⟩ | ⟨y₁, rfl⟩ <;>
    rcases markedClosureAmalgam_union_eq_univ hdc hBC' hABC' hBCD' q with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩
    · change dist (f (eL x₁)).1 (f (eL x₂)).1 = dist (eL x₁) (eL x₂)
      rw [hf_inl, hf_inl]; exact (eL.dist_eq x₁ x₂).symm
    · change dist (f (eL x₁)).1 (f (eR y₂)).1 = dist (eL x₁) (eR y₂)
      rw [hf_inl, hf_inr]
      exact (hDist_pair x₁.1 x₁.2 y₂.1 y₂.2).trans
        (crossDist_markedClosureAmalgam_eq hdc hBC' hABC' hBCD' hBC_dc' x₁ y₂).symm
    · change dist (f (eR y₁)).1 (f (eL x₂)).1 = dist (eR y₁) (eL x₂)
      rw [hf_inr, hf_inl, dist_comm y₁.1 x₂.1, hDist_pair x₂.1 x₂.2 y₁.1 y₁.2, dist_comm (eR y₁)]
      exact (crossDist_markedClosureAmalgam_eq hdc hBC' hABC' hBCD' hBC_dc' x₂ y₁).symm
    · change dist (f (eR y₁)).1 (f (eR y₂)).1 = dist (eR y₁) (eR y₂)
      rw [hf_inr, hf_inr]; exact (eR.dist_eq y₁ y₂).symm
  have hsurj : Surjective f := fun ⟨z, hz⟩ ↦ by
    have hz' : z ∈ Set.range g := by
      rw [markedClosureAmalgamGlue_range, ← hUnion, hABCD_eq]; exact hz
    obtain ⟨w, rfl⟩ := hz'; exact ⟨w, rfl⟩
  let φIso : markedClosureAmalgam hdc hBC' hABC' hBCD' ≃ᵢ
      M.restrict (markedClosure M (A ∪ B ∪ (C ∪ D))) hABCD₀ :=
    { toEquiv := Equiv.ofBijective f ⟨hf_isom.injective, hsurj⟩
      isometry_toFun := hf_isom }
  have hφIso_val : ∀ w, (φIso w).1 = g w := fun _ ↦ rfl
  have hImg_sub : Subtype.val '' (φIso '' S) = g '' S := by
    ext z; simp only [Set.mem_image]; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨φIso w, ⟨w, hw, rfl⟩, rfl⟩
  have hRange_dc : IsDeltaClosed δ
      (Set.range ((↑) : markedClosure M (A ∪ B ∪ (C ∪ D)) → M)) := by
    rw [Subtype.range_coe]; exact hdc _ hABCD₀
  have hDc_iff : IsDeltaClosed δ S ↔ IsDeltaClosed δ (g '' S) :=
    Iff.trans (isDeltaClosed_image_isometryEquiv_iff φIso).symm
      ⟨fun h ↦ hImg_sub ▸ isDeltaClosed_image_of_isometry isometry_subtype_coe hRange_dc h,
       fun h ↦ isDeltaClosed_of_image_isometry isometry_subtype_coe (hImg_sub.symm ▸ h)⟩
  have hMem_pre : ∀ (z : M) (hz : z ∈ markedClosure M (A ∪ (B ∪ C))),
      z ∈ g '' S ↔ ⟨z, hz⟩ ∈ eL ⁻¹' S := fun z hz ↦ by
    constructor
    · rintro ⟨w, hw, rfl⟩
      change eL ⟨g w, hz⟩ ∈ S
      have hw_eq : eL ⟨g w, hz⟩ = w := hf_isom.injective (Subtype.ext (hf_inl ⟨g w, hz⟩))
      rwa [hw_eq]
    · intro hx; exact ⟨eL ⟨z, hz⟩, hx, hf_inl ⟨z, hz⟩⟩
  have hMem_preR : ∀ (z : M) (hz : z ∈ markedClosure M ((B ∪ C) ∪ D)),
      z ∈ g '' S ↔ ⟨z, hz⟩ ∈ eR ⁻¹' S := fun z hz ↦ by
    constructor
    · rintro ⟨w, hw, rfl⟩
      change eR ⟨g w, hz⟩ ∈ S
      have hw_eq : eR ⟨g w, hz⟩ = w := hf_isom.injective (Subtype.ext (hf_inr ⟨g w, hz⟩))
      rwa [hw_eq]
    · intro hy; exact ⟨eR ⟨z, hz⟩, hy, hf_inr ⟨z, hz⟩⟩
  constructor
  · intro hS
    have hΦ_S : (Φ.symm '' (φIso '' S)) ∈
        (markedClosureAmalgam hdc hB₀ hAB₀ hBCD₀).distinguished →
        g '' S ∈ M.distinguished := by
      intro hMem
      have h1 := (hMark₀ hB₀ hAB₀ hBCD₀ (Φ.symm '' (φIso '' S))).mp hMem
      have hΦ_val : ∀ u : markedClosureAmalgam hdc hB₀ hAB₀ hBCD₀,
          (Φ u).1 = markedClosureAmalgamGlue hdc hB₀ hAB₀ hBCD₀ u := fun u ↦ by
        rcases markedClosureAmalgam_union_eq_univ hdc hB₀ hAB₀ hBCD₀ u with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · rw [hΦL x, markedClosureAmalgamGlue_inl]
        · rw [hΦR y, markedClosureAmalgamGlue_inr]
      have hEq : markedClosureAmalgamGlue hdc hB₀ hAB₀ hBCD₀ '' (Φ.symm '' (φIso '' S)) =
          g '' S := by
        ext z; simp only [Set.mem_image]; constructor
        · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
          exact ⟨w, hw, by rw [← hΦ_val (Φ.symm (φIso w)), Φ.apply_symm_apply, hφIso_val]⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨Φ.symm (φIso w), ⟨φIso w, ⟨w, hw, rfl⟩, rfl⟩,
            by rw [← hΦ_val (Φ.symm (φIso w)), Φ.apply_symm_apply, hφIso_val]⟩
      rwa [hEq] at h1
    apply hΦ_S
    have hS_dc' : IsDeltaClosed δ (Φ.symm '' (φIso '' S)) :=
      (isDeltaClosed_image_isometryEquiv_iff Φ.symm.toIsometryEquiv).mpr
        ((isDeltaClosed_image_isometryEquiv_iff φIso).mpr hS.1)
    let inl₀ := markedClosureAmalgamInl hdc hB₀ hAB₀ hBCD₀
    let inr₀ := markedClosureAmalgamInr hdc hB₀ hAB₀ hBCD₀
    refine ⟨hS_dc', ?_, ?_⟩
    · rintro ⟨u, ⟨v, ⟨w, hw, hvw⟩, huv⟩, x, hux⟩
      have hv : v = Φ (inl₀ x) := by rw [← Φ.apply_symm_apply v, huv, ← hux]; rfl
      have hgx_mem : x.1 ∈ g '' S :=
        ⟨w, hw, (hφIso_val w).symm.trans ((congrArg Subtype.val (hvw.trans hv)).trans (hΦL x))⟩
      have hAB_sub_ABC : markedClosure M (A ∪ B) ⊆ markedClosure M (A ∪ (B ∪ C)) :=
        markedClosure_mono (Set.union_subset_union_right A Set.subset_union_left)
      have hneL : (S ∩ Set.range eL).Nonempty :=
        ⟨eL ⟨x.1, hAB_sub_ABC x.2⟩, (hMem_pre x.1 (hAB_sub_ABC x.2)).mp hgx_mem,
          ⟨x.1, hAB_sub_ABC x.2⟩, rfl⟩
      have hT₁ : Subtype.val '' (eL ⁻¹' S) ∈ M.distinguished := hS.2.1 hneL
      have hpre₀ : Subtype.val '' (inl₀ ⁻¹' (Φ.symm '' (φIso '' S))) =
          (Subtype.val '' (eL ⁻¹' S)) ∩ markedClosure M (A ∪ B) := by
        ext z; simp only [Set.mem_image, Set.mem_inter_iff]; constructor
        · rintro ⟨x', ⟨v', ⟨w', hw', hvw'⟩, hv'⟩, rfl⟩
          have hv'' : v' = Φ (inl₀ x') := by rw [← Φ.apply_symm_apply v', hv']
          have hz_g : x'.1 ∈ g '' S :=
            ⟨w', hw', (hφIso_val w').symm.trans
              ((congrArg Subtype.val (hvw'.trans hv'')).trans (hΦL x'))⟩
          exact ⟨⟨⟨x'.1, hAB_sub_ABC x'.2⟩,
            (hMem_pre x'.1 (hAB_sub_ABC x'.2)).mp hz_g, rfl⟩, x'.2⟩
        · rintro ⟨⟨x', hx', rfl⟩, hzAB⟩
          refine ⟨⟨x'.1, hzAB⟩, ⟨φIso (eL x'), ⟨eL x', hx', rfl⟩, ?_⟩, rfl⟩
          apply Φ.injective; rw [Φ.apply_symm_apply]
          exact Subtype.ext ((hφIso_val (eL x')).trans
            ((hf_inl x').trans (hΦL ⟨x'.1, hzAB⟩).symm))
      change Subtype.val '' (inl₀ ⁻¹' (Φ.symm '' (φIso '' S))) ∈ M.distinguished
      rw [hpre₀]
      exact M.inter_mem hT₁ hAB₀
        ⟨x.1, ⟨⟨x.1, hAB_sub_ABC x.2⟩, (hMem_pre x.1 (hAB_sub_ABC x.2)).mp hgx_mem, rfl⟩, x.2⟩
    · rintro ⟨u, ⟨v, ⟨w, hw, hvw⟩, huv⟩, y, huy⟩
      have hv : v = Φ (inr₀ y) := by rw [← Φ.apply_symm_apply v, huv, ← huy]; rfl
      have hgy_mem : y.1 ∈ g '' S :=
        ⟨w, hw, (hφIso_val w).symm.trans ((congrArg Subtype.val (hvw.trans hv)).trans (hΦR y))⟩
      have hy_mem : y.1 ∈ markedClosure M ((B ∪ C) ∪ D) := by rw [hBCD_eq]; exact y.2
      have hneR : (S ∩ Set.range eR).Nonempty :=
        ⟨eR ⟨y.1, hy_mem⟩, (hMem_preR y.1 hy_mem).mp hgy_mem, ⟨y.1, hy_mem⟩, rfl⟩
      have hT₂ : Subtype.val '' (eR ⁻¹' S) ∈ M.distinguished := hS.2.2 hneR
      have hpre₀ : Subtype.val '' (inr₀ ⁻¹' (Φ.symm '' (φIso '' S))) =
          Subtype.val '' (eR ⁻¹' S) := by
        ext z; simp only [Set.mem_image]; constructor
        · rintro ⟨y', ⟨v', ⟨w', hw', hvw'⟩, hv'⟩, rfl⟩
          have hv'' : v' = Φ (inr₀ y') := by rw [← Φ.apply_symm_apply v', hv']
          have hz_g : y'.1 ∈ g '' S :=
            ⟨w', hw', (hφIso_val w').symm.trans
              ((congrArg Subtype.val (hvw'.trans hv'')).trans (hΦR y'))⟩
          have hy'_mem : y'.1 ∈ markedClosure M ((B ∪ C) ∪ D) := by rw [hBCD_eq]; exact y'.2
          exact ⟨⟨y'.1, hy'_mem⟩, (hMem_preR y'.1 hy'_mem).mp hz_g, rfl⟩
        · rintro ⟨y', hy', rfl⟩
          have hy'_mem : y'.1 ∈ markedClosure M (B ∪ (C ∪ D)) := by rw [← hBCD_eq]; exact y'.2
          refine ⟨⟨y'.1, hy'_mem⟩, ⟨φIso (eR y'), ⟨eR y', hy', rfl⟩, ?_⟩, rfl⟩
          apply Φ.injective; rw [Φ.apply_symm_apply]
          exact Subtype.ext ((hφIso_val (eR y')).trans
            ((hf_inr y').trans (hΦR ⟨y'.1, hy'_mem⟩).symm))
      change Subtype.val '' (inr₀ ⁻¹' (Φ.symm '' (φIso '' S))) ∈ M.distinguished
      rwa [hpre₀]
  · intro hgS
    refine ⟨hDc_iff.mpr (hdc _ hgS), fun hneL ↦ ?_, fun hneR ↦ ?_⟩
    · have hpreL_eq : Subtype.val '' (eL ⁻¹' S) =
          (g '' S) ∩ markedClosure M (A ∪ (B ∪ C)) := by
        ext z; simp only [Set.mem_image, Set.mem_inter_iff]; constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨eL x, hx, hf_inl x⟩, x.2⟩
        · rintro ⟨⟨w, hw, rfl⟩, hz⟩
          exact ⟨⟨g w, hz⟩, (hMem_pre (g w) hz).mp ⟨w, hw, rfl⟩, rfl⟩
      change Subtype.val '' (eL ⁻¹' S) ∈ M.distinguished
      rw [hpreL_eq]
      obtain ⟨_, hw, x, rfl⟩ := hneL
      exact M.inter_mem hgS hABC' ⟨x.1, ⟨eL x, hw, hf_inl x⟩, x.2⟩
    · have hpreR_eq : Subtype.val '' (eR ⁻¹' S) =
          (g '' S) ∩ markedClosure M ((B ∪ C) ∪ D) := by
        ext z; simp only [Set.mem_image, Set.mem_inter_iff]; constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨⟨eR y, hy, hf_inr y⟩, y.2⟩
        · rintro ⟨⟨w, hw, rfl⟩, hz⟩
          exact ⟨⟨g w, hz⟩, (hMem_preR (g w) hz).mp ⟨w, hw, rfl⟩, rfl⟩
      change Subtype.val '' (eR ⁻¹' S) ∈ M.distinguished
      rw [hpreR_eq]
      obtain ⟨_, hw, y, rfl⟩ := hneR
      exact M.inter_mem hgS hBCD' ⟨y.1, ⟨eR y, hw, hf_inr y⟩, y.2⟩

/-- Transitivity of `MarkedStationaryIndep` (`\label{prop:SIR}` (2)):
$\mathrm{Ind}(A, B, C) \land \mathrm{Ind}(A, B \cup C, D) \implies \mathrm{Ind}(A, B, C \cup D)$.
-/
theorem markedStationaryIndep_trans_right {C₀ : Set MarkedMetricSpace.{u}}
    {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hL : IsMarkedFraisseLimit C₀ M)
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S)
    (hfin : ∀ S ∈ M.distinguished, S.Finite)
    {A B C D : Set M}
    (hAmalg : ∀ (hB : markedClosure M B ∈ M.distinguished)
        (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
        (hBCD : markedClosure M (B ∪ (C ∪ D)) ∈ M.distinguished),
        markedClosureAmalgam hdc hB hAB hBCD ∈ C₀)
    (hABC : MarkedStationaryIndep hdc A B C)
    (hABCD : MarkedStationaryIndep hdc A (B ∪ C) D) :
    MarkedStationaryIndep hdc A B (C ∪ D) := by
  have hmem : ∀ {S : Set M}, S.Finite → S.Nonempty → markedClosure M S ∈ M.distinguished :=
    fun h1 h2 ↦ markedClosure_mem_distinguished_of_finite hL hfin h1 h2
  have ⟨hAfin, hBfin, hBne, hCfin, _⟩ := hABC
  have hDfin : D.Finite := hABCD.2.2.2.1
  have hCDfin : (C ∪ D).Finite := hCfin.union hDfin
  obtain ⟨A', hAB, hA'B, φ, hA'fin, hFix, hIndA'⟩ :=
    exists_markedStationaryIndep hL hdc hfin hAfin hBfin hBne hCDfin hAmalg
  have hIndA'_C := markedStationaryIndep_mono_right hdc hmem hIndA'
  have hIndA'_BC_D := markedStationaryIndep_base_mono_right hdc hmem hIndA'
  obtain ⟨hABC_d, hA'BC_d, ψC, hψCL, hψCR⟩ :=
    MarkedStationaryIndep.iso_union φ hFix hABC hIndA'_C
  have hA'BC_eq : markedClosure M (A' ∪ (B ∪ C)) = markedClosure M (A' ∪ B ∪ C) := by
    rw [Set.union_assoc]
  have hABC_eq : markedClosure M (A ∪ (B ∪ C)) = markedClosure M (A ∪ B ∪ C) := by
    rw [Set.union_assoc]
  have hABC_d' : markedClosure M (A ∪ (B ∪ C)) ∈ M.distinguished := hABC_eq ▸ hABC_d
  have hA'BC_d' : markedClosure M (A' ∪ (B ∪ C)) ∈ M.distinguished := hA'BC_eq ▸ hA'BC_d
  let ψC' := ((restrictCongrEq M hABC_d' hABC_d hABC_eq).trans ψC).trans
    (restrictCongrEq M hA'BC_d hA'BC_d' hA'BC_eq.symm)
  have hψC'_fix : ∀ b : markedClosure M (B ∪ C),
      (ψC' ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩).1 = b.1 := fun b ↦ hψCR b
  obtain ⟨hABCD_d, hA'BCD_d, ψCD, hψCD_L, hψCD_R⟩ :=
    MarkedStationaryIndep.iso_union ψC' hψC'_fix hABCD hIndA'_BC_D
  have hA'BCD_eq : markedClosure M (A' ∪ (B ∪ C) ∪ D) = markedClosure M (A' ∪ B ∪ (C ∪ D)) := by
    have hset : A' ∪ (B ∪ C) ∪ D = A' ∪ B ∪ (C ∪ D) := by ext z; simp only [Set.mem_union]; tauto
    rw [hset]
  have hABCD_eq : markedClosure M (A ∪ (B ∪ C) ∪ D) = markedClosure M (A ∪ B ∪ (C ∪ D)) := by
    have hset : A ∪ (B ∪ C) ∪ D = A ∪ B ∪ (C ∪ D) := by ext z; simp only [Set.mem_union]; tauto
    rw [hset]
  have hABCD_d' : markedClosure M (A ∪ B ∪ (C ∪ D)) ∈ M.distinguished := hABCD_eq ▸ hABCD_d
  have hA'BCD_d' : markedClosure M (A' ∪ B ∪ (C ∪ D)) ∈ M.distinguished := hA'BCD_eq ▸ hA'BCD_d
  let ψFull := ((restrictCongrEq M hABCD_d' hABCD_d hABCD_eq.symm).trans ψCD).trans
    (restrictCongrEq M hA'BCD_d hA'BCD_d' hA'BCD_eq)
  rcases hIndA' with ⟨_, _, _, _, hB₀, hA'B₀, hBCD₀, hA'BCD₀, Φ, hΦL, hΦR⟩
  have hB := hmem hBfin hBne
  have hBCD := hmem (hBfin.union hCDfin) (hBne.mono Set.subset_union_left)
  let φB := restrictCongrEq M hB hB₀ rfl
  let φAB_left := φ.trans (restrictCongrEq M hA'B hA'B₀ rfl)
  let φBC := restrictCongrEq M hBCD hBCD₀ rfl
  have hc₁ : ∀ b,
      φAB_left (restrictInclEmb M hB hAB (markedClosure_mono Set.subset_union_right) b) =
        restrictInclEmb M hB₀ hA'B₀ (markedClosure_mono Set.subset_union_right) (φB b) :=
    fun b ↦ Subtype.ext (hFix ⟨b.1, b.2⟩)
  have hc₂ : ∀ b,
      φBC (restrictInclEmb M hB hBCD (markedClosure_mono Set.subset_union_left) b) =
        restrictInclEmb M hB₀ hBCD₀ (markedClosure_mono Set.subset_union_left) (φB b) := fun _ ↦ rfl
  have hA₁ := range_restrictInclEmb_deltaClosed_of hdc hB hAB
    (markedClosure_mono Set.subset_union_right)
  have hA₂ := range_restrictInclEmb_deltaClosed_of hdc hB hBCD
    (markedClosure_mono Set.subset_union_left)
  have hj₁ := range_restrictInclEmb_deltaClosed_of hdc hB₀ hA'B₀
    (markedClosure_mono Set.subset_union_right)
  have hj₂ := range_restrictInclEmb_deltaClosed_of hdc hB₀ hBCD₀
    (markedClosure_mono Set.subset_union_left)
  let ψCongr := canonicalAmalgamMarkedCongr hA₁ hA₂ hj₁ hj₂ φB φAB_left φBC hc₁ hc₂
  let ψFull' := (ψFull.trans (restrictCongrEq M hA'BCD_d' hA'BCD₀ rfl)).symm
  let Φ₀ : MarkedMetricIso (markedClosureAmalgam hdc hB hAB hBCD)
      (M.restrict (markedClosure M (A ∪ B ∪ (C ∪ D))) hABCD_d') :=
    (ψCongr.trans Φ).trans ψFull'
  let zL (x : (M.restrict (markedClosure M (A ∪ B)) hAB).carrier) :
      (M.restrict (markedClosure M (A ∪ B ∪ (C ∪ D))) hABCD_d').carrier :=
    ⟨x.1, markedClosure_mono Set.subset_union_left x.2⟩
  let zR (y : (M.restrict (markedClosure M (B ∪ (C ∪ D))) hBCD).carrier) :
      (M.restrict (markedClosure M (A ∪ B ∪ (C ∪ D))) hABCD_d').carrier :=
    ⟨y.1, markedClosure_mono (Set.union_assoc A B (C ∪ D) ▸ Set.subset_union_right) y.2⟩
  refine ⟨hAfin, hBfin, hBne, hCDfin, hB, hAB, hBCD, hABCD_d', Φ₀, fun x ↦ ?_, fun y ↦ ?_⟩
  · have h1 : ψCongr (markedClosureAmalgamInl hdc hB hAB hBCD x) =
        markedClosureAmalgamInl hdc hB₀ hA'B₀ hBCD₀ (φAB_left x) :=
      canonicalAmalgamMarkedCongr_inl hA₁ hA₂ hj₁ hj₂ φB φAB_left φBC hc₁ hc₂ x
    have h2 : (Φ (markedClosureAmalgamInl hdc hB₀ hA'B₀ hBCD₀ (φAB_left x))).1 =
        (φ ⟨x.1, x.2⟩).1 := hΦL (φAB_left x)
    have hx_ABC : x.1 ∈ markedClosure M (A ∪ (B ∪ C)) :=
      markedClosure_mono (Set.union_subset_union_right A Set.subset_union_left) x.2
    have h3_cd : (ψFull (zL x)).1 =
        (ψCD ⟨x.1, markedClosure_mono Set.subset_union_left hx_ABC⟩).1 := rfl
    have h3 : (ψFull (zL x)).1 =
        (Φ (markedClosureAmalgamInl hdc hB₀ hA'B₀ hBCD₀ (φAB_left x))).1 :=
      h3_cd.trans ((hψCD_L ⟨x.1, hx_ABC⟩).trans ((hψCL ⟨x.1, x.2⟩).trans h2.symm))
    have hPre : (restrictCongrEq M hA'BCD_d' hA'BCD₀ rfl).symm
        (Φ (markedClosureAmalgamInl hdc hB₀ hA'B₀ hBCD₀ (φAB_left x))) = ψFull (zL x) :=
      Subtype.ext h3.symm
    have h4 : Φ₀ (markedClosureAmalgamInl hdc hB hAB hBCD x) = zL x := by
      change ψFull.symm ((restrictCongrEq M hA'BCD_d' hA'BCD₀ rfl).symm
        (Φ (ψCongr (markedClosureAmalgamInl hdc hB hAB hBCD x)))) = zL x
      rw [h1, hPre]
      exact ψFull.symm_apply_apply (zL x)
    exact congrArg Subtype.val h4
  · have h1 : ψCongr (markedClosureAmalgamInr hdc hB hAB hBCD y) =
        markedClosureAmalgamInr hdc hB₀ hA'B₀ hBCD₀ (φBC y) :=
      canonicalAmalgamMarkedCongr_inr hA₁ hA₂ hj₁ hj₂ φB φAB_left φBC hc₁ hc₂ y
    have h2 : (Φ (markedClosureAmalgamInr hdc hB₀ hA'B₀ hBCD₀ (φBC y))).1 = y.1 := hΦR (φBC y)
    have hy_BCD : y.1 ∈ markedClosure M ((B ∪ C) ∪ D) := by rw [Set.union_assoc]; exact y.2
    have h3_cd : (ψFull (zR y)).1 =
        (ψCD ⟨y.1, markedClosure_mono
          (Set.union_assoc A (B ∪ C) D ▸ Set.subset_union_right) hy_BCD⟩).1 := rfl
    have h3 : (ψFull (zR y)).1 = y.1 := h3_cd.trans (hψCD_R ⟨y.1, hy_BCD⟩)
    have hPre : (restrictCongrEq M hA'BCD_d' hA'BCD₀ rfl).symm
        (Φ (markedClosureAmalgamInr hdc hB₀ hA'B₀ hBCD₀ (φBC y))) = ψFull (zR y) :=
      Subtype.ext (h2.trans h3.symm)
    have h4 : Φ₀ (markedClosureAmalgamInr hdc hB hAB hBCD y) = zR y := by
      change ψFull.symm ((restrictCongrEq M hA'BCD_d' hA'BCD₀ rfl).symm
        (Φ (ψCongr (markedClosureAmalgamInr hdc hB hAB hBCD y)))) = zR y
      rw [h1, hPre]
      exact ψFull.symm_apply_apply (zR y)
    exact congrArg Subtype.val h4

/-- Equivalence of monotonicity and transitivity (`\label{prop:SIR}` (2)) for
`MarkedStationaryIndep`. -/
theorem markedStationaryIndep_union_right_iff {C₀ : Set MarkedMetricSpace.{u}}
    {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hL : IsMarkedFraisseLimit C₀ M)
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S)
    (hfin : ∀ S ∈ M.distinguished, S.Finite)
    {A B C D : Set M}
    (hAmalg : ∀ (hB : markedClosure M B ∈ M.distinguished)
        (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
        (hBCD : markedClosure M (B ∪ (C ∪ D)) ∈ M.distinguished),
        markedClosureAmalgam hdc hB hAB hBCD ∈ C₀) :
    MarkedStationaryIndep hdc A B (C ∪ D) ↔
      MarkedStationaryIndep hdc A B C ∧ MarkedStationaryIndep hdc A (B ∪ C) D := by
  have hmem : ∀ {S : Set M}, S.Finite → S.Nonempty → markedClosure M S ∈ M.distinguished :=
    fun h1 h2 ↦ markedClosure_mem_distinguished_of_finite hL hfin h1 h2
  exact ⟨fun h ↦ ⟨markedStationaryIndep_mono_right hdc hmem h,
      markedStationaryIndep_base_mono_right hdc hmem h⟩,
   fun ⟨h1, h2⟩ ↦ markedStationaryIndep_trans_right hL hdc hfin hAmalg h1 h2⟩

/-- Abstract Tent--Ziegler local stationary independence relation on a marked metric space `M`
for finite subsets with nonempty middle base. -/
@[expose] def IsLocalSIR (M : MarkedMetricSpace.{u})
    (Ind : Set M → Set M → Set M → Prop) : Prop :=
  (∀ {A B C : Set M} (σ : MarkedMetricIso M M),
    Ind (σ '' A) (σ '' B) (σ '' C) ↔ Ind A B C) ∧
  (∀ {A B C D : Set M}, Ind A B (C ∪ D) ↔ Ind A B C ∧ Ind A (B ∪ C) D) ∧
  (∀ {A B C : Set M}, Ind A B C ↔ Ind C B A) ∧
  (∀ {A B C : Set M}, A.Finite → B.Finite → B.Nonempty → C.Finite →
    ∃ (A' : Set M)
      (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
      (hA'B : markedClosure M (A' ∪ B) ∈ M.distinguished)
      (φ : MarkedMetricIso (M.restrict (markedClosure M (A ∪ B)) hAB)
        (M.restrict (markedClosure M (A' ∪ B)) hA'B)),
      A'.Finite ∧ (∀ b : markedClosure M B,
        (φ ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩).1 = b.1) ∧ Ind A' B C) ∧
  (∀ {A B C D : Set M}
    {hAB : markedClosure M (A ∪ B) ∈ M.distinguished}
    {hDB : markedClosure M (D ∪ B) ∈ M.distinguished}
    (φ : MarkedMetricIso (M.restrict (markedClosure M (A ∪ B)) hAB)
      (M.restrict (markedClosure M (D ∪ B)) hDB)),
    (∀ b : markedClosure M B, (φ ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩).1 = b.1) →
    Ind A B C → Ind D B C →
    ∃ (hABC : markedClosure M (A ∪ B ∪ C) ∈ M.distinguished)
      (hDBC : markedClosure M (D ∪ B ∪ C) ∈ M.distinguished)
      (ψ : MarkedMetricIso (M.restrict (markedClosure M (A ∪ B ∪ C)) hABC)
        (M.restrict (markedClosure M (D ∪ B ∪ C)) hDBC)),
      (∀ x : markedClosure M (A ∪ B),
        (ψ ⟨x.1, markedClosure_mono Set.subset_union_left x.2⟩).1 = (φ x).1) ∧
      (∀ y : markedClosure M (B ∪ C),
        (ψ ⟨y.1, markedClosure_mono (Set.union_assoc A B C ▸ Set.subset_union_right) y.2⟩).1 =
          y.1))

lemma isLocalSIR_def (M : MarkedMetricSpace.{u}) (Ind : Set M → Set M → Set M → Prop) :
    IsLocalSIR M Ind =
      ((∀ {A B C : Set M} (σ : MarkedMetricIso M M),
        Ind (σ '' A) (σ '' B) (σ '' C) ↔ Ind A B C) ∧
      (∀ {A B C D : Set M}, Ind A B (C ∪ D) ↔ Ind A B C ∧ Ind A (B ∪ C) D) ∧
      (∀ {A B C : Set M}, Ind A B C ↔ Ind C B A) ∧
      (∀ {A B C : Set M}, A.Finite → B.Finite → B.Nonempty → C.Finite →
        ∃ (A' : Set M)
          (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
          (hA'B : markedClosure M (A' ∪ B) ∈ M.distinguished)
          (φ : MarkedMetricIso (M.restrict (markedClosure M (A ∪ B)) hAB)
            (M.restrict (markedClosure M (A' ∪ B)) hA'B)),
          A'.Finite ∧ (∀ b : markedClosure M B,
            (φ ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩).1 = b.1) ∧ Ind A' B C) ∧
      (∀ {A B C D : Set M}
        {hAB : markedClosure M (A ∪ B) ∈ M.distinguished}
        {hDB : markedClosure M (D ∪ B) ∈ M.distinguished}
        (φ : MarkedMetricIso (M.restrict (markedClosure M (A ∪ B)) hAB)
          (M.restrict (markedClosure M (D ∪ B)) hDB)),
        (∀ b : markedClosure M B,
          (φ ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩).1 = b.1) →
        Ind A B C → Ind D B C →
        ∃ (hABC : markedClosure M (A ∪ B ∪ C) ∈ M.distinguished)
          (hDBC : markedClosure M (D ∪ B ∪ C) ∈ M.distinguished)
          (ψ : MarkedMetricIso (M.restrict (markedClosure M (A ∪ B ∪ C)) hABC)
            (M.restrict (markedClosure M (D ∪ B ∪ C)) hDBC)),
          (∀ x : markedClosure M (A ∪ B),
            (ψ ⟨x.1, markedClosure_mono Set.subset_union_left x.2⟩).1 = (φ x).1) ∧
          (∀ y : markedClosure M (B ∪ C),
            (ψ ⟨y.1, markedClosure_mono (Set.union_assoc A B C ▸ Set.subset_union_right) y.2⟩).1 =
              y.1))) := rfl

lemma isLocalSIR_iff {M : MarkedMetricSpace.{u}} {Ind : Set M → Set M → Set M → Prop} :
    IsLocalSIR M Ind ↔
      (∀ {A B C : Set M} (σ : MarkedMetricIso M M),
        Ind (σ '' A) (σ '' B) (σ '' C) ↔ Ind A B C) ∧
      (∀ {A B C D : Set M}, Ind A B (C ∪ D) ↔ Ind A B C ∧ Ind A (B ∪ C) D) ∧
      (∀ {A B C : Set M}, Ind A B C ↔ Ind C B A) ∧
      (∀ {A B C : Set M}, A.Finite → B.Finite → B.Nonempty → C.Finite →
        ∃ (A' : Set M)
          (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
          (hA'B : markedClosure M (A' ∪ B) ∈ M.distinguished)
          (φ : MarkedMetricIso (M.restrict (markedClosure M (A ∪ B)) hAB)
            (M.restrict (markedClosure M (A' ∪ B)) hA'B)),
          A'.Finite ∧ (∀ b : markedClosure M B,
            (φ ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩).1 = b.1) ∧ Ind A' B C) ∧
      (∀ {A B C D : Set M}
        {hAB : markedClosure M (A ∪ B) ∈ M.distinguished}
        {hDB : markedClosure M (D ∪ B) ∈ M.distinguished}
        (φ : MarkedMetricIso (M.restrict (markedClosure M (A ∪ B)) hAB)
          (M.restrict (markedClosure M (D ∪ B)) hDB)),
        (∀ b : markedClosure M B,
          (φ ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩).1 = b.1) →
        Ind A B C → Ind D B C →
        ∃ (hABC : markedClosure M (A ∪ B ∪ C) ∈ M.distinguished)
          (hDBC : markedClosure M (D ∪ B ∪ C) ∈ M.distinguished)
          (ψ : MarkedMetricIso (M.restrict (markedClosure M (A ∪ B ∪ C)) hABC)
            (M.restrict (markedClosure M (D ∪ B ∪ C)) hDBC)),
          (∀ x : markedClosure M (A ∪ B),
            (ψ ⟨x.1, markedClosure_mono Set.subset_union_left x.2⟩).1 = (φ x).1) ∧
          (∀ y : markedClosure M (B ∪ C),
            (ψ ⟨y.1, markedClosure_mono (Set.union_assoc A B C ▸ Set.subset_union_right) y.2⟩).1 =
              y.1)) := Iff.rfl

/-- General verification of `IsLocalSIR` for `MarkedStationaryIndep`. -/
theorem isLocalSIR_markedStationaryIndep {C₀ : Set MarkedMetricSpace.{u}}
    {M : MarkedMetricSpace.{u}} {δ : ℝ}
    (hL : IsMarkedFraisseLimit C₀ M)
    (hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S)
    (hfin : ∀ S ∈ M.distinguished, S.Finite)
    (hAmalg : ∀ {A B P : Set M}
      (hB : markedClosure M B ∈ M.distinguished)
      (hAB : markedClosure M (A ∪ B) ∈ M.distinguished)
      (hBP : markedClosure M (B ∪ P) ∈ M.distinguished),
      markedClosureAmalgam hdc hB hAB hBP ∈ C₀) :
    IsLocalSIR M (MarkedStationaryIndep hdc) :=
  ⟨fun σ ↦ markedStationaryIndep_map_aut_iff hdc σ,
   fun {_ _ _ _} ↦ markedStationaryIndep_union_right_iff hL hdc hfin hAmalg,
   fun {_ _ _} ↦ markedStationaryIndep_comm hdc,
   fun hA hB hBne hC ↦ exists_markedStationaryIndep hL hdc hfin hA hB hBne hC hAmalg,
   fun φ hFix hAC hDC ↦ MarkedStationaryIndep.iso_union φ hFix hAC hDC⟩

end MarkedStationaryIndepTrans

/-! ### Specialization to `markedHyperbolicLimit hC₀` -/

section MarkedLimitSIRTrans

variable {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}} (hC₀ : IsMarkedDeltaClass δ C₀)

/-- **Proposition 5.2 (2), monotonicity**:
$\mathrm{Ind}(A, B, C \cup D) \implies \mathrm{Ind}(A, B, C)$. -/
theorem stationaryIndep_mono_right (hfin : ∀ M ∈ C₀, Finite M)
    {A B C D : Set (markedHyperbolicLimit hC₀)} (hInd : StationaryIndep hC₀ A B (C ∪ D)) :
    StationaryIndep hC₀ A B C :=
  stationaryIndep_mono_right_aux hC₀ hfin hInd

/-- **Proposition 5.2 (2), base monotonicity**:
$\mathrm{Ind}(A, B, C \cup D) \implies \mathrm{Ind}(A, B \cup C, D)$. -/
theorem stationaryIndep_base_mono_right (hfin : ∀ M ∈ C₀, Finite M)
    {A B C D : Set (markedHyperbolicLimit hC₀)} (hInd : StationaryIndep hC₀ A B (C ∪ D)) :
    StationaryIndep hC₀ A (B ∪ C) D :=
  markedStationaryIndep_base_mono_right (limit_props hC₀).2.2
    (markedClosure_mem_distinguished_limit hC₀ hfin) hInd

/-- **Proposition 5.2 (2), transitivity**:
$\mathrm{Ind}(A, B, C) \land \mathrm{Ind}(A, B \cup C, D) \implies \mathrm{Ind}(A, B, C \cup D)$.
-/
theorem stationaryIndep_trans_right (hfin : ∀ M ∈ C₀, Finite M)
    {A B C D : Set (markedHyperbolicLimit hC₀)}
    (hABC : StationaryIndep hC₀ A B C) (hABCD : StationaryIndep hC₀ A (B ∪ C) D) :
    StationaryIndep hC₀ A B (C ∪ D) :=
  markedStationaryIndep_trans_right (limit_props hC₀).1 (limit_props hC₀).2.2
    (limit_props_finite hC₀ hfin) (stationaryIndepAmalgam_mem_markedDeltaClosureClass hC₀)
    hABC hABCD

/-- **Proposition 5.2 (2)**: monotonicity and transitivity equivalence:
$\mathrm{Ind}(A, B, C \cup D) \iff \mathrm{Ind}(A, B, C) \land \mathrm{Ind}(A, B \cup C, D)$. -/
theorem stationaryIndep_union_right_iff (hfin : ∀ M ∈ C₀, Finite M)
    {A B C D : Set (markedHyperbolicLimit hC₀)} :
    StationaryIndep hC₀ A B (C ∪ D) ↔
      StationaryIndep hC₀ A B C ∧ StationaryIndep hC₀ A (B ∪ C) D :=
  markedStationaryIndep_union_right_iff (limit_props hC₀).1 (limit_props hC₀).2.2
    (limit_props_finite hC₀ hfin) (stationaryIndepAmalgam_mem_markedDeltaClosureClass hC₀)

/-- **Proposition 5.2**: `StationaryIndep hC₀` defines a local stationary
independence relation on `markedHyperbolicLimit hC₀` whenever every space in `C₀` is finite. -/
theorem isLocalSIR_stationaryIndep (hfin : ∀ M ∈ C₀, Finite M) :
    IsLocalSIR (markedHyperbolicLimit hC₀) (StationaryIndep hC₀) :=
  isLocalSIR_markedStationaryIndep (limit_props hC₀).1 (limit_props hC₀).2.2
    (limit_props_finite hC₀ hfin) (stationaryIndepAmalgam_mem_markedDeltaClosureClass hC₀)

end MarkedLimitSIRTrans

/-! ### Specialization to $\mathbb{H}_\delta$ (`universalHyperbolicSpace δ hδ`) and Witnesses -/

section UniversalHyperbolicSIR

lemma universalHyperbolicSpace_all_deltaClosed {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ S ∈ (universalHyperbolicSpace.{0} δ hδ).distinguished, IsDeltaClosed δ S :=
  fun _ hS ↦ ((mem_distinguished_universalHyperbolicSpace_iff.{0} hδ).mp hS).2

lemma universalHyperbolicSpace_all_finite {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ S ∈ (universalHyperbolicSpace.{0} δ hδ).distinguished, S.Finite :=
  fun _ hS ↦ ((mem_distinguished_universalHyperbolicSpace_iff.{0} hδ).mp hS).1

/-- Every global isometry of `universalHyperbolicSpace δ hδ` is a marked metric automorphism. -/
@[expose] noncomputable def markedMetricIsoOfIsometryEquivH {δ : ℝ} (hδ : 0 ≤ δ)
    (g : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) :
    MarkedMetricIso (universalHyperbolicSpace.{0} δ hδ) (universalHyperbolicSpace.{0} δ hδ) where
  toIsometryEquiv := g
  map_distinguished_iff S := by
    rw [mem_distinguished_universalHyperbolicSpace_iff.{0} hδ,
      mem_distinguished_universalHyperbolicSpace_iff.{0} hδ,
      Set.finite_image_iff g.injective.injOn, isDeltaClosed_image_isometryEquiv_iff g]

@[simp]
lemma markedMetricIsoOfIsometryEquivH_apply {δ : ℝ} (hδ : 0 ≤ δ)
    (g : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ)
    (x : universalHyperbolicSpace.{0} δ hδ) :
    markedMetricIsoOfIsometryEquivH hδ g x = g x := rfl

/-- Marked closure in $\mathbb{H}_\delta$. -/
@[expose] noncomputable def markedClosureH {δ : ℝ} (hδ : 0 ≤ δ)
    (A : Set (universalHyperbolicSpace.{0} δ hδ)) : Set (universalHyperbolicSpace.{0} δ hδ) :=
  markedClosure (universalHyperbolicSpace.{0} δ hδ) A

lemma markedClosureH_def {δ : ℝ} (hδ : 0 ≤ δ)
    (A : Set (universalHyperbolicSpace.{0} δ hδ)) :
    markedClosureH hδ A = markedClosure (universalHyperbolicSpace.{0} δ hδ) A := rfl

/-- Every nonempty finite subset of $\mathbb{H}_\delta$ has distinguished marked closure. -/
theorem markedClosureH_mem_distinguished {δ : ℝ} (hδ : 0 ≤ δ)
    {A : Set (universalHyperbolicSpace.{0} δ hδ)} (hAfin : A.Finite) (hAne : A.Nonempty) :
    markedClosureH hδ A ∈ (universalHyperbolicSpace.{0} δ hδ).distinguished :=
  markedClosure_mem_distinguished_of_finite
    (isMarkedFraisseLimit_universalHyperbolicSpace.{0} δ hδ)
    (universalHyperbolicSpace_all_finite hδ) hAfin hAne

/-- Every nonempty finite subset of $\mathbb{H}_\delta$ has $\delta$-closed marked closure. -/
theorem isDeltaClosed_markedClosureH {δ : ℝ} (hδ : 0 ≤ δ)
    {A : Set (universalHyperbolicSpace.{0} δ hδ)} (hAfin : A.Finite) (hAne : A.Nonempty) :
    IsDeltaClosed δ (markedClosureH hδ A) :=
  universalHyperbolicSpace_all_deltaClosed hδ _ (markedClosureH_mem_distinguished hδ hAfin hAne)

/-- Every nonempty finite subset of $\mathbb{H}_\delta$ has finite marked closure. -/
theorem finite_markedClosureH {δ : ℝ} (hδ : 0 ≤ δ)
    {A : Set (universalHyperbolicSpace.{0} δ hδ)} (hAfin : A.Finite) (hAne : A.Nonempty) :
    (markedClosureH hδ A).Finite :=
  universalHyperbolicSpace_all_finite hδ _ (markedClosureH_mem_distinguished hδ hAfin hAne)

/-- In $\mathbb{H}_\delta$, `markedClosureH hδ A` coincides with `deltaClosure δ A` whenever `A` is
finite and nonempty. -/
theorem markedClosureH_eq_deltaClosure {δ : ℝ} (hδ : 0 ≤ δ)
    {A : Set (universalHyperbolicSpace.{0} δ hδ)} (hAfin : A.Finite) (hAne : A.Nonempty) :
    markedClosureH hδ A = deltaClosure δ A := by
  obtain ⟨B, hB_dist, hAB⟩ :=
    exists_mem_distinguished_superset_of_finite
      (isMarkedFraisseLimit_universalHyperbolicSpace.{0} δ hδ) hAfin
  obtain ⟨hB_fin, hB_dc⟩ := (mem_distinguished_universalHyperbolicSpace_iff.{0} hδ).mp hB_dist
  obtain ⟨hDc, hFin⟩ := isDeltaClosed_deltaClosure_of_finite hAne ⟨B, hB_fin, hB_dc, hAB⟩
  have hDist : deltaClosure δ A ∈ (universalHyperbolicSpace.{0} δ hδ).distinguished :=
    (mem_distinguished_universalHyperbolicSpace_iff.{0} hδ).mpr ⟨hFin, hDc⟩
  refine (eq_markedClosure_of_least hDist (subset_deltaClosure δ A) fun C hC hAC ↦ ?_).symm
  exact deltaClosure_subset ((mem_distinguished_universalHyperbolicSpace_iff.{0} hδ).mp hC).2 hAC

private lemma restrict_distinguished_universalHyperbolicSpace {δ : ℝ} (hδ : 0 ≤ δ)
    {T : Set (universalHyperbolicSpace.{0} δ hδ)}
    (hT : T ∈ (universalHyperbolicSpace.{0} δ hδ).distinguished) :
    ((universalHyperbolicSpace.{0} δ hδ).restrict T hT).distinguished =
      {U : Set ((universalHyperbolicSpace.{0} δ hδ).restrict T hT) | IsDeltaClosed δ U} := by
  obtain ⟨hT_fin, hT_dc⟩ := (mem_distinguished_universalHyperbolicSpace_iff.{0} hδ).mp hT
  have hRange : IsDeltaClosed δ (Set.range ((↑) : T → universalHyperbolicSpace.{0} δ hδ)) := by
    simpa only [Subtype.range_coe] using hT_dc
  ext U
  change Subtype.val '' U ∈ (universalHyperbolicSpace.{0} δ hδ).distinguished ↔ IsDeltaClosed δ U
  rw [mem_distinguished_universalHyperbolicSpace_iff.{0} hδ]
  exact ⟨fun ⟨_, hU_dc⟩ ↦ isDeltaClosed_of_image_isometry isometry_subtype_coe hU_dc,
    fun hU_dc ↦ ⟨hT_fin.subset (Subtype.coe_image_subset T U),
      isDeltaClosed_image_of_isometry isometry_subtype_coe hRange hU_dc⟩⟩

private lemma markedClosureAmalgam_mem_finiteRatDist {δ : ℝ} (hδ : 0 ≤ δ)
    {A B P : Set (universalHyperbolicSpace.{0} δ hδ)}
    (hB : markedClosure (universalHyperbolicSpace.{0} δ hδ) B ∈
      (universalHyperbolicSpace.{0} δ hδ).distinguished)
    (hAB : markedClosure (universalHyperbolicSpace.{0} δ hδ) (A ∪ B) ∈
      (universalHyperbolicSpace.{0} δ hδ).distinguished)
    (hBP : markedClosure (universalHyperbolicSpace.{0} δ hδ) (B ∪ P) ∈
      (universalHyperbolicSpace.{0} δ hδ).distinguished) :
    markedClosureAmalgam (universalHyperbolicSpace_all_deltaClosed hδ) hB hAB hBP ∈
      finiteRatDistDeltaHyperbolicMarkedClass.{0} δ := by
  let H := universalHyperbolicSpace.{0} δ hδ
  let hdc := universalHyperbolicSpace_all_deltaClosed hδ
  let i₁ := restrictInclEmb H hB hAB (markedClosure_mono Set.subset_union_right)
  let i₂ := restrictInclEmb H hB hBP (markedClosure_mono Set.subset_union_left)
  have hA₁ := range_restrictInclEmb_deltaClosed_of hdc hB hAB
    (markedClosure_mono Set.subset_union_right)
  have hA₂ := range_restrictInclEmb_deltaClosed_of hdc hB hBP
    (markedClosure_mono Set.subset_union_left)
  have _ : Finite (H.restrict (markedClosure H (A ∪ B)) hAB) :=
    (universalHyperbolicSpace_all_finite hδ _ hAB).to_subtype
  have _ : Finite (H.restrict (markedClosure H (B ∪ P)) hBP) :=
    (universalHyperbolicSpace_all_finite hδ _ hBP).to_subtype
  have hD_fin : Finite (markedClosureAmalgam hdc hB hAB hBP) :=
    inferInstanceAs
      (Finite (CanonicalAmalgam hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)))
  have hD_ne : Nonempty (markedClosureAmalgam hdc hB hAB hBP) :=
    inferInstanceAs
      (Nonempty (CanonicalAmalgam hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)))
  have hD_hyp : Metric.IsDeltaHyperbolic (markedClosureAmalgam hdc hB hAB hBP) δ :=
    isDeltaHyperbolic_canonicalAmalgamMarked i₁ i₂ hA₁ hA₂
      ((isDeltaHyperbolic_universalHyperbolicSpace.{0} δ hδ).subtype _)
      ((isDeltaHyperbolic_universalHyperbolicSpace.{0} δ hδ).subtype _)
  have hD_rat : HasRatDist (markedClosureAmalgam hdc hB hAB hBP) :=
    exists_rat_dist_canonicalAmalgam
      ((hasRatDist_universalHyperbolicSpace.{0} δ hδ).subtype _)
      ((hasRatDist_universalHyperbolicSpace.{0} δ hδ).subtype _)
  have hdist₁ := restrict_distinguished_universalHyperbolicSpace hδ hAB
  have hdist₂ := restrict_distinguished_universalHyperbolicSpace hδ hBP
  have hD_dist : (markedClosureAmalgam hdc hB hAB hBP).distinguished =
      {S : Set (markedClosureAmalgam hdc hB hAB hBP) | IsDeltaClosed δ S} := by
    ext S; constructor
    · exact fun hS ↦ hS.1
    · intro hS_dc
      let D := markedClosureAmalgam hdc hB hAB hBP
      let inl : H.restrict (markedClosure H (A ∪ B)) hAB → D := CanonicalAmalgam.inl
      let inr : H.restrict (markedClosure H (B ∪ P)) hBP → D :=
        CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)
      have hinl_dc : IsDeltaClosed (X := D) δ (Set.range inl) :=
        CanonicalAmalgam.isDeltaClosed_range_inl hA₁.isGated hA₂.isGated _ hA₂
      have hinr_dc : IsDeltaClosed (X := D) δ (Set.range inr) :=
        CanonicalAmalgam.isDeltaClosed_range_inr hA₁.isGated hA₂.isGated _ hA₁
      refine ⟨hS_dc, fun hne₁ ↦ ?_, fun hne₂ ↦ ?_⟩
      · change inl ⁻¹' S ∈ (H.restrict (markedClosure H (A ∪ B)) hAB).distinguished
        rw [hdist₁]
        change IsDeltaClosed δ (inl ⁻¹' S)
        have hImg_dc : IsDeltaClosed (X := D) δ (inl '' (inl ⁻¹' S)) := by
          rw [Set.image_preimage_eq_inter_range]; exact hS_dc.inter hinl_dc hne₁
        exact isDeltaClosed_of_image_isometry
          (CanonicalAmalgam.isometry_inl hA₁.isGated hA₂.isGated _) hImg_dc
      · change inr ⁻¹' S ∈ (H.restrict (markedClosure H (B ∪ P)) hBP).distinguished
        rw [hdist₂]
        change IsDeltaClosed δ (inr ⁻¹' S)
        have hImg_dc : IsDeltaClosed (X := D) δ (inr '' (inr ⁻¹' S)) := by
          rw [Set.image_preimage_eq_inter_range]; exact hS_dc.inter hinr_dc hne₂
        exact isDeltaClosed_of_image_isometry
          (CanonicalAmalgam.isometry_inr hA₁.isGated hA₂.isGated _) hImg_dc
  exact ⟨hD_fin, hD_ne, hD_hyp, hD_rat, hD_dist⟩

/-- **Canonical amalgam stationary independence** directly on
`universalHyperbolicSpace δ hδ`. -/
@[expose] def StationaryIndepH {δ : ℝ} (hδ : 0 ≤ δ)
    (A B C : Set (universalHyperbolicSpace.{0} δ hδ)) : Prop :=
  MarkedStationaryIndep (universalHyperbolicSpace_all_deltaClosed hδ) A B C

lemma stationaryIndepH_def {δ : ℝ} (hδ : 0 ≤ δ)
    (A B C : Set (universalHyperbolicSpace.{0} δ hδ)) :
    StationaryIndepH hδ A B C =
      MarkedStationaryIndep (universalHyperbolicSpace_all_deltaClosed hδ) A B C := rfl

lemma stationaryIndepH_iff {δ : ℝ} (hδ : 0 ≤ δ)
    {A B C : Set (universalHyperbolicSpace.{0} δ hδ)} :
    StationaryIndepH hδ A B C ↔
      MarkedStationaryIndep (universalHyperbolicSpace_all_deltaClosed hδ) A B C := Iff.rfl

/-- **Pure metric distance characterization of `StationaryIndepH` on $\mathbb{H}_\delta$**:
because every finite $\delta$-closed subset of $\mathbb{H}_\delta$ is distinguished, finite subsets
`A, C` are stationary independent over a nonempty finite subset `B` if and only if
`cl (A ∪ B ∪ C) = cl (A ∪ B) ∪ cl (B ∪ C)` and every cross-distance between `x ∈ cl (A ∪ B)` and
`y ∈ cl (B ∪ C)` equals `d(x, g(x)) + d(g(x), g(y)) + d(g(y), y)` for `g = gate (cl B)`. -/
theorem stationaryIndepH_iff_dist_eq {δ : ℝ} (hδ : 0 ≤ δ)
    {A B C : Set (universalHyperbolicSpace.{0} δ hδ)} :
    StationaryIndepH hδ A B C ↔
      A.Finite ∧ B.Finite ∧ B.Nonempty ∧ C.Finite ∧
      markedClosureH hδ (A ∪ B ∪ C) =
        markedClosureH hδ (A ∪ B) ∪ markedClosureH hδ (B ∪ C) ∧
      ∀ (hB_dc : IsDeltaClosed δ (markedClosureH hδ B)),
        ∀ x ∈ markedClosureH hδ (A ∪ B), ∀ y ∈ markedClosureH hδ (B ∪ C),
          dist x y =
            dist x (Metric.gate (markedClosureH hδ B) hB_dc.isGated x) +
            dist (Metric.gate (markedClosureH hδ B) hB_dc.isGated x)
                 (Metric.gate (markedClosureH hδ B) hB_dc.isGated y) +
            dist (Metric.gate (markedClosureH hδ B) hB_dc.isGated y) y := by
  let H := universalHyperbolicSpace.{0} δ hδ
  let hdc := universalHyperbolicSpace_all_deltaClosed hδ
  rw [stationaryIndepH_iff,
    markedStationaryIndep_iff_dist_eq hdc (markedClosureH_mem_distinguished hδ)]
  refine and_congr_right fun hAfin ↦ and_congr_right fun hBfin ↦
    and_congr_right fun hBne ↦ and_congr_right fun hCfin ↦
    and_congr_right fun hUnion ↦ ⟨fun h hB_dc ↦ (h hB_dc).1, fun h hB_dc ↦ ⟨h hB_dc, ?_⟩⟩
  intro hB hAB hBC S
  obtain ⟨hD_fin, _, _, _, hD_dist⟩ := markedClosureAmalgam_mem_finiteRatDist hδ hB hAB hBC
  let g := markedClosureAmalgamGlue hdc hB hAB hBC
  have hABC := markedClosureH_mem_distinguished hδ ((hAfin.union hBfin).union hCfin)
    (hBne.mono (Set.subset_union_right.trans Set.subset_union_left))
  have hg_mem : ∀ w, g w ∈ markedClosure H (A ∪ B ∪ C) := fun w ↦ by
    rw [show markedClosure H (A ∪ B ∪ C) = markedClosure H (A ∪ B) ∪ markedClosure H (B ∪ C) from
        hUnion, ← markedClosureAmalgamGlue_range hdc hB hAB hBC]
    exact ⟨w, rfl⟩
  let f : markedClosureAmalgam hdc hB hAB hBC → H.restrict (markedClosure H (A ∪ B ∪ C)) hABC :=
    fun w ↦ ⟨g w, hg_mem w⟩
  have hf_isom : Isometry f := Isometry.of_dist_eq fun p q ↦ by
    rcases markedClosureAmalgam_union_eq_univ hdc hB hAB hBC p with ⟨x₁, rfl⟩ | ⟨y₁, rfl⟩ <;>
    rcases markedClosureAmalgam_union_eq_univ hdc hB hAB hBC q with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩
    · change dist
        (markedClosureAmalgamGlue hdc hB hAB hBC (markedClosureAmalgamInl hdc hB hAB hBC x₁))
        (markedClosureAmalgamGlue hdc hB hAB hBC (markedClosureAmalgamInl hdc hB hAB hBC x₂)) = _
      rw [markedClosureAmalgamGlue_inl, markedClosureAmalgamGlue_inl]
      exact ((markedClosureAmalgamInl hdc hB hAB hBC).dist_eq x₁ x₂).symm
    · change dist
        (markedClosureAmalgamGlue hdc hB hAB hBC (markedClosureAmalgamInl hdc hB hAB hBC x₁))
        (markedClosureAmalgamGlue hdc hB hAB hBC (markedClosureAmalgamInr hdc hB hAB hBC y₂)) = _
      rw [markedClosureAmalgamGlue_inl, markedClosureAmalgamGlue_inr]
      exact (h hB_dc x₁.1 x₁.2 y₂.1 y₂.2).trans
        (crossDist_markedClosureAmalgam_eq hdc hB hAB hBC hB_dc x₁ y₂).symm
    · change dist
        (markedClosureAmalgamGlue hdc hB hAB hBC (markedClosureAmalgamInr hdc hB hAB hBC y₁))
        (markedClosureAmalgamGlue hdc hB hAB hBC (markedClosureAmalgamInl hdc hB hAB hBC x₂)) = _
      rw [markedClosureAmalgamGlue_inr, markedClosureAmalgamGlue_inl, dist_comm y₁.1 x₂.1,
        h hB_dc x₂.1 x₂.2 y₁.1 y₁.2, dist_comm (markedClosureAmalgamInr hdc hB hAB hBC y₁)]
      exact (crossDist_markedClosureAmalgam_eq hdc hB hAB hBC hB_dc x₂ y₁).symm
    · change dist
        (markedClosureAmalgamGlue hdc hB hAB hBC (markedClosureAmalgamInr hdc hB hAB hBC y₁))
        (markedClosureAmalgamGlue hdc hB hAB hBC (markedClosureAmalgamInr hdc hB hAB hBC y₂)) = _
      rw [markedClosureAmalgamGlue_inr, markedClosureAmalgamGlue_inr]
      exact ((markedClosureAmalgamInr hdc hB hAB hBC).dist_eq y₁ y₂).symm
  have hsurj : Surjective f := fun ⟨z, hz⟩ ↦ by
    have hz' : z ∈ Set.range g := by
      rw [markedClosureAmalgamGlue_range, ← show markedClosure H (A ∪ B ∪ C) = _ from hUnion]
      exact hz
    obtain ⟨w, rfl⟩ := hz'; exact ⟨w, rfl⟩
  let φIso : markedClosureAmalgam hdc hB hAB hBC ≃ᵢ
      H.restrict (markedClosure H (A ∪ B ∪ C)) hABC :=
    { toEquiv := Equiv.ofBijective f ⟨hf_isom.injective, hsurj⟩
      isometry_toFun := hf_isom }
  have hImg : Subtype.val '' (φIso '' S) = g '' S := by
    ext z; simp only [Set.mem_image]; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨φIso w, ⟨w, hw, rfl⟩, rfl⟩
  have hRange_dc : IsDeltaClosed δ (Set.range ((↑) : markedClosure H (A ∪ B ∪ C) → H)) := by
    rw [Subtype.range_coe]; exact hdc _ hABC
  have _ : Finite (markedClosureAmalgam hdc hB hAB hBC) := hD_fin
  rw [hD_dist, Set.mem_ofPred_eq, mem_distinguished_universalHyperbolicSpace_iff.{0} hδ]
  refine ⟨fun hS_dc ↦ ⟨(Set.toFinite S).image g, ?_⟩, fun ⟨_, hg_dc⟩ ↦ ?_⟩
  · rw [← hImg]
    exact isDeltaClosed_image_of_isometry isometry_subtype_coe hRange_dc
      ((isDeltaClosed_image_isometryEquiv_iff φIso).mpr hS_dc)
  · exact (isDeltaClosed_image_isometryEquiv_iff φIso).mp
      (isDeltaClosed_of_image_isometry isometry_subtype_coe (hImg.symm ▸ hg_dc))

/-- **Proposition 5.2 on $\mathbb{H}_\delta$**: `StationaryIndepH hδ` defines a
local stationary independence relation on `universalHyperbolicSpace δ hδ`. -/
theorem isLocalSIR_stationaryIndepH {δ : ℝ} (hδ : 0 ≤ δ) :
    IsLocalSIR (universalHyperbolicSpace.{0} δ hδ) (StationaryIndepH hδ) :=
  isLocalSIR_markedStationaryIndep
    (isMarkedFraisseLimit_universalHyperbolicSpace.{0} δ hδ)
    (universalHyperbolicSpace_all_deltaClosed hδ)
    (universalHyperbolicSpace_all_finite hδ)
    (markedClosureAmalgam_mem_finiteRatDist hδ)

/-- Invariance of `StationaryIndepH` under global isometries of $\mathbb{H}_\delta$. -/
theorem StationaryIndepH.map_isometryEquiv {δ : ℝ} {hδ : 0 ≤ δ}
    {A B C : Set (universalHyperbolicSpace.{0} δ hδ)}
    (hInd : StationaryIndepH hδ A B C)
    (g : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) :
    StationaryIndepH hδ (g '' A) (g '' B) (g '' C) :=
  (isLocalSIR_stationaryIndepH hδ).1 (markedMetricIsoOfIsometryEquivH hδ g) |>.mpr hInd

theorem stationaryIndepH_union_right_iff {δ : ℝ} (hδ : 0 ≤ δ)
    {A B C D : Set (universalHyperbolicSpace.{0} δ hδ)} :
    StationaryIndepH hδ A B (C ∪ D) ↔
      StationaryIndepH hδ A B C ∧ StationaryIndepH hδ A (B ∪ C) D :=
  (isLocalSIR_stationaryIndepH hδ).2.1

theorem stationaryIndepH_comm {δ : ℝ} (hδ : 0 ≤ δ)
    {A B C : Set (universalHyperbolicSpace.{0} δ hδ)} :
    StationaryIndepH hδ A B C ↔ StationaryIndepH hδ C B A :=
  (isLocalSIR_stationaryIndepH hδ).2.2.1

theorem exists_stationaryIndepH {δ : ℝ} (hδ : 0 ≤ δ)
    {A B C : Set (universalHyperbolicSpace.{0} δ hδ)}
    (hAfin : A.Finite) (hBfin : B.Finite) (hBne : B.Nonempty) (hCfin : C.Finite) :
    ∃ (A' : Set (universalHyperbolicSpace.{0} δ hδ))
      (hAB : markedClosure (universalHyperbolicSpace.{0} δ hδ) (A ∪ B) ∈
        (universalHyperbolicSpace.{0} δ hδ).distinguished)
      (hA'B : markedClosure (universalHyperbolicSpace.{0} δ hδ) (A' ∪ B) ∈
        (universalHyperbolicSpace.{0} δ hδ).distinguished)
      (φ : MarkedMetricIso
        ((universalHyperbolicSpace.{0} δ hδ).restrict
          (markedClosure (universalHyperbolicSpace.{0} δ hδ) (A ∪ B)) hAB)
        ((universalHyperbolicSpace.{0} δ hδ).restrict
          (markedClosure (universalHyperbolicSpace.{0} δ hδ) (A' ∪ B)) hA'B)),
      A'.Finite ∧ (∀ b : markedClosure (universalHyperbolicSpace.{0} δ hδ) B,
        (φ ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩).1 = b.1) ∧
      StationaryIndepH hδ A' B C :=
  (isLocalSIR_stationaryIndepH hδ).2.2.2.1 hAfin hBfin hBne hCfin

theorem StationaryIndepH.iso_union {δ : ℝ} {hδ : 0 ≤ δ}
    {A B C D : Set (universalHyperbolicSpace.{0} δ hδ)}
    {hAB : markedClosure (universalHyperbolicSpace.{0} δ hδ) (A ∪ B) ∈
      (universalHyperbolicSpace.{0} δ hδ).distinguished}
    {hDB : markedClosure (universalHyperbolicSpace.{0} δ hδ) (D ∪ B) ∈
      (universalHyperbolicSpace.{0} δ hδ).distinguished}
    (φ : MarkedMetricIso
      ((universalHyperbolicSpace.{0} δ hδ).restrict
        (markedClosure (universalHyperbolicSpace.{0} δ hδ) (A ∪ B)) hAB)
      ((universalHyperbolicSpace.{0} δ hδ).restrict
        (markedClosure (universalHyperbolicSpace.{0} δ hδ) (D ∪ B)) hDB))
    (hFix : ∀ b : markedClosure (universalHyperbolicSpace.{0} δ hδ) B,
      (φ ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩).1 = b.1)
    (hAC : StationaryIndepH hδ A B C) (hDC : StationaryIndepH hδ D B C) :
    ∃ (hABC : markedClosure (universalHyperbolicSpace.{0} δ hδ) (A ∪ B ∪ C) ∈
        (universalHyperbolicSpace.{0} δ hδ).distinguished)
      (hDBC : markedClosure (universalHyperbolicSpace.{0} δ hδ) (D ∪ B ∪ C) ∈
        (universalHyperbolicSpace.{0} δ hδ).distinguished)
      (ψ : MarkedMetricIso
        ((universalHyperbolicSpace.{0} δ hδ).restrict
          (markedClosure (universalHyperbolicSpace.{0} δ hδ) (A ∪ B ∪ C)) hABC)
        ((universalHyperbolicSpace.{0} δ hδ).restrict
          (markedClosure (universalHyperbolicSpace.{0} δ hδ) (D ∪ B ∪ C)) hDBC)),
      (∀ x : markedClosure (universalHyperbolicSpace.{0} δ hδ) (A ∪ B),
        (ψ ⟨x.1, markedClosure_mono Set.subset_union_left x.2⟩).1 = (φ x).1) ∧
      (∀ y : markedClosure (universalHyperbolicSpace.{0} δ hδ) (B ∪ C),
        (ψ ⟨y.1, markedClosure_mono (Set.union_assoc A B C ▸ Set.subset_union_right) y.2⟩).1 =
          y.1) :=
  (isLocalSIR_stationaryIndepH hδ).2.2.2.2 φ hFix hAC hDC

/-- Nontrivial positive witness in $\mathbb{H}_\delta$: there exist pairwise distinct points
`a, b, c` such that `{a}` is stationary independent from `{c}` over `{b}`. -/
theorem exists_nontrivial_stationaryIndepH {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ a b c : universalHyperbolicSpace.{0} δ hδ,
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ StationaryIndepH hδ {a} {b} {c} := by
  let H := universalHyperbolicSpace.{0} δ hδ
  obtain ⟨x₀, y₀, hxy, hxy_dc⟩ := exists_deltaClosed_pair_of_rat.{0} hδ (one_pos : (0 : ℚ) < 1)
  have hxy1 : dist x₀ y₀ = 1 := by simpa using hxy
  have hxy_ne : x₀ ≠ y₀ := fun h ↦ by subst h; rw [dist_self] at hxy1; norm_num at hxy1
  obtain ⟨A', hxy_m, hA'y_m, φ, hA'fin, hFix, hIndA'⟩ :=
    exists_stationaryIndepH hδ (Set.finite_singleton x₀) (Set.finite_singleton y₀)
      (Set.singleton_nonempty y₀) (Set.finite_singleton x₀)
  have hx₀y₀_m : markedClosure H ({x₀} ∪ {y₀}) = {x₀, y₀} := by
    have hDist : ({x₀, y₀} : Set H) ∈ H.distinguished :=
      (mem_distinguished_universalHyperbolicSpace_iff.{0} hδ).mpr
        ⟨(Set.finite_singleton y₀).insert x₀, hxy_dc⟩
    simpa only [Set.singleton_union] using markedClosure_of_mem_distinguished hDist
  have hx₀_sub : x₀ ∈ markedClosure H ({x₀} ∪ {y₀}) := by rw [hx₀y₀_m]; exact Or.inl rfl
  let a : H := (φ ⟨x₀, hx₀_sub⟩).1
  have ha_mem : a ∈ markedClosure H (A' ∪ {y₀}) := (φ ⟨x₀, hx₀_sub⟩).2
  have hy₀_mem : y₀ ∈ markedClosure H {y₀} := subset_markedClosure _ rfl
  have ha_dist : dist a y₀ = 1 := by
    have h1 := φ.dist_eq ⟨x₀, hx₀_sub⟩ ⟨y₀, markedClosure_mono Set.subset_union_right hy₀_mem⟩
    change dist a (φ ⟨y₀, markedClosure_mono Set.subset_union_right hy₀_mem⟩).1 = dist x₀ y₀ at h1
    rw [hFix ⟨y₀, hy₀_mem⟩] at h1
    exact h1.trans hxy1
  have hay_ne : a ≠ y₀ := fun h ↦ by rw [h, dist_self] at ha_dist; norm_num at ha_dist
  have ha_sub_A' : ({a} : Set H) ⊆ markedClosure H (A' ∪ {y₀}) :=
    Set.singleton_subset_iff.mpr ha_mem
  have hInd_a : StationaryIndepH hδ {a} {y₀} {x₀} := by
    have hA'y_eq : markedClosure H ({a} ∪ {y₀}) = markedClosure H (A' ∪ {y₀}) := by
      refine Set.Subset.antisymm
        (markedClosure_subset hA'y_m
          (Set.union_subset ha_sub_A'
            (Set.subset_union_right.trans (subset_markedClosure _)))) ?_
      have hay_m := markedClosureH_mem_distinguished hδ
        ((Set.finite_singleton a).union (Set.finite_singleton y₀)) ⟨a, Or.inl rfl⟩
      have hPre : ((↑) : markedClosure H (A' ∪ {y₀}) → H) ⁻¹' markedClosure H ({a} ∪ {y₀}) ∈
          (H.restrict (markedClosure H (A' ∪ {y₀})) hA'y_m).distinguished := by
        change Subtype.val '' _ ∈ H.distinguished
        have hImg : Subtype.val ''
            (((↑) : markedClosure H (A' ∪ {y₀}) → H) ⁻¹' markedClosure H ({a} ∪ {y₀})) =
            markedClosure H ({a} ∪ {y₀}) ∩ markedClosure H (A' ∪ {y₀}) := by
          ext z; exact ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨hw, w.2⟩,
            by rintro ⟨hz1, hz2⟩; exact ⟨⟨z, hz2⟩, hz1, rfl⟩⟩
        rw [hImg]
        exact H.inter_mem hay_m hA'y_m ⟨a, subset_markedClosure _ (Or.inl rfl), ha_mem⟩
      have hPull := (φ.symm.image_mem_distinguished_iff _).mpr hPre
      change Subtype.val '' _ ∈ H.distinguished at hPull
      have hSub_x0 : x₀ ∈ Subtype.val ''
          (φ.symm '' (((↑) : markedClosure H (A' ∪ {y₀}) → H) ⁻¹'
            markedClosure H ({a} ∪ {y₀}))) :=
        ⟨⟨x₀, hx₀_sub⟩, ⟨⟨a, ha_mem⟩, subset_markedClosure _ (Or.inl rfl),
          φ.symm_apply_apply _⟩, rfl⟩
      let yL : H.restrict (markedClosure H ({x₀} ∪ {y₀})) hxy_m :=
        ⟨y₀, markedClosure_mono Set.subset_union_right hy₀_mem⟩
      let yR : H.restrict (markedClosure H (A' ∪ {y₀})) hA'y_m :=
        ⟨y₀, markedClosure_mono Set.subset_union_right hy₀_mem⟩
      have hSub_y0 : y₀ ∈ Subtype.val ''
          (φ.symm '' (((↑) : markedClosure H (A' ∪ {y₀}) → H) ⁻¹'
            markedClosure H ({a} ∪ {y₀}))) := by
        refine ⟨yL, ⟨yR, subset_markedClosure _ (Or.inr rfl), ?_⟩, rfl⟩
        exact φ.injective ((φ.apply_symm_apply yR).trans (Subtype.ext (hFix ⟨y₀, hy₀_mem⟩)).symm)
      have hAll := markedClosure_subset hPull (Set.union_subset
        (Set.singleton_subset_iff.mpr hSub_x0) (Set.singleton_subset_iff.mpr hSub_y0))
      intro z hz
      let zR : H.restrict (markedClosure H (A' ∪ {y₀})) hA'y_m := ⟨z, hz⟩
      obtain ⟨v, ⟨u, hu, huv⟩, hvz⟩ := hAll (φ.symm zR).2
      have huz : u = zR := φ.symm.injective (huv.trans (Subtype.ext hvz))
      change zR.1 ∈ markedClosure H ({a} ∪ {y₀})
      rwa [← huz]
    have hA'yx_eq : markedClosure H ({a} ∪ {y₀} ∪ {x₀}) = markedClosure H (A' ∪ {y₀} ∪ {x₀}) := by
      have hm1 := markedClosureH_mem_distinguished hδ
        ((hA'fin.union (Set.finite_singleton y₀)).union (Set.finite_singleton x₀))
        ⟨x₀, Or.inr rfl⟩
      have hm2 := markedClosureH_mem_distinguished hδ
        (((Set.finite_singleton a).union (Set.finite_singleton y₀)).union
          (Set.finite_singleton x₀))
        ⟨x₀, Or.inr rfl⟩
      refine Set.Subset.antisymm (markedClosure_subset hm1 ?_) (markedClosure_subset hm2 ?_)
      · exact Set.union_subset (Set.union_subset
          (ha_sub_A'.trans (markedClosure_mono Set.subset_union_left))
          ((Set.subset_union_right.trans Set.subset_union_left).trans (subset_markedClosure _)))
          (Set.subset_union_right.trans (subset_markedClosure _))
      · exact Set.union_subset
          (((subset_markedClosure (A' ∪ {y₀})).trans hA'y_eq.symm.subset).trans
            (markedClosure_mono Set.subset_union_left))
          (Set.subset_union_right.trans (subset_markedClosure _))
    rw [stationaryIndepH_iff_dist_eq hδ] at hIndA' ⊢
    rcases hIndA' with ⟨_, hBfin', hBne', hCfin', hUn', hDist'⟩
    refine ⟨Set.finite_singleton a, hBfin', hBne', hCfin', ?_, fun hB_dc x hx y hy ↦ ?_⟩
    · change markedClosure H ({a} ∪ {y₀} ∪ {x₀}) =
        markedClosure H ({a} ∪ {y₀}) ∪ markedClosure H ({y₀} ∪ {x₀})
      rw [hA'yx_eq, hA'y_eq]; exact hUn'
    · change x ∈ markedClosure H ({a} ∪ {y₀}) at hx
      rw [hA'y_eq] at hx
      exact hDist' hB_dc x hx y hy
  have hy₀_cl : markedClosureH hδ {y₀} = {y₀} :=
    markedClosure_of_mem_distinguished ((mem_distinguished_universalHyperbolicSpace_iff.{0} hδ).mpr
      ⟨Set.finite_singleton y₀, isDeltaClosed_singleton hδ y₀⟩)
  have hB_dc := isDeltaClosed_markedClosureH hδ (Set.finite_singleton y₀)
    (Set.singleton_nonempty y₀)
  have hDist' := ((stationaryIndepH_iff_dist_eq hδ).mp hInd_a).2.2.2.2.2 hB_dc
    a (subset_markedClosure _ (Or.inl rfl)) x₀ (subset_markedClosure _ (Or.inr rfl))
  have hg_eq : ∀ z, Metric.gate (markedClosureH hδ {y₀}) hB_dc.isGated z = y₀ := fun z ↦ by
    have hmem := Metric.gate_mem (markedClosureH hδ {y₀}) hB_dc.isGated z
    exact Set.mem_singleton_iff.mp ((Set.ext_iff.mp hy₀_cl _).mp hmem)
  rw [hg_eq a, hg_eq x₀, dist_self, add_zero] at hDist'
  have hax_ne : a ≠ x₀ := fun h ↦ by
    have h0 : dist a x₀ = 0 := by rw [h, dist_self]
    have hyx : dist y₀ x₀ = 1 := by rw [dist_comm, hxy1]
    linarith
  exact ⟨a, y₀, x₀, hay_ne, hxy_ne.symm, hax_ne, hInd_a⟩

/-- Negative witness in $\mathbb{H}_\delta$: there exist distinct points `a, b` such that `{a}` is
not stationary independent from `{a}` over `{b}`. -/
theorem exists_not_stationaryIndepH {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ a b c : universalHyperbolicSpace.{0} δ hδ, a ≠ b ∧ ¬ StationaryIndepH hδ {a} {b} {c} := by
  obtain ⟨x, y, hxy, _⟩ := exists_deltaClosed_pair_of_rat.{0} hδ (one_pos : (0 : ℚ) < 1)
  have hxy1 : dist x y = 1 := by simpa using hxy
  have hxy_ne : x ≠ y := fun h ↦ by subst h; rw [dist_self] at hxy1; norm_num at hxy1
  refine ⟨x, y, x, hxy_ne, fun hInd ↦ ?_⟩
  have hB_dc := isDeltaClosed_markedClosureH hδ (Set.finite_singleton y) (Set.singleton_nonempty y)
  have hy_cl : markedClosureH hδ {y} = {y} :=
    markedClosure_of_mem_distinguished ((mem_distinguished_universalHyperbolicSpace_iff.{0} hδ).mpr
      ⟨Set.finite_singleton y, isDeltaClosed_singleton hδ y⟩)
  have hg_eq : Metric.gate (markedClosureH hδ {y}) hB_dc.isGated x = y := by
    have hmem := Metric.gate_mem (markedClosureH hδ {y}) hB_dc.isGated x
    exact Set.mem_singleton_iff.mp ((Set.ext_iff.mp hy_cl _).mp hmem)
  have hd := ((stationaryIndepH_iff_dist_eq hδ).mp hInd).2.2.2.2.2 hB_dc
    x (subset_markedClosure _ (Or.inl rfl)) x (subset_markedClosure _ (Or.inr rfl))
  rw [hg_eq, dist_self] at hd
  have hyy : dist y y = 0 := dist_self y
  have hyx : dist y x = 1 := by rw [dist_comm, hxy1]
  linarith

end UniversalHyperbolicSIR

end Papers.arxiv_2502_14813
