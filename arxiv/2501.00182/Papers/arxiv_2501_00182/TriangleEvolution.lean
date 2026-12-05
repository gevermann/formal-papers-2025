module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Nizhnik, "Deterministic diffusion in
   dynamical systems with a tiled phase space", arXiv:2501.00182,
   https://arxiv.org/abs/2501.00182v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00182.TriangleDiffusion
public import Papers.arxiv_2501_00182.TriangleModThree

/-!
# Spatial Evolution, Perron–Frobenius Pushforward, and `Λ = 4 + 3m`

This module formalizes the spatial Perron–Frobenius evolution for the `Λ = 4` equilateral
triangle tiling (`arXiv:2501.00182v1`, equations `(5)`–`(6)`, lines 160–213) and the expanding
`Λ = 4 + 3m` tile-and-measure preservation theorem (`lines 174–177`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* `triPreimagePoint`, `perronFrobeniusTri4Spatial`,
  `perronFrobeniusTri4Spatial_triScalarDensity_on_triInterior`:
  Genuine affine-pullback spatial Perron–Frobenius operator for `triMap 4` and proof of exact
  piecewise constancy `perronFrobeniusTri4Spatial (triScalarDensity α) y = triCellStep α idx`
  throughout every open triangle `triInterior idx` (whereas the literal Dirac convolution
  `perronFrobeniusTri4` of `Nizheq:5` agrees with `triCellStep α idx` at `triCenter idx` via
  `perronFrobeniusTri4_triCellDensity_eq_triCellStep` and is non-constant off centers via
  `perronFrobeniusTri4_not_const_on_triInterior`).
* `map_withDensity_triMap4`, `triMap4_measure_invariant`, `map_withDensity_triMap4_iterate`:
  Single-step and `n`-step `Measure.map ((triMap 4)^[n])` pushforward identities on
  `volume.withDensity (ofReal ∘ triScalarDensity α)` via `triCellStep^[n]`.
* `triMap_dilates_tile_preserves_tiling`: Full 5-part expanding (`m : ℕ`, `Λ = 4 + 3m`) tiling
  and uniform-measure preservation derived from `triMap_preserves_tiling_and_measure_of_mod_three`.

## Formalization Notes

* `main.tex`, lines 179–186 (`Nizheq:5`): Because upward and downward triangles are vertically
  inverted (`T_down = -T_up`), the literal spatial Dirac convolution `perronFrobeniusTri4` is
  not constant on `triInterior idx` (`perronFrobeniusTri4_not_const_on_triInterior`); the true
  spatial pushforward density is `perronFrobeniusTri4Spatial`. See `README.md#formalization-notes`
  Item 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_00182

open MeasureTheory Filter Topology
open scoped BigOperators

/-! ### 1. Spatial Perron–Frobenius Operator and Measure Pushforward (`Nizheq:5`) -/

/-- Index `idx' : TriIndex` of the unique child triangle at shift `s ∈ triShifts k j` relative
to target triangle `idx`, with `triCenter idx' = triCenter idx - shiftVec s`. -/
noncomputable def triPreimageIndex (idx : TriIndex) (_j : Fin 2) (s : ℤ × ℤ) : TriIndex :=
  locateTri ((triCenter idx).1 - (shiftVec s).1, (triCenter idx).2 - (shiftVec s).2)

theorem triPreimageIndex_spec {idx : TriIndex} {j : Fin 2} {s : ℤ × ℤ}
    (hs : s ∈ triShifts (triKindToFin idx.1) j) :
    (triPreimageIndex idx j s).1 = finToTriKind j ∧
      triCenter (triPreimageIndex idx j s) =
        ((triCenter idx).1 - (shiftVec s).1, (triCenter idx).2 - (shiftVec s).2) := by
  obtain ⟨idx', hkind, hc⟩ := exists_center_of_shift hs
  have hloc : triPreimageIndex idx j s = idx' := by
    rw [triPreimageIndex, ← hc, locateTri_triCenter]
  rw [hloc]
  exact ⟨hkind, hc⟩

/-- Affine inverse branch `c' + (y - c') / Λ` centered at `triCenter idx'`. -/
def triPreimagePoint (idx' : TriIndex) (Λ : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  let c' := triCenter idx'
  (c'.1 + (y.1 - c'.1) / Λ, c'.2 + (y.2 - c'.2) / Λ)

theorem triPreimagePoint_def (idx' : TriIndex) (Λ : ℝ) (y : ℝ × ℝ) :
    triPreimagePoint idx' Λ y =
      let c' := triCenter idx'
      (c'.1 + (y.1 - c'.1) / Λ, c'.2 + (y.2 - c'.2) / Λ) := by
  dsimp [triPreimagePoint]

private lemma triPreimagePoint_mem_triInterior_of_shift {idx : TriIndex} {y : ℝ × ℝ}
    (hy : y ∈ triInterior idx) {j : Fin 2} {s : ℤ × ℤ}
    (hs : s ∈ triShifts (triKindToFin idx.1) j) :
    triPreimagePoint (triPreimageIndex idx j s) 4 y ∈
      triInterior (triPreimageIndex idx j s) := by
  have hh_pos : 0 < triThirdHeight := triThirdHeight_pos
  have hh_ne : triThirdHeight ≠ 0 := triThirdHeight_ne_zero
  obtain ⟨hkind, hc⟩ := triPreimageIndex_spec hs
  set idx' := triPreimageIndex idx j s
  have hbounds :
      (idx.1 = .up → j = 0 →
          -3 ≤ s.2 ∧ s.2 - 3 * s.1 ≤ 6 ∧ s.2 + 3 * s.1 ≤ 6) ∧
       (idx.1 = .down → j = 0 →
          -2 ≤ s.2 ∧ s.2 - 3 * s.1 ≤ 4 ∧ s.2 + 3 * s.1 ≤ 4) ∧
       (idx.1 = .up → j = 1 →
          s.2 ≤ 2 ∧ -4 ≤ s.2 + 3 * s.1 ∧ -4 ≤ s.2 - 3 * s.1) ∧
       (idx.1 = .down → j = 1 →
          s.2 ≤ 3 ∧ -6 ≤ s.2 + 3 * s.1 ∧ -6 ≤ s.2 - 3 * s.1) := by
    rcases s with ⟨s₁, s₂⟩
    rcases hk_eq : idx.1 with _ | _ <;> fin_cases j <;> rw [hk_eq] at hs
    · have hs' : (s₁, s₂) ∈ shifts11 := by simpa [triKindToFin_up, triShifts_zero_zero] using hs
      rw [shifts11_def] at hs'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with h | h | h | h | h | h | h | h | h | h <;>
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> simp
    · have hs' : (s₁, s₂) ∈ shifts12 := by simpa [triKindToFin_up, triShifts_zero_one] using hs
      rw [← triShifts_zero_one, triShifts_zero_one_eq, triShifts_one_zero, shifts21_def] at hs'
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with h | h | h | h | h | h <;>
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> simp
    · have hs' : (s₁, s₂) ∈ shifts21 := by simpa [triKindToFin_down, triShifts_one_zero] using hs
      rw [shifts21_def] at hs'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with h | h | h | h | h | h <;>
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> simp
    · have hs' : (s₁, s₂) ∈ shifts22 := by simpa [triKindToFin_down, triShifts_one_one] using hs
      rw [← triShifts_one_one, triShifts_one_one_eq, triShifts_zero_zero, shifts11_def] at hs'
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with h | h | h | h | h | h | h | h | h | h <;>
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> simp
  let x := triPreimagePoint idx' 4 y
  have hx_eq : x = ((triCenter idx').1 + (y.1 - (triCenter idx').1) / 4,
      (triCenter idx').2 + (y.2 - (triCenter idx').2) / 4) := triPreimagePoint_def idx' 4 y
  rcases hidx_eq : idx with ⟨kind, p, q⟩
  rcases hidx'_eq : idx' with ⟨k', p', q'⟩
  have hk'_eq : k' = finToTriKind j := by rw [← hkind, hidx'_eq]
  rw [hidx_eq] at hy
  have hc' : triCenter (k', p', q') =
      ((triCenter (kind, p, q)).1 - (s.1 : ℝ),
       (triCenter (kind, p, q)).2 - (s.2 : ℝ) * triThirdHeight) := by
    simpa [hidx'_eq, hidx_eq, shiftVec_fst, shiftVec_snd] using hc
  have hx1 : x.1 - (triCenter (k', p', q')).1 =
      ((s.1 : ℝ) + (y.1 - (triCenter (kind, p, q)).1)) / 4 := by
    rw [hx_eq, hidx'_eq, hc']; dsimp; ring
  have hx2 : x.2 - (triCenter (k', p', q')).2 =
      ((s.2 : ℝ) * triThirdHeight + (y.2 - (triCenter (kind, p, q)).2)) / 4 := by
    rw [hx_eq, hidx'_eq, hc']; dsimp; ring
  cases kind <;> fin_cases j <;> rw [hidx_eq] at hbounds
  · rw [mem_triInterior_up] at hy; rcases hy with ⟨hy1, hy2, hy3⟩
    have hup : k' = .up := hk'_eq.trans finToTriKind_zero
    have hxe : triPreimagePoint (.up, p', q') 4 y = x := by dsimp [x]; rw [hidx'_eq, hup]
    rw [hup] at hx1 hx2 ⊢
    rw [mem_triInterior_up, hxe]; dsimp only
    rcases hbounds.1 rfl rfl with ⟨hb1, hb2, hb3⟩
    have hb1' : (-3 : ℝ) ≤ s.2 := by exact_mod_cast hb1
    have hb2' : (s.2 : ℝ) - 3 * s.1 ≤ 6 := by exact_mod_cast hb2
    have hb3' : (s.2 : ℝ) + 3 * s.1 ≤ 6 := by exact_mod_cast hb3
    rw [hx1, hx2]; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rw [mem_triInterior_up] at hy; rcases hy with ⟨hy1, hy2, hy3⟩
    have hdn : k' = .down := hk'_eq.trans finToTriKind_one
    have hxe : triPreimagePoint (.down, p', q') 4 y = x := by dsimp [x]; rw [hidx'_eq, hdn]
    rw [hdn] at hx1 hx2 ⊢
    rw [mem_triInterior_down, hxe]; dsimp only
    rcases hbounds.2.2.1 rfl rfl with ⟨hb1, hb2, hb3⟩
    have hb1' : (s.2 : ℝ) ≤ 2 := by exact_mod_cast hb1
    have hb2' : (-4 : ℝ) ≤ s.2 + 3 * s.1 := by exact_mod_cast hb2
    have hb3' : (-4 : ℝ) ≤ s.2 - 3 * s.1 := by exact_mod_cast hb3
    rw [hx1, hx2]; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rw [mem_triInterior_down] at hy; rcases hy with ⟨hy1, hy2, hy3⟩
    have hup : k' = .up := hk'_eq.trans finToTriKind_zero
    have hxe : triPreimagePoint (.up, p', q') 4 y = x := by dsimp [x]; rw [hidx'_eq, hup]
    rw [hup] at hx1 hx2 ⊢
    rw [mem_triInterior_up, hxe]; dsimp only
    rcases hbounds.2.1 rfl rfl with ⟨hb1, hb2, hb3⟩
    have hb1' : (-2 : ℝ) ≤ s.2 := by exact_mod_cast hb1
    have hb2' : (s.2 : ℝ) - 3 * s.1 ≤ 4 := by exact_mod_cast hb2
    have hb3' : (s.2 : ℝ) + 3 * s.1 ≤ 4 := by exact_mod_cast hb3
    rw [hx1, hx2]; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rw [mem_triInterior_down] at hy; rcases hy with ⟨hy1, hy2, hy3⟩
    have hdn : k' = .down := hk'_eq.trans finToTriKind_one
    have hxe : triPreimagePoint (.down, p', q') 4 y = x := by dsimp [x]; rw [hidx'_eq, hdn]
    rw [hdn] at hx1 hx2 ⊢
    rw [mem_triInterior_down, hxe]; dsimp only
    rcases hbounds.2.2.2 rfl rfl with ⟨hb1, hb2, hb3⟩
    have hb1' : (s.2 : ℝ) ≤ 3 := by exact_mod_cast hb1
    have hb2' : (-6 : ℝ) ≤ s.2 + 3 * s.1 := by exact_mod_cast hb2
    have hb3' : (-6 : ℝ) ≤ s.2 - 3 * s.1 := by exact_mod_cast hb3
    rw [hx1, hx2]; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Exact interior branch equivalence for `triMap 4` over a target open triangle
`triInterior idx`: `x ∈ triTile idx'` and `triMap 4 x = y` iff `idx'` is the child tile
associated with some `(j, s)` (`s ∈ triShifts (triKindToFin idx.1) j`) and `x` is the affine
inverse branch `c' + (y - c') / 4` (which in fact lies strictly in `triInterior idx'`). -/
theorem triMap4_preimage_triInterior_iff {idx : TriIndex} {y : ℝ × ℝ}
    (hy : y ∈ triInterior idx) (idx' : TriIndex) (x : ℝ × ℝ) :
    (x ∈ triTile idx' ∧ triMap 4 x = y) ↔
      ∃ j : Fin 2, ∃ s ∈ triShifts (triKindToFin idx.1) j,
        idx' = triPreimageIndex idx j s ∧
        x = ((triCenter idx').1 + (y.1 - (triCenter idx').1) / 4,
             (triCenter idx').2 + (y.2 - (triCenter idx').2) / 4) := by
  constructor
  · rintro ⟨hx_tile, hmap⟩
    have hloc : locateTri x = idx' := (eq_locateTri_of_mem_triTile hx_tile).symm
    obtain ⟨j, s, hs, _, hc', hx_eq⟩ := (triMap4_preimage_centers hy x).mp hmap
    rw [hloc] at hc' hx_eq
    refine ⟨j, s, hs, ?_, hx_eq⟩
    rw [triPreimageIndex, ← hc', locateTri_triCenter]
  · rintro ⟨j, s, hs, rfl, hx_eq⟩
    have hx_int : x ∈ triInterior (triPreimageIndex idx j s) := by
      have hx_pt : x = triPreimagePoint (triPreimageIndex idx j s) 4 y := by
        rw [hx_eq, triPreimagePoint_def]
      rw [hx_pt]
      exact triPreimagePoint_mem_triInterior_of_shift hy hs
    have hx_tile : x ∈ triTile (triPreimageIndex idx j s) :=
      triInterior_subset_triTile (triPreimageIndex idx j s) hx_int
    have hloc : locateTri x = triPreimageIndex idx j s :=
      (eq_locateTri_of_mem_triTile hx_tile).symm
    refine ⟨hx_tile, ?_⟩
    rw [triMap_def, tileCenter2D_def, hloc, hx_eq, dilateFrom_def]
    ext <;> ring

/-- Exact `16`-branch discrete Perron–Frobenius cell step induced on tile-level weights
`α : TriIndex → ℝ` under `triMap 4`:
`triCellStep α idx = (1 / 16) ∑_{j, s} α (triPreimageIndex idx j s)`. -/
noncomputable def triCellStep (α : TriIndex → ℝ) (idx : TriIndex) : ℝ :=
  (1 / 16 : ℝ) * ∑ j : Fin 2,
    (((triShifts (triKindToFin idx.1) j).map (triPreimageIndex idx j)).map α).sum

theorem triCellStep_def (α : TriIndex → ℝ) (idx : TriIndex) :
    triCellStep α idx = (1 / 16 : ℝ) * ∑ j : Fin 2,
      ((triShifts (triKindToFin idx.1) j).map fun s ↦ α (triPreimageIndex idx j s)).sum := by
  dsimp [triCellStep]
  simp only [List.map_map, Function.comp_def]

/-- True spatial Perron–Frobenius transfer operator `(ℱ ρ)(y)` for `triMap 4`, summing
`(1 / 16) * ρ(c' + (y - c') / 4)` over all interior preimage branches
`triPreimagePoint idx' 4 y ∈ triInterior idx'`. -/
def perronFrobeniusTri4Spatial (ρ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  (by classical exact ∑' idx' : TriIndex,
    if triPreimagePoint idx' 4 y ∈ triInterior idx' then
      (1 / 16 : ℝ) * ρ (triPreimagePoint idx' 4 y)
    else 0)

theorem perronFrobeniusTri4Spatial_def (ρ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    perronFrobeniusTri4Spatial ρ y =
      (by classical exact ∑' idx' : TriIndex,
        if triPreimagePoint idx' 4 y ∈ triInterior idx' then
          (1 / 16 : ℝ) * ρ (triPreimagePoint idx' 4 y)
        else 0) := by
  dsimp [perronFrobeniusTri4Spatial]

private lemma preimage_triShifts_nodup (idx : TriIndex) (j : Fin 2) :
    ((triShifts (triKindToFin idx.1) j).map (triPreimageIndex idx j)).Nodup := by
  rw [List.nodup_map_iff_inj_on]
  · intro s₁ hs₁ s₂ hs₂ h
    have hc1 := congrArg triCenter h
    rw [(triPreimageIndex_spec hs₁).2, (triPreimageIndex_spec hs₂).2] at hc1
    have h1 := congrArg Prod.fst hc1; have h2 := congrArg Prod.snd hc1
    simp only [shiftVec_fst, shiftVec_snd] at h1 h2
    have hs1_eq : (s₁.1 : ℝ) = s₂.1 := by linarith
    have hs2_eq : (s₁.2 : ℝ) * triThirdHeight = s₂.2 * triThirdHeight := by linarith
    have hs1_z : s₁.1 = s₂.1 := by exact_mod_cast hs1_eq
    have hs2_z : s₁.2 = s₂.2 := by
      exact_mod_cast mul_right_cancel₀ triThirdHeight_ne_zero hs2_eq
    exact Prod.ext hs1_z hs2_z
  · fin_cases j <;> cases idx.1 <;>
      simp [triShifts_zero_zero, triShifts_zero_one, triShifts_one_zero, triShifts_one_one,
        shifts11_nodup, shifts12_nodup, shifts21_nodup, shifts22_nodup]

private lemma preimage_triShifts_disj (idx : TriIndex) {s₁ s₂ : ℤ × ℤ}
    (hs₁ : s₁ ∈ triShifts (triKindToFin idx.1) 0)
    (hs₂ : s₂ ∈ triShifts (triKindToFin idx.1) 1) :
    triPreimageIndex idx 0 s₁ ≠ triPreimageIndex idx 1 s₂ := by
  intro h
  have hk := congrArg Prod.fst h
  rw [(triPreimageIndex_spec hs₁).1, (triPreimageIndex_spec hs₂).1] at hk
  simp [finToTriKind_zero, finToTriKind_one] at hk

/-- Exact spatial invariance on every open triangle `triInterior idx`: throughout `triInterior idx`,
the affine-pullback Perron–Frobenius operator `perronFrobeniusTri4Spatial (triScalarDensity α)`
is identically equal to `triCellStep α idx`. -/
theorem perronFrobeniusTri4Spatial_triScalarDensity_on_triInterior (α : TriIndex → ℝ)
    (idx : TriIndex) {y : ℝ × ℝ} (hy : y ∈ triInterior idx) :
    perronFrobeniusTri4Spatial (triScalarDensity α) y = triCellStep α idx := by
  classical
  rw [perronFrobeniusTri4Spatial_def, triCellStep_def]
  let S₀ : Finset TriIndex :=
    ((triShifts (triKindToFin idx.1) 0).map (triPreimageIndex idx 0)).toFinset
  let S₁ : Finset TriIndex :=
    ((triShifts (triKindToFin idx.1) 1).map (triPreimageIndex idx 1)).toFinset
  let S : Finset TriIndex := S₀ ∪ S₁
  have hmem_iff : ∀ idx' : TriIndex,
      idx' ∈ S ↔ ∃ j : Fin 2, ∃ s ∈ triShifts (triKindToFin idx.1) j,
        idx' = triPreimageIndex idx j s := fun idx' ↦ by
    simp only [S, S₀, S₁, Finset.mem_union, List.mem_toFinset, List.mem_map]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨0, s, hs, rfl⟩
      · exact ⟨1, s, hs, rfl⟩
    · rintro ⟨j, s, hs, rfl⟩
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · left; exact ⟨s, hs, rfl⟩
      · right; exact ⟨s, hs, rfl⟩
  have hzero : ∀ idx' : TriIndex, idx' ∉ S →
      (if triPreimagePoint idx' 4 y ∈ triInterior idx' then
        (1 / 16 : ℝ) * triScalarDensity α (triPreimagePoint idx' 4 y)
      else 0) = 0 := by
    intro idx' hnot
    split_ifs with hx_int
    · exfalso
      apply hnot
      rw [hmem_iff]
      have hx_tile : triPreimagePoint idx' 4 y ∈ triTile idx' :=
        triInterior_subset_triTile idx' hx_int
      have hloc : locateTri (triPreimagePoint idx' 4 y) = idx' :=
        (eq_locateTri_of_mem_triTile hx_tile).symm
      have hmap : triMap 4 (triPreimagePoint idx' 4 y) = y := by
        rw [triMap_def, tileCenter2D_def, hloc, dilateFrom_def, triPreimagePoint_def]
        ext <;> dsimp <;> ring
      obtain ⟨j, s, hs, hidx', _⟩ :=
        (triMap4_preimage_triInterior_iff hy idx' (triPreimagePoint idx' 4 y)).mp ⟨hx_tile, hmap⟩
      exact ⟨j, s, hs, hidx'⟩
    · rfl
  rw [tsum_eq_sum (s := S) hzero]
  have hterm : ∀ idx' ∈ S,
      (if triPreimagePoint idx' 4 y ∈ triInterior idx' then
        (1 / 16 : ℝ) * triScalarDensity α (triPreimagePoint idx' 4 y)
      else 0) = (1 / 16 : ℝ) * α idx' := by
    intro idx' hmem
    obtain ⟨j, s, hs, rfl⟩ := (hmem_iff idx').mp hmem
    have hx_int : triPreimagePoint (triPreimageIndex idx j s) 4 y ∈
        triInterior (triPreimageIndex idx j s) := triPreimagePoint_mem_triInterior_of_shift hy hs
    have hloc : locateTri (triPreimagePoint (triPreimageIndex idx j s) 4 y) =
        triPreimageIndex idx j s :=
      (eq_locateTri_of_mem_triTile (triInterior_subset_triTile _ hx_int)).symm
    simp only [hx_int, ↓reduceIte]; rw [triScalarDensity_def, hloc]
  rw [Finset.sum_congr rfl hterm]
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro a ha₀ ha₁
    simp only [S₀, S₁, List.mem_toFinset, List.mem_map] at ha₀ ha₁
    rcases ha₀ with ⟨s₁, hs₁, rfl⟩
    rcases ha₁ with ⟨s₂, hs₂, heq⟩
    exact absurd heq.symm (preimage_triShifts_disj idx hs₁ hs₂)
  rw [Finset.sum_union hdisj, Fin.sum_univ_two, mul_add]
  have heval0 : (∑ idx' ∈ S₀, (1 / 16 : ℝ) * α idx') =
      (1 / 16 : ℝ) *
        ((triShifts (triKindToFin idx.1) 0).map fun s ↦ α (triPreimageIndex idx 0 s)).sum := by
    rw [← Finset.mul_sum]
    congr 1
    simpa [S₀, List.map_map, Function.comp_def] using
      List.sum_toFinset α (preimage_triShifts_nodup idx 0)
  have heval1 : (∑ idx' ∈ S₁, (1 / 16 : ℝ) * α idx') =
      (1 / 16 : ℝ) *
        ((triShifts (triKindToFin idx.1) 1).map fun s ↦ α (triPreimageIndex idx 1 s)).sum := by
    rw [← Finset.mul_sum]
    congr 1
    simpa [S₁, List.map_map, Function.comp_def] using
      List.sum_toFinset α (preimage_triShifts_nodup idx 1)
  rw [heval0, heval1]

/-- Equivalence between `perronFrobeniusTri4 (triCellDensity α) (triKindToFin idx.1)`
at `triCenter idx` and `triCellStep α idx`. (Note: off tile centers, `perronFrobeniusTri4`
differs from the spatial pullback density `perronFrobeniusTri4Spatial`; see
`perronFrobeniusTri4_not_const_on_triInterior`.) -/
theorem perronFrobeniusTri4_triCellDensity_eq_triCellStep (α : TriIndex → ℝ) (idx : TriIndex) :
    perronFrobeniusTri4 (triCellDensity α) (triKindToFin idx.1) (triCenter idx) =
      triCellStep α idx := by
  rw [perronFrobeniusTri4_triCellDensity, triCellStep_def]
  rfl

theorem triScalarDensity_eq_sum (α : TriIndex → ℝ) (x : ℝ × ℝ) :
    triScalarDensity α x = triCellDensity α 0 x + triCellDensity α 1 x := by
  rw [triScalarDensity_def, triCellDensity_def, triCellDensity_def]
  cases hk : (locateTri x).1 <;> simp [finToTriKind_zero, finToTriKind_one]

/-- Exact invariance on `triInterior idx` expressed directly on the two-component sum
`triCellDensity α 0 + triCellDensity α 1`. -/
theorem perronFrobeniusTri4Spatial_add_triCellDensity_on_triInterior (α : TriIndex → ℝ)
    (idx : TriIndex) {y : ℝ × ℝ} (hy : y ∈ triInterior idx) :
    perronFrobeniusTri4Spatial (fun x ↦ triCellDensity α 0 x + triCellDensity α 1 x) y =
      triCellStep α idx := by
  have heq : (fun x ↦ triCellDensity α 0 x + triCellDensity α 1 x) = triScalarDensity α := by
    ext x; exact (triScalarDensity_eq_sum α x).symm
  rw [heq]
  exact perronFrobeniusTri4Spatial_triScalarDensity_on_triInterior α idx hy

private lemma volume_map_dilate4 (c : ℝ × ℝ) :
    Measure.map (fun x : ℝ × ℝ ↦ dilateFrom c 4 x) volume =
      ENNReal.ofReal (1 / 16 : ℝ) • volume := by
  simpa [show (1 / (4 : ℝ) ^ 2 : ℝ) = 1 / 16 by norm_num] using
    volume_map_dilate c (by norm_num : (4 : ℝ) ≠ 0)

private lemma volume_preimage_triMap4_null {B : Set (ℝ × ℝ)}
    (hB : MeasurableSet B) (hvol : volume B = 0) :
    volume (triMap 4 ⁻¹' B) = 0 := by
  have hsub : triMap 4 ⁻¹' B ⊆
      (⋃ pq : ℤ × ℤ, dilateFrom (triCenter (.up, pq.1, pq.2)) 4 ⁻¹' B) ∪
      (⋃ pq : ℤ × ℤ, dilateFrom (triCenter (.down, pq.1, pq.2)) 4 ⁻¹' B) := by
    intro x hx
    rcases hloc : locateTri x with ⟨k, p, q⟩
    have hmap : triMap 4 x = dilateFrom (triCenter (k, p, q)) 4 x := by
      rw [triMap_def, tileCenter2D_def, hloc]
    have hx' : dilateFrom (triCenter (k, p, q)) 4 x ∈ B := by
      rw [← hmap]; exact hx
    cases k
    · left; exact Set.mem_iUnion.mpr ⟨(p, q), hx'⟩
    · right; exact Set.mem_iUnion.mpr ⟨(p, q), hx'⟩
  refine measure_mono_null hsub (measure_union_null (measure_iUnion_null fun pq ↦ ?_)
    (measure_iUnion_null fun pq ↦ ?_))
  · have hmeas := measurable_dilateFrom (triCenter (.up, pq.1, pq.2)) 4
    rw [← Measure.map_apply hmeas hB, volume_map_dilate4, smul_apply, hvol, smul_zero]
  · have hmeas := measurable_dilateFrom (triCenter (.down, pq.1, pq.2)) 4
    rw [← Measure.map_apply hmeas hB, volume_map_dilate4, smul_apply, hvol, smul_zero]

private lemma triMap4_preimage_interior_decomp {idx : TriIndex} {t : Set (ℝ × ℝ)}
    (ht : t ⊆ triInterior idx) :
    triMap 4 ⁻¹' t =
      (⋃ s ∈ (triShifts (triKindToFin idx.1) 0).toFinset,
        dilateFrom (triCenter (triPreimageIndex idx 0 s)) 4 ⁻¹' t) ∪
      (⋃ s ∈ (triShifts (triKindToFin idx.1) 1).toFinset,
        dilateFrom (triCenter (triPreimageIndex idx 1 s)) 4 ⁻¹' t) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, List.mem_toFinset, exists_prop]
  constructor
  · intro hxt
    have hy : triMap 4 x ∈ triInterior idx := ht hxt
    obtain ⟨j, s, hs, _, hc', hx_eq⟩ := (triMap4_preimage_centers hy x).mp rfl
    have hidx' : locateTri x = triPreimageIndex idx j s := by
      rw [triPreimageIndex, ← hc', locateTri_triCenter]
    have hdil : dilateFrom (triCenter (triPreimageIndex idx j s)) 4 x = triMap 4 x := by
      rw [triMap_def, tileCenter2D_def, hidx']
    rw [← hdil] at hxt
    fin_cases j
    · left; exact ⟨s, hs, hxt⟩
    · right; exact ⟨s, hs, hxt⟩
  · rintro (⟨s, hs, hxt⟩ | ⟨s, hs, hxt⟩)
    · have hy : dilateFrom (triCenter (triPreimageIndex idx 0 s)) 4 x ∈ triInterior idx := ht hxt
      have hx_eq : x =
          ((triCenter (triPreimageIndex idx 0 s)).1 +
            ((dilateFrom (triCenter (triPreimageIndex idx 0 s)) 4 x).1 -
              (triCenter (triPreimageIndex idx 0 s)).1) / 4,
           (triCenter (triPreimageIndex idx 0 s)).2 +
            ((dilateFrom (triCenter (triPreimageIndex idx 0 s)) 4 x).2 -
              (triCenter (triPreimageIndex idx 0 s)).2) / 4) := by
        ext <;> rw [dilateFrom_def] <;> dsimp <;> ring
      have hmap :=
        ((triMap4_preimage_triInterior_iff hy (triPreimageIndex idx 0 s) x).mpr
          ⟨0, s, hs, rfl, hx_eq⟩).2
      rwa [hmap]
    · have hy : dilateFrom (triCenter (triPreimageIndex idx 1 s)) 4 x ∈ triInterior idx := ht hxt
      have hx_eq : x =
          ((triCenter (triPreimageIndex idx 1 s)).1 +
            ((dilateFrom (triCenter (triPreimageIndex idx 1 s)) 4 x).1 -
              (triCenter (triPreimageIndex idx 1 s)).1) / 4,
           (triCenter (triPreimageIndex idx 1 s)).2 +
            ((dilateFrom (triCenter (triPreimageIndex idx 1 s)) 4 x).2 -
              (triCenter (triPreimageIndex idx 1 s)).2) / 4) := by
        ext <;> rw [dilateFrom_def] <;> dsimp <;> ring
      have hmap :=
        ((triMap4_preimage_triInterior_iff hy (triPreimageIndex idx 1 s) x).mpr
          ⟨1, s, hs, rfl, hx_eq⟩).2
      rwa [hmap]

private lemma dilate4_preimage_subset_triTile {idx : TriIndex} {j : Fin 2} {s : ℤ × ℤ}
    (hs : s ∈ triShifts (triKindToFin idx.1) j) {t : Set (ℝ × ℝ)} (ht : t ⊆ triInterior idx) :
    dilateFrom (triCenter (triPreimageIndex idx j s)) 4 ⁻¹' t ⊆
      triTile (triPreimageIndex idx j s) := by
  intro x hxt
  have hy : dilateFrom (triCenter (triPreimageIndex idx j s)) 4 x ∈ triInterior idx := ht hxt
  have hx_eq : x =
      ((triCenter (triPreimageIndex idx j s)).1 +
        ((dilateFrom (triCenter (triPreimageIndex idx j s)) 4 x).1 -
          (triCenter (triPreimageIndex idx j s)).1) / 4,
       (triCenter (triPreimageIndex idx j s)).2 +
        ((dilateFrom (triCenter (triPreimageIndex idx j s)) 4 x).2 -
          (triCenter (triPreimageIndex idx j s)).2) / 4) := by
    ext <;> rw [dilateFrom_def] <;> dsimp <;> ring
  exact ((triMap4_preimage_triInterior_iff hy (triPreimageIndex idx j s) x).mpr
    ⟨j, s, hs, rfl, hx_eq⟩).1

private lemma lintegral_triMap4_preimage_interior {α : TriIndex → ℝ}
    (hα_nonneg : ∀ idx, 0 ≤ α idx) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (idx : TriIndex) :
    (∫⁻ x in triMap 4 ⁻¹' (s ∩ triInterior idx),
        ENNReal.ofReal (triScalarDensity α x) ∂volume) =
      ENNReal.ofReal (triCellStep α idx) * volume (s ∩ triInterior idx) := by
  have ht_sub : s ∩ triInterior idx ⊆ triInterior idx := Set.inter_subset_right
  have ht_meas : MeasurableSet (s ∩ triInterior idx) := hs.inter (measurableSet_triInterior idx)
  have hbranch_meas : ∀ (j : Fin 2) (sh : ℤ × ℤ),
      MeasurableSet (dilateFrom (triCenter (triPreimageIndex idx j sh)) 4 ⁻¹'
        (s ∩ triInterior idx)) := fun j sh ↦
    measurable_dilateFrom _ 4 ht_meas
  have hbranch_int : ∀ (j : Fin 2) {sh : ℤ × ℤ},
      sh ∈ triShifts (triKindToFin idx.1) j →
      (∫⁻ x in dilateFrom (triCenter (triPreimageIndex idx j sh)) 4 ⁻¹' (s ∩ triInterior idx),
          ENNReal.ofReal (triScalarDensity α x) ∂volume) =
        ENNReal.ofReal (α (triPreimageIndex idx j sh)) *
          (ENNReal.ofReal (1 / 16 : ℝ) * volume (s ∩ triInterior idx)) := by
    intro j sh hsh
    have hsub := dilate4_preimage_subset_triTile hsh ht_sub
    have hcongr : Set.EqOn
        (fun x ↦ ENNReal.ofReal (triScalarDensity α x))
        (fun _ ↦ ENNReal.ofReal (α (triPreimageIndex idx j sh)))
        (dilateFrom (triCenter (triPreimageIndex idx j sh)) 4 ⁻¹' (s ∩ triInterior idx)) := by
      intro x hx
      dsimp only
      rw [triScalarDensity_def, ← eq_locateTri_of_mem_triTile (hsub hx)]
    rw [setLIntegral_congr_fun (hbranch_meas j sh) hcongr, setLIntegral_const,
      ← Measure.map_apply (measurable_dilateFrom _ 4) ht_meas,
      volume_map_dilate4, smul_apply, smul_eq_mul]
  have hdisj_fin : ∀ j : Fin 2,
      Set.PairwiseDisjoint ((triShifts (triKindToFin idx.1) j).toFinset : Set (ℤ × ℤ))
        (fun sh ↦ dilateFrom (triCenter (triPreimageIndex idx j sh)) 4 ⁻¹'
          (s ∩ triInterior idx)) := by
    intro j s₁ hs₁ s₂ hs₂ hne
    rw [Finset.mem_coe, List.mem_toFinset] at hs₁ hs₂
    have hidx_ne : triPreimageIndex idx j s₁ ≠ triPreimageIndex idx j s₂ := by
      intro heq
      have hc := congrArg triCenter heq
      rw [(triPreimageIndex_spec hs₁).2, (triPreimageIndex_spec hs₂).2] at hc
      have h1 := congrArg Prod.fst hc; have h2 := congrArg Prod.snd hc
      simp only [shiftVec_fst, shiftVec_snd] at h1 h2
      have hz1 : s₁.1 = s₂.1 := by exact_mod_cast (by linarith : (s₁.1 : ℝ) = s₂.1)
      have hz2 : s₁.2 = s₂.2 := by
        exact_mod_cast mul_right_cancel₀ triThirdHeight_ne_zero
          (by linarith : (s₁.2 : ℝ) * triThirdHeight = s₂.2 * triThirdHeight)
      exact hne (Prod.ext hz1 hz2)
    exact (triTile_pairwiseDisjoint hidx_ne).mono
      (dilate4_preimage_subset_triTile hs₁ ht_sub)
      (dilate4_preimage_subset_triTile hs₂ ht_sub)
  have hdisj_01 : Disjoint
      (⋃ sh ∈ (triShifts (triKindToFin idx.1) 0).toFinset,
        dilateFrom (triCenter (triPreimageIndex idx 0 sh)) 4 ⁻¹' (s ∩ triInterior idx))
      (⋃ sh ∈ (triShifts (triKindToFin idx.1) 1).toFinset,
        dilateFrom (triCenter (triPreimageIndex idx 1 sh)) 4 ⁻¹' (s ∩ triInterior idx)) := by
    rw [Set.disjoint_iUnion₂_left]
    intro s₁ hs₁
    rw [Set.disjoint_iUnion₂_right]
    intro s₂ hs₂
    rw [List.mem_toFinset] at hs₁ hs₂
    exact (triTile_pairwiseDisjoint (preimage_triShifts_disj idx hs₁ hs₂)).mono
      (dilate4_preimage_subset_triTile hs₁ ht_sub)
      (dilate4_preimage_subset_triTile hs₂ ht_sub)
  have hm0 : MeasurableSet (⋃ sh ∈ (triShifts (triKindToFin idx.1) 0).toFinset,
      dilateFrom (triCenter (triPreimageIndex idx 0 sh)) 4 ⁻¹' (s ∩ triInterior idx)) :=
    Finset.measurableSet_biUnion _ fun sh _ ↦ hbranch_meas 0 sh
  have hm1 : MeasurableSet (⋃ sh ∈ (triShifts (triKindToFin idx.1) 1).toFinset,
      dilateFrom (triCenter (triPreimageIndex idx 1 sh)) 4 ⁻¹' (s ∩ triInterior idx)) :=
    Finset.measurableSet_biUnion _ fun sh _ ↦ hbranch_meas 1 sh
  rw [triMap4_preimage_interior_decomp ht_sub,
    lintegral_union (hAB := hdisj_01) (hB := hm1),
    lintegral_biUnion_finset (hd := hdisj_fin 0) (hm := fun sh _ ↦ hbranch_meas 0 sh),
    lintegral_biUnion_finset (hd := hdisj_fin 1) (hm := fun sh _ ↦ hbranch_meas 1 sh)]
  have hsum_j : ∀ j : Fin 2,
      (∑ sh ∈ (triShifts (triKindToFin idx.1) j).toFinset,
        ∫⁻ x in dilateFrom (triCenter (triPreimageIndex idx j sh)) 4 ⁻¹' (s ∩ triInterior idx),
          ENNReal.ofReal (triScalarDensity α x) ∂volume) =
      ENNReal.ofReal ((1 / 16 : ℝ) *
          ((triShifts (triKindToFin idx.1) j).map fun sh ↦ α (triPreimageIndex idx j sh)).sum) *
        volume (s ∩ triInterior idx) := by
    intro j
    have hcongr :
        (∑ sh ∈ (triShifts (triKindToFin idx.1) j).toFinset,
          ∫⁻ x in dilateFrom (triCenter (triPreimageIndex idx j sh)) 4 ⁻¹' (s ∩ triInterior idx),
            ENNReal.ofReal (triScalarDensity α x) ∂volume) =
        ∑ sh ∈ (triShifts (triKindToFin idx.1) j).toFinset,
          ENNReal.ofReal (α (triPreimageIndex idx j sh)) *
            (ENNReal.ofReal (1 / 16 : ℝ) * volume (s ∩ triInterior idx)) := by
      refine Finset.sum_congr rfl fun sh hsh ↦ ?_
      exact hbranch_int j (List.mem_toFinset.mp hsh)
    rw [hcongr, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun sh _ ↦ hα_nonneg _)]
    have hlist_nodup : (triShifts (triKindToFin idx.1) j).Nodup := by
      fin_cases j <;> cases idx.1 <;>
        simp [triShifts_zero_zero, triShifts_zero_one, triShifts_one_zero, triShifts_one_one,
          shifts11_nodup, shifts12_nodup, shifts21_nodup, shifts22_nodup]
    rw [← mul_assoc,
      mul_comm (ENNReal.ofReal (∑ sh ∈ (triShifts (triKindToFin idx.1) j).toFinset,
        α (triPreimageIndex idx j sh))) (ENNReal.ofReal (1 / 16 : ℝ)),
      ← ENNReal.ofReal_mul (by norm_num),
      List.sum_toFinset _ hlist_nodup]
  rw [hsum_j 0, hsum_j 1, ← add_mul, ← ENNReal.ofReal_add
    (mul_nonneg (by norm_num) (List.sum_nonneg fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨sh, _, rfl⟩; exact hα_nonneg _))
    (mul_nonneg (by norm_num) (List.sum_nonneg fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨sh, _, rfl⟩; exact hα_nonneg _))]
  congr 2
  rw [triCellStep_def, Fin.sum_univ_two, mul_add]

/-- Single-step Lebesgue measure pushforward under `triMap 4` (`Nizheq:5`, equation `(6)`):
for any nonnegative tile-level density `α : TriIndex → ℝ`,
`Measure.map (triMap 4) (volume.withDensity (ofReal ∘ triScalarDensity α)) =
  volume.withDensity (ofReal ∘ triScalarDensity (triCellStep α))`. -/
theorem map_withDensity_triMap4 {α : TriIndex → ℝ} (hα_nonneg : ∀ idx, 0 ≤ α idx) :
    Measure.map (triMap 4)
        (volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity α x))) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity (triCellStep α) x)) := by
  classical
  have hmeas_map := measurable_triMap 4
  let U_int : Set (ℝ × ℝ) :=
    (⋃ pq : ℤ × ℤ, triInterior (.up, pq.1, pq.2)) ∪
    (⋃ pq : ℤ × ℤ, triInterior (.down, pq.1, pq.2))
  have hU_meas : MeasurableSet U_int :=
    MeasurableSet.union
      (MeasurableSet.iUnion fun pq ↦ measurableSet_triInterior _)
      (MeasurableSet.iUnion fun pq ↦ measurableSet_triInterior _)
  have hU_compl_vol : volume U_intᶜ = 0 := by
    have hsub : U_intᶜ ⊆
        (⋃ pq : ℤ × ℤ, triTile (.up, pq.1, pq.2) \ triInterior (.up, pq.1, pq.2)) ∪
        (⋃ pq : ℤ × ℤ, triTile (.down, pq.1, pq.2) \ triInterior (.down, pq.1, pq.2)) := by
      intro x hx
      rcases hloc : locateTri x with ⟨k, p, q⟩
      have hxt : x ∈ triTile (k, p, q) := by rw [← hloc]; exact mem_triTile_locateTri x
      have hxi : x ∉ triInterior (k, p, q) := by
        intro hi
        apply hx
        cases k
        · left; exact Set.mem_iUnion.mpr ⟨(p, q), hi⟩
        · right; exact Set.mem_iUnion.mpr ⟨(p, q), hi⟩
      cases k
      · left; exact Set.mem_iUnion.mpr ⟨(p, q), hxt, hxi⟩
      · right; exact Set.mem_iUnion.mpr ⟨(p, q), hxt, hxi⟩
    refine measure_mono_null hsub (measure_union_null
      (measure_iUnion_null fun pq ↦ volume_triTile_diff_triInterior _)
      (measure_iUnion_null fun pq ↦ volume_triTile_diff_triInterior _))
  ext s hs
  rw [Measure.map_apply hmeas_map hs,
    withDensity_apply _ (hmeas_map hs), withDensity_apply _ hs]
  let s₀ : Set (ℝ × ℝ) := s ∩ U_int
  have hs_diff_meas : MeasurableSet (s \ U_int) := hs.diff hU_meas
  have hs_diff_vol : volume (s \ U_int) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) hU_compl_vol
  have hs_split : s = s₀ ∪ (s \ U_int) := (Set.inter_union_sdiff s U_int).symm
  have hs_disj : Disjoint s₀ (s \ U_int) :=
    disjoint_sdiff_self_right.mono_left Set.inter_subset_right
  have hpre_split : triMap 4 ⁻¹' s = (triMap 4 ⁻¹' s₀) ∪ (triMap 4 ⁻¹' (s \ U_int)) := by
    rw [← Set.preimage_union, ← hs_split]
  have hpre_disj : Disjoint (triMap 4 ⁻¹' s₀) (triMap 4 ⁻¹' (s \ U_int)) :=
    hs_disj.preimage (triMap 4)
  have hnull_lhs :
      (∫⁻ x in triMap 4 ⁻¹' (s \ U_int), ENNReal.ofReal (triScalarDensity α x) ∂volume) = 0 :=
    setLIntegral_measure_zero _ _ (volume_preimage_triMap4_null hs_diff_meas hs_diff_vol)
  have hnull_rhs :
      (∫⁻ x in s \ U_int, ENNReal.ofReal (triScalarDensity (triCellStep α) x) ∂volume) = 0 :=
    setLIntegral_measure_zero _ _ hs_diff_vol
  rw [hpre_split,
    lintegral_union (hAB := hpre_disj) (hB := hmeas_map hs_diff_meas),
    hnull_lhs, add_zero]
  conv_rhs =>
    rw [hs_split, lintegral_union (hAB := hs_disj) (hB := hs_diff_meas), hnull_rhs, add_zero]
  have hs₀_decomp : s₀ =
      (⋃ pq : ℤ × ℤ, s ∩ triInterior (.up, pq.1, pq.2)) ∪
      (⋃ pq : ℤ × ℤ, s ∩ triInterior (.down, pq.1, pq.2)) := by
    ext x
    simp only [s₀, U_int, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨hxs, ⟨pq, hx⟩ | ⟨pq, hx⟩⟩
      · left; exact ⟨pq, hxs, hx⟩
      · right; exact ⟨pq, hxs, hx⟩
    · rintro (⟨pq, hxs, hx⟩ | ⟨pq, hxs, hx⟩)
      · exact ⟨hxs, Or.inl ⟨pq, hx⟩⟩
      · exact ⟨hxs, Or.inr ⟨pq, hx⟩⟩
  have hdisj_int : ∀ k : TriKind, Pairwise (fun pq₁ pq₂ : ℤ × ℤ ↦
      Disjoint (s ∩ triInterior (k, pq₁.1, pq₁.2)) (s ∩ triInterior (k, pq₂.1, pq₂.2))) := by
    intro k pq₁ pq₂ hne
    have hidx : (k, pq₁.1, pq₁.2) ≠ (k, pq₂.1, pq₂.2) := by
      intro h; apply hne
      have h1 := congrArg (fun z : TriIndex ↦ z.2.1) h
      have h2 := congrArg (fun z : TriIndex ↦ z.2.2) h
      exact Prod.ext h1 h2
    exact (triTile_pairwiseDisjoint hidx).mono
      (Set.inter_subset_right.trans (triInterior_subset_triTile _))
      (Set.inter_subset_right.trans (triInterior_subset_triTile _))
  have hdisj_ud : Disjoint
      (⋃ pq : ℤ × ℤ, s ∩ triInterior (.up, pq.1, pq.2))
      (⋃ pq : ℤ × ℤ, s ∩ triInterior (.down, pq.1, pq.2)) := by
    rw [Set.disjoint_iUnion_left]
    intro pq₁
    rw [Set.disjoint_iUnion_right]
    intro pq₂
    exact (triTile_pairwiseDisjoint (by intro h; cases h)).mono
      (Set.inter_subset_right.trans (triInterior_subset_triTile _))
      (Set.inter_subset_right.trans (triInterior_subset_triTile _))
  have hm_down : MeasurableSet (⋃ pq : ℤ × ℤ, s ∩ triInterior (.down, pq.1, pq.2)) :=
    MeasurableSet.iUnion fun pq ↦ hs.inter (measurableSet_triInterior _)
  have hpre_s₀ : triMap 4 ⁻¹' s₀ =
      (⋃ pq : ℤ × ℤ, triMap 4 ⁻¹' (s ∩ triInterior (.up, pq.1, pq.2))) ∪
      (⋃ pq : ℤ × ℤ, triMap 4 ⁻¹' (s ∩ triInterior (.down, pq.1, pq.2))) := by
    rw [hs₀_decomp, Set.preimage_union, Set.preimage_iUnion, Set.preimage_iUnion]
  have hdisj_pre_ud : Disjoint
      (⋃ pq : ℤ × ℤ, triMap 4 ⁻¹' (s ∩ triInterior (.up, pq.1, pq.2)))
      (⋃ pq : ℤ × ℤ, triMap 4 ⁻¹' (s ∩ triInterior (.down, pq.1, pq.2))) := by
    simpa [Set.preimage_iUnion] using hdisj_ud.preimage (triMap 4)
  have hm_pre_down : MeasurableSet
      (⋃ pq : ℤ × ℤ, triMap 4 ⁻¹' (s ∩ triInterior (.down, pq.1, pq.2))) :=
    MeasurableSet.iUnion fun pq ↦ hmeas_map (hs.inter (measurableSet_triInterior _))
  rw [hpre_s₀,
    lintegral_union (hAB := hdisj_pre_ud) (hB := hm_pre_down),
    lintegral_iUnion (fun pq ↦ hmeas_map (hs.inter (measurableSet_triInterior _)))
      (fun a b hab ↦ (hdisj_int .up hab).preimage (triMap 4)),
    lintegral_iUnion (fun pq ↦ hmeas_map (hs.inter (measurableSet_triInterior _)))
      (fun a b hab ↦ (hdisj_int .down hab).preimage (triMap 4))]
  conv_rhs =>
    rw [hs₀_decomp, lintegral_union (hAB := hdisj_ud) (hB := hm_down),
      lintegral_iUnion (fun pq ↦ hs.inter (measurableSet_triInterior _)) (hdisj_int .up),
      lintegral_iUnion (fun pq ↦ hs.inter (measurableSet_triInterior _)) (hdisj_int .down)]
  have hrhs_term : ∀ (k : TriKind) (pq : ℤ × ℤ),
      (∫⁻ x in s ∩ triInterior (k, pq.1, pq.2),
        ENNReal.ofReal (triScalarDensity (triCellStep α) x) ∂volume) =
      ENNReal.ofReal (triCellStep α (k, pq.1, pq.2)) *
        volume (s ∩ triInterior (k, pq.1, pq.2)) := fun k pq ↦ by
    have hcongr : Set.EqOn
        (fun x ↦ ENNReal.ofReal (triScalarDensity (triCellStep α) x))
        (fun _ ↦ ENNReal.ofReal (triCellStep α (k, pq.1, pq.2)))
        (s ∩ triInterior (k, pq.1, pq.2)) := fun x hx ↦ by
      dsimp only
      rw [triScalarDensity_def, ← eq_locateTri_of_mem_triTile (triInterior_subset_triTile _ hx.2)]
    rw [setLIntegral_congr_fun (hs.inter (measurableSet_triInterior _)) hcongr,
      setLIntegral_const]
  congr 1
  · refine tsum_congr fun pq ↦ ?_
    rw [hrhs_term, lintegral_triMap4_preimage_interior hα_nonneg hs (.up, pq.1, pq.2)]
  · refine tsum_congr fun pq ↦ ?_
    rw [hrhs_term, lintegral_triMap4_preimage_interior hα_nonneg hs (.down, pq.1, pq.2)]

/-- Stationary uniform Lebesgue measure invariance under `triMap 4`:
`Measure.map (triMap 4) volume = volume`. -/
theorem triMap4_measure_invariant : Measure.map (triMap 4) volume = volume := by
  simpa using triMap_measure_invariant_of_mod_three 0

/-- Expanding tiling and uniform-measure invariance for `triMap (4 + 3m)` (Section 3, lines
174–177): for every `m : ℕ` (`Λ = 4 + 3m ≥ 4`), `triMap Λ` fixes every tile center, maps the
vertices of every dilated triangle onto grid vertices, aligns open dilated tiles with the
partition, pushes forward uniform measure on every tile `triTile idx` to uniform density
`1 / Λ^2` on `triMap Λ '' triInterior idx`, and preserves whole-plane Lebesgue measure. -/
theorem triMap_dilates_tile_preserves_tiling (m : ℕ) :
    (∀ idx : TriIndex, triMap (4 + 3 * (m : ℝ)) (triCenter idx) = triCenter idx) ∧
    (∀ idx : TriIndex, ∀ v ∈ triVertices idx,
      isTriGridVertex (dilateFrom (triCenter idx) (4 + 3 * (m : ℝ)) v)) ∧
    (∀ idx idx' : TriIndex,
      triInterior idx' ⊆ triMap (4 + 3 * (m : ℝ)) '' triInterior idx ∨
        Disjoint (triInterior idx') (triMap (4 + 3 * (m : ℝ)) '' triInterior idx)) ∧
    (∀ idx : TriIndex,
      Measure.map (triMap (4 + 3 * (m : ℝ))) (volume.restrict (triTile idx)) =
        ENNReal.ofReal (1 / (4 + 3 * (m : ℝ)) ^ 2) •
          volume.restrict (triMap (4 + 3 * (m : ℝ)) '' triInterior idx)) ∧
    Measure.map (triMap (4 + 3 * (m : ℝ))) volume = volume := by
  have h := triMap_preserves_tiling_and_measure_of_mod_three (m : ℤ)
  push_cast at h
  exact h

/-- `n`-step Lebesgue measure pushforward under `(triMap 4)^[n]` (`Nizheq:5`–`Nizheq:6`):
iterating `Measure.map (triMap 4)` (or pushing forward by `(triMap 4)^[n]`) on a nonnegative
piecewise-constant triangle density `triScalarDensity α` yields
`volume.withDensity (ofReal ∘ triScalarDensity (triCellStep^[n] α))`. -/
theorem map_withDensity_triMap4_iterate (n : ℕ) {α : TriIndex → ℝ}
    (hα_nonneg : ∀ idx, 0 ≤ α idx) :
    (Measure.map (triMap 4))^[n]
        (volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity α x))) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity (triCellStep^[n] α) x)) ∧
    Measure.map ((triMap 4)^[n])
        (volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity α x))) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity (triCellStep^[n] α) x)) := by
  have hcell_nn : ∀ k : ℕ, ∀ β : TriIndex → ℝ, (∀ idx, 0 ≤ β idx) →
      ∀ idx, 0 ≤ (triCellStep^[k] β) idx := by
    intro k
    induction k with
    | zero => intro β hβ idx; exact hβ idx
    | succ r ih =>
      intro β hβ idx
      rw [Function.iterate_succ_apply']
      rw [triCellStep_def]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ ↦ List.sum_nonneg fun y hy ↦ by
          rcases List.mem_map.mp hy with ⟨s, _, rfl⟩; exact ih β hβ _)
  have hstep1 : ∀ k : ℕ,
      (Measure.map (triMap 4))^[k]
          (volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity α x))) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity (triCellStep^[k] α) x)) := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact map_withDensity_triMap4 (hcell_nn r α hα_nonneg)
  have hstep2 : ∀ k : ℕ,
      Measure.map ((triMap 4)^[k])
          (volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity α x))) =
        (Measure.map (triMap 4))^[k]
          (volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity α x))) := by
    intro k
    induction k with
    | zero => simp [Measure.map_id]
    | succ r ih =>
      rw [Function.iterate_succ', Function.iterate_succ_apply', ← ih,
        Measure.map_map (measurable_triMap 4) ((measurable_triMap 4).iterate r)]
  exact ⟨hstep1 n, (hstep2 n).trans (hstep1 n)⟩

end Papers.arxiv_2501_00182
