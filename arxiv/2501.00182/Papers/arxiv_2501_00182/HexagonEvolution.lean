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

public import Papers.arxiv_2501_00182.HexagonDiffusion
public import Papers.arxiv_2501_00182.TriangleEvolution
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Spatial Pushforward, `Λ = 3` Corollaries, and Hexagon Measure Evolution (`Nizheq:*`)

Formalization of the `Λ = 3` specialization corollaries derived from general `m = 1` hexagon
results, null sector boundaries, exact hexagon-sector volume (`√3`), single-step and `n`-step
`Measure.map (hexMap (2 * m + 1))` pushforward identities, and Lebesgue measure invariance for
the regular hexagonal tiling in Section 3 of Irina L. Nizhnik,
*Deterministic diffusion in dynamical systems with a tiled phase space* (`arXiv:2501.00182v1`,
lines 283–284), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Λ = 3` corollaries derived from `m = 1`:
  `hex3Shifts0_perm_hexShifts0`, `hex3Shifts_perm_hexShifts`,
  `fourierMatrixHex3_eq_fourierMatrixHex`, `hex3OverlapCount_eq_hexOverlapCount`,
  `hex3CirculantEigenvalues_eq_hexCirculantEigenvalues`, `fourierMatrixHex3_zero`,
  `fourierMatrixHex3_zero_eigenvalues`, `fourierMatrixHex3_zero_mulVec_one`,
  `hex3FourierMatrix_conj_zero`, `fourierMatrixHex3_uniform_taylor`,
  `tendsto_fourier_hex3_rescaled`, `inverseFourier_gaussian2D_hex3`.
* Measure & spatial Perron–Frobenius foundations:
  `measurableSet_hexInterior`, `measurableSet_hexTile`, `volume_hexTile_diff_hexInterior`,
  `volume_hexTile`, `measurable_locateHex`, `measurable_hexMap`,
  `hexPreimageIndex`, `hexPreimageIndex_spec`, `hexMap_preimage_hexInterior_iff`,
  `hexCellStep`, `perronFrobeniusHex_hexScalarDensity_on_hexInterior`,
  `hexScalarDensity`, `measurable_hexScalarDensity`,
  `map_withDensity_hexMap`, `hexMap_odd_measure_invariant`,
  `hexMap_dilates_tile_preserves_tiling`, `map_withDensity_hexMap_iterate`.

## Source correspondence

* Section 3 (final paragraph, lines 283–284): `Λ = 3` specialization of the `m = 1` hexagon
  diffusion laws and the exact spatial-to-measure `Measure.map (hexMap (2 * m + 1))`
  evolution bridge.

## Formalization Notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_00182

open MeasureTheory Filter Topology
open scoped BigOperators Matrix

/-! ### 1. `Λ = 3` Corollaries Derived from `m = 1` -/

theorem hex3Shifts0_perm_hexShifts0 : hex3Shifts0.Perm (hexShifts0 1) :=
  hexShifts0_one_perm.symm

theorem hex3Shifts_perm_hexShifts (s : Fin 6) : (hex3Shifts s).Perm (hexShifts 1 s) := by
  rw [hex3Shifts_def, hexShifts_def]
  exact hex3Shifts0_perm_hexShifts0.map (Nat.iterate hexShiftStep s.val)

theorem fourierMatrixHex3_eq_fourierMatrixHex (lam : ℝ × ℝ) :
    fourierMatrixHex3 lam = fourierMatrixHex 1 lam := by
  ext s' s
  rw [fourierMatrixHex3_apply, fourierMatrixHex_apply]
  have hperm : ((hex3Shifts s).map fun item ↦ if item.2 = s' then
      Complex.exp (Complex.I * ((lam.1 * (hexCenter item.1.1 item.1.2).1 +
        lam.2 * (hexCenter item.1.1 item.1.2).2 : ℝ) : ℂ)) else 0).Perm
      ((hexShifts 1 s).map fun item ↦ if item.2 = s' then
        Complex.exp (Complex.I * ((lam.1 * (hexCenter item.1.1 item.1.2).1 +
          lam.2 * (hexCenter item.1.1 item.1.2).2 : ℝ) : ℂ)) else 0) :=
    (hex3Shifts_perm_hexShifts s).map _
  rw [hperm.sum_eq]
  norm_num

theorem hex3OverlapCount_eq_hexOverlapCount (s : Fin 6) :
    hex3OverlapCount s = (hexOverlapCount 1 s : ℂ) := by
  have hc0 : hexOverlapCount 1 0 = 2 := by
    rw [hexOverlapCount_def, hexShifts0_one_eq]; decide
  have hc1 : hexOverlapCount 1 1 = 1 := by
    rw [hexOverlapCount_def, hexShifts0_one_eq]; decide
  have hc2 : hexOverlapCount 1 2 = 2 := by
    rw [hexOverlapCount_def, hexShifts0_one_eq]; decide
  have hc3 : hexOverlapCount 1 3 = 1 := by
    rw [hexOverlapCount_def, hexShifts0_one_eq]; decide
  have hc4 : hexOverlapCount 1 4 = 2 := by
    rw [hexOverlapCount_def, hexShifts0_one_eq]; decide
  have hc5 : hexOverlapCount 1 5 = 1 := by
    rw [hexOverlapCount_def, hexShifts0_one_eq]; decide
  rcases s with ⟨v, hv⟩
  match v, hv with
  | 0, _ => rw [show (⟨0, _⟩ : Fin 6) = 0 from rfl, hex3OverlapCount_zero, hc0]; norm_num
  | 1, _ => rw [show (⟨1, _⟩ : Fin 6) = 1 from rfl, hex3OverlapCount_one, hc1]; norm_num
  | 2, _ => rw [show (⟨2, _⟩ : Fin 6) = 2 from rfl, hex3OverlapCount_two, hc2]; norm_num
  | 3, _ => rw [show (⟨3, _⟩ : Fin 6) = 3 from rfl, hex3OverlapCount_three, hc3]; norm_num
  | 4, _ => rw [show (⟨4, _⟩ : Fin 6) = 4 from rfl, hex3OverlapCount_four, hc4]; norm_num
  | 5, _ => rw [show (⟨5, _⟩ : Fin 6) = 5 from rfl, hex3OverlapCount_five, hc5]; norm_num

theorem hex3CirculantEigenvalues_eq_hexCirculantEigenvalues (k : Fin 6) :
    hex3CirculantEigenvalues k = hexCirculantEigenvalues 1 k := by
  fin_cases k <;>
    simp only [hex3CirculantEigenvalues_def, hexCirculantEigenvalues_def] <;>
    norm_num

theorem fourierMatrixHex3_zero (s' s : Fin 6) :
    fourierMatrixHex3 (0, 0) s' s = (1 / 9 : ℂ) * hex3OverlapCount (s' - s) := by
  rw [fourierMatrixHex3_eq_fourierMatrixHex, fourierMatrixHex_zero,
    hex3OverlapCount_eq_hexOverlapCount]
  norm_num

theorem fourierMatrixHex3_zero_eigenvalues (k : Fin 6) :
    (fourierMatrixHex3 (0, 0)).mulVec (fun s ↦ hex3FourierBasis k s) =
      fun s' ↦ hex3CirculantEigenvalues k * hex3FourierBasis k s' := by
  rw [fourierMatrixHex3_eq_fourierMatrixHex, hex3CirculantEigenvalues_eq_hexCirculantEigenvalues]
  exact (fourierMatrixHex_zero_eigenvalues 1 k).1

theorem fourierMatrixHex3_zero_mulVec_one :
    (fourierMatrixHex3 (0, 0)).mulVec (fun _ ↦ (1 : ℂ)) = fun _ ↦ (1 : ℂ) := by
  rw [fourierMatrixHex3_eq_fourierMatrixHex]
  exact fourierMatrixHex_zero_mulVec_one 1

theorem hex3FourierMatrix_conj_zero :
    hex3FourierMatrix * fourierMatrixHex3 (0, 0) * hex3FourierMatrixᴴ =
      Matrix.diagonal hex3CirculantEigenvalues := by
  rw [fourierMatrixHex3_eq_fourierMatrixHex, hexFourierMatrix_conj_zero 1]
  congr 1
  ext k
  exact (hex3CirculantEigenvalues_eq_hexCirculantEigenvalues k).symm

theorem fourierMatrixHex3_uniform_taylor :
    ∃ C > 0, ∀ lam : ℝ × ℝ, ‖lam‖ ≤ 1 →
      ‖((1 / 6 : ℂ) * ∑ s : Fin 6, ∑ s' : Fin 6, fourierMatrixHex3 lam s' s) -
        (1 - 4 * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2))‖ ≤ C * ‖lam‖ ^ 4 := by
  obtain ⟨C, hC, hbd⟩ := fourierMatrixHex_uniform_taylor 1
  refine ⟨C, hC, fun lam hlam ↦ ?_⟩
  have h1 := hbd lam hlam
  have hcoeff :
      ((5 * (2 * ((1 : ℕ) : ℂ) + 1) ^ 4 + 3 * (2 * ((1 : ℕ) : ℂ) + 1) ^ 2 +
        8 * (2 * ((1 : ℕ) : ℂ) + 1) *
          ((if (2 * 1 + 1) % 3 = 2 then (1 : ℂ) else 0) -
           (if (2 * 1 + 1) % 3 = 1 then (1 : ℂ) else 0))) /
        (12 * (2 * ((1 : ℕ) : ℂ) + 1) ^ 2)) = (4 : ℂ) := by
    norm_num
  rw [hcoeff] at h1
  simpa only [fourierMatrixHex3_eq_fourierMatrixHex] using h1

theorem tendsto_fourier_hex3_rescaled (lam : ℝ × ℝ) (ρ₀ : Fin 6 → ℂ) :
    Tendsto (fun n : ℕ ↦ ∑ s' : Fin 6,
      ((fourierMatrixHex3 (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) ^ n) *ᵥ ρ₀) s')
      atTop (nhds (Complex.exp (-(2 : ℂ) *
        ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)) * ∑ s : Fin 6, ρ₀ s)) := by
  have h := tendsto_fourier_hex_rescaled 1 le_rfl lam ρ₀
  simp only [fourierMatrixHex3_eq_fourierMatrixHex, hexEffDiffCoeff_one] at h ⊢
  exact h

theorem inverseFourier_gaussian2D_hex3 (n : ℕ) (hn : 1 ≤ n) (x : ℝ × ℝ) :
    (1 / (4 * Real.pi ^ 2 : ℂ)) * ∫ lam1 : ℝ, ∫ lam2 : ℝ,
      Complex.exp (-Complex.I * ((lam1 : ℂ) * x.1 + (lam2 : ℂ) * x.2)) *
        Complex.exp (-(n : ℂ) * (2 : ℂ) * ((lam1 : ℂ) ^ 2 + (lam2 : ℂ) ^ 2)) =
    (((1 / (8 * Real.pi * (n : ℝ))) *
      Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (8 * (n : ℝ))) : ℝ) : ℂ) := by
  have h := inverseFourier_gaussian2D_hex 1 n le_rfl hn x
  rw [hexEffDiffCoeff_one] at h
  push_cast at h ⊢
  rw [h]
  congr 1
  · ring
  · congr 1; ring

/-! ### 2. Measurability, Null Boundaries, and Volume of Hexagon Sector Tiles -/

private lemma hexShiftMap_measurePreserving :
    Measure.map (fun x : ℝ × ℝ ↦ (x.1 - 1, x.2)) volume = volume := by
  have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  change Measure.map (Prod.map (fun t ↦ t + (-1 : ℝ)) id) volume = volume
  rw [hprod, ← Measure.map_prod_map (volume : Measure ℝ) (volume : Measure ℝ)
    (measurable_add_const (-1 : ℝ)) measurable_id,
    map_add_right_eq_self, Measure.map_id]

private lemma hexInterior_eq_preimage_triInterior (idx : (ℤ × ℤ) × Fin 6) :
    hexInterior idx = (fun x : ℝ × ℝ ↦ (x.1 - 1, x.2)) ⁻¹' triInterior (hexToTriIndex idx) := by
  ext x
  rw [hexInterior_def, Set.mem_preimage]
  rcases hidx : hexToTriIndex idx with ⟨k, p, q⟩
  cases k <;> simp only [mem_triInterior_up, mem_triInterior_down] <;> rfl

private lemma hexTile_eq_preimage_triTile (idx : (ℤ × ℤ) × Fin 6) :
    hexTile idx = (fun x : ℝ × ℝ ↦ (x.1 - 1, x.2)) ⁻¹' triTile (hexToTriIndex idx) := by
  ext x
  rw [hexTile_def, Set.mem_preimage]
  rfl

theorem measurableSet_hexInterior (idx : (ℤ × ℤ) × Fin 6) : MeasurableSet (hexInterior idx) := by
  rw [hexInterior_eq_preimage_triInterior]
  exact ((measurable_fst.sub measurable_const).prodMk measurable_snd)
    (measurableSet_triInterior (hexToTriIndex idx))

theorem measurableSet_hexTile (idx : (ℤ × ℤ) × Fin 6) : MeasurableSet (hexTile idx) := by
  rw [hexTile_eq_preimage_triTile]
  exact ((measurable_fst.sub measurable_const).prodMk measurable_snd)
    (measurableSet_triTile (hexToTriIndex idx))

theorem hexInterior_subset_hexTile (idx : (ℤ × ℤ) × Fin 6) :
    hexInterior idx ⊆ hexTile idx := by
  intro x hx
  rw [hexInterior_eq_preimage_triInterior, Set.mem_preimage] at hx
  rw [hexTile_eq_preimage_triTile, Set.mem_preimage]
  exact triInterior_subset_triTile (hexToTriIndex idx) hx

theorem volume_hexTile_diff_hexInterior (idx : (ℤ × ℤ) × Fin 6) :
    volume (hexTile idx \ hexInterior idx) = 0 := by
  have hm : Measurable (fun x : ℝ × ℝ ↦ (x.1 - 1, x.2)) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  have hdiff : hexTile idx \ hexInterior idx =
      (fun x : ℝ × ℝ ↦ (x.1 - 1, x.2)) ⁻¹'
        (triTile (hexToTriIndex idx) \ triInterior (hexToTriIndex idx)) := by
    rw [hexTile_eq_preimage_triTile, hexInterior_eq_preimage_triInterior, Set.preimage_sdiff]
  rw [hdiff, ← Measure.map_apply hm
    ((measurableSet_triTile _).diff (measurableSet_triInterior _)),
    hexShiftMap_measurePreserving, volume_triTile_diff_triInterior]

theorem volume_hexTile (idx : (ℤ × ℤ) × Fin 6) :
    volume (hexTile idx) = ENNReal.ofReal triHeight := by
  have hm : Measurable (fun x : ℝ × ℝ ↦ (x.1 - 1, x.2)) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  rw [hexTile_eq_preimage_triTile,
    ← Measure.map_apply hm (measurableSet_triTile _),
    hexShiftMap_measurePreserving, volume_triTile]

theorem measurable_locateHex :
    @Measurable (ℝ × ℝ) ((ℤ × ℤ) × Fin 6) _ ⊤ locateHex := by
  classical
  intro s _
  have hpre : locateHex ⁻¹' s =
      ⋃ idx : (ℤ × ℤ) × Fin 6, if idx ∈ s then hexTile idx else ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hx
      exact ⟨locateHex x, by simp [hx, mem_hexTile_locateHex x]⟩
    · rintro ⟨idx, hx⟩
      split_ifs at hx with hidx
      · rwa [← eq_locateHex_of_mem_hexTile hx]
      · simp at hx
  rw [hpre]
  refine MeasurableSet.iUnion fun idx ↦ ?_
  split_ifs
  · exact measurableSet_hexTile idx
  · exact MeasurableSet.empty

@[fun_prop]
theorem measurable_hexMap (Λ : ℝ) : Measurable (hexMap Λ) := by
  classical
  have hc : Measurable hexTileCenter := by
    intro s _
    have hpre : hexTileCenter ⁻¹' s =
        ⋃ idx : (ℤ × ℤ) × Fin 6,
          if hexCenter idx.1.1 idx.1.2 ∈ s then hexTile idx else ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, hexTileCenter_def]
      constructor
      · intro hx
        exact ⟨locateHex x, by simp [hx, mem_hexTile_locateHex x]⟩
      · rintro ⟨idx, hx⟩
        split_ifs at hx with hidx
        · rwa [← eq_locateHex_of_mem_hexTile hx]
        · simp at hx
    rw [hpre]
    refine MeasurableSet.iUnion fun idx ↦ ?_
    split_ifs
    · exact measurableSet_hexTile idx
    · exact MeasurableSet.empty
  have hmap : hexMap Λ = fun x ↦
      ((hexTileCenter x).1 + Λ * (x.1 - (hexTileCenter x).1),
       (hexTileCenter x).2 + Λ * (x.2 - (hexTileCenter x).2)) := by
    ext x <;> rw [hexMap_def, dilateFrom_def]
  rw [hmap]
  exact ((measurable_fst.comp hc).add
      (measurable_const.mul (measurable_fst.sub (measurable_fst.comp hc)))).prodMk
    ((measurable_snd.comp hc).add
      (measurable_const.mul (measurable_snd.sub (measurable_snd.comp hc))))

/-! ### 3. Spatial Perron–Frobenius Operator and Measure Pushforward under `hexMap` -/

/-- Source sector index `idx : (ℤ × ℤ) × Fin 6` whose expansion by `Λ = 2m + 1` covers target
sector `idx'` via transition shift `(s, item)` with `item ∈ hexShifts m s` and `item.2 = idx'.2`. -/
def hexPreimageIndex (idx' : (ℤ × ℤ) × Fin 6) (s : Fin 6)
    (item : (ℤ × ℤ) × Fin 6) : (ℤ × ℤ) × Fin 6 :=
  (uvToPQ ((pqToUV idx'.1.1 idx'.1.2).1 - (pqToUV item.1.1 item.1.2).1)
          ((pqToUV idx'.1.1 idx'.1.2).2 - (pqToUV item.1.1 item.1.2).2), s)

theorem hexPreimageIndex_spec (idx' : (ℤ × ℤ) × Fin 6) (s : Fin 6) (item : (ℤ × ℤ) × Fin 6) :
    (hexPreimageIndex idx' s item).2 = s ∧
    pqToUV (hexPreimageIndex idx' s item).1.1 (hexPreimageIndex idx' s item).1.2 =
      ((pqToUV idx'.1.1 idx'.1.2).1 - (pqToUV item.1.1 item.1.2).1,
       (pqToUV idx'.1.1 idx'.1.2).2 - (pqToUV item.1.1 item.1.2).2) := by
  refine ⟨rfl, pqToUV_uvToPQ ?_⟩
  have h1 := pqToUV_sub_mod_three idx'.1.1 idx'.1.2
  have h2 := pqToUV_sub_mod_three item.1.1 item.1.2
  omega

private lemma measurable_dilateHex (c : ℝ × ℝ) (Λ : ℝ) : Measurable (dilateFrom c Λ) := by
  have hfun : dilateFrom c Λ = fun x ↦ (c.1 + Λ * (x.1 - c.1), c.2 + Λ * (x.2 - c.2)) := by
    ext x <;> rw [dilateFrom_def]
  rw [hfun]
  exact (measurable_const.add (measurable_const.mul (measurable_fst.sub measurable_const))).prodMk
    (measurable_const.add (measurable_const.mul (measurable_snd.sub measurable_const)))

private lemma volume_map_dilateHex (m : ℕ) (c : ℝ × ℝ) :
    Measure.map (dilateFrom c (2 * (m : ℝ) + 1)) volume =
      ENNReal.ofReal (1 / (2 * (m : ℝ) + 1) ^ 2) • volume := by
  have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hL_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have haff : ∀ c₀ : ℝ,
      Measure.map (fun t : ℝ ↦ c₀ + (2 * (m : ℝ) + 1) * (t - c₀)) volume =
        ENNReal.ofReal (1 / (2 * (m : ℝ) + 1)) • volume := fun c₀ ↦ by
    let L : ℝ := 2 * (m : ℝ) + 1
    have hfun : (fun t : ℝ ↦ c₀ + L * (t - c₀)) =
        (fun u : ℝ ↦ u + (1 - L) * c₀) ∘ (fun t : ℝ ↦ L * t) := by
      ext t; dsimp; ring
    have hmm : Measure.map ((fun u : ℝ ↦ u + (1 - L) * c₀) ∘ (fun t : ℝ ↦ L * t))
          (volume : Measure ℝ) =
        Measure.map (fun u : ℝ ↦ u + (1 - L) * c₀)
          (Measure.map (fun t : ℝ ↦ L * t) (volume : Measure ℝ)) :=
      (Measure.map_map (measurable_add_const ((1 - L) * c₀)) (measurable_const_mul L)).symm
    rw [hfun, hmm, Real.map_volume_mul_left hL_pos.ne', Measure.map_smul,
      map_add_right_eq_self]
    · congr 1; simp [abs_of_pos hL_pos, one_div]
    · exact (measurable_add_const ((1 - L) * c₀)).aemeasurable
  have hpmap : dilateFrom c (2 * (m : ℝ) + 1) =
      Prod.map (fun t : ℝ ↦ c.1 + (2 * (m : ℝ) + 1) * (t - c.1))
        (fun t : ℝ ↦ c.2 + (2 * (m : ℝ) + 1) * (t - c.2)) := by
    ext x <;> rw [dilateFrom_def] <;> rfl
  have hm1 : Measurable (fun t : ℝ ↦ c.1 + (2 * (m : ℝ) + 1) * (t - c.1)) :=
    measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const))
  have hm2 : Measurable (fun t : ℝ ↦ c.2 + (2 * (m : ℝ) + 1) * (t - c.2)) :=
    measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const))
  rw [hpmap, hprod, ← Measure.map_prod_map (volume : Measure ℝ) (volume : Measure ℝ) hm1 hm2,
    haff _, haff _, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hL_pos.ne']

private lemma volume_preimage_hexMap_null (m : ℕ) {B : Set (ℝ × ℝ)}
    (hB : MeasurableSet B) (hvol : volume B = 0) :
    volume (hexMap (2 * (m : ℝ) + 1) ⁻¹' B) = 0 := by
  have hsub : hexMap (2 * (m : ℝ) + 1) ⁻¹' B ⊆
      ⋃ pq : ℤ × ℤ, dilateFrom (hexCenter pq.1 pq.2) (2 * (m : ℝ) + 1) ⁻¹' B := by
    intro x hx
    rw [Set.mem_preimage, hexMap_def, hexTileCenter_def] at hx
    exact Set.mem_iUnion.mpr ⟨(locateHex x).1, hx⟩
  refine measure_mono_null hsub (measure_iUnion_null fun pq ↦ ?_)
  have hmeas := measurable_dilateHex (hexCenter pq.1 pq.2) (2 * (m : ℝ) + 1)
  rw [← Measure.map_apply hmeas hB, volume_map_dilateHex, smul_apply, hvol, smul_zero]

/-- Exact `(2m + 1)^2`-branch discrete Perron–Frobenius cell step induced on sector-level weights
`α : (ℤ × ℤ) × Fin 6 → ℝ` under `hexMap (2 * m + 1)`. -/
def hexCellStep (m : ℕ) (α : (ℤ × ℤ) × Fin 6 → ℝ) (idx' : (ℤ × ℤ) × Fin 6) : ℝ :=
  (1 / ((2 * (m : ℝ) + 1) ^ 2)) * ∑ s : Fin 6,
    ((hexShifts m s).map fun item ↦
      if item.2 = idx'.2 then α (hexPreimageIndex idx' s item) else 0).sum

theorem hexCellStep_def (m : ℕ) (α : (ℤ × ℤ) × Fin 6 → ℝ) (idx' : (ℤ × ℤ) × Fin 6) :
    hexCellStep m α idx' = (1 / ((2 * (m : ℝ) + 1) ^ 2)) * ∑ s : Fin 6,
      ((hexShifts m s).map fun item ↦
        if item.2 = idx'.2 then α (hexPreimageIndex idx' s item) else 0).sum := by
  dsimp [hexCellStep]

/-- Scalar piecewise-constant hexagon-sector density `x ↦ α (locateHex x)`. -/
noncomputable def hexScalarDensity (α : (ℤ × ℤ) × Fin 6 → ℝ) (x : ℝ × ℝ) : ℝ :=
  α (locateHex x)

theorem hexScalarDensity_def (α : (ℤ × ℤ) × Fin 6 → ℝ) (x : ℝ × ℝ) :
    hexScalarDensity α x = α (locateHex x) := by
  dsimp [hexScalarDensity]

theorem measurable_hexScalarDensity (α : (ℤ × ℤ) × Fin 6 → ℝ) :
    Measurable (hexScalarDensity α) := by
  classical
  intro s _
  have hpre : hexScalarDensity α ⁻¹' s =
      ⋃ idx : (ℤ × ℤ) × Fin 6,
        if α idx ∈ s then hexTile idx else ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, hexScalarDensity_def]
    constructor
    · intro hx
      exact ⟨locateHex x, by simp [hx, mem_hexTile_locateHex x]⟩
    · rintro ⟨idx, hx⟩
      split_ifs at hx with hidx
      · rwa [← eq_locateHex_of_mem_hexTile hx]
      · simp at hx
  rw [hpre]
  refine MeasurableSet.iUnion fun idx ↦ ?_
  split_ifs
  · exact measurableSet_hexTile idx
  · exact MeasurableSet.empty

private lemma preimage_hexInterior_decomp_ae (m : ℕ) (idx' : (ℤ × ℤ) × Fin 6)
    {t : Set (ℝ × ℝ)} (ht : t ⊆ hexInterior idx') :
    let branches : Finset ((ℤ × ℤ) × Fin 6) := Finset.univ.biUnion fun s : Fin 6 ↦
      ((hexShifts m s).filterMap fun item ↦
        if item.2 = idx'.2 then some (hexPreimageIndex idx' s item) else none).toFinset
    (∀ idx ∈ branches,
      dilateFrom (hexCenter idx.1.1 idx.1.2) (2 * (m : ℝ) + 1) ⁻¹' t ⊆ hexInterior idx) ∧
    (hexMap (2 * (m : ℝ) + 1) ⁻¹' t) \
        (⋃ idx ∈ branches,
          dilateFrom (hexCenter idx.1.1 idx.1.2) (2 * (m : ℝ) + 1) ⁻¹' t) ⊆
      ⋃ idx : (ℤ × ℤ) × Fin 6, hexTile idx \ hexInterior idx := by
  intro branches
  have hL : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hL_ne : (2 * (m : ℝ) + 1) ≠ 0 := hL.ne'
  have hbr_iff : ∀ idx : (ℤ × ℤ) × Fin 6, ∀ y ∈ hexInterior idx',
      idx ∈ branches ↔ hexSectorPreimage idx (2 * (m : ℝ) + 1) y ∈ hexInterior idx := by
    intro idx y hy
    rw [hexPreimage_mem_hexInterior_iff_shifts m idx idx' hy]
    simp only [branches, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
    constructor
    · rintro ⟨s, item, hmem, hs_eq, rfl⟩
      obtain ⟨_, huv⟩ := hexPreimageIndex_spec idx' s item
      refine ⟨item, hmem, hs_eq, ?_, ?_⟩
      · have h1 := congrArg Prod.fst huv; dsimp only at h1; omega
      · have h2 := congrArg Prod.snd huv; dsimp only at h2; omega
    · rintro ⟨item, hmem, hs_eq, hu, hv⟩
      refine ⟨idx.2, item, hmem, hs_eq, ?_⟩
      have huv : ((pqToUV idx'.1.1 idx'.1.2).1 - (pqToUV item.1.1 item.1.2).1,
          (pqToUV idx'.1.1 idx'.1.2).2 - (pqToUV item.1.1 item.1.2).2) =
          pqToUV idx.1.1 idx.1.2 := Prod.ext (by omega) (by omega)
      have hpq1 : uvToPQ ((pqToUV idx'.1.1 idx'.1.2).1 - (pqToUV item.1.1 item.1.2).1)
          ((pqToUV idx'.1.1 idx'.1.2).2 - (pqToUV item.1.1 item.1.2).2) = idx.1 := by
        have ha := congrArg (fun uv ↦ uvToPQ uv.1 uv.2) huv
        dsimp only at ha
        rwa [uvToPQ_pqToUV] at ha
      exact Prod.ext hpq1 rfl
  refine ⟨fun idx hidx x hxt ↦ ?_, fun x ⟨hx_map, hx_not⟩ ↦ ?_⟩
  · have hy : dilateFrom (hexCenter idx.1.1 idx.1.2) (2 * (m : ℝ) + 1) x ∈ hexInterior idx' :=
      ht hxt
    have hx_pre : hexSectorPreimage idx (2 * (m : ℝ) + 1)
        (dilateFrom (hexCenter idx.1.1 idx.1.2) (2 * (m : ℝ) + 1) x) = x := by
      ext <;> [ (rw [hexSectorPreimage_def, dilateFrom_def]; dsimp; field_simp [hL_ne]; ring);
                (rw [hexSectorPreimage_def, dilateFrom_def]; dsimp; field_simp [hL_ne]; ring) ]
    rw [← hx_pre]
    exact (hbr_iff idx _ hy).mp hidx
  · rw [Set.mem_preimage] at hx_map
    have hy : hexMap (2 * (m : ℝ) + 1) x ∈ hexInterior idx' := ht hx_map
    have hx_tile : x ∈ hexTile (locateHex x) := mem_hexTile_locateHex x
    have hmap_x : dilateFrom (hexCenter (locateHex x).1.1 (locateHex x).1.2)
        (2 * (m : ℝ) + 1) x ∈ hexInterior idx' := by
      rwa [← hexMap_eq_on_hexTile _ (locateHex x) hx_tile]
    have hx_pre : hexSectorPreimage (locateHex x) (2 * (m : ℝ) + 1)
        (dilateFrom (hexCenter (locateHex x).1.1 (locateHex x).1.2)
          (2 * (m : ℝ) + 1) x) = x := by
      ext <;> [ (rw [hexSectorPreimage_def, dilateFrom_def]; dsimp; field_simp [hL_ne]; ring);
                (rw [hexSectorPreimage_def, dilateFrom_def]; dsimp; field_simp [hL_ne]; ring) ]
    refine Set.mem_iUnion.mpr ⟨locateHex x, hx_tile, fun hx_int ↦ hx_not ?_⟩
    have hmem : locateHex x ∈ branches := (hbr_iff (locateHex x) _ hmap_x).mpr (by rwa [hx_pre])
    refine Set.mem_iUnion.mpr ⟨locateHex x, Set.mem_iUnion.mpr ⟨hmem, ?_⟩⟩
    rw [Set.mem_preimage, ← hexMap_eq_on_hexTile _ (locateHex x) hx_tile]
    exact hx_map

private lemma branches_preimage_eq (m : ℕ) (idx' : (ℤ × ℤ) × Fin 6)
    {t : Set (ℝ × ℝ)} (ht : t ⊆ hexInterior idx') :
    let branches : Finset ((ℤ × ℤ) × Fin 6) := Finset.univ.biUnion fun s : Fin 6 ↦
      ((hexShifts m s).filterMap fun item ↦
        if item.2 = idx'.2 then some (hexPreimageIndex idx' s item) else none).toFinset
    (⋃ idx ∈ branches,
      dilateFrom (hexCenter idx.1.1 idx.1.2) (2 * (m : ℝ) + 1) ⁻¹' t) ⊆
      hexMap (2 * (m : ℝ) + 1) ⁻¹' t := by
  intro branches x hx
  simp only [Set.mem_iUnion, Set.mem_preimage] at hx ⊢
  rcases hx with ⟨idx, hidx, hxt⟩
  have hsub := (preimage_hexInterior_decomp_ae m idx' ht).1 idx hidx
  have hx_tile : x ∈ hexTile idx := hexInterior_subset_hexTile idx (hsub hxt)
  rwa [hexMap_eq_on_hexTile _ idx hx_tile]

private lemma lintegral_hexMap_preimage_interior (m : ℕ) {α : (ℤ × ℤ) × Fin 6 → ℝ}
    (hα_nonneg : ∀ idx, 0 ≤ α idx) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (idx' : (ℤ × ℤ) × Fin 6) :
    (∫⁻ x in hexMap (2 * (m : ℝ) + 1) ⁻¹' (s ∩ hexInterior idx'),
        ENNReal.ofReal (hexScalarDensity α x) ∂volume) =
      ENNReal.ofReal (hexCellStep m α idx') * volume (s ∩ hexInterior idx') := by
  have ht_sub : s ∩ hexInterior idx' ⊆ hexInterior idx' := Set.inter_subset_right
  have ht_meas : MeasurableSet (s ∩ hexInterior idx') := hs.inter (measurableSet_hexInterior idx')
  let finList : Fin 6 → List ((ℤ × ℤ) × Fin 6) := fun sh ↦
    (hexShifts m sh).filterMap fun item ↦
      if item.2 = idx'.2 then some (hexPreimageIndex idx' sh item) else none
  let branches : Finset ((ℤ × ℤ) × Fin 6) :=
    Finset.univ.biUnion fun sh : Fin 6 ↦ (finList sh).toFinset
  have hdecomp := preimage_hexInterior_decomp_ae m idx' ht_sub
  have hsub_branches := branches_preimage_eq m idx' ht_sub
  let U_br : Set (ℝ × ℝ) :=
    ⋃ idx ∈ branches, dilateFrom (hexCenter idx.1.1 idx.1.2) (2 * (m : ℝ) + 1) ⁻¹'
      (s ∩ hexInterior idx')
  have hbr_meas : ∀ idx : (ℤ × ℤ) × Fin 6,
      MeasurableSet (dilateFrom (hexCenter idx.1.1 idx.1.2) (2 * (m : ℝ) + 1) ⁻¹'
        (s ∩ hexInterior idx')) := fun idx ↦
    (measurable_dilateHex (hexCenter idx.1.1 idx.1.2) (2 * (m : ℝ) + 1)) ht_meas
  have hU_meas : MeasurableSet U_br :=
    Finset.measurableSet_biUnion branches fun idx _ ↦ hbr_meas idx
  have hnull_diff : volume ((hexMap (2 * (m : ℝ) + 1) ⁻¹' (s ∩ hexInterior idx')) \ U_br) = 0 :=
    measure_mono_null hdecomp.2
      (measure_iUnion_null fun idx ↦ volume_hexTile_diff_hexInterior idx)
  have hpre_split : hexMap (2 * (m : ℝ) + 1) ⁻¹' (s ∩ hexInterior idx') =
      U_br ∪ ((hexMap (2 * (m : ℝ) + 1) ⁻¹' (s ∩ hexInterior idx')) \ U_br) := by
    ext x; constructor
    · intro hx; by_cases hu : x ∈ U_br
      · exact Or.inl hu
      · exact Or.inr ⟨hx, hu⟩
    · rintro (hu | hx)
      · exact hsub_branches hu
      · exact hx.1
  have hpre_disj : Disjoint U_br
      ((hexMap (2 * (m : ℝ) + 1) ⁻¹' (s ∩ hexInterior idx')) \ U_br) :=
    disjoint_sdiff_self_right
  have hm_pre : MeasurableSet ((hexMap (2 * (m : ℝ) + 1) ⁻¹' (s ∩ hexInterior idx')) \ U_br) :=
    ((measurable_hexMap (2 * (m : ℝ) + 1)) ht_meas).diff hU_meas
  rw [hpre_split, lintegral_union (hAB := hpre_disj) (hB := hm_pre),
    setLIntegral_measure_zero _ _ hnull_diff, add_zero]
  have hdisj_br : Set.PairwiseDisjoint (branches : Set ((ℤ × ℤ) × Fin 6))
      (fun idx ↦ dilateFrom (hexCenter idx.1.1 idx.1.2) (2 * (m : ℝ) + 1) ⁻¹'
        (s ∩ hexInterior idx')) := by
    intro idx₁ h₁ idx₂ h₂ hne
    exact (hexTile_pairwiseDisjoint hne).mono
      ((hdecomp.1 idx₁ h₁).trans (hexInterior_subset_hexTile idx₁))
      ((hdecomp.1 idx₂ h₂).trans (hexInterior_subset_hexTile idx₂))
  rw [show U_br = ⋃ idx ∈ branches, dilateFrom (hexCenter idx.1.1 idx.1.2) (2 * (m : ℝ) + 1) ⁻¹'
      (s ∩ hexInterior idx') from rfl,
    lintegral_biUnion_finset (hd := hdisj_br) (hm := fun idx _ ↦ hbr_meas idx)]
  have hbranch_int : ∀ idx ∈ branches,
      (∫⁻ x in dilateFrom (hexCenter idx.1.1 idx.1.2) (2 * (m : ℝ) + 1) ⁻¹'
          (s ∩ hexInterior idx'),
          ENNReal.ofReal (hexScalarDensity α x) ∂volume) =
        ENNReal.ofReal (α idx) *
          (ENNReal.ofReal (1 / (2 * (m : ℝ) + 1) ^ 2) * volume (s ∩ hexInterior idx')) := by
    intro idx hidx
    have hsub := (hdecomp.1 idx hidx).trans (hexInterior_subset_hexTile idx)
    have hcongr : Set.EqOn
        (fun x ↦ ENNReal.ofReal (hexScalarDensity α x))
        (fun _ ↦ ENNReal.ofReal (α idx))
        (dilateFrom (hexCenter idx.1.1 idx.1.2) (2 * (m : ℝ) + 1) ⁻¹'
          (s ∩ hexInterior idx')) := by
      intro x hx
      dsimp only
      rw [hexScalarDensity_def, ← eq_locateHex_of_mem_hexTile (hsub hx)]
    rw [setLIntegral_congr_fun (hbr_meas idx) hcongr, setLIntegral_const,
      ← Measure.map_apply (measurable_dilateHex (hexCenter idx.1.1 idx.1.2)
        (2 * (m : ℝ) + 1)) ht_meas,
      volume_map_dilateHex m _, smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl hbranch_int, ← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hα_nonneg _),
    ← mul_assoc,
    mul_comm (ENNReal.ofReal (∑ idx ∈ branches, α idx))
      (ENNReal.ofReal (1 / (2 * (m : ℝ) + 1) ^ 2)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hdisj_sh : Pairwise (fun s₁ s₂ : Fin 6 ↦
      Disjoint (finList s₁).toFinset (finList s₂).toFinset) := by
    intro s₁ s₂ hne; rw [Finset.disjoint_left]; intro idx h1 h2
    simp only [finList, List.mem_toFinset, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq] at h1 h2
    rcases h1 with ⟨_, _, _, rfl⟩; rcases h2 with ⟨_, _, _, hs⟩
    exact hne (congrArg Prod.snd hs).symm
  have hphi_inj : ∀ sh : Fin 6, ∀ a ∈ (hexShifts m sh).filter (fun it ↦ it.2 = idx'.2),
      ∀ b ∈ (hexShifts m sh).filter (fun it ↦ it.2 = idx'.2),
      hexPreimageIndex idx' sh a = hexPreimageIndex idx' sh b → a = b := by
    intro sh a ha b hb heq
    rw [List.mem_filter, decide_eq_true_eq] at ha hb
    have h1 := congrArg (fun idx ↦ pqToUV idx.1.1 idx.1.2) heq
    rw [(hexPreimageIndex_spec idx' sh a).2, (hexPreimageIndex_spec idx' sh b).2] at h1
    have h1a := congrArg Prod.fst h1; have h1b := congrArg Prod.snd h1
    dsimp only at h1a h1b
    have huv : pqToUV a.1.1 a.1.2 = pqToUV b.1.1 b.1.2 := by ext <;> omega
    have hpq := congrArg (fun uv ↦ uvToPQ uv.1 uv.2) huv
    rw [uvToPQ_pqToUV, uvToPQ_pqToUV] at hpq
    exact Prod.ext hpq (ha.2.trans hb.2.symm)
  rw [hexCellStep_def]
  congr 1
  rw [show branches = Finset.univ.biUnion (fun sh : Fin 6 ↦ (finList sh).toFinset) from rfl,
    Finset.sum_biUnion (fun s₁ _ s₂ _ hne ↦ hdisj_sh hne)]
  refine Finset.sum_congr rfl fun sh _ ↦ ?_
  have hnodup : (finList sh).Nodup := by
    have hfilt : ((hexShifts m sh).filter (fun it ↦ it.2 = idx'.2)).Nodup :=
      (hexShifts_nodup m sh).filter _
    have hmap : finList sh =
        ((hexShifts m sh).filter (fun it ↦ it.2 = idx'.2)).map (hexPreimageIndex idx' sh) := by
      have hfm : ∀ l : List ((ℤ × ℤ) × Fin 6),
          (l.filterMap fun item ↦
            if item.2 = idx'.2 then some (hexPreimageIndex idx' sh item) else none) =
            (l.filter (fun it ↦ it.2 == idx'.2)).map (hexPreimageIndex idx' sh) := fun l ↦ by
        induction l with
        | nil => simp
        | cons a t ih =>
          by_cases ha : a.2 = idx'.2
          · simp [ha, ih]
          · simp [ha, ih]
      exact hfm (hexShifts m sh)
    rw [hmap]; exact List.Nodup.map_on (fun a ha b hb h ↦ hphi_inj sh a ha b hb h) hfilt
  rw [List.sum_toFinset _ hnodup]
  have hstep : ∀ l : List ((ℤ × ℤ) × Fin 6),
      ((l.filterMap fun item ↦
        if item.2 = idx'.2 then some (hexPreimageIndex idx' sh item) else none).map α).sum =
      (l.map fun item ↦
        if item.2 = idx'.2 then α (hexPreimageIndex idx' sh item) else 0).sum := fun l ↦ by
    induction l with
    | nil => simp
    | cons a t ih =>
      by_cases ha : a.2 = idx'.2
      · simp [ha, ih]
      · simp [ha, ih]
  exact hstep (hexShifts m sh)

theorem perronFrobeniusHex_hexScalarDensity_on_hexInterior (m : ℕ)
    (α : (ℤ × ℤ) × Fin 6 → ℝ) (idx' : (ℤ × ℤ) × Fin 6)
    {y : ℝ × ℝ} (hy : y ∈ hexInterior idx') :
    perronFrobeniusHex (2 * (m : ℝ) + 1) (hexScalarDensity α) y = hexCellStep m α idx' := by
  classical
  let finList : Fin 6 → List ((ℤ × ℤ) × Fin 6) := fun sh ↦
    (hexShifts m sh).filterMap fun item ↦
      if item.2 = idx'.2 then some (hexPreimageIndex idx' sh item) else none
  let S : Finset ((ℤ × ℤ) × Fin 6) := Finset.univ.biUnion fun sh : Fin 6 ↦ (finList sh).toFinset
  have hS_iff : ∀ idx : (ℤ × ℤ) × Fin 6,
      idx ∈ S ↔ hexSectorPreimage idx (2 * (m : ℝ) + 1) y ∈ hexInterior idx := by
    intro idx
    rw [hexPreimage_mem_hexInterior_iff_shifts m idx idx' hy]
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset, finList,
      List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
    constructor
    · rintro ⟨sh, item, hmem, hs_eq, rfl⟩
      obtain ⟨_, huv⟩ := hexPreimageIndex_spec idx' sh item
      refine ⟨item, hmem, hs_eq, ?_, ?_⟩
      · have h1 := congrArg Prod.fst huv; dsimp only at h1; omega
      · have h2 := congrArg Prod.snd huv; dsimp only at h2; omega
    · rintro ⟨item, hmem, hs_eq, hu, hv⟩
      refine ⟨idx.2, item, hmem, hs_eq, ?_⟩
      have huv : ((pqToUV idx'.1.1 idx'.1.2).1 - (pqToUV item.1.1 item.1.2).1,
          (pqToUV idx'.1.1 idx'.1.2).2 - (pqToUV item.1.1 item.1.2).2) =
          pqToUV idx.1.1 idx.1.2 := Prod.ext (by omega) (by omega)
      have hpq1 : uvToPQ ((pqToUV idx'.1.1 idx'.1.2).1 - (pqToUV item.1.1 item.1.2).1)
          ((pqToUV idx'.1.1 idx'.1.2).2 - (pqToUV item.1.1 item.1.2).2) = idx.1 := by
        have ha := congrArg (fun uv ↦ uvToPQ uv.1 uv.2) huv
        dsimp only at ha
        rwa [uvToPQ_pqToUV] at ha
      exact Prod.ext hpq1 rfl
  rw [perronFrobeniusHex_def, tsum_eq_sum (s := S) (fun idx hidx ↦ by
    have hn : ¬ hexSectorPreimage idx (2 * (m : ℝ) + 1) y ∈ hexInterior idx :=
      mt (hS_iff idx).mpr hidx
    simp [hn])]
  have hterm : ∀ idx ∈ S,
      (if hexSectorPreimage idx (2 * (m : ℝ) + 1) y ∈ hexInterior idx then
        (1 / (2 * (m : ℝ) + 1) ^ 2) *
          hexScalarDensity α (hexSectorPreimage idx (2 * (m : ℝ) + 1) y)
      else 0) = (1 / (2 * (m : ℝ) + 1) ^ 2) * α idx := fun idx hidx ↦ by
    have hin : hexSectorPreimage idx (2 * (m : ℝ) + 1) y ∈ hexInterior idx := (hS_iff idx).mp hidx
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hin h), hexScalarDensity_def,
      ← eq_locateHex_of_mem_hexTile (hexInterior_subset_hexTile idx hin)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hdisj : Pairwise (fun s₁ s₂ : Fin 6 ↦
      Disjoint (finList s₁).toFinset (finList s₂).toFinset) := by
    intro s₁ s₂ hne; rw [Finset.disjoint_left]; intro idx h1 h2
    simp only [finList, List.mem_toFinset, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq] at h1 h2
    rcases h1 with ⟨_, _, _, rfl⟩; rcases h2 with ⟨_, _, _, hs⟩
    exact hne (congrArg Prod.snd hs).symm
  have hphi_inj : ∀ sh : Fin 6, ∀ a ∈ (hexShifts m sh).filter (fun it ↦ it.2 = idx'.2),
      ∀ b ∈ (hexShifts m sh).filter (fun it ↦ it.2 = idx'.2),
      hexPreimageIndex idx' sh a = hexPreimageIndex idx' sh b → a = b := by
    intro sh a ha b hb heq
    rw [List.mem_filter, decide_eq_true_eq] at ha hb
    have h1 := congrArg (fun idx ↦ pqToUV idx.1.1 idx.1.2) heq
    rw [(hexPreimageIndex_spec idx' sh a).2, (hexPreimageIndex_spec idx' sh b).2] at h1
    have h1a := congrArg Prod.fst h1; have h1b := congrArg Prod.snd h1
    dsimp only at h1a h1b
    have huv : pqToUV a.1.1 a.1.2 = pqToUV b.1.1 b.1.2 := by ext <;> omega
    have hpq := congrArg (fun uv ↦ uvToPQ uv.1 uv.2) huv
    rw [uvToPQ_pqToUV, uvToPQ_pqToUV] at hpq
    exact Prod.ext hpq (ha.2.trans hb.2.symm)
  rw [hexCellStep_def]
  congr 1
  change (∑ idx ∈ S, α idx) = _
  rw [show S = Finset.univ.biUnion (fun sh : Fin 6 ↦ (finList sh).toFinset) from rfl,
    Finset.sum_biUnion (fun s₁ _ s₂ _ hne ↦ hdisj hne)]
  refine Finset.sum_congr rfl fun sh _ ↦ ?_
  have hnodup : (finList sh).Nodup := by
    have hfilt : ((hexShifts m sh).filter (fun it ↦ it.2 = idx'.2)).Nodup :=
      (hexShifts_nodup m sh).filter _
    have hmap : finList sh =
        ((hexShifts m sh).filter (fun it ↦ it.2 = idx'.2)).map (hexPreimageIndex idx' sh) := by
      have hfm : ∀ l : List ((ℤ × ℤ) × Fin 6),
          (l.filterMap fun item ↦
            if item.2 = idx'.2 then some (hexPreimageIndex idx' sh item) else none) =
            (l.filter (fun it ↦ it.2 == idx'.2)).map (hexPreimageIndex idx' sh) := fun l ↦ by
        induction l with
        | nil => simp
        | cons a t ih =>
          by_cases ha : a.2 = idx'.2
          · simp [ha, ih]
          · simp [ha, ih]
      exact hfm (hexShifts m sh)
    rw [hmap]; exact List.Nodup.map_on (fun a ha b hb h ↦ hphi_inj sh a ha b hb h) hfilt
  rw [List.sum_toFinset _ hnodup]
  have hstep : ∀ l : List ((ℤ × ℤ) × Fin 6),
      ((l.filterMap fun item ↦
        if item.2 = idx'.2 then some (hexPreimageIndex idx' sh item) else none).map α).sum =
      (l.map fun item ↦
        if item.2 = idx'.2 then α (hexPreimageIndex idx' sh item) else 0).sum := fun l ↦ by
    induction l with
    | nil => simp
    | cons a t ih =>
      by_cases ha : a.2 = idx'.2
      · simp [ha, ih]
      · simp [ha, ih]
  exact hstep (hexShifts m sh)

/-- Single-step Lebesgue measure pushforward under `hexMap (2 * m + 1)`: for any nonnegative
sector-level density `α : (ℤ × ℤ) × Fin 6 → ℝ`,
`Measure.map (hexMap (2 * m + 1)) (volume.withDensity (ofReal ∘ hexScalarDensity α)) =
  volume.withDensity (ofReal ∘ hexScalarDensity (hexCellStep m α))`. -/
theorem map_withDensity_hexMap (m : ℕ) {α : (ℤ × ℤ) × Fin 6 → ℝ}
    (hα_nonneg : ∀ idx, 0 ≤ α idx) :
    Measure.map (hexMap (2 * (m : ℝ) + 1))
        (volume.withDensity (fun x ↦ ENNReal.ofReal (hexScalarDensity α x))) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (hexScalarDensity (hexCellStep m α) x)) := by
  classical
  have hmeas_map := measurable_hexMap (2 * (m : ℝ) + 1)
  let U_int : Set (ℝ × ℝ) := ⋃ idx : (ℤ × ℤ) × Fin 6, hexInterior idx
  have hU_meas : MeasurableSet U_int := MeasurableSet.iUnion fun idx ↦ measurableSet_hexInterior idx
  have hU_compl_vol : volume U_intᶜ = 0 := by
    have hsub : U_intᶜ ⊆ ⋃ idx : (ℤ × ℤ) × Fin 6, hexTile idx \ hexInterior idx := by
      intro x hx
      refine Set.mem_iUnion.mpr ⟨locateHex x, mem_hexTile_locateHex x, fun hi ↦ hx ?_⟩
      exact Set.mem_iUnion.mpr ⟨locateHex x, hi⟩
    exact measure_mono_null hsub (measure_iUnion_null fun idx ↦ volume_hexTile_diff_hexInterior idx)
  ext s hs
  rw [Measure.map_apply hmeas_map hs,
    withDensity_apply _ (hmeas_map hs), withDensity_apply _ hs]
  let s₀ : Set (ℝ × ℝ) := s ∩ U_int
  have hs_diff_meas : MeasurableSet (s \ U_int) := hs.diff hU_meas
  have hs_diff_vol : volume (s \ U_int) = 0 :=
    measure_mono_null (Set.sdiff_subset_iff.mpr (by
      intro x _; by_cases h : x ∈ U_int
      · left; exact h
      · right; exact h)) hU_compl_vol
  have hs_split : s = s₀ ∪ (s \ U_int) := (Set.inter_union_sdiff s U_int).symm
  have hs_disj : Disjoint s₀ (s \ U_int) :=
    disjoint_sdiff_self_right.mono_left Set.inter_subset_right
  have hpre_split : hexMap (2 * (m : ℝ) + 1) ⁻¹' s =
      (hexMap (2 * (m : ℝ) + 1) ⁻¹' s₀) ∪
      (hexMap (2 * (m : ℝ) + 1) ⁻¹' (s \ U_int)) := by
    rw [← Set.preimage_union, ← hs_split]
  have hpre_disj : Disjoint
      (hexMap (2 * (m : ℝ) + 1) ⁻¹' s₀)
      (hexMap (2 * (m : ℝ) + 1) ⁻¹' (s \ U_int)) :=
    hs_disj.preimage _
  have hnull_lhs :
      (∫⁻ x in hexMap (2 * (m : ℝ) + 1) ⁻¹' (s \ U_int),
          ENNReal.ofReal (hexScalarDensity α x) ∂volume) = 0 :=
    setLIntegral_measure_zero _ _ (volume_preimage_hexMap_null m hs_diff_meas hs_diff_vol)
  have hnull_rhs :
      (∫⁻ x in s \ U_int, ENNReal.ofReal (hexScalarDensity (hexCellStep m α) x) ∂volume) = 0 :=
    setLIntegral_measure_zero _ _ hs_diff_vol
  rw [hpre_split,
    lintegral_union (hAB := hpre_disj) (hB := hmeas_map hs_diff_meas),
    hnull_lhs, add_zero]
  conv_rhs =>
    rw [hs_split, lintegral_union (hAB := hs_disj) (hB := hs_diff_meas), hnull_rhs, add_zero]
  have hs₀_decomp : s₀ = ⋃ idx : (ℤ × ℤ) × Fin 6, s ∩ hexInterior idx := by
    ext x
    simp only [s₀, U_int, Set.mem_inter_iff, Set.mem_iUnion]
    exact ⟨fun ⟨hxs, idx, hxi⟩ ↦ ⟨idx, hxs, hxi⟩, fun ⟨idx, hxs, hxi⟩ ↦ ⟨hxs, idx, hxi⟩⟩
  have hdisj_int : Pairwise (fun idx₁ idx₂ : (ℤ × ℤ) × Fin 6 ↦
      Disjoint (s ∩ hexInterior idx₁) (s ∩ hexInterior idx₂)) := fun idx₁ idx₂ hne ↦
    (hexTile_pairwiseDisjoint hne).mono
      (Set.inter_subset_right.trans (hexInterior_subset_hexTile _))
      (Set.inter_subset_right.trans (hexInterior_subset_hexTile _))
  have hpre_s₀ : hexMap (2 * (m : ℝ) + 1) ⁻¹' s₀ =
      ⋃ idx : (ℤ × ℤ) × Fin 6, hexMap (2 * (m : ℝ) + 1) ⁻¹' (s ∩ hexInterior idx) := by
    rw [hs₀_decomp, Set.preimage_iUnion]
  rw [hpre_s₀,
    lintegral_iUnion (fun idx ↦ hmeas_map (hs.inter (measurableSet_hexInterior idx)))
      (fun a b hab ↦ (hdisj_int hab).preimage _)]
  conv_rhs =>
    rw [hs₀_decomp,
      lintegral_iUnion (fun idx ↦ hs.inter (measurableSet_hexInterior idx)) hdisj_int]
  refine tsum_congr fun idx' ↦ ?_
  have hrhs_term :
      (∫⁻ x in s ∩ hexInterior idx',
          ENNReal.ofReal (hexScalarDensity (hexCellStep m α) x) ∂volume) =
        ENNReal.ofReal (hexCellStep m α idx') * volume (s ∩ hexInterior idx') := by
    have hcongr : Set.EqOn
        (fun x ↦ ENNReal.ofReal (hexScalarDensity (hexCellStep m α) x))
        (fun _ ↦ ENNReal.ofReal (hexCellStep m α idx'))
        (s ∩ hexInterior idx') := fun x hx ↦ by
      dsimp only
      rw [hexScalarDensity_def, ← eq_locateHex_of_mem_hexTile (hexInterior_subset_hexTile _ hx.2)]
    rw [setLIntegral_congr_fun (hs.inter (measurableSet_hexInterior idx')) hcongr,
      setLIntegral_const]
  rw [hrhs_term, lintegral_hexMap_preimage_interior m hα_nonneg hs idx']

/-- Stationary uniform Lebesgue measure invariance under `hexMap (2 * m + 1)`:
`Measure.map (hexMap (2 * m + 1)) volume = volume`. -/
theorem hexMap_odd_measure_invariant (m : ℕ) :
    Measure.map (hexMap (2 * (m : ℝ) + 1)) volume = volume := by
  have h1 : (fun x : ℝ × ℝ ↦ ENNReal.ofReal (hexScalarDensity (fun _ ↦ 1) x)) = fun _ ↦ 1 := by
    ext x; simp [hexScalarDensity_def]
  have h2 : hexCellStep m (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext idx'
    rw [hexCellStep_def]
    have hsum_sh : ∀ sh : Fin 6,
        ((hexShifts m sh).map fun item ↦ if item.2 = idx'.2 then (1 : ℝ) else 0).sum =
          ((hexShifts m sh).countP (fun item ↦ item.2 == idx'.2) : ℝ) := fun sh ↦ by
      induction (hexShifts m sh) with
      | nil => simp
      | cons a t ih =>
        by_cases ha : a.2 = idx'.2
        · simp [ha, ih, add_comm]
        · simp [ha, ih]
    have hsum_total : (∑ sh : Fin 6,
        ((hexShifts m sh).map fun item ↦ if item.2 = idx'.2 then (1 : ℝ) else 0).sum) =
        ((2 * m + 1) ^ 2 : ℝ) := by
      have hcnt : ∀ sh : Fin 6,
          (hexShifts m sh).countP (fun item ↦ item.2 == idx'.2) =
            hexOverlapCount m (idx'.2 - sh) := fun sh ↦ by
        rw [hexOverlapCount_def, hexShifts_def, List.countP_map]
        refine List.countP_congr fun it _ ↦ ?_
        have hrot : ∀ (n : ℕ) (x : (ℤ × ℤ) × Fin 6),
            (Nat.iterate hexShiftStep n x).2 = x.2 + ⟨n % 6, Nat.mod_lt _ (by decide)⟩ := by
          intro n x; induction n with
          | zero => simp
          | succ k ih =>
            rw [Function.iterate_succ_apply', hexShiftStep_def]; dsimp only
            rw [ih]; ext; dsimp [Fin.add_def]; omega
        dsimp only [Function.comp_def]
        rw [hrot, show ⟨sh.val % 6, Nat.mod_lt _ (by decide)⟩ = sh from by
          ext; simp [Nat.mod_eq_of_lt sh.isLt]]
        by_cases h : it.2 + sh = idx'.2
        · have h' : it.2 = idx'.2 - sh := eq_sub_of_add_eq h
          simp [h']
        · have h' : it.2 ≠ idx'.2 - sh := fun h0 ↦ h (by rw [h0, sub_add_cancel])
          simp [h', show ¬ it.2 + sh = idx'.2 from h]
      simp_rw [hsum_sh, hcnt]
      have hbi : (∑ sh : Fin 6, (hexOverlapCount m (idx'.2 - sh) : ℝ)) =
          ∑ r : Fin 6, (hexOverlapCount m r : ℝ) :=
        Equiv.sum_comp (Equiv.subLeft idx'.2) fun r ↦ (hexOverlapCount m r : ℝ)
      rw [hbi]
      have hrel := hexOverlapCount_relations m
      have htot_nat : ∑ r : Fin 6, hexOverlapCount m r = (2 * m + 1) ^ 2 := by
        rw [Fin.sum_univ_six]
        have h024 : hexOverlapCount m 0 + hexOverlapCount m 2 + hexOverlapCount m 4 =
            (2 * m + 1) * (m + 1) := by
          rw [hrel.2.2.2.2.1, show (2 * m + 1) * (2 * m + 2) = 2 * ((2 * m + 1) * (m + 1)) by ring,
            Nat.mul_div_cancel_left _ (by decide)]
        have h315 : hexOverlapCount m 3 + hexOverlapCount m 1 + hexOverlapCount m 5 =
            m * (2 * m + 1) := by
          rw [hrel.2.2.2.2.2, show (2 * m) * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring,
            Nat.mul_div_cancel_left _ (by decide)]
        nlinarith [h024, h315]
      have := congrArg ((↑) : ℕ → ℝ) htot_nat
      push_cast at this ⊢
      exact this
    rw [hsum_total]
    have hL_ne : (2 * (m : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp [hL_ne]
  have hpush := map_withDensity_hexMap m (α := fun _ ↦ 1) (fun _ ↦ zero_le_one)
  rw [h2, h1] at hpush
  simpa [withDensity_one] using hpush

/-- Expanding sector-tiling and uniform-measure invariance for `hexMap (2 * m + 1)` (`Λ ≥ 3`,
`1 ≤ m`): for every `1 ≤ m`, `3 ≤ 2 * m + 1`, `hexMap (2 * m + 1)` dilates every sector from its
enclosing hexagon center, sends sector vertices onto `isHexGridVertex`, and preserves Lebesgue
measure (`Measure.map (hexMap (2 * m + 1)) volume = volume`). -/
theorem hexMap_dilates_tile_preserves_tiling (m : ℕ) (hm : 1 ≤ m) :
    (3 : ℝ) ≤ 2 * (m : ℝ) + 1 ∧
    (∀ idx : (ℤ × ℤ) × Fin 6,
      let c := hexCenter idx.1.1 idx.1.2
      let y₀ := (c.1 + (hexSectorCenter idx.2).1, c.2 + (hexSectorCenter idx.2).2)
      hexMap (2 * (m : ℝ) + 1) y₀ = dilateFrom c (2 * (m : ℝ) + 1) y₀) ∧
    (∀ idx : (ℤ × ℤ) × Fin 6, ∀ v ∈ hexSectorVertices idx,
      isHexGridVertex (dilateFrom (hexCenter idx.1.1 idx.1.2) (2 * (m : ℝ) + 1) v)) ∧
    Measure.map (hexMap (2 * (m : ℝ) + 1)) volume = volume := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact ⟨by linarith, fun idx ↦ (hexMap_odd_preserves_sectors m idx).1,
    fun idx v hv ↦ (hexMap_odd_preserves_sectors m idx).2 v hv, hexMap_odd_measure_invariant m⟩

/-- `n`-step Lebesgue measure pushforward under `(hexMap (2 * m + 1))^[n]`: iterating
`Measure.map (hexMap (2 * m + 1))` (or pushing forward by `(hexMap (2 * m + 1))^[n]`) on a
nonnegative piecewise-constant hexagon-sector density `hexScalarDensity α` yields
`volume.withDensity (ofReal ∘ hexScalarDensity ((hexCellStep m)^[n] α))`. -/
theorem map_withDensity_hexMap_iterate (m n : ℕ) {α : (ℤ × ℤ) × Fin 6 → ℝ}
    (hα_nonneg : ∀ idx, 0 ≤ α idx) :
    (Measure.map (hexMap (2 * (m : ℝ) + 1)))^[n]
        (volume.withDensity (fun x ↦ ENNReal.ofReal (hexScalarDensity α x))) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (hexScalarDensity ((hexCellStep m)^[n] α) x)) ∧
    Measure.map ((hexMap (2 * (m : ℝ) + 1))^[n])
        (volume.withDensity (fun x ↦ ENNReal.ofReal (hexScalarDensity α x))) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (hexScalarDensity ((hexCellStep m)^[n] α) x)) := by
  have hcell_nn : ∀ k : ℕ, ∀ β : (ℤ × ℤ) × Fin 6 → ℝ, (∀ idx, 0 ≤ β idx) →
      ∀ idx, 0 ≤ ((hexCellStep m)^[k] β) idx := by
    intro k
    induction k with
    | zero => intro β hβ idx; exact hβ idx
    | succ r ih =>
      intro β hβ idx'
      rw [Function.iterate_succ_apply', hexCellStep_def]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun sh _ ↦ List.sum_nonneg fun y hy ↦ ?_)
      rcases List.mem_map.mp hy with ⟨it, _, rfl⟩
      split_ifs
      · exact ih β hβ _
      · exact le_rfl
  have hstep1 : ∀ k : ℕ,
      (Measure.map (hexMap (2 * (m : ℝ) + 1)))^[k]
          (volume.withDensity (fun x ↦ ENNReal.ofReal (hexScalarDensity α x))) =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal (hexScalarDensity ((hexCellStep m)^[k] α) x)) := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact map_withDensity_hexMap m (hcell_nn r α hα_nonneg)
  have hstep2 : ∀ k : ℕ,
      Measure.map ((hexMap (2 * (m : ℝ) + 1))^[k])
          (volume.withDensity (fun x ↦ ENNReal.ofReal (hexScalarDensity α x))) =
        (Measure.map (hexMap (2 * (m : ℝ) + 1)))^[k]
          (volume.withDensity (fun x ↦ ENNReal.ofReal (hexScalarDensity α x))) := by
    intro k
    induction k with
    | zero => simp [Measure.map_id]
    | succ r ih =>
      rw [Function.iterate_succ', Function.iterate_succ_apply', ← ih,
        Measure.map_map (measurable_hexMap _) ((measurable_hexMap _).iterate r)]
  exact ⟨hstep1 n, (hstep2 n).trans (hstep1 n)⟩

end Papers.arxiv_2501_00182

end

