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

public import Papers.arxiv_2501_00182.HexagonLattice
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# General Odd-`Λ` Hexagon Tiling Transfer Matrix and Spectral Gap

Formalization of the general odd-`Λ = 2m + 1 ≥ 3` transfer kernel and spectral analysis in the
final paragraph of Section 3 of Irina Nizhnik,
*Deterministic diffusion in dynamical systems with a tiled phase space* (`arXiv:2501.00182v1`,
lines 283–284), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `hexPreimage_mem_hexInterior_iff_shifts`:
  Exact equivalence between interior preimage branches of `hexMap (2 * m + 1)` and membership in
  the `(2m + 1)^2` lattice-sector shift lists `hexShifts m s`.
* `diracKernelHex`, `perronFrobeniusHexConv`, `integral_diracKernelHex`,
  `perronFrobeniusHexConv_eq_sum`, `perronFrobeniusHex_eq_conv_at_sectorCenter`:
  Discrete Dirac transfer kernel `E_{s', s}` and 2D convolution equivalence for the
  Perron–Frobenius operator `perronFrobeniusHex (2 * m + 1)`.
* `fourierMatrixHex`, `hexOverlapCount`, `fourierMatrixHex_zero`, `hexOverlapCount_relations`,
  `hexCirculantEigenvalues`, `fourierMatrixHex_zero_eigenvalues`, `hexFourierMatrix_conj_zero`,
  `fourierMatrixHex_zero_mulVec_one`:
  Exact circulant structure, diagonalization by `hex3FourierMatrix`, and spectral gap
  `‖hexCirculantEigenvalues m k‖ ≤ 1 / (2m + 1) ≤ 1 / 3` (`k ≠ 0`) for every odd `Λ = 2m + 1 ≥ 3`.

## Source correspondence

* Section 3 (final paragraph, lines 283–284): exact transfer shifts, `6 × 6` Dirac kernel
  convolution representation of `perronFrobeniusHex (2 * m + 1)`, and `λ = 0` circulant
  spectral gap for every odd integer `Λ = 2m + 1 ≥ 3`.

## Formalization Notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_00182

open MeasureTheory Filter Topology
open scoped BigOperators Matrix

/-! ### 1. Geometric Correspondence with `perronFrobeniusHex (2m + 1)` -/

private noncomputable def hexCoord2 (x : ℝ × ℝ) : ℝ := (x.2 / triThirdHeight - 3 * x.1) / 6
private noncomputable def hexCoord3 (x : ℝ × ℝ) : ℝ := (x.2 / triThirdHeight + 3 * x.1) / 6

private def hexSectorInteriorUV (s : Fin 6) (d : ℝ × ℝ) : Prop :=
  match s with
  | 0 => 0 < d.1 ∧ 0 < d.2 ∧ d.1 + d.2 < 1
  | 1 => 0 < d.1 ∧ -1 < d.2 ∧ d.2 < 0 ∧ 0 < d.1 + d.2 ∧ d.1 < 1
  | 2 => 0 < d.1 ∧ d.1 < 1 ∧ -1 < d.2 ∧ d.2 < 0 ∧ -1 < d.1 + d.2 ∧ d.1 + d.2 < 0
  | 3 => -1 < d.1 ∧ d.1 < 0 ∧ -1 < d.2 ∧ d.2 < 0 ∧ -1 < d.1 + d.2
  | 4 => -1 < d.1 ∧ d.1 < 0 ∧ 0 < d.2 ∧ d.2 < 1 ∧ -1 < d.1 + d.2 ∧ d.1 + d.2 < 0
  | 5 => -1 < d.1 ∧ d.1 < 0 ∧ 0 < d.2 ∧ d.2 < 1 ∧ 0 < d.1 + d.2

private lemma hexCoord_hexCenter (p q : ℤ) :
    hexCoord2 (hexCenter p q) = ((pqToUV p q).1 : ℝ) ∧
    hexCoord3 (hexCenter p q) = ((pqToUV p q).2 : ℝ) := by
  have hne := triThirdHeight_ne_zero
  dsimp [hexCoord2, hexCoord3]
  rw [hexCenter_fst_eq_uv, hexCenter_snd_eq_uv]
  push_cast
  refine ⟨by field_simp [hne]; ring, by field_simp [hne]; ring⟩

private lemma fin6_cases_eq (s : Fin 6) :
    s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by
  fin_cases s <;> simp

private lemma mem_hexInterior_iff_sectorUV (idx : (ℤ × ℤ) × Fin 6) (x : ℝ × ℝ) :
    x ∈ hexInterior idx ↔
      hexSectorInteriorUV idx.2
        (hexCoord2 x - ((pqToUV idx.1.1 idx.1.2).1 : ℝ),
         hexCoord3 x - ((pqToUV idx.1.1 idx.1.2).2 : ℝ)) := by
  have hh := triThirdHeight_pos
  have hne := triThirdHeight_ne_zero
  rcases idx with ⟨⟨p, q⟩, s⟩
  obtain ⟨hc2, hc3⟩ := hexCoord_hexCenter p q
  set d2 : ℝ := hexCoord2 x - ((pqToUV p q).1 : ℝ)
  set d3 : ℝ := hexCoord3 x - ((pqToUV p q).2 : ℝ)
  have hx1 : (x.1 - 1) - (triCenter (hexToTriIndex ((p, q), s))).1 =
      (d3 - d2) - (hexSectorCenter s).1 := by
    rw [triCenter_hexToTriIndex]; dsimp [d2, d3]; rw [← hc2, ← hc3]; dsimp [hexCoord2, hexCoord3]
    ring
  have hx2 : x.2 - (triCenter (hexToTriIndex ((p, q), s))).2 =
      3 * triThirdHeight * (d2 + d3) - (hexSectorCenter s).2 := by
    rw [triCenter_hexToTriIndex]; dsimp [d2, d3]; rw [← hc2, ← hc3]; dsimp [hexCoord2, hexCoord3]
    field_simp [hne]; ring
  have ht_kind : (hexToTriIndex ((p, q), s)).1 = (hexBaseTri s).1 :=
    hexToTriIndex_fst ((p, q), s)
  rw [hexInterior_def]
  change (match (hexToTriIndex ((p, q), s)).1 with
    | .up => -triThirdHeight < x.2 - (triCenter (hexToTriIndex ((p, q), s))).2 ∧
        (x.2 - (triCenter (hexToTriIndex ((p, q), s))).2) -
          3 * triThirdHeight * ((x.1 - 1) - (triCenter (hexToTriIndex ((p, q), s))).1) <
            2 * triThirdHeight ∧
        (x.2 - (triCenter (hexToTriIndex ((p, q), s))).2) +
          3 * triThirdHeight * ((x.1 - 1) - (triCenter (hexToTriIndex ((p, q), s))).1) <
            2 * triThirdHeight
    | .down => x.2 - (triCenter (hexToTriIndex ((p, q), s))).2 < triThirdHeight ∧
        -2 * triThirdHeight < (x.2 - (triCenter (hexToTriIndex ((p, q), s))).2) +
          3 * triThirdHeight * ((x.1 - 1) - (triCenter (hexToTriIndex ((p, q), s))).1) ∧
        -2 * triThirdHeight < (x.2 - (triCenter (hexToTriIndex ((p, q), s))).2) -
          3 * triThirdHeight * ((x.1 - 1) - (triCenter (hexToTriIndex ((p, q), s))).1)) ↔
    hexSectorInteriorUV s (d2, d3)
  rw [hx1, hx2, ht_kind]
  rcases fin6_cases_eq s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [hexSectorInteriorUV]
  · change (match (hexBaseTri 0).1 with | _ => _) ↔ _; rw [hexBaseTri_zero]
    simp only [hexSectorCenter_zero, sub_zero]
    constructor <;> rintro h
    · refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · change (match (hexBaseTri 1).1 with | _ => _) ↔ _; rw [hexBaseTri_one]
    simp only [hexSectorCenter_one]
    constructor <;> rintro h
    · refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · change (match (hexBaseTri 2).1 with | _ => _) ↔ _; rw [hexBaseTri_two]
    simp only [hexSectorCenter_two]
    constructor <;> rintro h
    · refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · change (match (hexBaseTri 3).1 with | _ => _) ↔ _; rw [hexBaseTri_three]
    simp only [hexSectorCenter_three, sub_zero]
    constructor <;> rintro h
    · refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · change (match (hexBaseTri 4).1 with | _ => _) ↔ _; rw [hexBaseTri_four]
    simp only [hexSectorCenter_four]
    constructor <;> rintro h
    · refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · change (match (hexBaseTri 5).1 with | _ => _) ↔ _; rw [hexBaseTri_five]
    simp only [hexSectorCenter_five]
    constructor <;> rintro h
    · refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private def rotUV (d : ℝ × ℝ) : ℝ × ℝ := (d.1 + d.2, -d.1)
private def rotUVInt (uv : ℤ × ℤ) : ℤ × ℤ := (uv.1 + uv.2, -uv.1)

private lemma rotUV_hexSectorInteriorUV (s : Fin 6) (d : ℝ × ℝ) :
    hexSectorInteriorUV (s + 1) (rotUV d) ↔ hexSectorInteriorUV s d := by
  rcases fin6_cases_eq s with rfl | rfl | rfl | rfl | rfl | rfl
  · change hexSectorInteriorUV 1 (rotUV d) ↔ hexSectorInteriorUV 0 d
    dsimp [hexSectorInteriorUV, rotUV]; constructor <;> intro h
    · exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · change hexSectorInteriorUV 2 (rotUV d) ↔ hexSectorInteriorUV 1 d
    dsimp [hexSectorInteriorUV, rotUV]; constructor <;> intro h
    · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · change hexSectorInteriorUV 3 (rotUV d) ↔ hexSectorInteriorUV 2 d
    dsimp [hexSectorInteriorUV, rotUV]; constructor <;> intro h
    · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · change hexSectorInteriorUV 4 (rotUV d) ↔ hexSectorInteriorUV 3 d
    dsimp [hexSectorInteriorUV, rotUV]; constructor <;> intro h
    · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · change hexSectorInteriorUV 5 (rotUV d) ↔ hexSectorInteriorUV 4 d
    dsimp [hexSectorInteriorUV, rotUV]; constructor <;> intro h
    · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · change hexSectorInteriorUV 0 (rotUV d) ↔ hexSectorInteriorUV 5 d
    dsimp [hexSectorInteriorUV, rotUV]; constructor <;> intro h
    · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith⟩


private lemma iterate_rotUV_hexSectorInteriorUV (k : ℕ) (s : Fin 6) (d : ℝ × ℝ) :
    hexSectorInteriorUV (s + ⟨k % 6, Nat.mod_lt k (by decide)⟩) (Nat.iterate rotUV k d) ↔
      hexSectorInteriorUV s d := by
  induction k generalizing s d with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hfin : s + ⟨(n + 1) % 6, Nat.mod_lt _ (by decide)⟩ =
        (s + ⟨n % 6, Nat.mod_lt _ (by decide)⟩) + 1 := by
      ext; dsimp [Fin.add_def]; omega
    rw [hfin, rotUV_hexSectorInteriorUV, ih]

private lemma rotUV_eq_of_int (uv : ℤ × ℤ) :
    rotUV ((uv.1 : ℝ), (uv.2 : ℝ)) =
      (((rotUVInt uv).1 : ℝ), ((rotUVInt uv).2 : ℝ)) := by
  dsimp [rotUV, rotUVInt]; push_cast; rfl

private lemma iterate_rotUV_add (k : ℕ) (a b : ℝ × ℝ) :
    Nat.iterate rotUV k (a.1 + b.1, a.2 + b.2) =
      ((Nat.iterate rotUV k a).1 + (Nat.iterate rotUV k b).1,
       (Nat.iterate rotUV k a).2 + (Nat.iterate rotUV k b).2) := by
  induction k with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, rotUV]
    ext <;> dsimp <;> ring

private lemma iterate_rotUV_smul (k : ℕ) (c : ℝ) (a : ℝ × ℝ) :
    Nat.iterate rotUV k (c * a.1, c * a.2) =
      (c * (Nat.iterate rotUV k a).1, c * (Nat.iterate rotUV k a).2) := by
  induction k with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, rotUV]
    ext <;> dsimp <;> ring

private lemma int_add_real_gt_zero_of_neg_unit {x : ℤ} {r : ℝ} (hr1 : -1 < r) (hr2 : r < 0) :
    0 < (x : ℝ) + r ↔ 1 ≤ x :=
  ⟨fun h ↦ Int.le_of_sub_one_lt (by exact_mod_cast (by linarith : (0 : ℝ) < x)),
   fun h ↦ by
     have hx : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
     linarith⟩

private lemma int_add_real_gt_zero_of_pos_unit {x : ℤ} {r : ℝ} (hr1 : 0 < r) (hr2 : r < 1) :
    0 < (x : ℝ) + r ↔ 0 ≤ x :=
  ⟨fun h ↦ Int.le_of_sub_one_lt (by exact_mod_cast (by linarith : (-1 : ℝ) < x)),
   fun h ↦ by
     have hx : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
     linarith⟩

private lemma int_add_real_lt_nat_of_pos_unit {x : ℤ} {r : ℝ} {N : ℕ}
    (hr1 : 0 < r) (hr2 : r < 1) : (x : ℝ) + r < N ↔ x < N :=
  ⟨fun h ↦ by exact_mod_cast (by linarith : (x : ℝ) < N),
   fun h ↦ by
     have hx : (x : ℝ) ≤ (N : ℝ) - 1 := by exact_mod_cast (by omega : x ≤ (N : ℤ) - 1)
     linarith⟩

private lemma int_add_real_lt_nat_of_neg_unit {x : ℤ} {r : ℝ} {N : ℕ}
    (hr1 : -1 < r) (hr2 : r < 0) : (x : ℝ) + r < N ↔ x ≤ N :=
  ⟨fun h ↦ Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (x : ℝ) < (N : ℝ) + 1)),
   fun h ↦ by
     have hx : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
     linarith⟩

private lemma hexShifts0_mem_lower_from_uv (m : ℕ) {du dv : ℤ} (s : Fin 6)
    (hs : s = 0 ∨ s = 2 ∨ s = 4)
    (hsum : if s = 0 then 0 ≤ du ∧ 0 ≤ dv ∧ du + dv < 2 * m + 1
      else if s = 2 then 0 ≤ du ∧ 1 ≤ dv ∧ du + dv ≤ 2 * m + 1
      else 1 ≤ du ∧ 0 ≤ dv ∧ du + dv ≤ 2 * m + 1)
    (hmod : (du - dv) % 3 = 0) : (uvToPQ du dv, s) ∈ hexShifts0 m := by
  rw [hexShifts0_def, List.mem_append]; refine Or.inl ?_
  rw [List.mem_flatMap]
  rcases hs with rfl | rfl | rfl
  · simp only [↓reduceIte] at hsum
    lift du to ℕ using hsum.1; lift dv to ℕ using hsum.2.1
    refine ⟨du + dv, List.mem_range.mpr (by omega), mem_hexDiagLower_iff.mpr ?_⟩
    refine ⟨du, Nat.le_add_right _ _, ?_⟩
    have hsub : du + dv - du = dv := by omega
    simp [hsub, hmod]
  · simp only [show (2 : Fin 6) ≠ 0 by decide, ↓reduceIte] at hsum
    lift du to ℕ using hsum.1
    have hv1 : 0 ≤ dv - 1 := by omega
    lift (dv - 1) to ℕ using hv1 with b hb
    have hdv : dv = (b : ℤ) + 1 := by omega
    refine ⟨du + b, List.mem_range.mpr (by omega), mem_hexDiagLower_iff.mpr ?_⟩
    refine ⟨du, Nat.le_add_right _ _, ?_⟩
    have hsub : du + b - du = b := by omega
    have hm1 : ((du : ℤ) - (b : ℤ)) % 3 = 1 := by omega
    simp [hsub, hm1, hdv]
  · simp only [show (4 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 2 by decide, ↓reduceIte] at hsum
    have hu1 : 0 ≤ du - 1 := by omega
    lift (du - 1) to ℕ using hu1 with a ha
    lift dv to ℕ using hsum.2.1
    have hdu : du = (a : ℤ) + 1 := by omega
    refine ⟨a + dv, List.mem_range.mpr (by omega), mem_hexDiagLower_iff.mpr ?_⟩
    refine ⟨a, Nat.le_add_right _ _, ?_⟩
    have hsub : a + dv - a = dv := by omega
    have hne0 : ((a : ℤ) - (dv : ℤ)) % 3 ≠ 0 := by omega
    have hne1 : ((a : ℤ) - (dv : ℤ)) % 3 ≠ 1 := by omega
    simp [hsub, hne0, hne1, hdu]

private lemma hexShifts0_mem_upper_from_uv (m : ℕ) {du dv : ℤ} (s : Fin 6)
    (hs : s = 3 ∨ s = 1 ∨ s = 5)
    (hsum : if s = 3 then 1 ≤ du ∧ 1 ≤ dv ∧ du + dv ≤ 2 * m + 1
      else if s = 1 then 0 ≤ du ∧ 1 ≤ dv ∧ du + dv < 2 * m + 1
      else 1 ≤ du ∧ 0 ≤ dv ∧ du + dv < 2 * m + 1)
    (hmod : (du - dv) % 3 = 0) : (uvToPQ du dv, s) ∈ hexShifts0 m := by
  rw [hexShifts0_def, List.mem_append]; refine Or.inr ?_
  rw [List.mem_flatMap]
  rcases hs with rfl | rfl | rfl
  · simp only [↓reduceIte] at hsum
    have hu1 : 0 ≤ du - 1 := by omega
    have hv1 : 0 ≤ dv - 1 := by omega
    lift (du - 1) to ℕ using hu1 with a ha
    lift (dv - 1) to ℕ using hv1 with b hb
    have hdu : du = (a : ℤ) + 1 := by omega
    have hdv : dv = (b : ℤ) + 1 := by omega
    refine ⟨a + b, List.mem_range.mpr (by omega), mem_hexDiagUpper_iff.mpr ?_⟩
    refine ⟨a, Nat.le_add_right _ _, ?_⟩
    have hsub : a + b - a = b := by omega
    have hm0 : ((a : ℤ) - (b : ℤ)) % 3 = 0 := by omega
    simp [hsub, hm0, hdu, hdv]
  · simp only [show (1 : Fin 6) ≠ 3 by decide, ↓reduceIte] at hsum
    lift du to ℕ using hsum.1
    have hv1 : 0 ≤ dv - 1 := by omega
    lift (dv - 1) to ℕ using hv1 with b hb
    have hdv : dv = (b : ℤ) + 1 := by omega
    refine ⟨du + b, List.mem_range.mpr (by omega), mem_hexDiagUpper_iff.mpr ?_⟩
    refine ⟨du, Nat.le_add_right _ _, ?_⟩
    have hsub : du + b - du = b := by omega
    have hm1 : ((du : ℤ) - (b : ℤ)) % 3 = 1 := by omega
    simp [hsub, hm1, hdv]
  · simp only [show (5 : Fin 6) ≠ 3 by decide, show (5 : Fin 6) ≠ 1 by decide, ↓reduceIte] at hsum
    have hu1 : 0 ≤ du - 1 := by omega
    lift (du - 1) to ℕ using hu1 with a ha
    lift dv to ℕ using hsum.2.1
    have hdu : du = (a : ℤ) + 1 := by omega
    refine ⟨a + dv, List.mem_range.mpr (by omega), mem_hexDiagUpper_iff.mpr ?_⟩
    refine ⟨a, Nat.le_add_right _ _, ?_⟩
    have hsub : a + dv - a = dv := by omega
    have hne0 : ((a : ℤ) - (dv : ℤ)) % 3 ≠ 0 := by omega
    have hne1 : ((a : ℤ) - (dv : ℤ)) % 3 ≠ 1 := by omega
    simp [hsub, hne0, hne1, hdu]




private lemma hexShifts0_mem_lower_to_uv (m : ℕ) {du dv : ℤ} {s : Fin 6}
    (hs : s = 0 ∨ s = 2 ∨ s = 4) (hmod : (du - dv) % 3 = 0)
    (hmem : (uvToPQ du dv, s) ∈ hexShifts0 m) :
    ∃ d a : ℕ, d < 2 * m + 1 ∧ a ≤ d ∧
      (s = 0 → du = a ∧ dv = (d - a : ℕ)) ∧
      (s = 2 → du = a ∧ dv = ((d - a : ℕ) : ℤ) + 1) ∧
      (s = 4 → du = (a : ℤ) + 1 ∧ dv = (d - a : ℕ)) := by
  rw [hexShifts0_def, List.mem_append] at hmem
  rcases hmem with hl | hu
  · rw [List.mem_flatMap] at hl; rcases hl with ⟨d, hd, hx⟩
    rcases mem_hexDiagLower_iff.mp hx with ⟨a, ha, heq⟩
    rw [List.mem_range] at hd
    have p := hexDiagLower_item_prop ha
    have hs_eq := (congrArg Prod.snd heq).symm; dsimp only at hs_eq
    have huv := congrArg (fun z ↦ pqToUV z.1.1 z.1.2) heq; dsimp only at huv
    rw [pqToUV_uvToPQ hmod] at huv
    refine ⟨d, a, hd, ha, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 := p.2.2.2.1 (hs_eq.symm.trans h); rw [huv] at h0
      exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
    · have h2 := p.2.2.2.2.1 (hs_eq.symm.trans h); rw [huv] at h2
      exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
    · have h4 := p.2.2.2.2.2 (hs_eq.symm.trans h); rw [huv] at h4
      exact ⟨congrArg Prod.fst h4, congrArg Prod.snd h4⟩
  · rw [List.mem_flatMap] at hu; rcases hu with ⟨d, _, hx⟩
    rcases mem_hexDiagUpper_iff.mp hx with ⟨a, ha, heq⟩
    have p := hexDiagUpper_item_prop ha
    have hs_eq := congrArg Prod.snd heq; dsimp only at hs_eq
    rcases hs with rfl | rfl | rfl <;>
      rcases p.1 with h | h | h <;> rw [h] at hs_eq <;> cases hs_eq

private lemma hexShifts0_mem_upper_to_uv (m : ℕ) {du dv : ℤ} {s : Fin 6}
    (hs : s = 3 ∨ s = 1 ∨ s = 5) (hmod : (du - dv) % 3 = 0)
    (hmem : (uvToPQ du dv, s) ∈ hexShifts0 m) :
    ∃ d a : ℕ, d < 2 * m ∧ a ≤ d ∧
      (s = 3 → du = (a : ℤ) + 1 ∧ dv = ((d - a : ℕ) : ℤ) + 1) ∧
      (s = 1 → du = a ∧ dv = ((d - a : ℕ) : ℤ) + 1) ∧
      (s = 5 → du = (a : ℤ) + 1 ∧ dv = (d - a : ℕ)) := by
  rw [hexShifts0_def, List.mem_append] at hmem
  rcases hmem with hl | hu
  · rw [List.mem_flatMap] at hl; rcases hl with ⟨d, _, hx⟩
    rcases mem_hexDiagLower_iff.mp hx with ⟨a, ha, heq⟩
    have p := hexDiagLower_item_prop ha
    have hs_eq := congrArg Prod.snd heq; dsimp only at hs_eq
    rcases hs with rfl | rfl | rfl <;>
      rcases p.1 with h | h | h <;> rw [h] at hs_eq <;> cases hs_eq
  · rw [List.mem_flatMap] at hu; rcases hu with ⟨d, hd, hx⟩
    rcases mem_hexDiagUpper_iff.mp hx with ⟨a, ha, heq⟩
    rw [List.mem_range] at hd
    have p := hexDiagUpper_item_prop ha
    have hs_eq := (congrArg Prod.snd heq).symm; dsimp only at hs_eq
    have huv := congrArg (fun z ↦ pqToUV z.1.1 z.1.2) heq; dsimp only at huv
    rw [pqToUV_uvToPQ hmod] at huv
    refine ⟨d, a, hd, ha, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have h3 := p.2.2.2.1 (hs_eq.symm.trans h); rw [huv] at h3
      exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
    · have h1 := p.2.2.2.2.1 (hs_eq.symm.trans h); rw [huv] at h1
      exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    · have h5 := p.2.2.2.2.2 (hs_eq.symm.trans h); rw [huv] at h5
      exact ⟨congrArg Prod.fst h5, congrArg Prod.snd h5⟩

private lemma hexShifts0_mem_iff_uv (m : ℕ) {du dv : ℤ} (hmod : (du - dv) % 3 = 0)
    (s : Fin 6) {dz : ℝ × ℝ} (hdz : hexSectorInteriorUV s dz) :
    (0 < (du : ℝ) + dz.1 ∧ 0 < (dv : ℝ) + dz.2 ∧
      (du : ℝ) + dz.1 + ((dv : ℝ) + dz.2) < (2 * m + 1 : ℝ)) ↔
      (uvToPQ du dv, s) ∈ hexShifts0 m := by
  have hsum_cast : ((du : ℝ) + dz.1 + ((dv : ℝ) + dz.2)) =
      ((du + dv : ℤ) : ℝ) + (dz.1 + dz.2) := by push_cast; ring
  have hN_cast : (2 * (m : ℝ) + 1 : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by push_cast; ring
  fin_cases s <;> dsimp [hexSectorInteriorUV] at hdz
  · rcases hdz with ⟨hz1, hz2, hz12⟩
    rw [int_add_real_gt_zero_of_pos_unit hz1 (by linarith),
      int_add_real_gt_zero_of_pos_unit hz2 (by linarith),
      hsum_cast, hN_cast, int_add_real_lt_nat_of_pos_unit (by linarith) hz12]
    refine ⟨fun h ↦ hexShifts0_mem_lower_from_uv m 0 (Or.inl rfl) (by simpa using h) hmod,
      fun h ↦ ?_⟩
    obtain ⟨d, a, hd, ha, h0, _⟩ := hexShifts0_mem_lower_to_uv m (Or.inl rfl) hmod h
    obtain ⟨rfl, rfl⟩ := h0 rfl; omega
  · rcases hdz with ⟨hz1, hz2a, hz2b, hz12a, hz1b⟩
    rw [int_add_real_gt_zero_of_pos_unit hz1 hz1b,
      int_add_real_gt_zero_of_neg_unit hz2a hz2b,
      hsum_cast, hN_cast, int_add_real_lt_nat_of_pos_unit hz12a (by linarith)]
    refine ⟨fun h ↦ hexShifts0_mem_upper_from_uv m 1
        (Or.inr (Or.inl rfl)) (by simpa using h) hmod, fun h ↦ ?_⟩
    obtain ⟨d, a, hd, ha, _, h1, _⟩ := hexShifts0_mem_upper_to_uv m (Or.inr (Or.inl rfl)) hmod h
    obtain ⟨rfl, rfl⟩ := h1 rfl; omega
  · rcases hdz with ⟨hz1a, hz1b, hz2a, hz2b, hz12a, hz12b⟩
    rw [int_add_real_gt_zero_of_pos_unit hz1a hz1b,
      int_add_real_gt_zero_of_neg_unit hz2a hz2b,
      hsum_cast, hN_cast, int_add_real_lt_nat_of_neg_unit hz12a hz12b]
    refine ⟨fun h ↦ hexShifts0_mem_lower_from_uv m 2
        (Or.inr (Or.inl rfl)) (by simpa using h) hmod, fun h ↦ ?_⟩
    obtain ⟨d, a, hd, ha, _, h2, _⟩ := hexShifts0_mem_lower_to_uv m (Or.inr (Or.inl rfl)) hmod h
    obtain ⟨rfl, rfl⟩ := h2 rfl; omega
  · rcases hdz with ⟨hz1a, hz1b, hz2a, hz2b, hz12a⟩
    rw [int_add_real_gt_zero_of_neg_unit hz1a hz1b,
      int_add_real_gt_zero_of_neg_unit hz2a hz2b,
      hsum_cast, hN_cast, int_add_real_lt_nat_of_neg_unit hz12a (by linarith)]
    refine ⟨fun h ↦ hexShifts0_mem_upper_from_uv m 3 (Or.inl rfl) (by simpa using h) hmod,
      fun h ↦ ?_⟩
    obtain ⟨d, a, hd, ha, h3, _⟩ := hexShifts0_mem_upper_to_uv m (Or.inl rfl) hmod h
    obtain ⟨rfl, rfl⟩ := h3 rfl; omega
  · rcases hdz with ⟨hz1a, hz1b, hz2a, hz2b, hz12a, hz12b⟩
    rw [int_add_real_gt_zero_of_neg_unit hz1a hz1b,
      int_add_real_gt_zero_of_pos_unit hz2a hz2b,
      hsum_cast, hN_cast, int_add_real_lt_nat_of_neg_unit hz12a hz12b]
    refine ⟨fun h ↦ hexShifts0_mem_lower_from_uv m 4
        (Or.inr (Or.inr rfl)) (by simpa using h) hmod, fun h ↦ ?_⟩
    obtain ⟨d, a, hd, ha, _, _, h4⟩ := hexShifts0_mem_lower_to_uv m (Or.inr (Or.inr rfl)) hmod h
    obtain ⟨rfl, rfl⟩ := h4 rfl; omega
  · rcases hdz with ⟨hz1a, hz1b, hz2a, hz2b, hz12a⟩
    rw [int_add_real_gt_zero_of_neg_unit hz1a hz1b,
      int_add_real_gt_zero_of_pos_unit hz2a hz2b,
      hsum_cast, hN_cast, int_add_real_lt_nat_of_pos_unit hz12a (by linarith)]
    refine ⟨fun h ↦ hexShifts0_mem_upper_from_uv m 5
        (Or.inr (Or.inr rfl)) (by simpa using h) hmod, fun h ↦ ?_⟩
    obtain ⟨d, a, hd, ha, _, _, h5⟩ := hexShifts0_mem_upper_to_uv m (Or.inr (Or.inr rfl)) hmod h
    obtain ⟨rfl, rfl⟩ := h5 rfl; omega

/-- Exact geometric characterization of preimages under `hexMap (2 * m + 1)` inside
`hexInterior idx'`. -/
theorem hexPreimage_mem_hexInterior_iff_shifts (m : ℕ) (idx idx' : (ℤ × ℤ) × Fin 6)
    {y : ℝ × ℝ} (hy : y ∈ hexInterior idx') :
    hexSectorPreimage idx (2 * (m : ℝ) + 1) y ∈ hexInterior idx ↔
      ∃ item ∈ hexShifts m idx.2, item.2 = idx'.2 ∧
        (pqToUV idx'.1.1 idx'.1.2).1 - (pqToUV idx.1.1 idx.1.2).1 =
          (pqToUV item.1.1 item.1.2).1 ∧
        (pqToUV idx'.1.1 idx'.1.2).2 - (pqToUV idx.1.1 idx.1.2).2 =
          (pqToUV item.1.1 item.1.2).2 := by
  have hL : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hne := triThirdHeight_ne_zero
  rcases idx with ⟨⟨p, q⟩, s⟩
  rcases idx' with ⟨⟨p', q'⟩, s'⟩
  rw [mem_hexInterior_iff_sectorUV] at hy ⊢
  obtain ⟨hc2, hc3⟩ := hexCoord_hexCenter p q
  have hpre2 : hexCoord2 (hexSectorPreimage ((p, q), s) (2 * (m : ℝ) + 1) y) -
      ((pqToUV p q).1 : ℝ) =
      (hexCoord2 y - ((pqToUV p q).1 : ℝ)) / (2 * (m : ℝ) + 1) := by
    rw [hexSectorPreimage_def]; dsimp [hexCoord2]
    rw [hexCenter_fst_eq_uv, hexCenter_snd_eq_uv]
    push_cast; field_simp [hne, hL.ne']; ring
  have hpre3 : hexCoord3 (hexSectorPreimage ((p, q), s) (2 * (m : ℝ) + 1) y) -
      ((pqToUV p q).2 : ℝ) =
      (hexCoord3 y - ((pqToUV p q).2 : ℝ)) / (2 * (m : ℝ) + 1) := by
    rw [hexSectorPreimage_def]; dsimp [hexCoord3]
    rw [hexCenter_fst_eq_uv, hexCenter_snd_eq_uv]
    push_cast; field_simp [hne, hL.ne']; ring
  rw [hpre2, hpre3]
  set dy : ℝ × ℝ := (hexCoord2 y - ((pqToUV p' q').1 : ℝ), hexCoord3 y - ((pqToUV p' q').2 : ℝ))
  set k : ℕ := (6 - s.val) % 6
  have hk_add_fin : s + ⟨k % 6, Nat.mod_lt _ (by decide)⟩ = 0 := by
    ext; dsimp [Fin.add_def]; fin_cases s <;> decide
  have hk_inv_int : ∀ uv : ℤ × ℤ,
      Nat.iterate rotUVInt s.val (Nat.iterate rotUVInt k uv) = uv := by
    intro uv
    rw [← Function.iterate_add_apply]
    have hs6 : s.val + k = 0 ∨ s.val + k = 6 := by fin_cases s <;> decide
    rcases hs6 with h0 | h6
    · rw [h0]; rfl
    · rw [h6]; dsimp [Nat.iterate, rotUVInt]; ext <;> omega
  have hiter_int : ∀ (n : ℕ) (pq : ℤ × ℤ),
      pqToUV (Nat.iterate hexLatticeRot60 n pq).1 (Nat.iterate hexLatticeRot60 n pq).2 =
        Nat.iterate rotUVInt n (pqToUV pq.1 pq.2) := by
    intro n pq; induction n with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [pqToUV_hexLatticeRot60, ih]; rfl
  have hiter_item : ∀ (n : ℕ) (it : (ℤ × ℤ) × Fin 6),
      Nat.iterate hexShiftStep n it =
        (Nat.iterate hexLatticeRot60 n it.1, it.2 + ⟨n % 6, Nat.mod_lt _ (by decide)⟩) := by
    intro n it; induction n with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, hexShiftStep_def]
      ext
      · rw [Function.iterate_succ_apply']
      · rw [Function.iterate_succ_apply']
      · dsimp [Fin.add_def]; omega
  have hcoord_split1 : hexCoord2 y - ((pqToUV p q).1 : ℝ) =
      ((pqToUV p' q').1 - (pqToUV p q).1 : ℤ) + dy.1 := by dsimp [dy]; push_cast; ring
  have hcoord_split2 : hexCoord3 y - ((pqToUV p q).2 : ℝ) =
      ((pqToUV p' q').2 - (pqToUV p q).2 : ℤ) + dy.2 := by dsimp [dy]; push_cast; ring
  rw [hcoord_split1, hcoord_split2,
    show ((((pqToUV p' q').1 - (pqToUV p q).1 : ℤ) : ℝ) + dy.1) /
      (2 * (m : ℝ) + 1) =
      (1 / (2 * (m : ℝ) + 1)) * (((pqToUV p' q').1 - (pqToUV p q).1 : ℤ) + dy.1) by ring,
    show ((((pqToUV p' q').2 - (pqToUV p q).2 : ℤ) : ℝ) + dy.2) / (2 * (m : ℝ) + 1) =
      (1 / (2 * (m : ℝ) + 1)) * (((pqToUV p' q').2 - (pqToUV p q).2 : ℤ) + dy.2) by ring]
  have hrot_s : hexSectorInteriorUV s
      ((1 / (2 * (m : ℝ) + 1)) * (((pqToUV p' q').1 - (pqToUV p q).1 : ℤ) + dy.1),
       (1 / (2 * (m : ℝ) + 1)) * (((pqToUV p' q').2 - (pqToUV p q).2 : ℤ) + dy.2)) ↔
      hexSectorInteriorUV 0
        ((1 / (2 * (m : ℝ) + 1)) * (Nat.iterate rotUV k
            (((pqToUV p' q').1 - (pqToUV p q).1 : ℤ),
             ((pqToUV p' q').2 - (pqToUV p q).2 : ℤ))).1 +
          (1 / (2 * (m : ℝ) + 1)) * (Nat.iterate rotUV k dy).1,
         (1 / (2 * (m : ℝ) + 1)) * (Nat.iterate rotUV k
            (((pqToUV p' q').1 - (pqToUV p q).1 : ℤ),
             ((pqToUV p' q').2 - (pqToUV p q).2 : ℤ))).2 +
          (1 / (2 * (m : ℝ) + 1)) * (Nat.iterate rotUV k dy).2) := by
    have hrot_s1 := iterate_rotUV_hexSectorInteriorUV k s
      ((1 / (2 * (m : ℝ) + 1)) * (((pqToUV p' q').1 - (pqToUV p q).1 : ℤ) + dy.1),
       (1 / (2 * (m : ℝ) + 1)) * (((pqToUV p' q').2 - (pqToUV p q).2 : ℤ) + dy.2))
    have hrot_vec : Nat.iterate rotUV k
        ((1 / (2 * (m : ℝ) + 1)) * (((pqToUV p' q').1 - (pqToUV p q).1 : ℤ) + dy.1),
         (1 / (2 * (m : ℝ) + 1)) * (((pqToUV p' q').2 - (pqToUV p q).2 : ℤ) + dy.2)) =
        ((1 / (2 * (m : ℝ) + 1)) * (Nat.iterate rotUV k
            ((((pqToUV p' q').1 - (pqToUV p q).1 : ℤ) : ℝ),
             (((pqToUV p' q').2 - (pqToUV p q).2 : ℤ) : ℝ))).1 +
          (1 / (2 * (m : ℝ) + 1)) * (Nat.iterate rotUV k dy).1,
         (1 / (2 * (m : ℝ) + 1)) * (Nat.iterate rotUV k
            ((((pqToUV p' q').1 - (pqToUV p q).1 : ℤ) : ℝ),
             (((pqToUV p' q').2 - (pqToUV p q).2 : ℤ) : ℝ))).2 +
          (1 / (2 * (m : ℝ) + 1)) * (Nat.iterate rotUV k dy).2) := by
      have harg : ((1 / (2 * (m : ℝ) + 1)) * (((pqToUV p' q').1 - (pqToUV p q).1 : ℤ) + dy.1),
          (1 / (2 * (m : ℝ) + 1)) * (((pqToUV p' q').2 - (pqToUV p q).2 : ℤ) + dy.2)) =
          (((1 / (2 * (m : ℝ) + 1)) * (((pqToUV p' q').1 - (pqToUV p q).1 : ℤ) : ℝ),
            (1 / (2 * (m : ℝ) + 1)) * (((pqToUV p' q').2 - (pqToUV p q).2 : ℤ) : ℝ)).1 +
           ((1 / (2 * (m : ℝ) + 1)) * dy.1, (1 / (2 * (m : ℝ) + 1)) * dy.2).1,
           ((1 / (2 * (m : ℝ) + 1)) * (((pqToUV p' q').1 - (pqToUV p q).1 : ℤ) : ℝ),
            (1 / (2 * (m : ℝ) + 1)) * (((pqToUV p' q').2 - (pqToUV p q).2 : ℤ) : ℝ)).2 +
           ((1 / (2 * (m : ℝ) + 1)) * dy.1, (1 / (2 * (m : ℝ) + 1)) * dy.2).2) := by
        ext <;> dsimp <;> ring
      rw [harg, iterate_rotUV_add,
        iterate_rotUV_smul k (1 / (2 * (m : ℝ) + 1))
          ((((pqToUV p' q').1 - (pqToUV p q).1 : ℤ) : ℝ),
           (((pqToUV p' q').2 - (pqToUV p q).2 : ℤ) : ℝ)),
        iterate_rotUV_smul k (1 / (2 * (m : ℝ) + 1)) dy]
    rw [hk_add_fin, hrot_vec] at hrot_s1
    exact hrot_s1.symm
  dsimp only at hrot_s ⊢
  rw [hrot_s]
  have hrot_div : hexSectorInteriorUV 0
      ((1 / (2 * (m : ℝ) + 1)) * (Nat.iterate rotUV k
          (((pqToUV p' q').1 - (pqToUV p q).1 : ℤ),
           ((pqToUV p' q').2 - (pqToUV p q).2 : ℤ))).1 +
        (1 / (2 * (m : ℝ) + 1)) * (Nat.iterate rotUV k dy).1,
       (1 / (2 * (m : ℝ) + 1)) * (Nat.iterate rotUV k
          (((pqToUV p' q').1 - (pqToUV p q).1 : ℤ),
           ((pqToUV p' q').2 - (pqToUV p q).2 : ℤ))).2 +
        (1 / (2 * (m : ℝ) + 1)) * (Nat.iterate rotUV k dy).2) ↔
      0 < (Nat.iterate rotUV k
          (((pqToUV p' q').1 - (pqToUV p q).1 : ℤ),
           ((pqToUV p' q').2 - (pqToUV p q).2 : ℤ))).1 + (Nat.iterate rotUV k dy).1 ∧
      0 < (Nat.iterate rotUV k
          (((pqToUV p' q').1 - (pqToUV p q).1 : ℤ),
           ((pqToUV p' q').2 - (pqToUV p q).2 : ℤ))).2 + (Nat.iterate rotUV k dy).2 ∧
      (Nat.iterate rotUV k
          (((pqToUV p' q').1 - (pqToUV p q).1 : ℤ),
           ((pqToUV p' q').2 - (pqToUV p q).2 : ℤ))).1 + (Nat.iterate rotUV k dy).1 +
        ((Nat.iterate rotUV k
          (((pqToUV p' q').1 - (pqToUV p q).1 : ℤ),
           ((pqToUV p' q').2 - (pqToUV p q).2 : ℤ))).2 + (Nat.iterate rotUV k dy).2) <
        2 * (m : ℝ) + 1 := by
    dsimp [hexSectorInteriorUV]
    have hL1 : ∀ a : ℝ, 0 < (1 / (2 * (m : ℝ) + 1)) * a ↔ 0 < a := fun a ↦
      mul_pos_iff_of_pos_left (div_pos one_pos hL)
    have hL2 : ∀ a : ℝ, (1 / (2 * (m : ℝ) + 1)) * a < 1 ↔ a < 2 * (m : ℝ) + 1 := fun a ↦ by
      rw [one_div, inv_mul_lt_iff₀ hL, mul_one]
    rw [← mul_add, ← mul_add, hL1, hL1, ← mul_add, hL2]
  have hk_int_real : ∀ (uv : ℤ × ℤ),
      Nat.iterate rotUV k (uv.1, uv.2) =
        (((Nat.iterate rotUVInt k uv).1 : ℝ), ((Nat.iterate rotUVInt k uv).2 : ℝ)) := by
    intro uv; induction k with
    | zero => simp
    | succ t ih => simp only [Function.iterate_succ_apply', ih, rotUV_eq_of_int]
  set duv0 : ℤ × ℤ := Nat.iterate rotUVInt k
    ((pqToUV p' q').1 - (pqToUV p q).1, (pqToUV p' q').2 - (pqToUV p q).2)
  have hmod_diff : (((pqToUV p' q').1 - (pqToUV p q).1) -
      ((pqToUV p' q').2 - (pqToUV p q).2)) % 3 = 0 := by
    have h1 := pqToUV_sub_mod_three p' q'; have h2 := pqToUV_sub_mod_three p q; omega
  have hmod_duv0 : (duv0.1 - duv0.2) % 3 = 0 := by
    have hstep : ∀ n (uv : ℤ × ℤ), (uv.1 - uv.2) % 3 = 0 →
        ((Nat.iterate rotUVInt n uv).1 - (Nat.iterate rotUVInt n uv).2) % 3 = 0 := fun n uv h ↦ by
      induction n with
      | zero => exact h
      | succ t ih => rw [Function.iterate_succ_apply']; dsimp [rotUVInt]; omega
    exact hstep k _ hmod_diff
  have hdy_rot : hexSectorInteriorUV (s' - s) (Nat.iterate rotUV k dy) := by
    have hfin' : s' + ⟨k % 6, Nat.mod_lt _ (by decide)⟩ = s' - s := by
      have hkneg : ⟨k % 6, Nat.mod_lt _ (by decide)⟩ = -s := by
        ext; fin_cases s <;> decide
      rw [hkneg]; exact (sub_eq_add_neg s' s).symm
    have hrot_dy := iterate_rotUV_hexSectorInteriorUV k s' dy
    rw [hfin'] at hrot_dy
    exact hrot_dy.mpr hy
  have hduv0_cast : Nat.iterate rotUV k
      ((((pqToUV p' q').1 - (pqToUV p q).1 : ℤ) : ℝ),
       (((pqToUV p' q').2 - (pqToUV p q).2 : ℤ) : ℝ)) =
      ((duv0.1 : ℝ), (duv0.2 : ℝ)) :=
    hk_int_real ((pqToUV p' q').1 - (pqToUV p q).1, (pqToUV p' q').2 - (pqToUV p q).2)
  rw [hrot_div, hduv0_cast, hexShifts0_mem_iff_uv m hmod_duv0 (s' - s) hdy_rot]
  constructor
  · intro hmem
    refine ⟨Nat.iterate hexShiftStep s.val (uvToPQ duv0.1 duv0.2, s' - s),
      by rw [hexShifts_def]; exact List.mem_map.mpr ⟨_, hmem, rfl⟩, ?_, ?_, ?_⟩
    · rw [hiter_item]; dsimp only
      have : ⟨s.val % 6, Nat.mod_lt _ (by decide)⟩ = s := by
        ext; simp [Nat.mod_eq_of_lt s.isLt]
      rw [this]; abel
    · rw [hiter_item]; dsimp only; rw [hiter_int, pqToUV_uvToPQ hmod_duv0]
      exact (congrArg Prod.fst (hk_inv_int ((pqToUV p' q').1 - (pqToUV p q).1,
        (pqToUV p' q').2 - (pqToUV p q).2))).symm
    · rw [hiter_item]; dsimp only; rw [hiter_int, pqToUV_uvToPQ hmod_duv0]
      exact (congrArg Prod.snd (hk_inv_int ((pqToUV p' q').1 - (pqToUV p q).1,
        (pqToUV p' q').2 - (pqToUV p q).2))).symm
  · rintro ⟨item, hmem, hs_eq, hu_eq, hv_eq⟩
    rw [hexShifts_def, List.mem_map] at hmem
    rcases hmem with ⟨it0, hit0, rfl⟩
    rw [hiter_item] at hs_eq hu_eq hv_eq
    dsimp only at hs_eq hu_eq hv_eq
    have hs_fin : ⟨s.val % 6, Nat.mod_lt _ (by decide)⟩ = s := by
      ext; simp [Nat.mod_eq_of_lt s.isLt]
    rw [hs_fin] at hs_eq
    have hit0_s : it0.2 = s' - s := eq_sub_of_add_eq hs_eq
    rw [hiter_int] at hu_eq hv_eq
    have huv_rot : Nat.iterate rotUVInt s.val (pqToUV it0.1.1 it0.1.2) =
        ((pqToUV p' q').1 - (pqToUV p q).1, (pqToUV p' q').2 - (pqToUV p q).2) :=
      Prod.ext hu_eq.symm hv_eq.symm
    have hit0_uv : pqToUV it0.1.1 it0.1.2 = duv0 := by
      have h1 := congrArg (Nat.iterate rotUVInt k) huv_rot
      rw [← Function.iterate_add_apply] at h1
      have hks : k + s.val = 0 ∨ k + s.val = 6 := by fin_cases s <;> decide
      have hid : Nat.iterate rotUVInt (k + s.val) (pqToUV it0.1.1 it0.1.2) =
          pqToUV it0.1.1 it0.1.2 := by
        rcases hks with h | h <;> rw [h]
        · rfl
        · dsimp [Nat.iterate, rotUVInt]; ext <;> omega
      rw [hid] at h1; exact h1
    have hit0_eq : it0 = (uvToPQ duv0.1 duv0.2, s' - s) := by
      have hpq : it0.1 = uvToPQ duv0.1 duv0.2 := by
        ext
        · have := congrArg (fun uv ↦ (uvToPQ uv.1 uv.2).1) hit0_uv
          rwa [uvToPQ_pqToUV] at this
        · have := congrArg (fun uv ↦ (uvToPQ uv.1 uv.2).2) hit0_uv
          rwa [uvToPQ_pqToUV] at this
      exact Prod.ext hpq hit0_s
    rwa [← hit0_eq]

/-! ### 2. Dirac Kernel Convolution Equivalence for `perronFrobeniusHex (2m + 1)` -/

/-- Discrete Dirac transfer kernel `E_{s', s}` for the hexagonal tiling at `Λ = 2m + 1`. -/
def diracKernelHex (m : ℕ) (s' s : Fin 6) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (1 / ((2 * (m : ℝ) + 1) ^ 2))) •
    ((hexShifts m s).map fun item ↦
      if item.2 = s' then Measure.dirac (hexCenter item.1.1 item.1.2) else 0).sum

/-- Two-dimensional convolution Perron–Frobenius operator `(E * ρ)_{s'}(x)` acting on 6-sector
density vectors `ρ : Fin 6 → ℝ × ℝ → ℝ` for odd dilation `Λ = 2m + 1`. -/
def perronFrobeniusHexConv (m : ℕ) (ρ : Fin 6 → ℝ × ℝ → ℝ) (s' : Fin 6) (x : ℝ × ℝ) : ℝ :=
  ∑ s : Fin 6, ∫ z, ρ s (x.1 - z.1, x.2 - z.2) ∂diracKernelHex m s' s

private lemma integral_list_sum_ite_dirac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (l : List ((ℤ × ℤ) × Fin 6)) (s' : Fin 6) (f : ℝ × ℝ → E) :
    ∫ z, f z ∂(l.map fun item ↦
        if item.2 = s' then Measure.dirac (hexCenter item.1.1 item.1.2) else 0).sum =
      (l.map fun item ↦ if item.2 = s' then f (hexCenter item.1.1 item.1.2) else 0).sum := by
  have hint : ∀ xs : List ((ℤ × ℤ) × Fin 6), Integrable f
      (xs.map fun item ↦
        if item.2 = s' then Measure.dirac (hexCenter item.1.1 item.1.2) else 0).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      split_ifs with h
      · exact (integrable_dirac (by simp)).add_measure ih
      · simpa using ih
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    split_ifs with h
    · rw [integral_add_measure (integrable_dirac (by simp)) (hint t), integral_dirac, ih]
    · simpa using ih

theorem integral_diracKernelHex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (m : ℕ) (s' s : Fin 6) (f : ℝ × ℝ → E) :
    ∫ z, f z ∂diracKernelHex m s' s =
      (1 / ((2 * (m : ℝ) + 1) ^ 2)) •
        ((hexShifts m s).map fun item ↦
          if item.2 = s' then f (hexCenter item.1.1 item.1.2) else 0).sum := by
  rw [diracKernelHex, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_list_sum_ite_dirac]

theorem perronFrobeniusHexConv_eq_sum (m : ℕ) (ρ : Fin 6 → ℝ × ℝ → ℝ) (s' : Fin 6) (x : ℝ × ℝ) :
    perronFrobeniusHexConv m ρ s' x =
      (1 / ((2 * (m : ℝ) + 1) ^ 2)) * ∑ s : Fin 6,
        ((hexShifts m s).map fun item ↦
          if item.2 = s' then
            ρ s (x.1 - (hexCenter item.1.1 item.1.2).1, x.2 - (hexCenter item.1.1 item.1.2).2)
          else 0).sum := by
  dsimp [perronFrobeniusHexConv]
  simp only [integral_diracKernelHex, smul_eq_mul, ← Finset.mul_sum]

private lemma hexCenter_add_sectorCenter_mem_hexInterior (p q : ℤ) (s : Fin 6) :
    ((hexCenter p q).1 + (hexSectorCenter s).1,
     (hexCenter p q).2 + (hexSectorCenter s).2) ∈ hexInterior ((p, q), s) := by
  have hne := triThirdHeight_ne_zero
  rw [mem_hexInterior_iff_sectorUV]
  have hy2 : hexCoord2 ((hexCenter p q).1 + (hexSectorCenter s).1,
      (hexCenter p q).2 + (hexSectorCenter s).2) - ((pqToUV p q).1 : ℝ) =
      hexCoord2 (hexSectorCenter s) := by
    dsimp [hexCoord2]; rw [hexCenter_fst_eq_uv, hexCenter_snd_eq_uv]
    push_cast; field_simp [hne]; ring
  have hy3 : hexCoord3 ((hexCenter p q).1 + (hexSectorCenter s).1,
      (hexCenter p q).2 + (hexSectorCenter s).2) - ((pqToUV p q).2 : ℝ) =
      hexCoord3 (hexSectorCenter s) := by
    dsimp [hexCoord3]; rw [hexCenter_fst_eq_uv, hexCenter_snd_eq_uv]
    push_cast; field_simp [hne]; ring
  rw [hy2, hy3]
  have hh := triThirdHeight_pos
  rcases fin6_cases_eq s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [hexCoord2, hexCoord3, hexSectorInteriorUV]
  · rw [hexSectorCenter_zero]; field_simp [hne]; refine ⟨by linarith, by linarith, by linarith⟩
  · rw [hexSectorCenter_one]; field_simp [hne]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [hexSectorCenter_two]; field_simp [hne]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [hexSectorCenter_three]; field_simp [hne]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [hexSectorCenter_four]; field_simp [hne]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [hexSectorCenter_five]; field_simp [hne]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem perronFrobeniusHex_eq_conv_at_sectorCenter (m : ℕ) {ρ : ℝ × ℝ → ℝ}
    (hρ : isPiecewiseConstHex ρ) (idx' : (ℤ × ℤ) × Fin 6) :
    let y := ((hexCenter idx'.1.1 idx'.1.2).1 + (hexSectorCenter idx'.2).1,
              (hexCenter idx'.1.1 idx'.1.2).2 + (hexSectorCenter idx'.2).2)
    perronFrobeniusHex (2 * (m : ℝ) + 1) ρ y =
      perronFrobeniusHexConv m
        (fun s x ↦ ρ (x.1 + (hexSectorCenter s).1, x.2 + (hexSectorCenter s).2))
        idx'.2 (hexCenter idx'.1.1 idx'.1.2) := by
  classical
  intro y
  rcases idx' with ⟨⟨p', q'⟩, s'⟩
  have hy_in : y ∈ hexInterior ((p', q'), s') :=
    hexCenter_add_sectorCenter_mem_hexInterior p' q' s'
  let phi : Fin 6 → ((ℤ × ℤ) × Fin 6) → (ℤ × ℤ) × Fin 6 := fun s item ↦
    (uvToPQ ((pqToUV p' q').1 - (pqToUV item.1.1 item.1.2).1)
            ((pqToUV p' q').2 - (pqToUV item.1.1 item.1.2).2), s)
  have hphi_uv : ∀ s item, pqToUV (phi s item).1.1 (phi s item).1.2 =
      ((pqToUV p' q').1 - (pqToUV item.1.1 item.1.2).1,
       (pqToUV p' q').2 - (pqToUV item.1.1 item.1.2).2) := fun s item ↦ by
    apply pqToUV_uvToPQ
    have h1 := pqToUV_sub_mod_three p' q'; have h2 := pqToUV_sub_mod_three item.1.1 item.1.2
    omega
  have hphi_ctr : ∀ s item,
      hexCenter (phi s item).1.1 (phi s item).1.2 =
        ((hexCenter p' q').1 - (hexCenter item.1.1 item.1.2).1,
         (hexCenter p' q').2 - (hexCenter item.1.1 item.1.2).2) := fun s item ↦ by
    have huv := hphi_uv s item
    have h1 := congrArg Prod.fst huv; have h2 := congrArg Prod.snd huv
    dsimp only at h1 h2
    ext
    · rw [hexCenter_fst_eq_uv, hexCenter_fst_eq_uv, hexCenter_fst_eq_uv, h1, h2]
      push_cast; ring
    · rw [hexCenter_snd_eq_uv, hexCenter_snd_eq_uv, hexCenter_snd_eq_uv, h1, h2]
      push_cast; ring
  let finList : Fin 6 → List ((ℤ × ℤ) × Fin 6) := fun s ↦
    (hexShifts m s).filterMap fun item ↦ if item.2 = s' then some (phi s item) else none
  let S : Finset ((ℤ × ℤ) × Fin 6) := Finset.univ.biUnion fun s : Fin 6 ↦ (finList s).toFinset
  have hS_iff : ∀ idx : (ℤ × ℤ) × Fin 6,
      idx ∈ S ↔ hexSectorPreimage idx (2 * (m : ℝ) + 1) y ∈ hexInterior idx := by
    intro idx
    rw [hexPreimage_mem_hexInterior_iff_shifts m idx ((p', q'), s') hy_in]
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset, finList,
      List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
    constructor
    · rintro ⟨s, item, hmem, hs_eq, rfl⟩
      refine ⟨item, hmem, hs_eq, ?_, ?_⟩
      · have h1 := congrArg Prod.fst (hphi_uv s item); dsimp only at h1; omega
      · have h2 := congrArg Prod.snd (hphi_uv s item); dsimp only at h2; omega
    · rintro ⟨item, hmem, hs_eq, hu, hv⟩
      refine ⟨idx.2, item, hmem, hs_eq, ?_⟩
      have hu' : (pqToUV p' q').1 - (pqToUV item.1.1 item.1.2).1 = (pqToUV idx.1.1 idx.1.2).1 := by
        omega
      have hv' : (pqToUV p' q').2 - (pqToUV item.1.1 item.1.2).2 = (pqToUV idx.1.1 idx.1.2).2 := by
        omega
      have huv_eq : ((pqToUV p' q').1 - (pqToUV item.1.1 item.1.2).1,
          (pqToUV p' q').2 - (pqToUV item.1.1 item.1.2).2) = pqToUV idx.1.1 idx.1.2 :=
        Prod.ext hu' hv'
      have hpq1 := congrArg (fun uv ↦ (uvToPQ uv.1 uv.2).1) huv_eq
      have hpq2 := congrArg (fun uv ↦ (uvToPQ uv.1 uv.2).2) huv_eq
      dsimp only at hpq1 hpq2
      rw [uvToPQ_pqToUV] at hpq1 hpq2
      exact Prod.ext (Prod.ext hpq1 hpq2) rfl
  let val : (ℤ × ℤ) × Fin 6 → ℝ := fun idx ↦
    ρ ((hexCenter idx.1.1 idx.1.2).1 + (hexSectorCenter idx.2).1,
       (hexCenter idx.1.1 idx.1.2).2 + (hexSectorCenter idx.2).2)
  have htsum : perronFrobeniusHex (2 * (m : ℝ) + 1) ρ y =
      ∑ idx ∈ S, (1 / (2 * (m : ℝ) + 1) ^ 2) * val idx := by
    rw [perronFrobeniusHex_def]
    rw [tsum_eq_sum (s := S) (fun idx hidx ↦ by
      have hn : ¬ hexSectorPreimage idx (2 * (m : ℝ) + 1) y ∈ hexInterior idx :=
        mt (hS_iff idx).mpr hidx
      simp [hn])]
    refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    have hin : hexSectorPreimage idx (2 * (m : ℝ) + 1) y ∈ hexInterior idx := (hS_iff idx).mp hidx
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hin h)]
    congr 1
    exact (isPiecewiseConstHex_def ρ).mp hρ idx _ _ hin
      (hexCenter_add_sectorCenter_mem_hexInterior idx.1.1 idx.1.2 idx.2)
  have hphi_inj : ∀ s : Fin 6, ∀ a ∈ (hexShifts m s).filter (fun it ↦ it.2 = s'),
      ∀ b ∈ (hexShifts m s).filter (fun it ↦ it.2 = s'),
      phi s a = phi s b → a = b := by
    intro s a ha b hb heq
    rw [List.mem_filter, decide_eq_true_eq] at ha hb
    have h1 := congrArg (fun idx ↦ pqToUV idx.1.1 idx.1.2) heq
    rw [hphi_uv, hphi_uv] at h1
    have h1a := congrArg Prod.fst h1
    have h1b := congrArg Prod.snd h1
    dsimp only at h1a h1b
    have huv : pqToUV a.1.1 a.1.2 = pqToUV b.1.1 b.1.2 := by ext <;> omega
    have hpq := congrArg (fun uv ↦ uvToPQ uv.1 uv.2) huv
    rw [uvToPQ_pqToUV, uvToPQ_pqToUV] at hpq
    exact Prod.ext hpq (ha.2.trans hb.2.symm)
  have hdisj : Pairwise (fun s₁ s₂ : Fin 6 ↦
      Disjoint (finList s₁).toFinset (finList s₂).toFinset) := by
    intro s₁ s₂ hne; rw [Finset.disjoint_left]; intro idx h1 h2
    simp only [finList, List.mem_toFinset, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq] at h1 h2
    rcases h1 with ⟨_, _, _, rfl⟩; rcases h2 with ⟨_, _, _, hs⟩
    exact hne (congrArg Prod.snd hs).symm
  rw [htsum, Finset.sum_biUnion (fun s₁ _ s₂ _ hne ↦ hdisj hne), perronFrobeniusHexConv_eq_sum]
  have h_out : ∑ s : Fin 6, ∑ idx ∈ (finList s).toFinset, (1 / (2 * (m : ℝ) + 1) ^ 2) * val idx =
      (1 / (2 * (m : ℝ) + 1) ^ 2) * ∑ s : Fin 6, ∑ idx ∈ (finList s).toFinset, val idx := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.mul_sum]
  rw [h_out]; congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hnodup : (finList s).Nodup := by
    have hfilt : ((hexShifts m s).filter (fun it ↦ it.2 = s')).Nodup :=
      (hexShifts_nodup m s).filter _
    have hmap : finList s = ((hexShifts m s).filter (fun it ↦ it.2 = s')).map (phi s) := by
      have hfm : ∀ l : List ((ℤ × ℤ) × Fin 6),
          (l.filterMap fun item ↦ if item.2 = s' then some (phi s item) else none) =
            (l.filter (fun it ↦ it.2 == s')).map (phi s) := fun l ↦ by
        induction l with
        | nil => simp
        | cons a t ih =>
          by_cases ha : a.2 = s'
          · simp [ha, ih]
          · simp [ha, ih]
      exact hfm (hexShifts m s)
    rw [hmap]; exact List.Nodup.map_on (fun a ha b hb h ↦ hphi_inj s a ha b hb h) hfilt
  rw [List.sum_toFinset _ hnodup]
  have hstep : ∀ l : List ((ℤ × ℤ) × Fin 6),
      ((l.filterMap fun item ↦ if item.2 = s' then some (phi s item) else none).map val).sum =
      (l.map fun item ↦
        if item.2 = s' then
          ρ ((hexCenter p' q').1 - (hexCenter item.1.1 item.1.2).1 + (hexSectorCenter s).1,
             (hexCenter p' q').2 - (hexCenter item.1.1 item.1.2).2 + (hexSectorCenter s).2)
        else 0).sum := fun l ↦ by
    induction l with
    | nil => simp
    | cons a t ih =>
      by_cases ha : a.2 = s'
      · simp only [List.filterMap_cons, ha, ↓reduceIte, List.map_cons, List.sum_cons, ih]
        congr 1; dsimp [val]; rw [hphi_ctr s a]
      · simp only [List.filterMap_cons, ha, ↓reduceIte, List.map_cons,
          List.sum_cons, zero_add, ih]
  simpa using hstep (hexShifts m s)

/-! ### 3. Fourier Transfer Matrix & Circulant Spectral Gap -/

/-- The `6 × 6` Fourier transfer matrix `Ẽ(λ)` for the regular hexagonal tiling at odd
`Λ = 2m + 1`. -/
def fourierMatrixHex (m : ℕ) (lam : ℝ × ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun s' s ↦
    (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * ((hexShifts m s).map fun item ↦
      if item.2 = s' then Complex.exp (Complex.I *
        ((lam.1 * (hexCenter item.1.1 item.1.2).1 +
          lam.2 * (hexCenter item.1.1 item.1.2).2 : ℝ) : ℂ)) else 0).sum

@[simp]
theorem fourierMatrixHex_apply (m : ℕ) (lam : ℝ × ℝ) (s' s : Fin 6) :
    fourierMatrixHex m lam s' s =
      (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * ((hexShifts m s).map fun item ↦
        if item.2 = s' then Complex.exp (Complex.I *
          ((lam.1 * (hexCenter item.1.1 item.1.2).1 +
            lam.2 * (hexCenter item.1.1 item.1.2).2 : ℝ) : ℂ)) else 0).sum := by
  dsimp [fourierMatrixHex]

/-- Count of shifts in `hexShifts0 m` landing in sector `s : Fin 6`. -/
def hexOverlapCount (m : ℕ) (s : Fin 6) : ℕ :=
  (hexShifts0 m).countP (fun item ↦ item.2 == s)

theorem hexOverlapCount_def (m : ℕ) (s : Fin 6) :
    hexOverlapCount m s = (hexShifts0 m).countP (fun item ↦ item.2 == s) := by
  dsimp [hexOverlapCount]

theorem fourierMatrixHex_zero (m : ℕ) (s' s : Fin 6) :
    fourierMatrixHex m (0, 0) s' s =
      (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * (hexOverlapCount m (s' - s) : ℂ) := by
  rw [fourierMatrixHex_apply]
  congr 1
  have hs : ∀ (n : ℕ) (x : (ℤ × ℤ) × Fin 6),
      (Nat.iterate hexShiftStep n x).2 = x.2 + ⟨n % 6, Nat.mod_lt _ (by decide)⟩ := by
    intro n x; induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hexShiftStep_def]; dsimp only
      rw [ih]; ext; dsimp [Fin.add_def]; omega
  have hmap : ∀ it : (ℤ × ℤ) × Fin 6,
      ((Nat.iterate hexShiftStep s.val it).2 = s') ↔ (it.2 = s' - s) := by
    intro it
    rw [hs, show ⟨s.val % 6, Nat.mod_lt _ (by decide)⟩ = s from by
      ext; simp [Nat.mod_eq_of_lt s.isLt]]
    exact ⟨fun h ↦ eq_sub_of_add_eq h, fun h ↦ by rw [h, sub_add_cancel]⟩
  have hcount : ∀ l : List ((ℤ × ℤ) × Fin 6),
      ((l.map fun item ↦
          if (Nat.iterate hexShiftStep s.val item).2 = s' then (1 : ℂ) else 0).sum) =
        ((l.countP (fun item ↦ item.2 == s' - s) : ℕ) : ℂ) := fun l ↦ by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, ih, hmap a, beq_iff_eq]
      split_ifs <;> simp [add_comm]
  rw [hexShifts_def, List.map_map]
  simpa [Function.comp_def, hexOverlapCount] using hcount (hexShifts0 m)

private def diagRes (d r : ℕ) : ℕ :=
  (List.range (d + 1)).countP
    (fun a : ℕ ↦ (((((a : ℤ) - ((d : ℤ) - (a : ℤ))) % 3).toNat : ℕ) == r))

private lemma diagRes_add_three (d r : ℕ) (hr : r < 3) :
    diagRes (d + 3) r = diagRes d r + 1 := by
  dsimp [diagRes]
  rw [show d + 3 + 1 = 3 + (d + 1) by omega, List.range_add]
  have happ := List.countP_append
    (p := fun a : ℕ ↦ (((((a : ℤ) - (((d : ℤ) + 3) - (a : ℤ))) % 3).toNat : ℕ) == r))
    (l₁ := List.range 3) (l₂ := (List.range (d + 1)).map (3 + ·))
  rw [happ]
  have hfirst : (List.range 3).countP (fun a : ℕ ↦
      (((((a : ℤ) - (((d : ℤ) + 3) - (a : ℤ))) % 3).toNat : ℕ) == r)) = 1 := by
    have hmod : ∀ a : ℤ, ((a - (((d : ℤ) + 3) - a)) % 3) =
        ((a - (((d % 3 : ℕ) : ℤ) - a)) % 3) := fun a ↦ by omega
    have heq : (List.range 3).countP (fun a : ℕ ↦
        (((((a : ℤ) - (((d : ℤ) + 3) - (a : ℤ))) % 3).toNat : ℕ) == r)) =
        (List.range 3).countP (fun a : ℕ ↦
          (((((a : ℤ) - (((d % 3 : ℕ) : ℤ) - (a : ℤ))) % 3).toNat : ℕ) == r)) := by
      refine List.countP_congr fun a _ ↦ ?_
      simp only [hmod (a : ℤ)]
    rw [heq]
    have hd : d % 3 < 3 := Nat.mod_lt d (by decide)
    have hr3 : r < 3 := hr
    interval_cases (d % 3) <;> interval_cases r <;> decide
  have hsecond : ((List.range (d + 1)).map (fun x ↦ 3 + x)).countP (fun a : ℕ ↦
      (((((a : ℤ) - (((d : ℤ) + 3) - (a : ℤ))) % 3).toNat : ℕ) == r)) =
      (List.range (d + 1)).countP (fun a : ℕ ↦
        (((((a : ℤ) - ((d : ℤ) - (a : ℤ))) % 3).toNat : ℕ) == r)) := by
    rw [List.countP_map]
    refine List.countP_congr fun a _ ↦ ?_
    have heq : (((3 + a : ℕ) : ℤ) - (((d : ℤ) + 3) - ((3 + a : ℕ) : ℤ))) % 3 =
        ((a : ℤ) - ((d : ℤ) - (a : ℤ))) % 3 := by omega
    simp only [Function.comp_def, heq]
  rw [hfirst, hsecond, add_comm]

private lemma diagRes_relations (d : ℕ) :
    diagRes d 1 = diagRes d 2 ∧
    (diagRes d 0 : ℤ) - diagRes d 1 =
      (if d % 3 = 0 then 1 else if d % 3 = 1 then -1 else 0) ∧
    diagRes d 0 + diagRes d 1 + diagRes d 2 = d + 1 := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 3 with hn3 | hn3
    · interval_cases n
      · refine ⟨by decide, ?_, by decide⟩
        change ((diagRes 0 0 : ℤ) - diagRes 0 1) = 1; decide
      · refine ⟨by decide, ?_, by decide⟩
        change ((diagRes 1 0 : ℤ) - diagRes 1 1) = -1; decide
      · refine ⟨by decide, ?_, by decide⟩
        change ((diagRes 2 0 : ℤ) - diagRes 2 1) = 0; decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have hk := ih k (by omega)
      have h0 := diagRes_add_three k 0 (by decide)
      have h1 := diagRes_add_three k 1 (by decide)
      have h2 := diagRes_add_three k 2 (by decide)
      have hm : (k + 3) % 3 = k % 3 := by omega
      rw [h0, h1, h2, hm]
      refine ⟨by omega, ?_, by omega⟩
      split_ifs <;> omega

private lemma sum_range_succ_id'' (n : ℕ) :
    2 * (∑ d ∈ Finset.range n, (d + 1)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma diagRes_sum_relations (n : ℕ) :
    (∑ d ∈ Finset.range n, diagRes d 1) = (∑ d ∈ Finset.range n, diagRes d 2) ∧
    ((∑ d ∈ Finset.range n, (diagRes d 0 : ℤ)) - ∑ d ∈ Finset.range n, (diagRes d 1 : ℤ)) =
      (if n % 3 = 1 then 1 else 0) ∧
    (∑ d ∈ Finset.range n, diagRes d 0) + (∑ d ∈ Finset.range n, diagRes d 1) +
      (∑ d ∈ Finset.range n, diagRes d 2) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hd := diagRes_relations k
    simp only [Finset.sum_range_succ]
    refine ⟨by omega, ?_, ?_⟩
    · have hk1 : (∑ d ∈ Finset.range k, (diagRes d 0 : ℤ)) -
          ∑ d ∈ Finset.range k, (diagRes d 1 : ℤ) = if k % 3 = 1 then 1 else 0 := ih.2.1
      have hd1 := hd.2.1
      have hkm := Nat.mod_lt k (by decide : 0 < 3)
      interval_cases h : k % 3
      · have hk1' : (∑ d ∈ Finset.range k, (diagRes d 0 : ℤ)) -
            ∑ d ∈ Finset.range k, (diagRes d 1 : ℤ) = 0 := by simpa using hk1
        have hd1' : (diagRes k 0 : ℤ) - (diagRes k 1 : ℤ) = 1 := by simpa using hd1
        have h11 : (k + 1) % 3 = 1 := by omega
        simp only [h11, ↓reduceIte]; linarith
      · have hk1' : (∑ d ∈ Finset.range k, (diagRes d 0 : ℤ)) -
            ∑ d ∈ Finset.range k, (diagRes d 1 : ℤ) = 1 := hk1
        have hd1' : (diagRes k 0 : ℤ) - (diagRes k 1 : ℤ) = -1 := by simpa using hd1
        have h1n : ¬ (k + 1) % 3 = 1 := by omega
        simp only [h1n, ↓reduceIte]; linarith
      · have hk1' : (∑ d ∈ Finset.range k, (diagRes d 0 : ℤ)) -
            ∑ d ∈ Finset.range k, (diagRes d 1 : ℤ) = 0 := by simpa using hk1
        have hd1' : (diagRes k 0 : ℤ) - (diagRes k 1 : ℤ) = 0 := by simpa using hd1
        have h2n : ¬ (k + 1) % 3 = 1 := by omega
        simp only [h2n, ↓reduceIte]; linarith
    · have hk_id : (∑ d ∈ Finset.range k, diagRes d 0) + (∑ d ∈ Finset.range k, diagRes d 1) +
          (∑ d ∈ Finset.range k, diagRes d 2) = k * (k + 1) / 2 := ih.2.2
      have hdiv2 : ∀ m : ℕ, 2 ∣ m * (m + 1) := fun m ↦ by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (t + t + 1), by ring⟩
        · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
      have hk2 : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' (hdiv2 k)
      have hk2' : 2 * ((k + 1) * (k + 1 + 1) / 2) = (k + 1) * (k + 1 + 1) :=
        Nat.mul_div_cancel' (hdiv2 (k + 1))
      refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
      calc 2 * ((∑ d ∈ Finset.range k, diagRes d 0 + diagRes k 0) +
            (∑ d ∈ Finset.range k, diagRes d 1 + diagRes k 1) +
            (∑ d ∈ Finset.range k, diagRes d 2 + diagRes k 2))
          = 2 * ((∑ d ∈ Finset.range k, diagRes d 0 + ∑ d ∈ Finset.range k, diagRes d 1 +
              ∑ d ∈ Finset.range k, diagRes d 2) + (diagRes k 0 + diagRes k 1 + diagRes k 2)) := by
            ring
        _ = 2 * (k * (k + 1) / 2 + (k + 1)) := by rw [hk_id, hd.2.2]
        _ = (k + 1) * (k + 1 + 1) := by rw [mul_add, hk2]; ring
        _ = 2 * ((k + 1) * (k + 1 + 1) / 2) := hk2'.symm

private lemma mod3_toNat_eq_iff (z : ℤ) (r : ℕ) :
    ((z % 3).toNat == r) = decide (z % 3 = (r : ℤ)) := by
  have hm0 : 0 ≤ z % 3 := Int.emod_nonneg z (by omega)
  have ht : ((z % 3).toNat : ℤ) = z % 3 := Int.toNat_of_nonneg hm0
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  omega

private lemma list_countP_map_eq_match {d : ℕ} (s : Fin 6)
    (g : ℕ → (ℤ × ℤ) × Fin 6) (rhs : ℕ → Bool)
    (hr : ∀ a ∈ List.range (d + 1), ((g a).2 == s) = rhs a) :
    ((List.range (d + 1)).map g).countP (fun it ↦ it.2 == s) =
      (List.range (d + 1)).countP rhs := by
  rw [List.countP_map]
  exact List.countP_congr fun a ha ↦ by simp only [Function.comp_def]; rw [hr a ha]

private lemma hexDiagLower_countP (d : ℕ) (s : Fin 6) :
    (hexDiagLower d).countP (fun it ↦ it.2 == s) =
      match s.val with
      | 0 => diagRes d 0 | 2 => diagRes d 1 | 4 => diagRes d 2 | _ => 0 := by
  rw [hexDiagLower_def]
  have hr : ∀ a ∈ List.range (d + 1),
      ((let b : ℕ := d - a
        if ((a : ℤ) - (b : ℤ)) % 3 = 0 then (uvToPQ a b, 0)
        else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then (uvToPQ a (b + 1), 2)
        else (uvToPQ (a + 1) b, 4)).2 == s) =
      (match s.val with
        | 0 => (((((a : ℤ) - ((d : ℤ) - (a : ℤ))) % 3).toNat : ℕ) == 0)
        | 2 => (((((a : ℤ) - ((d : ℤ) - (a : ℤ))) % 3).toNat : ℕ) == 1)
        | 4 => (((((a : ℤ) - ((d : ℤ) - (a : ℤ))) % 3).toNat : ℕ) == 2)
        | _ => false) := by
    intro a ha
    rw [List.mem_range, Nat.lt_succ_iff] at ha
    have hda : ((d - a : ℕ) : ℤ) = (d : ℤ) - (a : ℤ) := by omega
    dsimp only; rw [hda]
    set z : ℤ := ((a : ℤ) - ((d : ℤ) - (a : ℤ)))
    rw [mod3_toNat_eq_iff z 0, mod3_toNat_eq_iff z 1, mod3_toNat_eq_iff z 2]
    fin_cases s <;> simp only [Fin.isValue] <;> split_ifs <;> simp_all <;> omega
  rw [list_countP_map_eq_match s _ _ hr]
  fin_cases s <;> simp [diagRes]

private lemma hexDiagUpper_countP (d : ℕ) (s : Fin 6) :
    (hexDiagUpper d).countP (fun it ↦ it.2 == s) =
      match s.val with
      | 3 => diagRes d 0 | 1 => diagRes d 1 | 5 => diagRes d 2 | _ => 0 := by
  rw [hexDiagUpper_def]
  have hr : ∀ a ∈ List.range (d + 1),
      ((let b : ℕ := d - a
        if ((a : ℤ) - (b : ℤ)) % 3 = 0 then (uvToPQ (a + 1) (b + 1), 3)
        else if ((a : ℤ) - (b : ℤ)) % 3 = 1 then (uvToPQ a (b + 1), 1)
        else (uvToPQ (a + 1) b, 5)).2 == s) =
      (match s.val with
        | 3 => (((((a : ℤ) - ((d : ℤ) - (a : ℤ))) % 3).toNat : ℕ) == 0)
        | 1 => (((((a : ℤ) - ((d : ℤ) - (a : ℤ))) % 3).toNat : ℕ) == 1)
        | 5 => (((((a : ℤ) - ((d : ℤ) - (a : ℤ))) % 3).toNat : ℕ) == 2)
        | _ => false) := by
    intro a ha
    rw [List.mem_range, Nat.lt_succ_iff] at ha
    have hda : ((d - a : ℕ) : ℤ) = (d : ℤ) - (a : ℤ) := by omega
    dsimp only; rw [hda]
    set z : ℤ := ((a : ℤ) - ((d : ℤ) - (a : ℤ)))
    rw [mod3_toNat_eq_iff z 0, mod3_toNat_eq_iff z 1, mod3_toNat_eq_iff z 2]
    fin_cases s <;> simp only [Fin.isValue] <;> split_ifs <;> simp_all <;> omega
  rw [list_countP_map_eq_match s _ _ hr]
  fin_cases s <;> simp [diagRes]

private lemma list_flatMap_countP {α : Type*} (l : List ℕ) (f : ℕ → List α) (p : α → Bool) :
    (l.flatMap f).countP p = (l.map fun x ↦ (f x).countP p).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.countP_append, ih]

private lemma list_range_map_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ d ∈ Finset.range n, f d := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ]

theorem hexOverlapCount_relations (m : ℕ) :
    hexOverlapCount m 2 = hexOverlapCount m 4 ∧
    hexOverlapCount m 1 = hexOverlapCount m 5 ∧
    (hexOverlapCount m 0 : ℤ) - hexOverlapCount m 2 =
      (if (2 * m + 1) % 3 = 1 then 1 else 0) ∧
    (hexOverlapCount m 3 : ℤ) - hexOverlapCount m 1 =
      (if (2 * m + 1) % 3 = 2 then 1 else 0) ∧
    hexOverlapCount m 0 + hexOverlapCount m 2 + hexOverlapCount m 4 =
      (2 * m + 1) * (2 * m + 2) / 2 ∧
    hexOverlapCount m 3 + hexOverlapCount m 1 + hexOverlapCount m 5 =
      (2 * m) * (2 * m + 1) / 2 := by
  have heval : ∀ s : Fin 6, hexOverlapCount m s =
      (∑ d ∈ Finset.range (2 * m + 1), (hexDiagLower d).countP (fun it ↦ it.2 == s)) +
      (∑ d ∈ Finset.range (2 * m), (hexDiagUpper d).countP (fun it ↦ it.2 == s)) := fun s ↦ by
    rw [hexOverlapCount, hexShifts0_def, List.countP_append, list_flatMap_countP,
      list_flatMap_countP, list_range_map_sum, list_range_map_sum]
  have hc0 : hexOverlapCount m 0 = ∑ d ∈ Finset.range (2 * m + 1), diagRes d 0 := by
    simp [heval 0, hexDiagLower_countP, hexDiagUpper_countP]
  have hc2 : hexOverlapCount m 2 = ∑ d ∈ Finset.range (2 * m + 1), diagRes d 1 := by
    simp [heval 2, hexDiagLower_countP, hexDiagUpper_countP]
  have hc4 : hexOverlapCount m 4 = ∑ d ∈ Finset.range (2 * m + 1), diagRes d 2 := by
    simp [heval 4, hexDiagLower_countP, hexDiagUpper_countP]
  have hc3 : hexOverlapCount m 3 = ∑ d ∈ Finset.range (2 * m), diagRes d 0 := by
    simp [heval 3, hexDiagLower_countP, hexDiagUpper_countP]
  have hc1 : hexOverlapCount m 1 = ∑ d ∈ Finset.range (2 * m), diagRes d 1 := by
    simp [heval 1, hexDiagLower_countP, hexDiagUpper_countP]
  have hc5 : hexOverlapCount m 5 = ∑ d ∈ Finset.range (2 * m), diagRes d 2 := by
    simp [heval 5, hexDiagLower_countP, hexDiagUpper_countP]
  have s1 := diagRes_sum_relations (2 * m + 1)
  have s2 := diagRes_sum_relations (2 * m)
  rw [hc0, hc2, hc4, hc3, hc1, hc5]
  refine ⟨s1.1, s2.1, by push_cast; exact s1.2.1, ?_, s1.2.2, s2.2.2⟩
  push_cast; rw [s2.2.1]
  have hiff : (2 * m) % 3 = 1 ↔ (2 * m + 1) % 3 = 2 := by omega
  simp [hiff]

/-- Exact circulant eigenvalues of `fourierMatrixHex m (0, 0)` for all `m : ℕ` and `k : Fin 6`. -/
def hexCirculantEigenvalues (m : ℕ) (k : Fin 6) : ℂ :=
  let L2 : ℂ := ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)
  match k.val with
  | 0 => 1
  | 3 => 1 / ((2 * (m : ℝ) + 1 : ℝ) : ℂ)
  | _ =>
    let d0 : ℂ := if (2 * m + 1) % 3 = 1 then 1 else 0
    let d1 : ℂ := if (2 * m + 1) % 3 = 2 then 1 else 0
    (d0 + ((-1 : ℂ) ^ k.val) * d1) / L2

theorem hexCirculantEigenvalues_def (m : ℕ) (k : Fin 6) :
    hexCirculantEigenvalues m k =
      let L2 : ℂ := ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)
      match k.val with
      | 0 => 1
      | 3 => 1 / ((2 * (m : ℝ) + 1 : ℝ) : ℂ)
      | _ =>
        let d0 : ℂ := if (2 * m + 1) % 3 = 1 then 1 else 0
        let d1 : ℂ := if (2 * m + 1) % 3 = 2 then 1 else 0
        (d0 + ((-1 : ℂ) ^ k.val) * d1) / L2 := by
  dsimp [hexCirculantEigenvalues]; rfl

private noncomputable def hexOmega : ℂ :=
  (1 / 2 : ℂ) + (3 / 2 : ℂ) * (triThirdHeight : ℂ) * Complex.I
private lemma hexOmega_sq : hexOmega ^ 2 = hexOmega - 1 := by
  have htri : (triThirdHeight : ℂ) ^ 2 = 1 / 3 := by
    simpa using congrArg ((↑) : ℝ → ℂ) triThirdHeight_sq
  calc hexOmega ^ 2 = (1 / 4 : ℂ) + (3 / 2 : ℂ) * (triThirdHeight : ℂ) * Complex.I +
        (9 / 4 : ℂ) * ((triThirdHeight : ℂ) ^ 2) * (Complex.I ^ 2) := by dsimp [hexOmega]; ring
    _ = hexOmega - 1 := by rw [htri, Complex.I_sq]; dsimp [hexOmega]; ring
private lemma hexOmega_pow_three : hexOmega ^ 3 = -1 := by
  linear_combination (hexOmega + 1) * hexOmega_sq
private lemma hexOmega_pow_six : hexOmega ^ 6 = 1 := by
  linear_combination (hexOmega ^ 3 - 1) * hexOmega_pow_three
private lemma hexOmega_pow_mod_six (n : ℕ) : hexOmega ^ n = hexOmega ^ (n % 6) := by
  conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, hexOmega_pow_six, one_pow, one_mul]
private lemma hexOmega_pow_eval (n : ℕ) : hexOmega ^ n = match n % 6 with
    | 0 => 1 | 1 => hexOmega | 2 => hexOmega - 1
    | 3 => -1 | 4 => -hexOmega | _ => 1 - hexOmega := by
  have h4 : hexOmega ^ 4 = -hexOmega := by linear_combination hexOmega * hexOmega_pow_three
  have h5 : hexOmega ^ 5 = 1 - hexOmega := by linear_combination hexOmega * h4 - hexOmega_sq
  rw [hexOmega_pow_mod_six]; have hlt : n % 6 < 6 := Nat.mod_lt n (by omega)
  interval_cases (n % 6) <;> simp [hexOmega_sq, hexOmega_pow_three, h4, h5]
private lemma starRingEnd_hexOmega : (starRingEnd ℂ) hexOmega = hexOmega ^ 5 := by
  rw [hexOmega_pow_eval (n := 5)]; dsimp [hexOmega]
  simp only [map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma hex3FourierBasis_eq_omega (k s : Fin 6) :
    hex3FourierBasis k s = ((1 / Real.sqrt 6 : ℝ) : ℂ) * hexOmega ^ (k.val * s.val) := by
  rw [hex3FourierBasis_def]; rfl

/-- Spectral decomposition of `fourierMatrixHex m (0, 0)` in the `hex3FourierBasis` eigenbasis,
showing every nontrivial eigenvalue (`k ≠ 0`) has modulus `≤ 1 / (2m + 1) ≤ 1 / 3`. -/
theorem fourierMatrixHex_zero_eigenvalues (m : ℕ) (k : Fin 6) :
    (fourierMatrixHex m (0, 0)).mulVec (fun s ↦ hex3FourierBasis k s) =
      (fun s' ↦ hexCirculantEigenvalues m k * hex3FourierBasis k s') ∧
    (1 ≤ m → k ≠ 0 → ‖hexCirculantEigenvalues m k‖ ≤ 1 / (2 * (m : ℝ) + 1)) := by
  have hL_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hL_ne : ((2 * (m : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hL_pos.ne'
  refine ⟨?_, fun hm hk ↦ ?_⟩
  · ext s'
    simp only [Matrix.mulVec, dotProduct, fourierMatrixHex_zero, hex3FourierBasis_eq_omega]
    rw [← Equiv.sum_comp (Equiv.subLeft s')]
    have hom : ∀ j : Fin 6, hexOmega ^ (k.val * (s' - j).val) * hexOmega ^ (k.val * j.val) =
        hexOmega ^ (k.val * s'.val) := fun j ↦ by
      rw [← pow_add, hexOmega_pow_mod_six, hexOmega_pow_mod_six (n := k.val * s'.val)]
      congr 1; fin_cases k <;> fin_cases s' <;> fin_cases j <;> decide
    have hinv : ∀ j : Fin 6, hexOmega ^ (k.val * (s' - j).val) =
        hexOmega ^ (k.val * s'.val) * hexOmega ^ ((6 - k.val) % 6 * j.val) := fun j ↦ by
      have h1 : hexOmega ^ (k.val * (s' - j).val) * hexOmega ^ (k.val * j.val) =
          hexOmega ^ (k.val * s'.val) := hom j
      have h2 : hexOmega ^ (k.val * j.val) * hexOmega ^ ((6 - k.val) % 6 * j.val) = 1 := by
        rw [← pow_add, hexOmega_pow_mod_six]
        have hd : (k.val * j.val + (6 - k.val) % 6 * j.val) % 6 = 0 := by
          fin_cases k <;> fin_cases j <;> decide
        rw [hd, pow_zero]
      calc hexOmega ^ (k.val * (s' - j).val)
          = hexOmega ^ (k.val * (s' - j).val) *
              (hexOmega ^ (k.val * j.val) * hexOmega ^ ((6 - k.val) % 6 * j.val)) := by
            rw [h2, mul_one]
        _ = (hexOmega ^ (k.val * (s' - j).val) * hexOmega ^ (k.val * j.val)) *
              hexOmega ^ ((6 - k.val) % 6 * j.val) := by ring
        _ = hexOmega ^ (k.val * s'.val) * hexOmega ^ ((6 - k.val) % 6 * j.val) := by rw [h1]
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    have hfact :
        ∑ x : Fin 6, (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * (hexOverlapCount m x : ℂ) *
          (((1 / Real.sqrt 6 : ℝ) : ℂ) * hexOmega ^ (k.val * (s' - x).val)) =
        ((1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) *
          ∑ x : Fin 6, (hexOverlapCount m x : ℂ) * hexOmega ^ ((6 - k.val) % 6 * x.val)) *
          (((1 / Real.sqrt 6 : ℝ) : ℂ) * hexOmega ^ (k.val * s'.val)) := by
      calc ∑ x : Fin 6, (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * (hexOverlapCount m x : ℂ) *
            (((1 / Real.sqrt 6 : ℝ) : ℂ) * hexOmega ^ (k.val * (s' - x).val))
          = ∑ x : Fin 6, ((1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) *
              ((hexOverlapCount m x : ℂ) * hexOmega ^ ((6 - k.val) % 6 * x.val))) *
              (((1 / Real.sqrt 6 : ℝ) : ℂ) * hexOmega ^ (k.val * s'.val)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [hinv x]; ring
        _ = (∑ x : Fin 6, (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) *
              ((hexOverlapCount m x : ℂ) * hexOmega ^ ((6 - k.val) % 6 * x.val))) *
              (((1 / Real.sqrt 6 : ℝ) : ℂ) * hexOmega ^ (k.val * s'.val)) := by
            rw [← Finset.sum_mul]
        _ = ((1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) *
              ∑ x : Fin 6, (hexOverlapCount m x : ℂ) * hexOmega ^ ((6 - k.val) % 6 * x.val)) *
              (((1 / Real.sqrt 6 : ℝ) : ℂ) * hexOmega ^ (k.val * s'.val)) := by
            rw [← Finset.mul_sum]
    rw [hfact]; congr 1
    obtain ⟨h24, h15, hd0, hd1, hsumL, hsumU⟩ := hexOverlapCount_relations m
    have hd0C : (hexOverlapCount m 0 : ℂ) - (hexOverlapCount m 2 : ℂ) =
        if (2 * m + 1) % 3 = 1 then 1 else 0 := by
      have := congrArg ((↑) : ℤ → ℂ) hd0
      push_cast at this; simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero] using this
    have hd1C : (hexOverlapCount m 3 : ℂ) - (hexOverlapCount m 1 : ℂ) =
        if (2 * m + 1) % 3 = 2 then 1 else 0 := by
      have := congrArg ((↑) : ℤ → ℂ) hd1
      push_cast at this; simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero] using this
    have hsumLC : (hexOverlapCount m 0 : ℂ) + (hexOverlapCount m 2 : ℂ) +
        (hexOverlapCount m 4 : ℂ) =
        (((2 * m + 1) * (2 * m + 2) / 2 : ℕ) : ℂ) := by exact_mod_cast hsumL
    have hsumUC : (hexOverlapCount m 3 : ℂ) + (hexOverlapCount m 1 : ℂ) +
        (hexOverlapCount m 5 : ℂ) =
        (((2 * m) * (2 * m + 1) / 2 : ℕ) : ℂ) := by exact_mod_cast hsumU
    have hhalfL : (((2 * m + 1) * (2 * m + 2) / 2 : ℕ) : ℂ) =
        (2 * (m : ℂ) + 1) * ((m : ℂ) + 1) := by
      have hdiv : 2 ∣ (2 * m + 1) * (2 * m + 2) := ⟨(2 * m + 1) * (m + 1), by ring⟩
      rw [Nat.cast_div hdiv (by norm_num)]; push_cast; ring
    have hhalfU : (((2 * m) * (2 * m + 1) / 2 : ℕ) : ℂ) =
        (m : ℂ) * (2 * (m : ℂ) + 1) := by
      have hdiv : 2 ∣ (2 * m) * (2 * m + 1) := ⟨m * (2 * m + 1), by ring⟩
      rw [Nat.cast_div hdiv (by norm_num)]; push_cast; ring
    have h24C : (hexOverlapCount m 4 : ℂ) = (hexOverlapCount m 2 : ℂ) := by exact_mod_cast h24.symm
    have h15C : (hexOverlapCount m 5 : ℂ) = (hexOverlapCount m 1 : ℂ) := by exact_mod_cast h15.symm
    have hv0 : ((0 : Fin 6) : ℕ) = 0 := rfl
    have hv1 : ((1 : Fin 6) : ℕ) = 1 := rfl
    have hv2 : ((2 : Fin 6) : ℕ) = 2 := rfl
    have hv3 : ((3 : Fin 6) : ℕ) = 3 := rfl
    have hv4 : ((4 : Fin 6) : ℕ) = 4 := rfl
    have hv5 : ((5 : Fin 6) : ℕ) = 5 := rfl
    rcases fin6_cases_eq k with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Fin.sum_univ_six, hexCirculantEigenvalues, hexOmega_pow_eval, h24C, h15C,
        hv0, hv1, hv2, hv3, hv4, hv5]
      have htot : (hexOverlapCount m 0 : ℂ) * 1 + (hexOverlapCount m 1 : ℂ) * 1 +
          (hexOverlapCount m 2 : ℂ) * 1 + (hexOverlapCount m 3 : ℂ) * 1 +
          (hexOverlapCount m 2 : ℂ) * 1 + (hexOverlapCount m 1 : ℂ) * 1 =
          (2 * (m : ℂ) + 1) ^ 2 := by
        linear_combination hsumLC + hsumUC + hhalfL + hhalfU - h24C - h15C
      rw [htot]; push_cast at hL_ne ⊢; field_simp [hL_ne]
    · simp only [Fin.sum_univ_six, hexCirculantEigenvalues, hexOmega_pow_eval, h24C, h15C,
        hv0, hv1, hv2, hv3, hv4, hv5]
      norm_num only
      rw [one_div_mul_eq_div]; congr 1
      calc (hexOverlapCount m 0 : ℂ) * 1 + (hexOverlapCount m 1 : ℂ) * (1 - hexOmega) +
            (hexOverlapCount m 2 : ℂ) * (-hexOmega) + (hexOverlapCount m 3 : ℂ) * (-1) +
            (hexOverlapCount m 2 : ℂ) * (hexOmega - 1) + (hexOverlapCount m 1 : ℂ) * hexOmega
          = ((hexOverlapCount m 0 : ℂ) - (hexOverlapCount m 2 : ℂ)) +
              (-1 : ℂ) * ((hexOverlapCount m 3 : ℂ) - (hexOverlapCount m 1 : ℂ)) := by ring
        _ = (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0) +
              (-1 : ℂ) * (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) := by rw [hd0C, hd1C]
    · simp only [Fin.sum_univ_six, hexCirculantEigenvalues, hexOmega_pow_eval, h24C, h15C,
        hv0, hv1, hv2, hv3, hv4, hv5]
      norm_num only
      rw [one_div_mul_eq_div]; congr 1; linear_combination hd0C + hd1C
    · simp only [Fin.sum_univ_six, hexCirculantEigenvalues, hexOmega_pow_eval, h24C, h15C,
        hv0, hv1, hv2, hv3, hv4, hv5]
      have hdiff : (hexOverlapCount m 0 : ℂ) * 1 + (hexOverlapCount m 1 : ℂ) * (-1) +
          (hexOverlapCount m 2 : ℂ) * 1 + (hexOverlapCount m 3 : ℂ) * (-1) +
          (hexOverlapCount m 2 : ℂ) * 1 + (hexOverlapCount m 1 : ℂ) * (-1) =
          (2 * (m : ℂ) + 1) := by
        linear_combination hsumLC - hsumUC + hhalfL - hhalfU - h24C + h15C
      rw [hdiff]; push_cast at hL_ne ⊢; field_simp [hL_ne]
    · simp only [Fin.sum_univ_six, hexCirculantEigenvalues, hexOmega_pow_eval, h24C, h15C,
        hv0, hv1, hv2, hv3, hv4, hv5]
      norm_num only
      rw [one_div_mul_eq_div]; congr 1; linear_combination hd0C + hd1C
    · simp only [Fin.sum_univ_six, hexCirculantEigenvalues, hexOmega_pow_eval, h24C, h15C,
        hv0, hv1, hv2, hv3, hv4, hv5]
      norm_num only
      rw [one_div_mul_eq_div]; congr 1
      calc (hexOverlapCount m 0 : ℂ) * 1 + (hexOverlapCount m 1 : ℂ) * hexOmega +
            (hexOverlapCount m 2 : ℂ) * (hexOmega - 1) + (hexOverlapCount m 3 : ℂ) * (-1) +
            (hexOverlapCount m 2 : ℂ) * (-hexOmega) + (hexOverlapCount m 1 : ℂ) * (1 - hexOmega)
          = ((hexOverlapCount m 0 : ℂ) - (hexOverlapCount m 2 : ℂ)) +
              (-1 : ℂ) * ((hexOverlapCount m 3 : ℂ) - (hexOverlapCount m 1 : ℂ)) := by ring
        _ = (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0) +
              (-1 : ℂ) * (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) := by rw [hd0C, hd1C]
  · have hL_ge3 : (3 : ℝ) ≤ 2 * (m : ℝ) + 1 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hL2_ge : (2 * (m : ℝ) + 1) ≤ (2 * (m : ℝ) + 1) ^ 2 := by nlinarith
    have hbd_even : ∀ c : ℂ, ‖c‖ ≤ 1 →
        ‖c / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)‖ ≤ 1 / (2 * (m : ℝ) + 1) := fun c hc ↦ by
      rw [norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hL_pos.le]
      calc ‖c‖ / (2 * (m : ℝ) + 1) ^ 2
          ≤ 1 / (2 * (m : ℝ) + 1) ^ 2 := div_le_div_of_nonneg_right hc (by positivity)
        _ ≤ 1 / (2 * (m : ℝ) + 1) := one_div_le_one_div_of_le hL_pos hL2_ge
    have hnum_le : ∀ (s : ℂ), ‖s‖ = 1 →
        ‖(if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0) +
          s * (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0)‖ ≤ 1 := fun s hs ↦ by
      have hm3 : (2 * m + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases hmod : (2 * m + 1) % 3 <;> simp [hs]
    rcases fin6_cases_eq k with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hk
    · change ‖((if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0) +
          (-1 : ℂ) ^ 1 * (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0)) /
          ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)‖ ≤ _
      exact hbd_even _ (hnum_le _ (by norm_num))
    · change ‖((if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0) +
          (-1 : ℂ) ^ 2 * (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0)) /
          ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)‖ ≤ _
      exact hbd_even _ (hnum_le _ (by norm_num))
    · change ‖1 / ((2 * (m : ℝ) + 1 : ℝ) : ℂ)‖ ≤ _
      rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hL_pos.le, one_div]
    · change ‖((if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0) +
          (-1 : ℂ) ^ 4 * (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0)) /
          ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)‖ ≤ _
      exact hbd_even _ (hnum_le _ (by norm_num))
    · change ‖((if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0) +
          (-1 : ℂ) ^ 5 * (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0)) /
          ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)‖ ≤ _
      exact hbd_even _ (hnum_le _ (by norm_num))

private lemma hexFourierMatrix_inv_six :
    ((1 / Real.sqrt 6 : ℝ) : ℂ) * ((1 / Real.sqrt 6 : ℝ) : ℂ) = 1 / 6 := by
  rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma hexFourierMatrix_unitary :
    hex3FourierMatrix * hex3FourierMatrixᴴ = 1 ∧ hex3FourierMatrixᴴ * hex3FourierMatrix = 1 := by
  have hunit : ∀ i j : Fin 6,
      (∑ s : Fin 6, hex3FourierBasis i s * star (hex3FourierBasis j s)) =
        (1 : Matrix (Fin 6) (Fin 6) ℂ) i j := fun i j ↦ by
    have horth : (∑ s : Fin 6, (1 / 6 : ℂ) * hexOmega ^ (i.val * s.val + 5 * (j.val * s.val))) =
        (1 : Matrix (Fin 6) (Fin 6) ℂ) i j := by
      fin_cases i <;> fin_cases j <;> dsimp only <;>
        simp only [Matrix.one_apply, Fin.sum_univ_six, hexOmega_pow_eval, Fin.ext_iff,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
          Fin.isValue] <;> norm_num <;> ring
    simp only [hex3FourierBasis_eq_omega, star_mul, star_pow, Complex.star_def, Complex.conj_ofReal,
      starRingEnd_hexOmega, ← pow_mul]
    exact (Finset.sum_congr rfl fun s _ ↦ by
      rw [show (((1 / Real.sqrt 6 : ℝ) : ℂ) * hexOmega ^ (i.val * s.val)) *
          (hexOmega ^ (5 * (j.val * s.val)) * ((1 / Real.sqrt 6 : ℝ) : ℂ)) =
          (((1 / Real.sqrt 6 : ℝ) : ℂ) * ((1 / Real.sqrt 6 : ℝ) : ℂ)) *
            (hexOmega ^ (i.val * s.val) * hexOmega ^ (5 * (j.val * s.val))) by ring,
        hexFourierMatrix_inv_six, ← pow_add]).trans horth
  refine ⟨?_, ?_⟩ <;> ext i j <;>
    simp only [hex3FourierMatrix_def, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · exact hunit i j
  · have hsymm : ∀ a b : Fin 6, hex3FourierBasis a b = hex3FourierBasis b a := fun a b ↦ by
      rw [hex3FourierBasis_eq_omega, hex3FourierBasis_eq_omega, Nat.mul_comm]
    simpa [hsymm, mul_comm, Matrix.one_apply, eq_comm] using hunit j i

theorem hexFourierMatrix_conj_zero (m : ℕ) :
    hex3FourierMatrix * fourierMatrixHex m (0, 0) * hex3FourierMatrixᴴ =
      Matrix.diagonal (hexCirculantEigenvalues m) := by
  have hmul : fourierMatrixHex m (0, 0) * hex3FourierMatrixᴴ =
      hex3FourierMatrixᴴ * Matrix.diagonal (hexCirculantEigenvalues m) := by
    ext s k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hex3FourierMatrix_def,
      hex3FourierBasis_eq_omega, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, star_mul, star_pow, Complex.star_def, Complex.conj_ofReal,
      starRingEnd_hexOmega]
    have hconj : ∀ u : Fin 6,
        (hexOmega ^ 5) ^ (k.val * u.val) = hexOmega ^ ((6 - k.val) % 6 * u.val) := fun u ↦ by
      rw [← pow_mul, hexOmega_pow_mod_six, hexOmega_pow_mod_six (n := (6 - k.val) % 6 * u.val)]
      congr 1; fin_cases k <;> fin_cases u <;> decide
    have hval : hexCirculantEigenvalues m k =
        hexCirculantEigenvalues m ⟨(6 - k.val) % 6, by omega⟩ := by
      fin_cases k <;> simp [hexCirculantEigenvalues] <;> norm_num
    have heig := congrFun (fourierMatrixHex_zero_eigenvalues m ⟨(6 - k.val) % 6, by omega⟩).1 s
    simp only [Matrix.mulVec, dotProduct, hex3FourierBasis_eq_omega] at heig
    rw [hconj s, hval]; simp_rw [hconj]; simpa [mul_comm, mul_left_comm, mul_assoc] using heig
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, hexFourierMatrix_unitary.1, Matrix.one_mul]

theorem fourierMatrixHex_zero_mulVec_one (m : ℕ) :
    (fourierMatrixHex m (0, 0)).mulVec (fun _ ↦ (1 : ℂ)) = fun _ ↦ (1 : ℂ) := by
  have heig := (fourierMatrixHex_zero_eigenvalues m 0).1
  ext s'
  have h0 := congrFun heig s'
  simp only [Matrix.mulVec, dotProduct, hex3FourierBasis_eq_omega, hexCirculantEigenvalues,
    Fin.val_zero, zero_mul, pow_zero, mul_one, one_mul, Fin.isValue] at h0 ⊢
  have hne : ((1 / Real.sqrt 6 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hmul : ((1 / Real.sqrt 6 : ℝ) : ℂ) *
      ∑ x : Fin 6, fourierMatrixHex m (0, 0) s' x =
      ((1 / Real.sqrt 6 : ℝ) : ℂ) * 1 := by
    rw [Finset.mul_sum]; rw [mul_one]; convert h0 using 2 with x; ring
  exact mul_left_cancel₀ hne hmul

end Papers.arxiv_2501_00182

end

