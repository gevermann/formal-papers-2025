module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghavendra N. Bhat, Cristian Cobeli, Shuta
   Iwai, Zimeng Ye, Alexandru Zaharescu, "Twisted aughts of alternating involutions",
   arXiv:2509.17838, https://arxiv.org/abs/2509.17838v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17838.LatticeApprox
public import Papers.arxiv_2509_17838.Orbits2D

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Disk Orbit Perimeter Average and Modular Orbit Tallies

Formalization of Sections 8.4 (`SectionSqrt5`, `TheoremPerimeterOrbitsDisk`) and 8.5
(`Theorem_rmodd`) of `arXiv:2509.17838v1`, under standard Lean axioms:

* **Disk perimeter average (`TheoremPerimeterOrbitsDisk`)**: `avgPerimeterDisk`, piecewise linear
  formulas on the three base sectors (`perimeter2D_sector1`, `perimeter2D_sector2`,
  `perimeter2D_sector3`), 12-sector decomposition of `diskLattice R`,
  `isBigO_sum_perimeter2D_disk`, and `theorem_perimeter_orbits_disk`.
* **Modular orbit tallies (`Theorem_rmodd`)**: `boxOrbits`, `tallyOrbitsModEq`, exact vanishing
  conditions (`tallyOrbitsModEq_eq_zero`), the three asymptotic regimes
  (`tallyOrbitsModEq_odd`, `tallyOrbitsModEq_two_exact`, `tallyOrbitsModEq_four_dvd`), and the
  unified statement `theorem_rmodd`.

Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2509_17838

open Filter Function MeasureTheory Set
open scoped Real

/-! ### 1. Disk Average Perimeter and Piecewise Formulas (`SectionSqrt5`) -/

/-- Average orbit perimeter $\mathrm{Av}_{B_E, P}(R)$ over all lattice points in the closed
Euclidean disk of radius `R`. -/
noncomputable def avgPerimeterDisk (R : ℕ) : ℝ :=
  (∑ x ∈ diskLattice R, (perimeter2D x : ℝ)) / ((diskLattice R).card : ℝ)

theorem avgPerimeterDisk_def :
    avgPerimeterDisk = fun R : ℕ ↦
      (∑ x ∈ diskLattice R, (perimeter2D x : ℝ)) / ((diskLattice R).card : ℝ) :=
  rfl

@[simp]
theorem avgPerimeterDisk_apply (R : ℕ) :
    avgPerimeterDisk R =
      (∑ x ∈ diskLattice R, (perimeter2D x : ℝ)) / ((diskLattice R).card : ℝ) :=
  rfl

private lemma int_natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma perimeter2D_of_signs {x : ℤ × ℤ} {c : ℤ} (hc : 0 ≤ c)
    (h : 2 * ((2 * x.1 - x.2).natAbs + (x.1 + x.2).natAbs + (2 * x.2 - x.1).natAbs) = c.toNat) :
    (perimeter2D x : ℝ) = (c : ℝ) := by
  have hp : perimeter2D x = c.toNat := by simpa [perimeter2D_apply, semiPerimeter2D_apply] using h
  rw [hp, ← Int.cast_natCast, Int.toNat_of_nonneg hc]

/-- On the sector $0 \le x_1 \le x_2 \le 2x_1$, the orbit perimeter equals $4(x_1 + x_2)$. -/
theorem perimeter2D_sector1 {x : ℤ × ℤ} (h12 : x.1 ≤ x.2) (h21 : x.2 ≤ 2 * x.1) :
    (perimeter2D x : ℝ) = 4 * ((x.1 : ℝ) + x.2) := by
  rw [← show ((4 * (x.1 + x.2) : ℤ) : ℝ) = 4 * ((x.1 : ℝ) + x.2) by push_cast; ring]
  refine perimeter2D_of_signs (by omega) ?_
  rcases Int.natAbs_eq (2 * x.1 - x.2) with _ | _ <;>
    rcases Int.natAbs_eq (x.1 + x.2) with _ | _ <;>
    rcases Int.natAbs_eq (2 * x.2 - x.1) with _ | _ <;> omega

/-- On the sector $0 \le 2x_1 \le x_2$, the orbit perimeter equals $4(2x_2 - x_1)$. -/
theorem perimeter2D_sector2 {x : ℤ × ℤ} (h0 : 0 ≤ 2 * x.1) (h12 : 2 * x.1 ≤ x.2) :
    (perimeter2D x : ℝ) = 4 * (2 * (x.2 : ℝ) - x.1) := by
  rw [← show ((4 * (2 * x.2 - x.1) : ℤ) : ℝ) = 4 * (2 * (x.2 : ℝ) - x.1) by push_cast; ring]
  refine perimeter2D_of_signs (by omega) ?_
  rcases Int.natAbs_eq (2 * x.1 - x.2) with _ | _ <;>
    rcases Int.natAbs_eq (x.1 + x.2) with _ | _ <;>
    rcases Int.natAbs_eq (2 * x.2 - x.1) with _ | _ <;> omega

/-- On the sector $x_2 \le -x_1 \le 0$, the orbit perimeter equals $4(x_1 - 2x_2)$. -/
theorem perimeter2D_sector3 {x : ℤ × ℤ} (h21 : x.2 ≤ -x.1) (h10 : -x.1 ≤ 0) :
    (perimeter2D x : ℝ) = 4 * ((x.1 : ℝ) - 2 * x.2) := by
  rw [← show ((4 * (x.1 - 2 * x.2) : ℤ) : ℝ) = 4 * ((x.1 : ℝ) - 2 * x.2) by push_cast; ring]
  refine perimeter2D_of_signs (by omega) ?_
  rcases Int.natAbs_eq (2 * x.1 - x.2) with _ | _ <;>
    rcases Int.natAbs_eq (x.1 + x.2) with _ | _ <;>
    rcases Int.natAbs_eq (2 * x.2 - x.1) with _ | _ <;> omega

/-- Uniform bound `perimeter2D x ≤ 16 * R` for lattice points in `diskLattice R`. -/
theorem perimeter2D_le_of_mem_diskLattice {R : ℝ} (hR : 0 ≤ R) {x : ℤ × ℤ}
    (hx : x ∈ diskLattice R) : (perimeter2D x : ℝ) ≤ 16 * R := by
  have hsq : (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 ≤ R ^ 2 := (mem_diskLattice_iff.mp hx).2
  have hx1 : |(x.1 : ℝ)| ≤ R :=
    (sq_le_sq₀ (abs_nonneg _) hR).mp (by rw [sq_abs]; nlinarith [sq_nonneg (x.2 : ℝ)])
  have hx2 : |(x.2 : ℝ)| ≤ R :=
    (sq_le_sq₀ (abs_nonneg _) hR).mp (by rw [sq_abs]; nlinarith [sq_nonneg (x.1 : ℝ)])
  simp only [perimeter2D_apply, semiPerimeter2D_apply, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
    int_natAbs_cast_real]
  push_cast
  have h1 : |2 * (x.1 : ℝ) - x.2| ≤ 3 * R :=
    le_trans (abs_sub _ _) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  have h2 : |(x.1 : ℝ) + x.2| ≤ 2 * R := le_trans (abs_add_le _ _) (by linarith)
  have h3 : |2 * (x.2 : ℝ) - x.1| ≤ 3 * R :=
    le_trans (abs_sub _ _) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  linarith

/-! ### 2. Twelve-Sector Decomposition and `TheoremPerimeterOrbitsDisk` -/

private def symmOp (k : Fin 4) (x : ℤ × ℤ) : ℤ × ℤ :=
  match k with
  | 0 => x
  | 1 => (x.2, x.1)
  | 2 => (-x.1, -x.2)
  | 3 => (-x.2, -x.1)

private lemma symmOp_zero (x : ℤ × ℤ) : symmOp 0 x = x := rfl
private lemma symmOp_one (x : ℤ × ℤ) : symmOp 1 x = (x.2, x.1) := rfl
private lemma symmOp_two (x : ℤ × ℤ) : symmOp 2 x = (-x.1, -x.2) := rfl
private lemma symmOp_three (x : ℤ × ℤ) : symmOp 3 x = (-x.2, -x.1) := rfl

private lemma symmOp_involutive (k : Fin 4) (x : ℤ × ℤ) : symmOp k (symmOp k x) = x := by
  fin_cases k <;> ext <;> simp [symmOp]

private lemma symmOp_injective (k : Fin 4) : Function.Injective (symmOp k) :=
  fun _ _ h ↦ by simpa [symmOp_involutive] using congrArg (symmOp k) h

private lemma perimeter2D_symmOp (k : Fin 4) (x : ℤ × ℤ) :
    perimeter2D (symmOp k x) = perimeter2D x := by
  fin_cases k
  · rfl
  · exact perimeter2D_swap x
  · exact perimeter2D_neg x
  · simpa [symmOp] using (perimeter2D_neg (x.2, x.1)).trans (perimeter2D_swap x)

private lemma mem_diskLattice_symmOp (k : Fin 4) {R : ℝ} {x : ℤ × ℤ} :
    symmOp k x ∈ diskLattice R ↔ x ∈ diskLattice R := by
  simp only [mem_diskLattice_iff]
  fin_cases k <;> dsimp [symmOp] <;> push_cast <;> ring_nf

private noncomputable def baseSector (i : Fin 3) (R : ℝ) : Finset (ℤ × ℤ) :=
  match i with
  | 0 => latticeInSector R (-1, 1) (2, -1)
  | 1 => latticeInSector R (-2, 1) (1, 0)
  | 2 => latticeInSector R (1, 0) (-1, -1)

private lemma mem_baseSector_zero_iff {R : ℝ} {x : ℤ × ℤ} :
    x ∈ baseSector 0 R ↔ x ∈ diskLattice R ∧ x.1 ≤ x.2 ∧ x.2 ≤ 2 * x.1 := by
  simp only [baseSector, mem_latticeInSector_iff, mem_diskLattice_iff]
  have h1 : (0 : ℝ) ≤ (-1 : ℝ) * x.1 + 1 * x.2 ↔ x.1 ≤ x.2 := by
    rw [show (-1 : ℝ) * x.1 + 1 * x.2 = ((x.2 - x.1 : ℤ) : ℝ) by push_cast; ring]
    exact_mod_cast (sub_nonneg : (0 : ℤ) ≤ x.2 - x.1 ↔ x.1 ≤ x.2)
  have h2 : (0 : ℝ) ≤ 2 * (x.1 : ℝ) + (-1 : ℝ) * x.2 ↔ x.2 ≤ 2 * x.1 := by
    rw [show 2 * (x.1 : ℝ) + (-1 : ℝ) * x.2 = ((2 * x.1 - x.2 : ℤ) : ℝ) by push_cast; ring]
    exact_mod_cast (sub_nonneg : (0 : ℤ) ≤ 2 * x.1 - x.2 ↔ x.2 ≤ 2 * x.1)
  rw [h1, h2, and_assoc]

private lemma mem_baseSector_one_iff {R : ℝ} {x : ℤ × ℤ} :
    x ∈ baseSector 1 R ↔ x ∈ diskLattice R ∧ 0 ≤ x.1 ∧ 2 * x.1 ≤ x.2 := by
  simp only [baseSector, mem_latticeInSector_iff, mem_diskLattice_iff]
  have h1 : (0 : ℝ) ≤ (-2 : ℝ) * x.1 + 1 * x.2 ↔ 2 * x.1 ≤ x.2 := by
    rw [show (-2 : ℝ) * x.1 + 1 * x.2 = ((x.2 - 2 * x.1 : ℤ) : ℝ) by push_cast; ring]
    exact_mod_cast (sub_nonneg : (0 : ℤ) ≤ x.2 - 2 * x.1 ↔ 2 * x.1 ≤ x.2)
  have h2 : (0 : ℝ) ≤ 1 * (x.1 : ℝ) + 0 * x.2 ↔ 0 ≤ x.1 := by
    rw [one_mul, zero_mul, add_zero]; exact_mod_cast Iff.rfl
  rw [h1, h2, and_assoc, and_comm (a := 2 * x.1 ≤ x.2)]

private lemma mem_baseSector_two_iff {R : ℝ} {x : ℤ × ℤ} :
    x ∈ baseSector 2 R ↔ x ∈ diskLattice R ∧ 0 ≤ x.1 ∧ x.2 ≤ -x.1 := by
  simp only [baseSector, mem_latticeInSector_iff, mem_diskLattice_iff]
  have h1 : (0 : ℝ) ≤ 1 * (x.1 : ℝ) + 0 * x.2 ↔ 0 ≤ x.1 := by
    rw [one_mul, zero_mul, add_zero]; exact_mod_cast Iff.rfl
  have h2 : (0 : ℝ) ≤ (-1 : ℝ) * x.1 + (-1 : ℝ) * x.2 ↔ x.2 ≤ -x.1 := by
    rw [show (-1 : ℝ) * x.1 + (-1 : ℝ) * x.2 = ((-x.1 - x.2 : ℤ) : ℝ) by push_cast; ring]
    exact_mod_cast (sub_nonneg : (0 : ℤ) ≤ -x.1 - x.2 ↔ x.2 ≤ -x.1)
  rw [h1, h2, and_assoc]

private lemma mem_sectorImage_iff (i : Fin 3) (k : Fin 4) {R : ℝ} {x : ℤ × ℤ} :
    x ∈ (baseSector i R).image (symmOp k) ↔ symmOp k x ∈ baseSector i R := by
  rw [Finset.mem_image]; constructor
  · rintro ⟨y, hy, rfl⟩; rwa [symmOp_involutive]
  · intro hx; exact ⟨symmOp k x, hx, symmOp_involutive k x⟩

private lemma sectorImage_subset_diskLattice (i : Fin 3) (k : Fin 4) (R : ℝ) :
    (baseSector i R).image (symmOp k) ⊆ diskLattice R := fun x hx ↦ by
  rw [mem_sectorImage_iff] at hx
  have hmem : symmOp k x ∈ diskLattice R := by
    fin_cases i
    · exact (mem_baseSector_zero_iff.mp hx).1
    · exact (mem_baseSector_one_iff.mp hx).1
    · exact (mem_baseSector_two_iff.mp hx).1
  exact (mem_diskLattice_symmOp k).mp hmem

private lemma diskLattice_covered_by_sectors {R : ℝ} {x : ℤ × ℤ} (hx : x ∈ diskLattice R) :
    ∃ p : Fin 3 × Fin 4, x ∈ (baseSector p.1 R).image (symmOp p.2) := by
  have hd : ∀ k : Fin 4, symmOp k x ∈ diskLattice R := fun k ↦ (mem_diskLattice_symmOp k).mpr hx
  have g0 : ∀ k, symmOp k x ∈ diskLattice R →
      (symmOp k x).1 ≤ (symmOp k x).2 → (symmOp k x).2 ≤ 2 * (symmOp k x).1 →
      ∃ p : Fin 3 × Fin 4, x ∈ (baseSector p.1 R).image (symmOp p.2) :=
    fun k hk h1 h2 ↦ ⟨(0, k), (mem_sectorImage_iff 0 k).mpr
      (mem_baseSector_zero_iff.mpr ⟨hk, h1, h2⟩)⟩
  have g1 : ∀ k, symmOp k x ∈ diskLattice R →
      0 ≤ (symmOp k x).1 → 2 * (symmOp k x).1 ≤ (symmOp k x).2 →
      ∃ p : Fin 3 × Fin 4, x ∈ (baseSector p.1 R).image (symmOp p.2) :=
    fun k hk h1 h2 ↦ ⟨(1, k), (mem_sectorImage_iff 1 k).mpr
      (mem_baseSector_one_iff.mpr ⟨hk, h1, h2⟩)⟩
  have g2 : ∀ k, symmOp k x ∈ diskLattice R →
      0 ≤ (symmOp k x).1 → (symmOp k x).2 ≤ -(symmOp k x).1 →
      ∃ p : Fin 3 × Fin 4, x ∈ (baseSector p.1 R).image (symmOp p.2) :=
    fun k hk h1 h2 ↦ ⟨(2, k), (mem_sectorImage_iff 2 k).mpr
      (mem_baseSector_two_iff.mpr ⟨hk, h1, h2⟩)⟩
  by_cases hsum : 0 ≤ x.1 + x.2
  · by_cases h1 : 0 ≤ x.1 <;> by_cases h2 : 0 ≤ x.2
    · by_cases h12 : x.1 ≤ x.2
      · by_cases h21 : x.2 ≤ 2 * x.1
        · exact g0 0 (hd 0) h12 h21
        · exact g1 0 (hd 0) (by rw [symmOp_zero]; exact h1) (by rw [symmOp_zero]; omega)
      · by_cases h12' : x.1 ≤ 2 * x.2
        · exact g0 1 (hd 1) (by rw [symmOp_one]; omega) (by rw [symmOp_one]; omega)
        · exact g1 1 (hd 1) (by rw [symmOp_one]; exact h2) (by rw [symmOp_one]; omega)
    · exact g2 3 (hd 3) (by rw [symmOp_three]; omega) (by rw [symmOp_three]; omega)
    · exact g2 2 (hd 2) (by rw [symmOp_two]; omega) (by rw [symmOp_two]; omega)
    · omega
  · by_cases h1 : x.1 ≤ 0 <;> by_cases h2 : x.2 ≤ 0
    · by_cases h12 : x.2 ≤ x.1
      · by_cases h21 : 2 * x.1 ≤ x.2
        · exact g0 2 (hd 2) (by rw [symmOp_two]; omega) (by rw [symmOp_two]; omega)
        · exact g1 2 (hd 2) (by rw [symmOp_two]; omega) (by rw [symmOp_two]; omega)
      · by_cases h12' : 2 * x.2 ≤ x.1
        · exact g0 3 (hd 3) (by rw [symmOp_three]; omega) (by rw [symmOp_three]; omega)
        · exact g1 3 (hd 3) (by rw [symmOp_three]; omega) (by rw [symmOp_three]; omega)
    · exact g2 1 (hd 1) (by rw [symmOp_one]; omega) (by rw [symmOp_one]; omega)
    · exact g2 0 (hd 0) (by rw [symmOp_zero]; omega) (by rw [symmOp_zero]; omega)
    · omega

private def onSectorRay (x : ℤ × ℤ) : Prop :=
  x.1 = 0 ∨ x.2 = 0 ∨ x.1 = x.2 ∨ x.1 + x.2 = 0 ∨ x.2 = 2 * x.1 ∨ x.1 = 2 * x.2

private instance instDecidableOnSectorRay : DecidablePred onSectorRay := fun x ↦ by
  unfold onSectorRay; infer_instance

private def inStrictSector (p : Fin 3 × Fin 4) (x : ℤ × ℤ) : Prop :=
  match p with
  | (0, 0) => 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < 2 * x.1
  | (0, 1) => 0 < x.2 ∧ x.2 < x.1 ∧ x.1 < 2 * x.2
  | (0, 2) => x.1 < 0 ∧ x.2 < x.1 ∧ 2 * x.1 < x.2
  | (0, 3) => x.2 < 0 ∧ x.1 < x.2 ∧ 2 * x.2 < x.1
  | (1, 0) => 0 < x.1 ∧ 2 * x.1 < x.2
  | (1, 1) => 0 < x.2 ∧ 2 * x.2 < x.1
  | (1, 2) => x.1 < 0 ∧ x.2 < 2 * x.1
  | (1, 3) => x.2 < 0 ∧ x.1 < 2 * x.2
  | (2, 0) => 0 < x.1 ∧ x.2 < 0 ∧ x.1 + x.2 < 0
  | (2, 1) => x.1 < 0 ∧ 0 < x.2 ∧ x.1 + x.2 < 0
  | (2, 2) => x.1 < 0 ∧ 0 < x.2 ∧ 0 < x.1 + x.2
  | (2, 3) => 0 < x.1 ∧ x.2 < 0 ∧ 0 < x.1 + x.2

private lemma inStrictSector_of_mem_sectorImage {R : ℝ} {x : ℤ × ℤ} (hray : ¬ onSectorRay x)
    {p : Fin 3 × Fin 4} (hp : x ∈ (baseSector p.1 R).image (symmOp p.2)) :
    inStrictSector p x := by
  rw [mem_sectorImage_iff] at hp
  rcases p with ⟨i, k⟩
  simp only [onSectorRay, not_or] at hray
  rcases hray with ⟨hx1, hx2, hxy, hsum, hy2x, hx2y⟩
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hi with rfl | rfl | rfl <;>
    [rw [mem_baseSector_zero_iff] at hp; rw [mem_baseSector_one_iff] at hp;
     rw [mem_baseSector_two_iff] at hp] <;>
    (rcases hk with rfl | rfl | rfl | rfl <;>
      simp only [symmOp_zero, symmOp_one, symmOp_two, symmOp_three] at hp <;>
      dsimp [inStrictSector] <;> omega)

private lemma sectorImage_disj {R : ℝ} {x : ℤ × ℤ} (hray : ¬ onSectorRay x)
    {p q : Fin 3 × Fin 4}
    (hp : x ∈ (baseSector p.1 R).image (symmOp p.2))
    (hq : x ∈ (baseSector q.1 R).image (symmOp q.2)) : p = q := by
  have hsp := inStrictSector_of_mem_sectorImage hray hp
  have hsq := inStrictSector_of_mem_sectorImage hray hq
  rcases p with ⟨i, k⟩; rcases q with ⟨j, l⟩
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by fin_cases l <;> simp
  by_cases h1 : 0 < x.1 <;> by_cases h2 : 0 < x.2 <;>
    (rcases hi with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl <;>
      dsimp [inStrictSector] at hsp <;> try omega) <;>
    (rcases hj with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl | rfl <;>
      dsimp [inStrictSector] at hsq <;> first | rfl | omega)

private lemma card_rayDiskPoints_le {R : ℝ} (hR : 1 ≤ R) :
    ((diskLattice R).filter onSectorRay).card ≤ 30 * R := by
  set K : ℤ := ⌈R⌉
  have hK : 0 ≤ K := Int.le_ceil_iff.mpr (by norm_num; linarith)
  set I := Finset.Icc (-K) K
  have hbox : (diskLattice R).filter onSectorRay ⊆ (I ×ˢ I).filter onSectorRay := fun x hx ↦ by
    rw [Finset.mem_filter] at hx ⊢
    have hsq := (mem_diskLattice_iff.mp hx.1).2
    have h1 : |(x.1 : ℝ)| ≤ K :=
      ((sq_le_sq₀ (abs_nonneg _) (by linarith)).mp
        (by rw [sq_abs]; nlinarith [sq_nonneg (x.2 : ℝ)])).trans (Int.le_ceil R)
    have h2 : |(x.2 : ℝ)| ≤ K :=
      ((sq_le_sq₀ (abs_nonneg _) (by linarith)).mp
        (by rw [sq_abs]; nlinarith [sq_nonneg (x.1 : ℝ)])).trans (Int.le_ceil R)
    exact ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr
        ⟨by exact_mod_cast (abs_le.mp h1).1, by exact_mod_cast (abs_le.mp h1).2⟩,
       Finset.mem_Icc.mpr
        ⟨by exact_mod_cast (abs_le.mp h2).1, by exact_mod_cast (abs_le.mp h2).2⟩⟩,
      hx.2⟩
  have hline : ∀ (P : ℤ × ℤ → Prop) [DecidablePred P] (g : ℤ × ℤ → ℤ),
      (∀ x ∈ I ×ˢ I, P x → g x ∈ I) → (∀ x y, P x → P y → g x = g y → x = y) →
      ((I ×ˢ I).filter P).card ≤ I.card := fun P _ g hg hinj ↦
    Finset.card_le_card_of_injOn g
      (fun x hx ↦ hg x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
      (fun x hx y hy hxy ↦ hinj x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy)
  have h_or : ∀ (P Q : ℤ × ℤ → Prop) [DecidablePred P] [DecidablePred Q],
      ((I ×ˢ I).filter (fun x ↦ P x ∨ Q x)).card ≤
        ((I ×ˢ I).filter P).card + ((I ×ˢ I).filter Q).card := fun P _ Q _ ↦
    (Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_union, Finset.mem_filter] at hx ⊢; tauto).trans
      (Finset.card_union_le _ _)
  have hc1 := hline (fun x ↦ x.1 = 0) Prod.snd (fun x hx _ ↦ (Finset.mem_product.mp hx).2)
    (fun _ _ h1 h2 hs ↦ Prod.ext (h1.trans h2.symm) hs)
  have hc2 := hline (fun x ↦ x.2 = 0) Prod.fst (fun x hx _ ↦ (Finset.mem_product.mp hx).1)
    (fun _ _ h1 h2 hs ↦ Prod.ext hs (h1.trans h2.symm))
  have hc3 := hline (fun x ↦ x.1 = x.2) Prod.fst (fun x hx _ ↦ (Finset.mem_product.mp hx).1)
    (fun _ _ h1 h2 hs ↦ Prod.ext hs (by omega))
  have hc4 := hline (fun x ↦ x.1 + x.2 = 0) Prod.fst (fun x hx _ ↦ (Finset.mem_product.mp hx).1)
    (fun _ _ h1 h2 hs ↦ Prod.ext hs (by omega))
  have hc5 := hline (fun x ↦ x.2 = 2 * x.1) Prod.fst (fun x hx _ ↦ (Finset.mem_product.mp hx).1)
    (fun _ _ h1 h2 hs ↦ Prod.ext hs (by omega))
  have hc6 := hline (fun x ↦ x.1 = 2 * x.2) Prod.snd (fun x hx _ ↦ (Finset.mem_product.mp hx).2)
    (fun _ _ h1 h2 hs ↦ Prod.ext (by omega) hs)
  have hcardN : ((diskLattice R).filter onSectorRay).card ≤ 6 * I.card := by
    have h12 : ((I ×ˢ I).filter onSectorRay).card ≤
        ((I ×ˢ I).filter (fun x ↦ x.1 = 0)).card +
        ((I ×ˢ I).filter (fun x ↦ x.2 = 0 ∨ x.1 = x.2 ∨ x.1 + x.2 = 0 ∨
          x.2 = 2 * x.1 ∨ x.1 = 2 * x.2)).card := h_or _ _
    have h23 := h_or (fun x ↦ x.2 = 0)
      (fun x ↦ x.1 = x.2 ∨ x.1 + x.2 = 0 ∨ x.2 = 2 * x.1 ∨ x.1 = 2 * x.2)
    have h34 := h_or (fun x ↦ x.1 = x.2)
      (fun x ↦ x.1 + x.2 = 0 ∨ x.2 = 2 * x.1 ∨ x.1 = 2 * x.2)
    have h45 := h_or (fun x ↦ x.1 + x.2 = 0) (fun x ↦ x.2 = 2 * x.1 ∨ x.1 = 2 * x.2)
    have h56 := h_or (fun x ↦ x.2 = 2 * x.1) (fun x ↦ x.1 = 2 * x.2)
    exact (Finset.card_le_card hbox).trans (by omega)
  have hI : (I.card : ℝ) ≤ 5 * R := by
    rw [Int.card_Icc, show K + 1 - -K = 2 * K + 1 by ring, ← Int.cast_natCast,
      Int.toNat_of_nonneg (by omega)]
    push_cast; linarith [Int.ceil_lt_add_one R]
  calc (((diskLattice R).filter onSectorRay).card : ℝ)
      ≤ 6 * (I.card : ℝ) := by exact_mod_cast hcardN
    _ ≤ 6 * (5 * R) := by linarith
    _ = 30 * R := by ring

/-- Decomposing the perimeter sum over `diskLattice R` into the three base sectors `S₁`, `S₂`,
`S₃` leaves an `O(R ^ 2)` error from boundary overlaps along the 6 rays. -/
theorem exists_abs_sum_perimeter2D_disk_sub_sectors_le :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
      |∑ x ∈ diskLattice R, (perimeter2D x : ℝ) -
        (16 * ∑ x ∈ latticeInSector R (-1, 1) (2, -1), ((x.1 : ℝ) + x.2) +
          16 * ∑ x ∈ latticeInSector R (-2, 1) (1, 0), (2 * (x.2 : ℝ) - x.1) +
          16 * ∑ x ∈ latticeInSector R (1, 0) (-1, -1), ((x.1 : ℝ) - 2 * x.2))| ≤ C * R ^ 2 := by
  refine ⟨5760, fun R hR ↦ ?_⟩
  set D := diskLattice R
  set B := D.filter onSectorRay
  let T : Fin 3 × Fin 4 → Finset (ℤ × ℤ) := fun p ↦ (baseSector p.1 R).image (symmOp p.2)
  have hBsub : B ⊆ D := Finset.filter_subset _ _
  have hdisj : ((Finset.univ : Finset (Fin 3 × Fin 4)) : Set (Fin 3 × Fin 4)).PairwiseDisjoint
      (fun p ↦ T p \ B) := fun p _ q _ hpq ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro x hxp hxq
    rw [Finset.mem_sdiff] at hxp hxq
    have hnot : ¬ onSectorRay x := fun hr ↦ hxp.2 (Finset.mem_filter.mpr
      ⟨sectorImage_subset_diskLattice p.1 p.2 R hxp.1, hr⟩)
    exact hpq (sectorImage_disj hnot hxp.1 hxq.1)
  have hunion : (Finset.univ : Finset (Fin 3 × Fin 4)).biUnion (fun p ↦ T p \ B) = D \ B := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨p, hp, hxB⟩; exact ⟨sectorImage_subset_diskLattice p.1 p.2 R hp, hxB⟩
    · rintro ⟨hxD, hxB⟩; obtain ⟨p, hp⟩ := diskLattice_covered_by_sectors hxD; exact ⟨p, hp, hxB⟩
  have hsum_T : ∀ p : Fin 3 × Fin 4, ∑ x ∈ T p, (perimeter2D x : ℝ) =
      ∑ x ∈ T p \ B, (perimeter2D x : ℝ) + ∑ x ∈ T p ∩ B, (perimeter2D x : ℝ) := fun p ↦ by
    have h1 := Finset.sum_sdiff (Finset.inter_subset_left : T p ∩ B ⊆ T p)
      (f := fun x ↦ (perimeter2D x : ℝ))
    have h2 : T p \ (T p ∩ B) = T p \ B := by ext x; simp
    rw [h2] at h1; linarith
  have hdiff_eq : (∑ p : Fin 3 × Fin 4, ∑ x ∈ T p, (perimeter2D x : ℝ)) -
      ∑ x ∈ D, (perimeter2D x : ℝ) =
      (∑ p : Fin 3 × Fin 4, ∑ x ∈ T p ∩ B, (perimeter2D x : ℝ)) -
        ∑ x ∈ B, (perimeter2D x : ℝ) := by
    have hsum_off : ∑ p : Fin 3 × Fin 4, ∑ x ∈ T p \ B, (perimeter2D x : ℝ) =
        ∑ x ∈ D \ B, (perimeter2D x : ℝ) := by rw [← hunion, Finset.sum_biUnion hdisj]
    have hsum_D : ∑ x ∈ D, (perimeter2D x : ℝ) =
        ∑ x ∈ D \ B, (perimeter2D x : ℝ) + ∑ x ∈ B, (perimeter2D x : ℝ) := by
      rw [← Finset.sum_sdiff hBsub]
    simp_rw [hsum_T, Finset.sum_add_distrib, hsum_off, hsum_D]; ring
  have hsum_B_bd : ∀ S : Finset (ℤ × ℤ), S ⊆ B →
      0 ≤ ∑ x ∈ S, (perimeter2D x : ℝ) ∧ ∑ x ∈ S, (perimeter2D x : ℝ) ≤ (B.card : ℝ) * (16 * R) :=
    fun S hS ↦ ⟨Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _,
      (Finset.sum_le_sum fun x hx ↦
        perimeter2D_le_of_mem_diskLattice (by linarith) (hBsub (hS hx))).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hS)
              (by linarith))⟩
  have hBd_single := hsum_B_bd B Subset.rfl
  have hBd_sum : 0 ≤ ∑ p : Fin 3 × Fin 4, ∑ x ∈ T p ∩ B, (perimeter2D x : ℝ) ∧
      ∑ p : Fin 3 × Fin 4, ∑ x ∈ T p ∩ B, (perimeter2D x : ℝ) ≤ 12 * ((B.card : ℝ) * (16 * R)) :=
    ⟨Finset.sum_nonneg fun p _ ↦ (hsum_B_bd _ Finset.inter_subset_right).1,
      (Finset.sum_le_sum fun p _ ↦ (hsum_B_bd _ Finset.inter_subset_right).2).trans
        (by rw [Finset.sum_const, Finset.card_univ]; norm_num)⟩
  have hcardB : (B.card : ℝ) ≤ 30 * R := card_rayDiskPoints_le hR
  have herr_bd : |∑ x ∈ D, (perimeter2D x : ℝ) -
      ∑ p : Fin 3 × Fin 4, ∑ x ∈ T p, (perimeter2D x : ℝ)| ≤ 5760 * R ^ 2 := by
    rw [abs_sub_comm, hdiff_eq, abs_le]
    have hmul : (B.card : ℝ) * (16 * R) ≤ 480 * R ^ 2 := by nlinarith
    exact ⟨by linarith, by linarith⟩
  have hT_eq : ∑ p : Fin 3 × Fin 4, ∑ x ∈ T p, (perimeter2D x : ℝ) =
      16 * ∑ x ∈ latticeInSector R (-1, 1) (2, -1), ((x.1 : ℝ) + x.2) +
      16 * ∑ x ∈ latticeInSector R (-2, 1) (1, 0), (2 * (x.2 : ℝ) - x.1) +
      16 * ∑ x ∈ latticeInSector R (1, 0) (-1, -1), ((x.1 : ℝ) - 2 * x.2) := by
    have hsum_k : ∀ i : Fin 3, ∑ k : Fin 4, ∑ x ∈ T (i, k), (perimeter2D x : ℝ) =
        4 * ∑ x ∈ baseSector i R, (perimeter2D x : ℝ) := fun i ↦ by
      have hk : ∀ k : Fin 4, ∑ x ∈ T (i, k), (perimeter2D x : ℝ) =
          ∑ x ∈ baseSector i R, (perimeter2D x : ℝ) := fun k ↦ by
        dsimp [T]
        rw [Finset.sum_image (fun _ _ _ _ h ↦ symmOp_injective k h)]
        exact Finset.sum_congr rfl fun x _ ↦ congrArg (Nat.cast : ℕ → ℝ) (perimeter2D_symmOp k x)
      simp_rw [hk, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
    rw [Fintype.sum_prod_type, Fin.sum_univ_three, hsum_k 0, hsum_k 1, hsum_k 2]
    have hs1 : ∑ x ∈ baseSector 0 R, (perimeter2D x : ℝ) =
        4 * ∑ x ∈ latticeInSector R (-1, 1) (2, -1), ((x.1 : ℝ) + x.2) := by
      dsimp [baseSector]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := mem_baseSector_zero_iff.mp hx
      exact perimeter2D_sector1 hx'.2.1 hx'.2.2
    have hs2 : ∑ x ∈ baseSector 1 R, (perimeter2D x : ℝ) =
        4 * ∑ x ∈ latticeInSector R (-2, 1) (1, 0), (2 * (x.2 : ℝ) - x.1) := by
      dsimp [baseSector]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := mem_baseSector_one_iff.mp hx
      exact perimeter2D_sector2 (by omega) hx'.2.2
    have hs3 : ∑ x ∈ baseSector 2 R, (perimeter2D x : ℝ) =
        4 * ∑ x ∈ latticeInSector R (1, 0) (-1, -1), ((x.1 : ℝ) - 2 * x.2) := by
      dsimp [baseSector]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := mem_baseSector_two_iff.mp hx
      exact perimeter2D_sector3 hx'.2.2 (by omega)
    rw [hs1, hs2, hs3]; ring
  rwa [← hT_eq]

/-- Total perimeter sum over `diskLattice R` equals `(8 / 3)(√2 + 2√5) R ^ 3 + O(R ^ 2)`. -/
theorem isBigO_sum_perimeter2D_disk :
    (fun R : ℕ ↦ (∑ x ∈ diskLattice R, (perimeter2D x : ℝ)) -
      (8 / 3 : ℝ) * (Real.sqrt 2 + 2 * Real.sqrt 5) * (R : ℝ) ^ 3) =O[Filter.atTop]
      (fun R : ℕ ↦ (R : ℝ) ^ 2) := by
  have h0 := exists_abs_sum_perimeter2D_disk_sub_sectors_le
  have h1 := exists_abs_sum_latticeInSector_sub_integral_le (-1, 1) (2, -1) (1, 1)
  have h2 := exists_abs_sum_latticeInSector_sub_integral_le (-2, 1) (1, 0) (-1, 2)
  have h3 := exists_abs_sum_latticeInSector_sub_integral_le (1, 0) (-1, -1) (1, -2)
  rcases h0 with ⟨C₀, hC₀⟩; rcases h1 with ⟨C₁, hC₁⟩
  rcases h2 with ⟨C₂, hC₂⟩; rcases h3 with ⟨C₃, hC₃⟩
  refine Asymptotics.IsBigO.of_bound (max C₀ 0 + 16 * (max C₁ 0 + max C₂ 0 + max C₃ 0)) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with R hRN
  have hR : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRN
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := by linarith
  have b0 := (hC₀ R hR).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ (0 : ℝ)) (sq_nonneg _))
  have b1 := (hC₁ R hR).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ (0 : ℝ)) (sq_nonneg _))
  have b2 := (hC₂ R hR).trans (mul_le_mul_of_nonneg_right (le_max_left C₂ (0 : ℝ)) (sq_nonneg _))
  have b3 := (hC₃ R hR).trans (mul_le_mul_of_nonneg_right (le_max_left C₃ (0 : ℝ)) (sq_nonneg _))
  dsimp only at b1 b2 b3
  simp only [one_mul] at b1
  have e2 : ∀ a b : ℝ, -1 * a + 2 * b = 2 * b - a := fun _ _ ↦ by ring
  have e3 : ∀ a b : ℝ, 1 * a + -2 * b = a - 2 * b := fun _ _ ↦ by ring
  simp_rw [e2] at b2; simp_rw [e3] at b3
  rw [integral_rayDiskSector_S1 hR0] at b1
  rw [integral_rayDiskSector_S2 hR0] at b2
  rw [integral_rayDiskSector_S3 hR0] at b3
  set Ssum := ∑ x ∈ diskLattice R, (perimeter2D x : ℝ)
  set I₁ := (R : ℝ) ^ 3 / 3 * ∫ θ in (Real.pi / 4)..(Real.arctan 2), (Real.cos θ + Real.sin θ)
  set I₂ := (R : ℝ) ^ 3 / 3 * ∫ θ in (Real.arctan 2)..(Real.pi / 2), (2 * Real.sin θ - Real.cos θ)
  set I₃ := (R : ℝ) ^ 3 / 3 * ∫ θ in (-Real.pi / 2)..(-Real.pi / 4), (Real.cos θ - 2 * Real.sin θ)
  set S₁ := ∑ x ∈ latticeInSector R (-1, 1) (2, -1), ((x.1 : ℝ) + x.2)
  set S₂ := ∑ x ∈ latticeInSector R (-2, 1) (1, 0), (2 * (x.2 : ℝ) - x.1)
  set S₃ := ∑ x ∈ latticeInSector R (1, 0) (-1, -1), ((x.1 : ℝ) - 2 * x.2)
  have hI : 16 * I₁ + 16 * I₂ + 16 * I₃ =
      (8 / 3 : ℝ) * (Real.sqrt 2 + 2 * Real.sqrt 5) * (R : ℝ) ^ 3 := by
    have hs := sum_sector_angle_integrals
    calc 16 * I₁ + 16 * I₂ + 16 * I₃
        = 16 * ((R : ℝ) ^ 3 / 3) *
            ((∫ θ in (Real.pi / 4)..(Real.arctan 2), (Real.cos θ + Real.sin θ)) +
             (∫ θ in (Real.arctan 2)..(Real.pi / 2), (2 * Real.sin θ - Real.cos θ)) +
             (∫ θ in (-Real.pi / 2)..(-Real.pi / 4), (Real.cos θ - 2 * Real.sin θ))) := by ring
      _ = 16 * ((R : ℝ) ^ 3 / 3) * (Real.sqrt 2 / 2 + Real.sqrt 5) := by rw [hs]
      _ = (8 / 3 : ℝ) * (Real.sqrt 2 + 2 * Real.sqrt 5) * (R : ℝ) ^ 3 := by ring
  have hsplit : Ssum - (8 / 3 : ℝ) * (Real.sqrt 2 + 2 * Real.sqrt 5) * (R : ℝ) ^ 3 =
      (Ssum - (16 * S₁ + 16 * S₂ + 16 * S₃)) +
        (16 * (S₁ - I₁) + 16 * (S₂ - I₂) + 16 * (S₃ - I₃)) := by
    rw [← hI]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq, hsplit]
  have ha1 := abs_add_le (Ssum - (16 * S₁ + 16 * S₂ + 16 * S₃))
    (16 * (S₁ - I₁) + 16 * (S₂ - I₂) + 16 * (S₃ - I₃))
  have ha2 := abs_add_le (16 * (S₁ - I₁) + 16 * (S₂ - I₂)) (16 * (S₃ - I₃))
  have ha3 := abs_add_le (16 * (S₁ - I₁)) (16 * (S₂ - I₂))
  have hm1 : |16 * (S₁ - I₁)| = 16 * |S₁ - I₁| := by rw [abs_mul, abs_of_pos (by norm_num)]
  have hm2 : |16 * (S₂ - I₂)| = 16 * |S₂ - I₂| := by rw [abs_mul, abs_of_pos (by norm_num)]
  have hm3 : |16 * (S₃ - I₃)| = 16 * |S₃ - I₃| := by rw [abs_mul, abs_of_pos (by norm_num)]
  linarith

/-- **Theorem `TheoremPerimeterOrbitsDisk`**: for $R \in \mathbb{N}$, the average perimeter of
orbits with a node in the Euclidean disk $\mathcal{B}_E(R)$ equals
$\frac{8}{3\pi}(\sqrt{2} + 2\sqrt{5}) R + O(1)$. -/
theorem theorem_perimeter_orbits_disk :
    (fun R : ℕ ↦ avgPerimeterDisk R -
      (8 / (3 * Real.pi)) * (Real.sqrt 2 + 2 * Real.sqrt 5) * (R : ℝ)) =O[Filter.atTop]
      (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨Cs, hCs⟩ := isBigO_sum_perimeter2D_disk.bound
  obtain ⟨Cc, hCc⟩ := isBigO_card_diskLattice_sub_pi_mul_sq.bound
  have hN := (Filter.eventually_atTop.mp hCs)
  have hC := (Filter.eventually_atTop.mp (hCc.natCast_atTop))
  rcases hN with ⟨N₁, hN₁⟩
  rcases hC with ⟨N₂, hN₂⟩
  set L : ℝ := (8 / (3 * Real.pi)) * (Real.sqrt 2 + 2 * Real.sqrt 5)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL0 : 0 ≤ L := by positivity
  set N₀ : ℕ := max (max N₁ N₂) (Nat.ceil (2 * max Cc 0 / Real.pi) + 1)
  refine Asymptotics.IsBigO.of_bound ((max Cs 0 + L * max Cc 0) / (Real.pi / 2)) ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with R hRN
  have hR1 : N₁ ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hRN)
  have hR2 : N₂ ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hRN)
  have hR3 : (2 * max Cc 0 / Real.pi) + 1 ≤ (R : ℝ) := by
    have : Nat.ceil (2 * max Cc 0 / Real.pi) + 1 ≤ R := (le_max_right _ _).trans hRN
    have hceil : 2 * max Cc 0 / Real.pi ≤ (Nat.ceil (2 * max Cc 0 / Real.pi) : ℝ) := Nat.le_ceil _
    have hcast : ((Nat.ceil (2 * max Cc 0 / Real.pi) + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast this
    push_cast at hcast; linarith
  have hRpos : (1 : ℝ) ≤ (R : ℝ) := by
    have : (0 : ℝ) ≤ 2 * max Cc 0 / Real.pi := by positivity
    linarith
  have hs := hN₁ R hR1
  have hc := hN₂ R hR2
  simp only [Real.norm_eq_abs, abs_sq, id_eq, abs_of_nonneg (by linarith : (0 : ℝ) ≤ R)] at hs hc
  have hCs' : |∑ x ∈ diskLattice R, (perimeter2D x : ℝ) -
      (8 / 3 : ℝ) * (Real.sqrt 2 + 2 * Real.sqrt 5) * (R : ℝ) ^ 3| ≤ max Cs 0 * (R : ℝ) ^ 2 :=
    hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hCc' : |((diskLattice R).card : ℝ) - Real.pi * (R : ℝ) ^ 2| ≤ max Cc 0 * (R : ℝ) :=
    hc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hcard_lb : (Real.pi / 2) * (R : ℝ) ^ 2 ≤ ((diskLattice R).card : ℝ) := by
    have hlow := (abs_le.mp hCc').1
    have hRcc : max Cc 0 ≤ (Real.pi / 2) * (R : ℝ) := by
      have hdiv : 2 * max Cc 0 / Real.pi ≤ (R : ℝ) := by linarith
      rw [div_le_iff₀ hpi] at hdiv
      linarith
    nlinarith [sq_nonneg (R : ℝ)]
  have hcard_pos : 0 < ((diskLattice R).card : ℝ) := by
    have : 0 < (Real.pi / 2) * (R : ℝ) ^ 2 := by positivity
    linarith
  have hnum_eq : avgPerimeterDisk R - L * (R : ℝ) =
      ((∑ x ∈ diskLattice R, (perimeter2D x : ℝ) -
          (8 / 3 : ℝ) * (Real.sqrt 2 + 2 * Real.sqrt 5) * (R : ℝ) ^ 3) -
        L * (R : ℝ) * (((diskLattice R).card : ℝ) - Real.pi * (R : ℝ) ^ 2)) /
        ((diskLattice R).card : ℝ) := by
    rw [avgPerimeterDisk_apply]
    have hne : ((diskLattice R).card : ℝ) ≠ 0 := hcard_pos.ne'
    dsimp [L]
    field_simp
    ring
  have hnum_bd : |(∑ x ∈ diskLattice R, (perimeter2D x : ℝ) -
        (8 / 3 : ℝ) * (Real.sqrt 2 + 2 * Real.sqrt 5) * (R : ℝ) ^ 3) -
      L * (R : ℝ) * (((diskLattice R).card : ℝ) - Real.pi * (R : ℝ) ^ 2)| ≤
      (max Cs 0 + L * max Cc 0) * (R : ℝ) ^ 2 := by
    calc |_ - _| ≤ |∑ x ∈ diskLattice R, (perimeter2D x : ℝ) -
            (8 / 3 : ℝ) * (Real.sqrt 2 + 2 * Real.sqrt 5) * (R : ℝ) ^ 3| +
          |L * (R : ℝ) * (((diskLattice R).card : ℝ) - Real.pi * (R : ℝ) ^ 2)| := abs_sub _ _
      _ = _ + L * (R : ℝ) * |((diskLattice R).card : ℝ) - Real.pi * (R : ℝ) ^ 2| := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hL0 (by linarith))]
      _ ≤ max Cs 0 * (R : ℝ) ^ 2 + L * (R : ℝ) * (max Cc 0 * (R : ℝ)) :=
          add_le_add hCs' (mul_le_mul_of_nonneg_left hCc' (mul_nonneg hL0 (by linarith)))
      _ = (max Cs 0 + L * max Cc 0) * (R : ℝ) ^ 2 := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, hnum_eq, abs_div,
    abs_of_pos hcard_pos, div_le_iff₀ hcard_pos]
  calc |∑ x ∈ diskLattice R, (perimeter2D x : ℝ) -
          (8 / 3 : ℝ) * (Real.sqrt 2 + 2 * Real.sqrt 5) * (R : ℝ) ^ 3 -
        L * (R : ℝ) * (((diskLattice R).card : ℝ) - Real.pi * (R : ℝ) ^ 2)|
      ≤ (max Cs 0 + L * max Cc 0) * (R : ℝ) ^ 2 := hnum_bd
    _ = ((max Cs 0 + L * max Cc 0) / (Real.pi / 2)) * ((Real.pi / 2) * (R : ℝ) ^ 2) := by
        have hpi2 : Real.pi / 2 ≠ 0 := by positivity
        field_simp
    _ ≤ ((max Cs 0 + L * max Cc 0) / (Real.pi / 2)) * ((diskLattice R).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard_lb (by positivity)

/-! ### 3. Modular Orbit Tallies (`Theorem_rmodd`) -/

/-- Distinct 2D orbits intersecting the lattice square $[0, M]^2 \cap \mathbb{Z}^2$. -/
def boxOrbits (M : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (Finset.Icc 0 (M : ℤ) ×ˢ Finset.Icc 0 (M : ℤ)).image orbit2D

theorem boxOrbits_def :
    boxOrbits = fun M : ℕ ↦
      (Finset.Icc 0 (M : ℤ) ×ˢ Finset.Icc 0 (M : ℤ)).image orbit2D :=
  rfl

@[simp]
theorem mem_boxOrbits_iff {M : ℕ} {o : Finset (ℤ × ℤ)} :
    o ∈ boxOrbits M ↔ ∃ x : ℤ × ℤ, inBox2D M x ∧ orbit2D x = o := by
  simp [boxOrbits, inBox2D_iff, and_assoc]

/-- Tally $N_{r, d}(M)$ of orbits intersecting $[0, M]^2 \cap \mathbb{Z}^2$ whose perimeter is
congruent to `r` modulo `d`. -/
def tallyOrbitsModEq (d r M : ℕ) : ℕ :=
  ((boxOrbits M).filter (fun o ↦ ∃ x ∈ o, perimeter2D x % d = r)).card

theorem tallyOrbitsModEq_def :
    tallyOrbitsModEq = fun d r M : ℕ ↦
      ((boxOrbits M).filter (fun o ↦ ∃ x ∈ o, perimeter2D x % d = r)).card :=
  rfl

@[simp]
theorem tallyOrbitsModEq_apply (d r M : ℕ) :
    tallyOrbitsModEq d r M =
      ((boxOrbits M).filter (fun o ↦ ∃ x ∈ o, perimeter2D x % d = r)).card :=
  rfl

/-- Local decidability predicate for `inFundCone2D`. -/
local instance instDecidableInFundCone2D : DecidablePred inFundCone2D :=
  fun x ↦ decidable_of_iff (0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.2 ≤ 2 * x.1) (inFundCone2D_iff x).symm

/-- `tallyOrbitsModEq d r M` equals the number of fundamental-cone representatives in
$[0, M]^2 \cap \mathbb{Z}^2$ with perimeter congruent to `r` modulo `d`. -/
theorem tallyOrbitsModEq_eq_card_fundCone (d r M : ℕ) :
    tallyOrbitsModEq d r M =
      ((Finset.Icc 0 (M : ℤ) ×ˢ Finset.Icc 0 (M : ℤ)).filter
        (fun x ↦ inFundCone2D x ∧ perimeter2D x % d = r)).card := by
  rw [tallyOrbitsModEq_apply]
  symm
  refine Finset.card_bij (fun x _ ↦ orbit2D x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx ⊢
    exact ⟨mem_boxOrbits_iff.mpr
      ⟨x, (inBox2D_iff M x).mpr ⟨hx.1.1.1, hx.1.1.2, hx.1.2.1, hx.1.2.2⟩, rfl⟩,
      x, mem_orbit2D_self x, hx.2.2⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_filter] at hx hy
    obtain ⟨w, _, hw⟩ := existsUnique_inFundCone2D x
    exact (hw x ⟨mem_orbit2D_self x, hx.2.1⟩).trans
      (hw y ⟨hxy ▸ mem_orbit2D_self y, hy.2.1⟩).symm
  · intro o ho
    simp only [Finset.mem_filter, mem_boxOrbits_iff] at ho
    rcases ho with ⟨⟨w, hwbox, rfl⟩, ⟨z, hz, hzr⟩⟩
    obtain ⟨y, ⟨hy, hyc, hybox⟩, _⟩ := existsUnique_inFundCone2D_of_inBox2D hwbox
    have hyz : perimeter2D y = perimeter2D z :=
      (perimeter2D_eq_of_mem hy).trans (perimeter2D_eq_of_mem hz).symm
    refine ⟨y, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hybox.1, hybox.2.1⟩,
        Finset.mem_Icc.mpr ⟨hybox.2.2.1, hybox.2.2.2⟩⟩, hyc, hyz ▸ hzr⟩),
      orbit2D_eq_of_mem hy⟩

private lemma dvd_mod_of_dvd_of_dvd {k d n : ℕ} (hkd : k ∣ d) (hkn : k ∣ n) : k ∣ n % d :=
  (Nat.dvd_add_right (dvd_mul_of_dvd_left hkd (n / d))).mp ((Nat.div_add_mod n d).symm ▸ hkn)

/-- Exact vanishing of `tallyOrbitsModEq` when `2 ∥ d` and `2 ∤ r`, or `4 ∣ d` and `4 ∤ r`. -/
theorem tallyOrbitsModEq_eq_zero {d r M : ℕ}
    (hzero : (2 ∣ d ∧ ¬ 4 ∣ d ∧ ¬ 2 ∣ r) ∨ (4 ∣ d ∧ ¬ 4 ∣ r)) :
    tallyOrbitsModEq d r M = 0 := by
  rw [tallyOrbitsModEq_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro o _ ho
  rcases ho with ⟨x, _, hxr⟩
  have h4 := four_dvd_perimeter2D x
  rcases hzero with ⟨h2d, _, hn2r⟩ | ⟨h4d, hn4r⟩
  · exact hn2r (hxr ▸ dvd_mod_of_dvd_of_dvd h2d (dvd_trans (by decide : 2 ∣ 4) h4))
  · exact hn4r (hxr ▸ dvd_mod_of_dvd_of_dvd h4d h4)

private lemma perimeter2D_of_inFundCone2D {x : ℤ × ℤ} (hx : inFundCone2D x) :
    (perimeter2D x : ℤ) = 4 * (x.1 + x.2) := by
  rw [inFundCone2D_iff] at hx
  simp only [perimeter2D_apply, semiPerimeter2D_apply]
  rcases Int.natAbs_eq (2 * x.1 - x.2) with ha | ha <;>
    rcases Int.natAbs_eq (x.1 + x.2) with hb | hb <;>
    rcases Int.natAbs_eq (2 * x.2 - x.1) with hc | hc <;> omega

private lemma isBigO_tallyOrbitsModEq_of_modEq {d r q : ℕ} (hr : r < d)
    (hq : 0 < q) (c : ℤ → ℤ)
    (hc : ∀ x₁ m : ℤ, 4 * (x₁ + m) ≡ (r : ℤ) [ZMOD (d : ℤ)] ↔ x₁ ≡ c m [ZMOD (q : ℤ)]) :
    (fun M : ℕ ↦ (tallyOrbitsModEq d r M : ℝ) - (1 / (2 * (q : ℝ))) * (M : ℝ) ^ 2)
      =O[Filter.atTop] (fun M : ℕ ↦ (M : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 9 ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
  set B := Finset.Icc 0 (M : ℤ) ×ˢ Finset.Icc 0 (M : ℤ)
  set F := B.filter (fun x ↦ inFundCone2D x ∧ perimeter2D x % d = r)
  set U := F.filter (fun x ↦ x.1 ≤ x.2)
  set L := F.filter (fun x ↦ x.2 ≤ x.1)
  have hUunionL : U ∪ L = F := by
    ext x; simp only [U, L, Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (h | h) <;> exact h.1, fun hx ↦ (le_total x.1 x.2).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩
  have hUinterL : U ∩ L = F.filter (fun x ↦ x.1 = x.2) := by
    ext x; simp only [U, L, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨⟨h, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨h, le_antisymm h1 h2⟩,
      fun ⟨h, h0⟩ ↦ ⟨⟨h, h0.le⟩, ⟨h, h0.ge⟩⟩⟩
  have hcard_inter : (U ∩ L).card ≤ M + 1 := by
    rw [hUinterL]
    have hinj := Finset.card_le_card_of_injOn Prod.fst
      (s := F.filter (fun x ↦ x.1 = x.2)) (t := Finset.Icc 0 (M : ℤ))
      (fun x hx ↦ (Finset.mem_product.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hx).1).1).1)
      (fun x hx y hy hxy ↦ Prod.ext hxy
        (by have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega))
    refine hinj.trans ?_
    rw [Int.card_Icc, show (M : ℤ) + 1 - 0 = ((M + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  have hcard_UL : L.card = U.card := by
    refine Finset.card_bij (fun x _ ↦ (x.2, x.1)) ?_ ?_ ?_
    · intro x hx; dsimp only [L, U, F, B] at hx ⊢
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, inFundCone2D_iff] at hx ⊢
      exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, ⟨by omega, by omega, by omega⟩,
        by rw [perimeter2D_swap]; exact hx.1.2.2⟩, hx.2⟩
    · intro x _ y _ hxy; exact Prod.ext (Prod.ext_iff.mp hxy).2 (Prod.ext_iff.mp hxy).1
    · intro x hx; dsimp only [L, U, F, B] at hx ⊢
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, inFundCone2D_iff] at hx ⊢
      exact ⟨(x.2, x.1), ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, ⟨by omega, by omega, by omega⟩,
        by rw [perimeter2D_swap]; exact hx.1.2.2⟩, hx.2⟩, rfl⟩
  have hsum_eq : F.card + (U ∩ L).card = 2 * U.card := by
    rw [← hUunionL, Finset.card_union_add_card_inter, hcard_UL, two_mul]
  set U₁ := U.filter (fun x ↦ 1 ≤ x.2)
  have hU1_le : U₁.card ≤ U.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hU_le : U.card ≤ U₁.card + 1 := by
    have hsplit : U ⊆ U₁ ∪ {(0, 0)} := fun x hx ↦ by
      simp only [U₁, U, F, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc, Finset.mem_singleton] at hx ⊢
      by_cases hx2 : 1 ≤ x.2
      · exact Or.inl ⟨hx, hx2⟩
      · exact Or.inr (Prod.ext (by omega) (by omega))
    exact (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans (by simp))
  let fib : ℕ → Finset (ℤ × ℤ) := fun m ↦
    ((Finset.Icc (((m : ℤ) + 1) / 2) (m : ℤ)).filter
      (fun x₁ ↦ x₁ ≡ c m [ZMOD (q : ℤ)])).image (fun x₁ ↦ (x₁, (m : ℤ)))
  have hU1_eq : U₁ = (Finset.Icc 1 M).biUnion fib := by
    ext x; dsimp only [U₁, U, F, B, fib]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_biUnion, Finset.mem_image, inFundCone2D_iff]
    constructor
    · rintro ⟨⟨⟨⟨⟨hx10, hx1M⟩, ⟨hx20, hx2M⟩⟩, ⟨_, hc1, hc2⟩, hper⟩, h12⟩, hx21⟩
      refine ⟨x.2.toNat, ⟨by omega, by omega⟩, x.1, ⟨⟨by omega, by omega⟩, ?_⟩,
        Prod.ext rfl (Int.toNat_of_nonneg hx20)⟩
      rw [Int.toNat_of_nonneg hx20, ← hc,
        ← perimeter2D_of_inFundCone2D ((inFundCone2D_iff x).mpr ⟨hx10, hc1, hc2⟩), Int.ModEq]
      exact_mod_cast hper.trans (Nat.mod_eq_of_lt hr).symm
    · rintro ⟨m, ⟨hm1, hmM⟩, x₁, ⟨⟨hxlo, hxhi⟩, hmod⟩, rfl⟩
      have hcone : inFundCone2D (x₁, (m : ℤ)) :=
        (inFundCone2D_iff _).mpr ⟨by omega, by omega, by omega⟩
      refine ⟨⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hcone, ?_⟩, by omega⟩, by omega⟩
      have hmod' : (perimeter2D (x₁, (m : ℤ)) : ℤ) ≡ (r : ℤ) [ZMOD (d : ℤ)] := by
        rw [perimeter2D_of_inFundCone2D hcone]; exact (hc x₁ m).mpr hmod
      rw [Int.ModEq] at hmod'
      exact Int.natCast_inj.mp (by
        push_cast; rw [hmod', Int.emod_eq_of_lt (Int.natCast_nonneg r) (by exact_mod_cast hr)])
  have hfib_disj : ((Finset.Icc 1 M : Finset ℕ) : Set ℕ).PairwiseDisjoint fib := by
    intro m₁ _ m₂ _ hm; rw [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
    dsimp only [fib] at hx1 hx2; simp only [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h2⟩
    exact hm (Int.ofNat.inj (Prod.ext_iff.mp h2).2).symm
  have hU1_card : (U₁.card : ℝ) = ∑ m ∈ Finset.Icc 1 M,
      (countModEqIcc (((m : ℤ) + 1) / 2) (m : ℤ) (c m) q hq : ℝ) := by
    rw [hU1_eq, Finset.card_biUnion hfib_disj, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [fib]
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1), countModEqIcc_apply]
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      |(countModEqIcc (((m : ℤ) + 1) / 2) (m : ℤ) (c m) q hq : ℝ) -
        (m : ℝ) / (2 * (q : ℝ))| ≤ 2 := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hcnt := abs_countModEqIcc_sub_le (c := c m) hq (by omega : ((m : ℤ) + 1) / 2 ≤ m)
    push_cast at hcnt
    have hhalfZ : |(m : ℤ) - 2 * (((m : ℤ) + 1) / 2)| ≤ 1 := by
      rw [abs_le]; constructor <;> omega
    have hhalf : |((m : ℝ) - ((((m : ℤ) + 1) / 2 : ℤ) : ℝ)) - (m : ℝ) / 2| ≤ 1 / 2 := by
      have hR : |(m : ℝ) - 2 * ((((m : ℤ) + 1) / 2 : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hhalfZ
      rw [show (m : ℝ) - ((((m : ℤ) + 1) / 2 : ℤ) : ℝ) - (m : ℝ) / 2 =
        ((m : ℝ) - 2 * ((((m : ℤ) + 1) / 2 : ℤ) : ℝ)) / 2 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hdiv : |((m : ℝ) - ((((m : ℤ) + 1) / 2 : ℤ) : ℝ)) / q - (m : ℝ) / (2 * (q : ℝ))| ≤
        1 := by
      rw [show ((m : ℝ) - ((((m : ℤ) + 1) / 2 : ℤ) : ℝ)) / q - (m : ℝ) / (2 * (q : ℝ)) =
        (((m : ℝ) - ((((m : ℤ) + 1) / 2 : ℤ) : ℝ)) - (m : ℝ) / 2) / q by ring,
        abs_div, abs_of_pos hqR, div_le_one hqR]
      linarith
    have htri := abs_add_le
      ((countModEqIcc (((m : ℤ) + 1) / 2) (m : ℤ) (c m) q hq : ℝ) -
        ((m : ℝ) - ((((m : ℤ) + 1) / 2 : ℤ) : ℝ)) / q)
      (((m : ℝ) - ((((m : ℤ) + 1) / 2 : ℤ) : ℝ)) / q - (m : ℝ) / (2 * (q : ℝ)))
    rw [show (countModEqIcc (((m : ℤ) + 1) / 2) (m : ℤ) (c m) q hq : ℝ) -
        (m : ℝ) / (2 * (q : ℝ)) =
      ((countModEqIcc (((m : ℤ) + 1) / 2) (m : ℤ) (c m) q hq : ℝ) -
        ((m : ℝ) - ((((m : ℤ) + 1) / 2 : ℤ) : ℝ)) / q) +
      (((m : ℝ) - ((((m : ℤ) + 1) / 2 : ℤ) : ℝ)) / q - (m : ℝ) / (2 * (q : ℝ))) by ring]
    linarith
  have hsum_err1 : |(U₁.card : ℝ) - (1 / (2 * (q : ℝ))) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ)| ≤
      2 * (M : ℝ) := by
    rw [hU1_card, Finset.mul_sum, show ∑ m ∈ Finset.Icc 1 M, 1 / (2 * (q : ℝ)) * (m : ℝ) =
        ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) / (2 * (q : ℝ))) by
      refine Finset.sum_congr rfl fun m _ ↦ by ring, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans
      (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]; linarith))
  have hsum_err2 : |(1 / (2 * (q : ℝ))) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) -
      (1 / (4 * (q : ℝ))) * (M : ℝ) ^ 2| ≤ (M : ℝ) := by
    have hs := abs_sum_Icc_real_sub_le M
    rw [show (1 / (2 * (q : ℝ))) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) -
        (1 / (4 * (q : ℝ))) * (M : ℝ) ^ 2 =
      (1 / (2 * (q : ℝ))) * (∑ m ∈ Finset.Icc 1 M, (m : ℝ) - (M : ℝ) ^ 2 / 2) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    have hinv : 1 / (2 * (q : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact (mul_le_mul hinv hs (abs_nonneg _) (by positivity)).trans (one_mul _).le
  have hU1_err : |(U₁.card : ℝ) - (1 / (4 * (q : ℝ))) * (M : ℝ) ^ 2| ≤ 3 * (M : ℝ) := by
    have htri := abs_add_le
      ((U₁.card : ℝ) - (1 / (2 * (q : ℝ))) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ))
      ((1 / (2 * (q : ℝ))) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) - (1 / (4 * (q : ℝ))) * (M : ℝ) ^ 2)
    rw [show (U₁.card : ℝ) - (1 / (4 * (q : ℝ))) * (M : ℝ) ^ 2 =
      ((U₁.card : ℝ) - (1 / (2 * (q : ℝ))) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ)) +
      ((1 / (2 * (q : ℝ))) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) -
        (1 / (4 * (q : ℝ))) * (M : ℝ) ^ 2) by ring]
    linarith
  have hF_diff : |(F.card : ℝ) - 2 * (U₁.card : ℝ)| ≤ (M : ℝ) + 2 := by
    have hsumR : (F.card : ℝ) + ((U ∩ L).card : ℝ) = 2 * (U.card : ℝ) := by exact_mod_cast hsum_eq
    have hiR : ((U ∩ L).card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hcard_inter
    have h1R : (U₁.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU1_le
    have h2R : (U.card : ℝ) ≤ (U₁.card : ℝ) + 1 := by exact_mod_cast hU_le
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  rw [tallyOrbitsModEq_eq_card_fundCone, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ M)]
  change |(F.card : ℝ) - (1 / (2 * (q : ℝ))) * (M : ℝ) ^ 2| ≤ 9 * (M : ℝ)
  have htri := abs_add_le ((F.card : ℝ) - 2 * (U₁.card : ℝ))
    (2 * ((U₁.card : ℝ) - (1 / (4 * (q : ℝ))) * (M : ℝ) ^ 2))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  rw [show (F.card : ℝ) - (1 / (2 * (q : ℝ))) * (M : ℝ) ^ 2 =
    ((F.card : ℝ) - 2 * (U₁.card : ℝ)) +
    2 * ((U₁.card : ℝ) - (1 / (4 * (q : ℝ))) * (M : ℝ) ^ 2) by ring]
  linarith

/-- Odd modulus case of `Theorem_rmodd`: for `2 ∤ d`, `N_{r, d}(M) = (1 / (2d)) M^2 + O(M)`. -/
theorem tallyOrbitsModEq_odd {d r : ℕ} (hd : 2 ≤ d) (hr : r < d) (hodd : ¬ 2 ∣ d) :
    (fun M : ℕ ↦ (tallyOrbitsModEq d r M : ℝ) - (1 / (2 * (d : ℝ))) * (M : ℝ) ^ 2)
      =O[Filter.atTop] (fun M : ℕ ↦ (M : ℝ)) := by
  have hcop : Nat.Coprime 4 d := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left 2
  have hbez := Nat.gcd_eq_gcd_ab 4 d; rw [hcop.gcd_eq_one] at hbez
  set u : ℤ := Nat.gcdA 4 d; set v : ℤ := Nat.gcdB 4 d
  have huv : 4 * u + (d : ℤ) * v = 1 := by push_cast at hbez; linarith
  refine isBigO_tallyOrbitsModEq_of_modEq hr (by omega)
    (fun m ↦ u * ((r : ℤ) - 4 * m)) fun x₁ m ↦ ?_
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨u * k - v * x₁, by linear_combination u * hk + x₁ * huv⟩,
    fun ⟨k, hk⟩ ↦ ⟨v * ((r : ℤ) - 4 * m) + 4 * k,
      by linear_combination 4 * hk - ((r : ℤ) - 4 * m) * huv⟩⟩

/-- Singly even modulus case of `Theorem_rmodd`: for `2 ∥ d` and `2 ∣ r`,
`N_{r, d}(M) = (1 / d) M^2 + O(M)`. -/
theorem tallyOrbitsModEq_two_exact {d r : ℕ} (hd : 2 ≤ d) (hr : r < d)
    (h2 : 2 ∣ d) (h4 : ¬ 4 ∣ d) (hr2 : 2 ∣ r) :
    (fun M : ℕ ↦ (tallyOrbitsModEq d r M : ℝ) - (1 / (d : ℝ)) * (M : ℝ) ^ 2)
      =O[Filter.atTop] (fun M : ℕ ↦ (M : ℝ)) := by
  rcases h2 with ⟨d', rfl⟩; rcases hr2 with ⟨r', rfl⟩
  have hnd' : ¬ 2 ∣ d' := fun ⟨t, ht⟩ ↦ h4 ⟨t, by omega⟩
  have hd'0 : 0 < d' := by omega
  have hcop : Nat.Coprime 2 d' := Nat.prime_two.coprime_iff_not_dvd.mpr hnd'
  have hbez := Nat.gcd_eq_gcd_ab 2 d'; rw [hcop.gcd_eq_one] at hbez
  set u : ℤ := Nat.gcdA 2 d'; set v : ℤ := Nat.gcdB 2 d'
  have huv : 2 * u + (d' : ℤ) * v = 1 := by push_cast at hbez; linarith
  have hc : ∀ x₁ m : ℤ,
      4 * (x₁ + m) ≡ ((2 * r' : ℕ) : ℤ) [ZMOD ((2 * d' : ℕ) : ℤ)] ↔
        x₁ ≡ u * ((r' : ℤ) - 2 * m) [ZMOD (d' : ℤ)] := fun x₁ m ↦ by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨u * k - v * x₁, by
        have hk' : (r' : ℤ) - 2 * (x₁ + m) = (d' : ℤ) * k := by push_cast at hk; linarith
        linear_combination u * hk' + x₁ * huv⟩,
      fun ⟨k, hk⟩ ↦ ⟨v * ((r' : ℤ) - 2 * m) + 2 * k, by
        push_cast; linear_combination 4 * hk - 2 * ((r' : ℤ) - 2 * m) * huv⟩⟩
  have hO := isBigO_tallyOrbitsModEq_of_modEq hr hd'0 _ hc
  have hcast : ((2 * d' : ℕ) : ℝ) = 2 * (d' : ℝ) := by push_cast; ring
  simpa only [hcast] using hO

/-- Divisible-by-4 modulus case of `Theorem_rmodd`: for `4 ∣ d` and `4 ∣ r`,
`N_{r, d}(M) = (2 / d) M^2 + O(M)`. -/
theorem tallyOrbitsModEq_four_dvd {d r : ℕ} (hd : 2 ≤ d) (hr : r < d)
    (h4 : 4 ∣ d) (hr4 : 4 ∣ r) :
    (fun M : ℕ ↦ (tallyOrbitsModEq d r M : ℝ) - (2 / (d : ℝ)) * (M : ℝ) ^ 2)
      =O[Filter.atTop] (fun M : ℕ ↦ (M : ℝ)) := by
  rcases h4 with ⟨d'', rfl⟩; rcases hr4 with ⟨r'', rfl⟩
  have hd''0 : 0 < d'' := by omega
  have hc : ∀ x₁ m : ℤ,
      4 * (x₁ + m) ≡ ((4 * r'' : ℕ) : ℤ) [ZMOD ((4 * d'' : ℕ) : ℤ)] ↔
        x₁ ≡ (r'' : ℤ) - m [ZMOD (d'' : ℤ)] := fun x₁ m ↦ by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by push_cast at hk; linarith⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by push_cast; linarith⟩⟩
  have hO := isBigO_tallyOrbitsModEq_of_modEq hr hd''0 _ hc
  have hd''R : (d'' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd''0.ne'
  have hcoeff : 1 / (2 * (d'' : ℝ)) = 2 / ((4 * d'' : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  simpa only [hcoeff] using hO

/-- **Theorem `Theorem_rmodd`**: for integers `d ≥ 2`, `0 ≤ r ≤ d - 1`, and `M ≥ 1`, the tally
`N_{r, d}(M)` of orbits intersecting `[0, M]^2 ∩ ℤ^2` with perimeter congruent to `r` modulo `d`
vanishes when `(2 ∥ d ∧ 2 ∤ r) ∨ (4 ∣ d ∧ 4 ∤ r)` and satisfies `(1 / d) M^2 + O(M)` if
`2 ∥ d ∧ 2 ∣ r`, `(2 / d) M^2 + O(M)` if `4 ∣ d ∧ 4 ∣ r`, and `(1 / (2d)) M^2 + O(M)`
if `2 ∤ d`. -/
theorem theorem_rmodd {d r : ℕ} (hd : 2 ≤ d) (hr : r < d) :
    (((2 ∣ d ∧ ¬ 4 ∣ d ∧ ¬ 2 ∣ r) ∨ (4 ∣ d ∧ ¬ 4 ∣ r)) →
      ∀ M : ℕ, 1 ≤ M → tallyOrbitsModEq d r M = 0) ∧
    (2 ∣ d ∧ ¬ 4 ∣ d ∧ 2 ∣ r →
      (fun M : ℕ ↦ (tallyOrbitsModEq d r M : ℝ) - (1 / (d : ℝ)) * (M : ℝ) ^ 2)
        =O[Filter.atTop] (fun M : ℕ ↦ (M : ℝ))) ∧
    (4 ∣ d ∧ 4 ∣ r →
      (fun M : ℕ ↦ (tallyOrbitsModEq d r M : ℝ) - (2 / (d : ℝ)) * (M : ℝ) ^ 2)
        =O[Filter.atTop] (fun M : ℕ ↦ (M : ℝ))) ∧
    (¬ 2 ∣ d →
      (fun M : ℕ ↦ (tallyOrbitsModEq d r M : ℝ) - (1 / (2 * (d : ℝ))) * (M : ℝ) ^ 2)
        =O[Filter.atTop] (fun M : ℕ ↦ (M : ℝ))) :=
  ⟨fun hz _M _hM ↦ tallyOrbitsModEq_eq_zero hz,
   fun ⟨h2, h4, hr2⟩ ↦ tallyOrbitsModEq_two_exact hd hr h2 h4 hr2,
   fun ⟨h4, hr4⟩ ↦ tallyOrbitsModEq_four_dvd hd hr h4 hr4,
   fun hodd ↦ tallyOrbitsModEq_odd hd hr hodd⟩

end Papers.arxiv_2509_17838
