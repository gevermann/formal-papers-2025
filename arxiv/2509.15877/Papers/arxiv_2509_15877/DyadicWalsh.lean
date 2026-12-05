module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer, "The
   star discrepancy of a union of randomly digitally shifted Korobov polynomial lattice point
   sets depends polynomially on the dimension", arXiv:2509.15877 (v2),
   https://arxiv.org/abs/2509.15877, DOI: https://doi.org/10.1016/j.jco.2026.102032. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumberTheory.BracketingCover.Discrepancy
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.WalshBasis
import Mathlib.Data.Nat.Bitwise
/-!
# Dyadic Grids, Digital Shifts, and Dyadic Walsh Functions (`arXiv:2509.15877v2`)

Foundational dyadic grids, signed normalized local discrepancy, depth-$m$ digital shifts, and
real-valued base-$2$ Walsh functions in `Papers.«arxiv-2509.15877»` for Josef Dick and Friedrich
Pillichshammer, *The star discrepancy of a union of randomly digitally shifted Korobov polynomial
lattice point sets depends polynomially on the dimension* (`arXiv:2509.15877v2`,
`Lat_Star_Dis_acc.tex`, Section 1.1 and Section 2.1).

## Main declarations

* `Papers.«arxiv-2509.15877».dyadicGrid`, `Papers.«arxiv-2509.15877».dyadicClosedGrid`,
  `Papers.«arxiv-2509.15877».dyadicGridCube`, `Papers.«arxiv-2509.15877».dyadicClosedGridCube`:
  one-dimensional and $s$-dimensional dyadic grids $\mathbb{Q}_{2^m}$ and
  $\overline{\mathbb{Q}}_{2^m}$.
* `Papers.«arxiv-2509.15877».signedLocalDiscrepancy`: signed normalized local discrepancy
  $\Delta(P, J) = A(J, P) / N - \lambda(J)$ bridged to `normLocalDiscrepancy`.
* `Papers.«arxiv-2509.15877».digitalShift`, `Papers.«arxiv-2509.15877».digitalShiftVec`,
  `Papers.«arxiv-2509.15877».digitalShiftPointSet`: depth-$m$ dyadic digital shifts
  $x \oplus \sigma$, $\bm{x} \oplus \bm{\sigma}$, and $P \oplus \bm{\sigma}$.
* `Papers.«arxiv-2509.15877».dyadicWalsh`, `Papers.«arxiv-2509.15877».dyadicWalshMulti`,
  `Papers.«arxiv-2509.15877».freqCube`, `Papers.«arxiv-2509.15877».nonzeroFreqCube`,
  `Papers.«arxiv-2509.15877».dyadicWalsh_eq_on_cell`,
  `Papers.«arxiv-2509.15877».sum_dyadicWalshMulti_dyadicGridCube`: real-valued base-$2$ Walsh
  functions bridged to `QMC.walsh 2` and `QMC.walshMulti 2`, digital-shift multiplicativity, XOR
  multiplication, cell constancy, and dyadic grid character orthogonality.

## Source correspondence

* `Lat_Star_Dis_acc.tex` (`arXiv:2509.15877v2`):
  * Section 1.1 (`\label{def_Delta}`, lines 119–165): `dyadicGrid`, `dyadicClosedGrid`,
    `dyadicGridCube`, `dyadicClosedGridCube`, `signedLocalDiscrepancy`, `digitalShift`,
    `digitalShiftVec`, `digitalShiftPointSet`, `dyadicWalsh`, `dyadicWalshMulti`.
  * Section 2.1, Lemma 2.2 (`\label{lem_Q}`, lines 240–250):
    `sum_dyadicWalshMulti_dyadicGridCube`.
-/

public section

namespace Papers.arxiv_2509_15877

open MeasureTheory Set
open scoped BigOperators

/-! ### 1. Dyadic Grids (`Lat_Star_Dis_acc.tex`, Section 1.1) -/

/-- The half-open $s$-dimensional unit cube $[0, 1)^s$. -/
def unitCube (s : ℕ) : Set (Fin s → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1

theorem mem_unitCube {s : ℕ} {x : Fin s → ℝ} :
    x ∈ unitCube s ↔ ∀ j, x j ∈ Set.Ico (0 : ℝ) 1 := by
  simp [unitCube]

/-- The one-dimensional half-open dyadic grid
$\mathbb{Q}_{2^m} = \{v / 2^m : 0 \le v < 2^m\} \subset [0, 1)$. -/
noncomputable def dyadicGrid (m : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ m)).image fun v : ℕ ↦ (v : ℝ) / (2 : ℝ) ^ m
theorem dyadicGrid_def (m : ℕ) :
    dyadicGrid m = (Finset.range (2 ^ m)).image fun v : ℕ ↦ (v : ℝ) / (2 : ℝ) ^ m := by rfl

/-- The one-dimensional closed dyadic grid
$\overline{\mathbb{Q}}_{2^m} = \mathbb{Q}_{2^m} \cup \{1\}$. -/
noncomputable def dyadicClosedGrid (m : ℕ) : Finset ℝ := insert 1 (dyadicGrid m)
theorem dyadicClosedGrid_def (m : ℕ) : dyadicClosedGrid m = insert 1 (dyadicGrid m) := by rfl

/-- The $s$-dimensional dyadic grid $\mathbb{Q}_{2^m}^s \subset [0, 1)^s$. -/
noncomputable def dyadicGridCube (m s : ℕ) : Finset (Fin s → ℝ) :=
  Fintype.piFinset fun _ : Fin s ↦ dyadicGrid m
theorem dyadicGridCube_def (m s : ℕ) :
    dyadicGridCube m s = Fintype.piFinset fun _ : Fin s ↦ dyadicGrid m := by rfl

/-- The $s$-dimensional closed dyadic grid $\overline{\mathbb{Q}}_{2^m}^s \subset [0, 1]^s$. -/
noncomputable def dyadicClosedGridCube (m s : ℕ) : Finset (Fin s → ℝ) :=
  Fintype.piFinset fun _ : Fin s ↦ dyadicClosedGrid m
theorem dyadicClosedGridCube_def (m s : ℕ) :
    dyadicClosedGridCube m s = Fintype.piFinset fun _ : Fin s ↦ dyadicClosedGrid m := by rfl

@[simp, grind =] theorem mem_dyadicGrid_iff {m : ℕ} {x : ℝ} :
    x ∈ dyadicGrid m ↔ ∃ v : ℕ, v < 2 ^ m ∧ x = (v : ℝ) / (2 : ℝ) ^ m := by
  simp [dyadicGrid_def, eq_comm]
@[simp, grind =] theorem mem_dyadicClosedGrid_iff {m : ℕ} {x : ℝ} :
    x ∈ dyadicClosedGrid m ↔ x = 1 ∨ ∃ v : ℕ, v < 2 ^ m ∧ x = (v : ℝ) / (2 : ℝ) ^ m := by
  simp [dyadicClosedGrid_def]
@[simp, grind =] theorem mem_dyadicGridCube_iff {m s : ℕ} {x : Fin s → ℝ} :
    x ∈ dyadicGridCube m s ↔ ∀ j, ∃ v : ℕ, v < 2 ^ m ∧ x j = (v : ℝ) / (2 : ℝ) ^ m := by
  simp [dyadicGridCube_def]
@[simp, grind =] theorem mem_dyadicClosedGridCube_iff {m s : ℕ} {x : Fin s → ℝ} :
    x ∈ dyadicClosedGridCube m s ↔
      ∀ j, x j = 1 ∨ ∃ v : ℕ, v < 2 ^ m ∧ x j = (v : ℝ) / (2 : ℝ) ^ m := by
  simp [dyadicClosedGridCube_def]
theorem mem_dyadicGridCube_iff_forall {m s : ℕ} {x : Fin s → ℝ} :
    x ∈ dyadicGridCube m s ↔ ∀ j, x j ∈ dyadicGrid m := by simp [dyadicGridCube_def]
theorem mem_dyadicClosedGridCube_iff_forall {m s : ℕ} {x : Fin s → ℝ} :
    x ∈ dyadicClosedGridCube m s ↔ ∀ j, x j ∈ dyadicClosedGrid m := by
  simp [dyadicClosedGridCube_def]

/-- Every point of `dyadicGrid m` lies in `[0, 1)`. -/
theorem mem_Ico_of_mem_dyadicGrid {m : ℕ} {x : ℝ} (hx : x ∈ dyadicGrid m) :
    x ∈ Set.Ico (0 : ℝ) 1 := by
  rcases mem_dyadicGrid_iff.mp hx with ⟨v, hv, rfl⟩
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  exact ⟨by positivity, (div_lt_one hpow).mpr (by exact_mod_cast hv)⟩
/-- Characterization of `dyadicClosedGrid m` as $\{v / 2^m : 0 \le v \le 2^m\}$. -/
theorem exists_nat_le_of_mem_dyadicClosedGrid {m : ℕ} {b : ℝ} :
    b ∈ dyadicClosedGrid m ↔ ∃ v : ℕ, v ≤ 2 ^ m ∧ b = (v : ℝ) / (2 : ℝ) ^ m := by
  rw [mem_dyadicClosedGrid_iff]
  refine ⟨fun h ↦ ?_, fun ⟨v, hv, h⟩ ↦ ?_⟩
  · rcases h with rfl | ⟨v, hv, rfl⟩
    · exact ⟨2 ^ m, le_rfl, by simp⟩
    · exact ⟨v, hv.le, rfl⟩
  · subst h; rcases hv.eq_or_lt with rfl | hlt
    · exact Or.inl (by simp)
    · exact Or.inr ⟨v, hlt, rfl⟩
/-- Every point of `dyadicClosedGrid m` lies in `[0, 1]`. -/
theorem mem_Icc_of_mem_dyadicClosedGrid {m : ℕ} {x : ℝ} (hx : x ∈ dyadicClosedGrid m) :
    x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases exists_nat_le_of_mem_dyadicClosedGrid.mp hx with ⟨v, hv, rfl⟩
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  exact ⟨by positivity, (div_le_one hpow).mpr (by exact_mod_cast hv)⟩
/-- Every point of `dyadicGridCube m s` lies in the half-open unit cube `[0, 1)^s`. -/
theorem mem_unitCube_of_mem_dyadicGridCube {m s : ℕ} {x : Fin s → ℝ}
    (hx : x ∈ dyadicGridCube m s) : x ∈ unitCube s := by
  exact mem_unitCube.mpr fun j ↦
    mem_Ico_of_mem_dyadicGrid (mem_dyadicGridCube_iff_forall.mp hx j)
/-- Every point of `dyadicClosedGridCube m s` lies in the closed unit cube `[0, 1]^s`. -/
theorem mem_closedUnitCube_of_mem_dyadicClosedGridCube {m s : ℕ} {x : Fin s → ℝ}
    (hx : x ∈ dyadicClosedGridCube m s) :
    x ∈ NumberTheory.BracketingCover.closedUnitCube s := by
  exact NumberTheory.BracketingCover.mem_closedUnitCube_iff.mpr fun j ↦
    mem_Icc_of_mem_dyadicClosedGrid (mem_dyadicClosedGridCube_iff_forall.mp hx j)
/-- Cardinality of `dyadicGrid m` is $2^m$. -/
theorem card_dyadicGrid (m : ℕ) : (dyadicGrid m).card = 2 ^ m := by
  rw [dyadicGrid_def, Finset.card_image_of_injective, Finset.card_range]
  intro u v huv
  exact Nat.cast_injective (div_left_inj₀ (by positivity : (2 : ℝ) ^ m ≠ 0) |>.mp huv)
/-- Cardinality of `dyadicClosedGrid m` is $2^m + 1$. -/
theorem card_dyadicClosedGrid (m : ℕ) : (dyadicClosedGrid m).card = 2 ^ m + 1 := by
  have hnot : (1 : ℝ) ∉ dyadicGrid m := fun h1 ↦ (mem_Ico_of_mem_dyadicGrid h1).2.ne rfl
  rw [dyadicClosedGrid_def, Finset.card_insert_of_notMem hnot, card_dyadicGrid]
/-- Cardinality of `dyadicGridCube m s` is $2^{m s}$. -/
theorem card_dyadicGridCube (m s : ℕ) : (dyadicGridCube m s).card = 2 ^ (m * s) := by
  rw [dyadicGridCube_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_dyadicGrid, ← pow_mul]
/-- Cardinality of `dyadicClosedGridCube m s` is $(2^m + 1)^s$. -/
theorem card_dyadicClosedGridCube (m s : ℕ) :
    (dyadicClosedGridCube m s).card = (2 ^ m + 1) ^ s := by
  rw [dyadicClosedGridCube_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_dyadicClosedGrid]
/-- `dyadicGrid m` is nonempty (it contains `0`). -/
theorem dyadicGrid_nonempty (m : ℕ) : (dyadicGrid m).Nonempty := by
  exact ⟨0, mem_dyadicGrid_iff.mpr ⟨0, by positivity, by simp⟩⟩
/-- `dyadicClosedGrid m` is nonempty. -/
theorem dyadicClosedGrid_nonempty (m : ℕ) : (dyadicClosedGrid m).Nonempty := by
  exact ⟨1, by simp [dyadicClosedGrid_def]⟩
/-- `dyadicGridCube m s` is nonempty. -/
theorem dyadicGridCube_nonempty (m s : ℕ) : (dyadicGridCube m s).Nonempty := by
  exact ⟨0, mem_dyadicGridCube_iff.mpr fun _ ↦ ⟨0, by positivity, by simp⟩⟩
/-- `dyadicClosedGridCube m s` is nonempty. -/
theorem dyadicClosedGridCube_nonempty (m s : ℕ) : (dyadicClosedGridCube m s).Nonempty := by
  exact ⟨1, mem_dyadicClosedGridCube_iff.mpr fun _ ↦ Or.inl rfl⟩

/-- For $x \in \mathbb{Q}_{2^m}$, all base-$2$ fractional digits at index $a \ge m$ vanish. -/
theorem realDigit_eq_zero_of_mem_dyadicGrid {m a : ℕ} {x : ℝ} (hx : x ∈ dyadicGrid m)
    (ha : m ≤ a) : QMC.realDigit 2 x a = 0 := by
  rcases mem_dyadicGrid_iff.mp hx with ⟨v, _, rfl⟩
  have hpow : (2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ m * (2 : ℝ) ^ (a + 1 - m) := by
    rw [← pow_add]; congr 1; omega
  have hpow_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hmul : (v : ℝ) / (2 : ℝ) ^ m * (2 : ℝ) ^ (a + 1) =
      ((v * 2 ^ (a + 1 - m) : ℕ) : ℝ) := by
    rw [hpow]; push_cast; field_simp [hpow_ne]
  have hdvd : 2 ∣ v * 2 ^ (a + 1 - m) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) v
  rw [QMC.realDigit_def, Nat.cast_ofNat, hmul, Nat.floor_natCast, Nat.mod_eq_zero_of_dvd hdvd]

private lemma sum_realDigit_eq_floor_div {m : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∑ j ∈ Finset.range m, (QMC.realDigit 2 x j : ℝ) / (2 : ℝ) ^ (j + 1) =
      (Nat.floor (x * (2 : ℝ) ^ m) : ℝ) / (2 : ℝ) ^ m := by
  set c : ℕ := Nat.floor (x * (2 : ℝ) ^ m)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hx_nonneg : 0 ≤ x * (2 : ℝ) ^ m := mul_nonneg hx.1 hpow_pos.le
  have hc_lt : c < 2 ^ m := by
    refine (Nat.floor_lt hx_nonneg).mpr ?_
    calc x * (2 : ℝ) ^ m < 1 * (2 : ℝ) ^ m := mul_lt_mul_of_pos_right hx.2 hpow_pos
      _ = ((2 ^ m : ℕ) : ℝ) := by push_cast; ring
  have hlo' : (c : ℝ) / ((2 : ℕ) : ℝ) ^ m ≤ x := by
    rw [Nat.cast_ofNat]; exact (div_le_iff₀ hpow_pos).mpr (Nat.floor_le hx_nonneg)
  have hhi' : x < ((c + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ m := by
    have hlt_c : x * (2 : ℝ) ^ m < (c : ℝ) + 1 := Nat.lt_floor_add_one (x * (2 : ℝ) ^ m)
    rw [Nat.cast_ofNat, lt_div_iff₀ hpow_pos]; exact_mod_cast hlt_c
  have hterm : ∀ j ∈ Finset.range m,
      (QMC.realDigit 2 x j : ℝ) / (2 : ℝ) ^ (j + 1) =
        ((QMC.digit 2 c (m - 1 - j) * 2 ^ (m - 1 - j) : ℕ) : ℝ) / (2 : ℝ) ^ m := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    rw [QMC.realDigit_of_mem_cell (b := 2) (by norm_num) hjm hlo' hhi']
    have hp : (2 : ℝ) ^ m = (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (m - 1 - j) := by
      rw [← pow_add]; congr 1; omega
    have hpos : (2 : ℝ) ^ (m - 1 - j) ≠ 0 := by positivity
    push_cast; rw [hp, mul_div_mul_right _ _ hpos]
  have hrefl : ∑ x ∈ Finset.range m, QMC.digit 2 c (m - 1 - x) * 2 ^ (m - 1 - x) =
      ∑ i ∈ Finset.range m, QMC.digit 2 c i * 2 ^ i :=
    Finset.sum_range_reflect (fun i ↦ QMC.digit 2 c i * 2 ^ i) m
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, hrefl,
    QMC.sum_digit_mul_pow (b := 2) (by norm_num) hc_lt]

/-- Any point $x \in \mathbb{Q}_{2^m}$ equals its depth-$m$ dyadic digit expansion. -/
theorem sum_realDigit_of_mem_dyadicGrid {m : ℕ} {x : ℝ} (hx : x ∈ dyadicGrid m) :
    ∑ j ∈ Finset.range m, (QMC.realDigit 2 x j : ℝ) / (2 : ℝ) ^ (j + 1) = x := by
  rw [sum_realDigit_eq_floor_div (mem_Ico_of_mem_dyadicGrid hx)]
  rcases mem_dyadicGrid_iff.mp hx with ⟨v, _, rfl⟩
  rw [div_mul_cancel₀ _ (by positivity), Nat.floor_natCast]

/-- Any finite depth-$m$ binary expansion $\sum_{j < m} \xi_j / 2^{j+1}$ with $\xi_j < 2$ belongs
to $\mathbb{Q}_{2^m}$. -/
theorem mem_dyadicGrid_of_sum_digits_lt {m : ℕ} {ξ : ℕ → ℕ} (hξ : ∀ j < m, ξ j < 2) :
    (∑ j ∈ Finset.range m, (ξ j : ℝ) / (2 : ℝ) ^ (j + 1)) ∈ dyadicGrid m := by
  let v : ℕ := ∑ i ∈ Finset.range m, ξ (m - 1 - i) * 2 ^ i
  have hv : v < 2 ^ m := QMC.sum_lt_pow_of_digits_lt (by norm_num) fun i hi ↦
    hξ (m - 1 - i) (by omega)
  refine mem_dyadicGrid_iff.mpr ⟨v, hv, ?_⟩
  have hrev : (v : ℝ) = ∑ j ∈ Finset.range m, ((ξ j * 2 ^ (m - 1 - j) : ℕ) : ℝ) := by
    dsimp only [v]
    rw [← Finset.sum_range_reflect (fun i ↦ ξ (m - 1 - i) * 2 ^ i) m, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    rw [show m - 1 - (m - 1 - j) = j by omega]
  rw [hrev, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j < m := Finset.mem_range.mp hj
  have hp : (2 : ℝ) ^ m = (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (m - 1 - j) := by
    rw [← pow_add]; congr 1; omega
  have hpos : (2 : ℝ) ^ (m - 1 - j) ≠ 0 := by positivity
  push_cast; rw [hp, mul_div_mul_right _ _ hpos]

/-! ### 2. Signed Normalized Local Discrepancy (`Lat_Star_Dis_acc.tex`, `\label{def_Delta}`) -/

/-- Signed normalized local discrepancy $\Delta(P, J) = A(J, P) / N - \lambda(J)$, defined as
`-(NumberTheory.BracketingCover.normLocalDiscrepancy P J)`. Evaluates to `0` when `N = 0`. -/
noncomputable def signedLocalDiscrepancy {s N : ℕ} (P : Fin N → Fin s → ℝ)
    (J : Set (Fin s → ℝ)) : ℝ :=
  -(NumberTheory.BracketingCover.normLocalDiscrepancy P J)
theorem signedLocalDiscrepancy_def {s N : ℕ} (P : Fin N → Fin s → ℝ)
    (J : Set (Fin s → ℝ)) :
    signedLocalDiscrepancy P J = -(NumberTheory.BracketingCover.normLocalDiscrepancy P J) := by rfl
/-- For $N \ne 0$, `signedLocalDiscrepancy P J` equals $A(J, P) / N - \lambda(J)$. -/
theorem signedLocalDiscrepancy_eq_sub {s N : ℕ} (P : Fin N → Fin s → ℝ)
    (J : Set (Fin s → ℝ)) (hN : N ≠ 0) :
    signedLocalDiscrepancy P J =
      (NumberTheory.Discrepancy.pointCount P J : ℝ) / (N : ℝ) - MeasureTheory.volume.real J := by
  rw [signedLocalDiscrepancy_def,
    NumberTheory.BracketingCover.neg_normLocalDiscrepancy_eq_sub P J hN]
/-- For $N \ne 0$, `signedLocalDiscrepancy P J` equals
$\frac{1}{N} \sum_{n=0}^{N-1} \mathbf{1}_J(P_n) - \lambda(J)$. -/
theorem signedLocalDiscrepancy_eq_sum_indicator {s N : ℕ} (P : Fin N → Fin s → ℝ)
    (J : Set (Fin s → ℝ)) (hN : N ≠ 0) :
    signedLocalDiscrepancy P J =
      (1 / (N : ℝ)) * (∑ n : Fin N, J.indicator (1 : (Fin s → ℝ) → ℝ) (P n)) -
        MeasureTheory.volume.real J := by
  rw [signedLocalDiscrepancy_eq_sub P J hN,
    NumberTheory.Discrepancy.cast_pointCount_eq_sum_indicator, one_div_mul_eq_div]
/-- Absolute value bridge between `signedLocalDiscrepancy` and `normLocalDiscrepancy`. -/
theorem abs_signedLocalDiscrepancy_eq {s N : ℕ} (P : Fin N → Fin s → ℝ)
    (J : Set (Fin s → ℝ)) :
    |signedLocalDiscrepancy P J| = |NumberTheory.BracketingCover.normLocalDiscrepancy P J| := by
  rw [signedLocalDiscrepancy_def, abs_neg]
/-- If $\lambda(J) \le 1$, then $|\Delta(P, J)| \le 1$. -/
theorem abs_signedLocalDiscrepancy_le_one {s N : ℕ} (P : Fin N → Fin s → ℝ)
    {J : Set (Fin s → ℝ)} (hvol : MeasureTheory.volume.real J ≤ 1) :
    |signedLocalDiscrepancy P J| ≤ 1 := by
  rw [abs_signedLocalDiscrepancy_eq]
  exact NumberTheory.BracketingCover.abs_normLocalDiscrepancy_le_one P hvol
/-- For every $\bm{b} \in [0, 1]^s$, $|\Delta(P, [\bm{0}, \bm{b}))| \le 1$. -/
theorem abs_signedLocalDiscrepancy_anchoredBox_le_one {s N : ℕ} (P : Fin N → Fin s → ℝ)
    {b : Fin s → ℝ} (hb : b ∈ NumberTheory.BracketingCover.closedUnitCube s) :
    |signedLocalDiscrepancy P (NumberTheory.BracketingCover.anchoredBox b)| ≤ 1 := by
  exact abs_signedLocalDiscrepancy_le_one P
    (NumberTheory.BracketingCover.volume_real_le_one_of_subset_closedUnitCube
      (NumberTheory.BracketingCover.anchoredBox_subset_closedUnitCube hb))

/-! ### 3. Depth-`m` Dyadic Digital Shifts (`Lat_Star_Dis_acc.tex`, Section 1.1) -/

/-- Univariate depth-$m$ dyadic digital shift $x \oplus \sigma$: shifts the first $m$ base-$2$
fractional digits modulo $2$ and preserves the tail beyond depth $m$. -/
noncomputable def digitalShift (m : ℕ) (x σ : ℝ) : ℝ :=
  (∑ j ∈ Finset.range m,
      (((QMC.realDigit 2 x j + QMC.realDigit 2 σ j) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1)) +
    (x - ∑ j ∈ Finset.range m, (QMC.realDigit 2 x j : ℝ) / (2 : ℝ) ^ (j + 1))
theorem digitalShift_def (m : ℕ) (x σ : ℝ) :
    digitalShift m x σ =
      (∑ j ∈ Finset.range m,
          (((QMC.realDigit 2 x j + QMC.realDigit 2 σ j) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1)) +
        (x - ∑ j ∈ Finset.range m, (QMC.realDigit 2 x j : ℝ) / (2 : ℝ) ^ (j + 1)) := by rfl
/-- Coordinatewise depth-$m$ dyadic digital shift $\bm{x} \oplus \bm{\sigma}$ on $\mathbb{R}^s$. -/
noncomputable def digitalShiftVec (m : ℕ) {s : ℕ} (x σ : Fin s → ℝ) : Fin s → ℝ :=
  fun j ↦ digitalShift m (x j) (σ j)
theorem digitalShiftVec_def (m : ℕ) {s : ℕ} (x σ : Fin s → ℝ) :
    digitalShiftVec m x σ = fun j ↦ digitalShift m (x j) (σ j) := by rfl
@[simp, grind =] theorem digitalShiftVec_apply (m : ℕ) {s : ℕ} (x σ : Fin s → ℝ) (j : Fin s) :
    digitalShiftVec m x σ j = digitalShift m (x j) (σ j) := by rfl
/-- Pointwise depth-$m$ dyadic digital shift $P \oplus \bm{\sigma}$ of an $N$-point configuration
in $\mathbb{R}^s$. -/
noncomputable def digitalShiftPointSet (m : ℕ) {s N : ℕ} (P : Fin N → Fin s → ℝ)
    (σ : Fin s → ℝ) : Fin N → Fin s → ℝ :=
  fun n ↦ digitalShiftVec m (P n) σ
theorem digitalShiftPointSet_def (m : ℕ) {s N : ℕ} (P : Fin N → Fin s → ℝ)
    (σ : Fin s → ℝ) :
    digitalShiftPointSet m P σ = fun n ↦ digitalShiftVec m (P n) σ := by rfl
@[simp, grind =] theorem digitalShiftPointSet_apply (m : ℕ) {s N : ℕ} (P : Fin N → Fin s → ℝ)
    (σ : Fin s → ℝ) (n : Fin N) :
    digitalShiftPointSet m P σ n = digitalShiftVec m (P n) σ := by rfl
/-- When $x \in \mathbb{Q}_{2^m}$, the tail term in `digitalShift m x σ` vanishes, leaving the
depth-$m$ XOR sum. -/
theorem digitalShift_of_mem_dyadicGrid {m : ℕ} {x : ℝ} (hx : x ∈ dyadicGrid m) (σ : ℝ) :
    digitalShift m x σ =
      ∑ j ∈ Finset.range m,
        (((QMC.realDigit 2 x j + QMC.realDigit 2 σ j) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1) := by
  rw [digitalShift_def, sum_realDigit_of_mem_dyadicGrid hx, sub_self, add_zero]
/-- `dyadicGrid m` is closed under depth-$m$ digital shifts on the right. -/
theorem digitalShift_mem_dyadicGrid {m : ℕ} {x : ℝ} (hx : x ∈ dyadicGrid m) (σ : ℝ) :
    digitalShift m x σ ∈ dyadicGrid m := by
  rw [digitalShift_of_mem_dyadicGrid hx σ]
  exact mem_dyadicGrid_of_sum_digits_lt fun _ _ ↦ Nat.mod_lt _ (by norm_num)
/-- `dyadicGridCube m s` is closed under depth-$m$ digital shifts on the right. -/
theorem digitalShiftVec_mem_dyadicGridCube {m s : ℕ} {x : Fin s → ℝ}
    (hx : x ∈ dyadicGridCube m s) (σ : Fin s → ℝ) :
    digitalShiftVec m x σ ∈ dyadicGridCube m s := by
  exact mem_dyadicGridCube_iff_forall.mpr fun j ↦
    digitalShift_mem_dyadicGrid (mem_dyadicGridCube_iff_forall.mp hx j) (σ j)

private lemma tail_digitalShift_mem_Ico {m : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    x - (∑ j ∈ Finset.range m, (QMC.realDigit 2 x j : ℝ) / (2 : ℝ) ^ (j + 1)) ∈
      Set.Ico (0 : ℝ) (1 / (2 : ℝ) ^ m) := by
  rw [sum_realDigit_eq_floor_div hx]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hx_nonneg : 0 ≤ x * (2 : ℝ) ^ m := mul_nonneg hx.1 hpow.le
  have hlo : (Nat.floor (x * (2 : ℝ) ^ m) : ℝ) / (2 : ℝ) ^ m ≤ x :=
    (div_le_iff₀ hpow).mpr (Nat.floor_le hx_nonneg)
  have hhi : x < ((Nat.floor (x * (2 : ℝ) ^ m) : ℝ) + 1) / (2 : ℝ) ^ m :=
    (lt_div_iff₀ hpow).mpr (Nat.lt_floor_add_one _)
  rw [add_div] at hhi
  exact ⟨sub_nonneg.mpr hlo, by linarith⟩

/-- `[0, 1)` is closed under depth-$m$ digital shifts. -/
theorem digitalShift_mem_Ico {m : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (σ : ℝ) :
    digitalShift m x σ ∈ Set.Ico (0 : ℝ) 1 := by
  have hS : (∑ j ∈ Finset.range m,
      (((QMC.realDigit 2 x j + QMC.realDigit 2 σ j) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1)) ∈
      dyadicGrid m :=
    mem_dyadicGrid_of_sum_digits_lt fun _ _ ↦ Nat.mod_lt _ (by norm_num)
  rcases mem_dyadicGrid_iff.mp hS with ⟨u, hu, hSu⟩
  have htail := tail_digitalShift_mem_Ico (m := m) hx
  rw [digitalShift_def, hSu]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hnonneg := htail.1
  refine ⟨by positivity, ?_⟩
  have hlt : (u : ℝ) / (2 : ℝ) ^ m +
      (x - ∑ j ∈ Finset.range m, (QMC.realDigit 2 x j : ℝ) / (2 : ℝ) ^ (j + 1)) <
      ((u + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
    push_cast; rw [add_div]; linarith [htail.2]
  exact hlt.trans_le ((div_le_one hpow).mpr (by exact_mod_cast hu))

/-- `[0, 1)^s` is closed under coordinatewise depth-$m$ digital shifts. -/
theorem digitalShiftVec_mem_unitCube {m s : ℕ} {x : Fin s → ℝ}
    (hx : x ∈ unitCube s) (σ : Fin s → ℝ) :
    digitalShiftVec m x σ ∈ unitCube s := by
  exact mem_unitCube.mpr fun j ↦
    digitalShift_mem_Ico (mem_unitCube.mp hx j) (σ j)

/-- For $j < m$ and $x \in [0, 1)$, the $j$-th base-$2$ fractional digit of `digitalShift m x σ`
is the modulo-$2$ sum of the $j$-th digits of $x$ and $\sigma$. -/
theorem realDigit_digitalShift {m j : ℕ} (hj : j < m) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (σ : ℝ) :
    QMC.realDigit 2 (digitalShift m x σ) j =
      (QMC.realDigit 2 x j + QMC.realDigit 2 σ j) % 2 := by
  let ξ : ℕ → ℕ := fun r ↦ if r < m then (QMC.realDigit 2 x r + QMC.realDigit 2 σ r) % 2 else 0
  set S : ℝ := ∑ r ∈ Finset.range m, (ξ r : ℝ) / (2 : ℝ) ^ (r + 1)
  have hS_eq : (∑ r ∈ Finset.range m,
      (((QMC.realDigit 2 x r + QMC.realDigit 2 σ r) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1)) = S :=
    Finset.sum_congr rfl fun r hr ↦ by simp [ξ, Finset.mem_range.mp hr]
  have hS_mem : S ∈ dyadicGrid m :=
    mem_dyadicGrid_of_sum_digits_lt fun r hr ↦ by simp [ξ, hr, Nat.mod_lt _ (by norm_num : 0 < 2)]
  rcases mem_dyadicGrid_iff.mp hS_mem with ⟨u, _, hSu⟩
  have htail := tail_digitalShift_mem_Ico (m := m) hx
  have hd_lo : (u : ℝ) / ((2 : ℕ) : ℝ) ^ m ≤ digitalShift m x σ := by
    rw [Nat.cast_ofNat, digitalShift_def, hS_eq, hSu]; linarith [htail.1]
  have hd_hi : digitalShift m x σ < ((u + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ m := by
    rw [Nat.cast_ofNat, digitalShift_def, hS_eq, hSu]; push_cast; rw [add_div]; linarith [htail.2]
  have hS_lo : (u : ℝ) / ((2 : ℕ) : ℝ) ^ m ≤ S := by rw [Nat.cast_ofNat]; exact hSu.symm.le
  have hS_hi : S < ((u + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ m := by
    rw [Nat.cast_ofNat, hSu]; gcongr; exact Nat.lt_succ_self u
  have hcell1 := QMC.realDigit_of_mem_cell (b := 2) (by norm_num) hj hd_lo hd_hi
  have hcell2 := QMC.realDigit_of_mem_cell (b := 2) (by norm_num) hj hS_lo hS_hi
  have hrec := QMC.realDigit_sum_b_adic (b := 2) (M := m) (by norm_num) ξ
    (fun a ha ↦ by simp [ξ, ha, Nat.mod_lt _ (by norm_num : 0 < 2)])
    (fun a ha ↦ by simp [ξ, Nat.not_lt.mpr ha]) j
  rw [hcell1, ← hcell2]
  simpa [S, ξ, hj] using hrec

@[simp, grind =] theorem digitalShift_zero_right (m : ℕ) (x : ℝ) : digitalShift m x 0 = x := by
  have hcongr : ∑ j ∈ Finset.range m,
      (((QMC.realDigit 2 x j + QMC.realDigit 2 0 j) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1) =
      ∑ j ∈ Finset.range m, (QMC.realDigit 2 x j : ℝ) / (2 : ℝ) ^ (j + 1) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [QMC.realDigit_zero, add_zero, Nat.mod_eq_of_lt (QMC.realDigit_lt (by norm_num) x j)]
  rw [digitalShift_def, hcongr, add_sub_cancel]

/-- For $x \in \mathbb{Q}_{2^m}$, shifting $x$ by itself yields `0`. -/
theorem digitalShift_self_of_mem_dyadicGrid {m : ℕ} {x : ℝ} (hx : x ∈ dyadicGrid m) :
    digitalShift m x x = 0 := by
  rw [digitalShift_of_mem_dyadicGrid hx x]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hmod : (QMC.realDigit 2 x j + QMC.realDigit 2 x j) % 2 = 0 := by omega
  simp [hmod]

/-- Right digital shift by $\sigma$ is an involution on $[0, 1)$. -/
theorem digitalShift_involutive_right {m : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (σ : ℝ) :
    digitalShift m (digitalShift m x σ) σ = x := by
  set y : ℝ := digitalShift m x σ
  have hdig : ∀ j ∈ Finset.range m,
      QMC.realDigit 2 y j = (QMC.realDigit 2 x j + QMC.realDigit 2 σ j) % 2 := fun j hj ↦
    realDigit_digitalShift (Finset.mem_range.mp hj) hx σ
  have hsum1 : ∑ j ∈ Finset.range m,
      (((QMC.realDigit 2 y j + QMC.realDigit 2 σ j) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1) =
      ∑ j ∈ Finset.range m, (QMC.realDigit 2 x j : ℝ) / (2 : ℝ) ^ (j + 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hxlt : QMC.realDigit 2 x j < 2 := QMC.realDigit_lt (by norm_num) x j
    have hmod : (QMC.realDigit 2 y j + QMC.realDigit 2 σ j) % 2 = QMC.realDigit 2 x j := by
      rw [hdig j hj]; omega
    rw [hmod]
  have hsum2 : ∑ j ∈ Finset.range m, (QMC.realDigit 2 y j : ℝ) / (2 : ℝ) ^ (j + 1) =
      ∑ j ∈ Finset.range m,
        (((QMC.realDigit 2 x j + QMC.realDigit 2 σ j) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hdig j hj]
  rw [digitalShift_def, hsum1, hsum2]; dsimp only [y]; rw [digitalShift_def]; ring

/-! ### 4. Real-Valued Dyadic Walsh Functions & Character Orthogonality -/

/-- The $k$-th real-valued base-$2$ Walsh function
$\mathrm{wal}_k(x) = (-1)^{\sum_j \kappa_j \xi_{j+1}} \in \{-1, 1\}$. -/
noncomputable def dyadicWalsh (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (∑ j ∈ Finset.range (QMC.digitLen 2 k), QMC.digit 2 k j * QMC.realDigit 2 x j)
theorem dyadicWalsh_def (k : ℕ) (x : ℝ) :
    dyadicWalsh k x =
      (-1 : ℝ) ^ (∑ j ∈ Finset.range (QMC.digitLen 2 k),
        QMC.digit 2 k j * QMC.realDigit 2 x j) := by rfl

/-- The $\bm{k}$-th $s$-dimensional real-valued tensor-product base-$2$ Walsh function
$\mathrm{wal}_{\bm{k}}(\bm{x}) = \prod_{j=1}^s \mathrm{wal}_{k_j}(x_j)$. -/
noncomputable def dyadicWalshMulti {s : ℕ} (k : Fin s → ℕ) (x : Fin s → ℝ) : ℝ :=
  ∏ j : Fin s, dyadicWalsh (k j) (x j)
theorem dyadicWalshMulti_def {s : ℕ} (k : Fin s → ℕ) (x : Fin s → ℝ) :
    dyadicWalshMulti k x = ∏ j : Fin s, dyadicWalsh (k j) (x j) := by rfl
@[simp, grind =] theorem dyadicWalsh_zero (x : ℝ) : dyadicWalsh 0 x = 1 := by
  rw [dyadicWalsh_def, QMC.digitLen_zero]; simp
@[simp, grind =] theorem dyadicWalshMulti_zero {s : ℕ} (x : Fin s → ℝ) :
    dyadicWalshMulti (0 : Fin s → ℕ) x = 1 := by simp [dyadicWalshMulti_def]

private lemma walshRoot_two : QMC.walshRoot 2 = -1 := by
  rw [QMC.walshRoot_def]
  have hpi : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [hpi, Complex.exp_pi_mul_I]
@[simp] theorem coe_dyadicWalsh (k : ℕ) (x : ℝ) : (dyadicWalsh k x : ℂ) = QMC.walsh 2 k x := by
  rw [dyadicWalsh_def, QMC.walsh_eq_pow_sum (by norm_num) le_rfl, walshRoot_two]
  push_cast; rfl
@[simp] theorem coe_dyadicWalshMulti {s : ℕ} (k : Fin s → ℕ) (x : Fin s → ℝ) :
    (dyadicWalshMulti k x : ℂ) = QMC.walshMulti 2 k x := by
  rw [dyadicWalshMulti_def, QMC.walshMulti_def, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦ coe_dyadicWalsh (k j) (x j)
/-- Every real-valued dyadic Walsh function has absolute value `1`. -/
theorem abs_dyadicWalsh (k : ℕ) (x : ℝ) : |dyadicWalsh k x| = 1 := by
  rw [dyadicWalsh_def, abs_pow, abs_neg, abs_one, one_pow]
/-- Every real-valued dyadic Walsh function squares to `1`. -/
theorem dyadicWalsh_sq (k : ℕ) (x : ℝ) : dyadicWalsh k x ^ 2 = 1 := by
  rw [← sq_abs, abs_dyadicWalsh, one_pow]

private lemma neg_one_pow_eq_mod_two (n : ℕ) : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
  norm_num
private lemma dyadicWalsh_eq_pow_sum_of_le {M k : ℕ} (hM : QMC.digitLen 2 k ≤ M) (x : ℝ) :
    dyadicWalsh k x =
      (-1 : ℝ) ^ (∑ j ∈ Finset.range M, QMC.digit 2 k j * QMC.realDigit 2 x j) := by
  rw [dyadicWalsh_def, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_subset (Finset.range_mono hM) fun j _ hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [QMC.digit_eq_zero_of_ge_digitLen (by norm_num) hj, zero_mul, pow_zero]
private lemma dyadicWalsh_eq_pow_sum_of_lt_pow {m k : ℕ} (hk : k < 2 ^ m) (x : ℝ) :
    dyadicWalsh k x =
      (-1 : ℝ) ^ (∑ j ∈ Finset.range m, QMC.digit 2 k j * QMC.realDigit 2 x j) :=
  dyadicWalsh_eq_pow_sum_of_le (QMC.digitLen_le_of_lt_pow hk) x

/-- For $k < 2^m$ and $x \in [0, 1)$, `dyadicWalsh k` converts depth-$m$ digital shifts into
products: $\mathrm{wal}_k(x \oplus \sigma) = \mathrm{wal}_k(x) \mathrm{wal}_k(\sigma)$. -/
theorem dyadicWalsh_digitalShift {m k : ℕ} (hk : k < 2 ^ m) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (σ : ℝ) :
    dyadicWalsh k (digitalShift m x σ) = dyadicWalsh k x * dyadicWalsh k σ := by
  rw [dyadicWalsh_eq_pow_sum_of_lt_pow hk, dyadicWalsh_eq_pow_sum_of_lt_pow hk x,
    dyadicWalsh_eq_pow_sum_of_lt_pow hk σ, ← pow_add, ← Finset.sum_add_distrib,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [realDigit_digitalShift (Finset.mem_range.mp hj) hx σ, neg_one_pow_eq_mod_two,
    neg_one_pow_eq_mod_two (QMC.digit 2 k j * QMC.realDigit 2 x j + _)]
  have hmod : (QMC.digit 2 k j * ((QMC.realDigit 2 x j + QMC.realDigit 2 σ j) % 2)) % 2 =
      (QMC.digit 2 k j * QMC.realDigit 2 x j + QMC.digit 2 k j * QMC.realDigit 2 σ j) % 2 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_add]
  rw [hmod]

/-- Multivariate digital-shift multiplicativity for $\bm{k} \in \{0, \dots, 2^m - 1\}^s$ and
$\bm{x} \in [0, 1)^s$. -/
theorem dyadicWalshMulti_digitalShiftVec {m s : ℕ} {k : Fin s → ℕ} (hk : ∀ j, k j < 2 ^ m)
    {x : Fin s → ℝ} (hx : x ∈ unitCube s) (σ : Fin s → ℝ) :
    dyadicWalshMulti k (digitalShiftVec m x σ) =
      dyadicWalshMulti k x * dyadicWalshMulti k σ := by
  rw [dyadicWalshMulti_def, dyadicWalshMulti_def, dyadicWalshMulti_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦
    dyadicWalsh_digitalShift (hk j) (mem_unitCube.mp hx j) (σ j)

/-- Pointwise product of two univariate dyadic Walsh functions corresponds to bitwise XOR of
their frequencies. -/
theorem dyadicWalsh_mul_dyadicWalsh (k k' : ℕ) (x : ℝ) :
    dyadicWalsh k x * dyadicWalsh k' x = dyadicWalsh (Nat.xor k k') x := by
  let M : ℕ := max (QMC.digitLen 2 (Nat.xor k k')) (max (QMC.digitLen 2 k) (QMC.digitLen 2 k'))
  have hM1 : QMC.digitLen 2 k ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM2 : QMC.digitLen 2 k' ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM3 : QMC.digitLen 2 (Nat.xor k k') ≤ M := le_max_left _ _
  rw [dyadicWalsh_eq_pow_sum_of_le hM1, dyadicWalsh_eq_pow_sum_of_le hM2,
    dyadicWalsh_eq_pow_sum_of_le hM3, ← pow_add, ← Finset.sum_add_distrib,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hdig : QMC.digit 2 (Nat.xor k k') j = (QMC.digit 2 k j + QMC.digit 2 k' j) % 2 := by
    rw [QMC.digit_def, QMC.digit_def, QMC.digit_def]
    change ((k ^^^ k') / 2 ^ j) % 2 = ((k / 2 ^ j) % 2 + (k' / 2 ^ j) % 2) % 2
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, Nat.xor_mod_two_eq,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.add_mod]
  rw [hdig, neg_one_pow_eq_mod_two,
    neg_one_pow_eq_mod_two (((QMC.digit 2 k j + QMC.digit 2 k' j) % 2) * _)]
  have hmod : (((QMC.digit 2 k j + QMC.digit 2 k' j) % 2) * QMC.realDigit 2 x j) % 2 =
      (QMC.digit 2 k j * QMC.realDigit 2 x j + QMC.digit 2 k' j * QMC.realDigit 2 x j) % 2 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, add_mul]
  rw [hmod]

/-- Pointwise product of two multivariate dyadic Walsh functions corresponds to coordinatewise
bitwise XOR of their frequency vectors. -/
theorem dyadicWalshMulti_mul_dyadicWalshMulti {s : ℕ} (k k' : Fin s → ℕ) (x : Fin s → ℝ) :
    dyadicWalshMulti k x * dyadicWalshMulti k' x =
      dyadicWalshMulti (fun j ↦ Nat.xor (k j) (k' j)) x := by
  rw [dyadicWalshMulti_def, dyadicWalshMulti_def, dyadicWalshMulti_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ dyadicWalsh_mul_dyadicWalsh (k j) (k' j) (x j)
/-- The finite dyadic frequency cube $\{0, 1, \dots, 2^m - 1\}^s$. -/
def freqCube (m s : ℕ) : Finset (Fin s → ℕ) :=
  Fintype.piFinset fun _ : Fin s ↦ Finset.range (2 ^ m)
theorem freqCube_def (m s : ℕ) :
    freqCube m s = Fintype.piFinset fun _ : Fin s ↦ Finset.range (2 ^ m) := by rfl
@[simp, grind =] theorem mem_freqCube_iff {m s : ℕ} {k : Fin s → ℕ} :
    k ∈ freqCube m s ↔ ∀ j, k j < 2 ^ m := by simp [freqCube_def]
/-- The nonzero dyadic frequency cube $\{0, 1, \dots, 2^m - 1\}^s \setminus \{\bm{0}\}$. -/
def nonzeroFreqCube (m s : ℕ) : Finset (Fin s → ℕ) := (freqCube m s).erase 0
theorem nonzeroFreqCube_def (m s : ℕ) : nonzeroFreqCube m s = (freqCube m s).erase 0 := by rfl
@[simp, grind =] theorem mem_nonzeroFreqCube_iff {m s : ℕ} {k : Fin s → ℕ} :
    k ∈ nonzeroFreqCube m s ↔ k ≠ 0 ∧ ∀ j, k j < 2 ^ m := by simp [nonzeroFreqCube_def]

/-- For $k < 2^m$, the real-valued dyadic Walsh function `dyadicWalsh k` is constant on each
dyadic interval $[v / 2^m, (v + 1) / 2^m)$. -/
theorem dyadicWalsh_eq_on_cell {m k v : ℕ} (hk : k < 2 ^ m) {x : ℝ}
    (hx1 : (v : ℝ) / (2 : ℝ) ^ m ≤ x) (hx2 : x < ((v + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) :
    dyadicWalsh k x = dyadicWalsh k ((v : ℝ) / (2 : ℝ) ^ m) := by
  apply Complex.ofReal_injective
  have hx1' : (v : ℝ) / ((2 : ℕ) : ℝ) ^ m ≤ x := by rw [Nat.cast_ofNat]; exact hx1
  have hx2' : x < ((v + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ m := by rw [Nat.cast_ofNat]; exact hx2
  have hv1 : (v : ℝ) / ((2 : ℕ) : ℝ) ^ m ≤ (v : ℝ) / (2 : ℝ) ^ m := by rw [Nat.cast_ofNat]
  have hv2 : (v : ℝ) / (2 : ℝ) ^ m < ((v + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ m := by
    rw [Nat.cast_ofNat]; gcongr; exact Nat.lt_succ_self v
  rw [coe_dyadicWalsh, coe_dyadicWalsh,
    QMC.walsh_eq_on_cell (b := 2) (by norm_num) hk hx1' hx2',
    QMC.walsh_eq_on_cell (b := 2) (by norm_num) hk hv1 hv2]

private lemma sum_dyadicWalsh_dyadicGrid {m k : ℕ} (hk : k < 2 ^ m) :
    ∑ u ∈ dyadicGrid m, dyadicWalsh k u = if k = 0 then (2 : ℝ) ^ m else 0 := by
  have hinj : Function.Injective (fun v : ℕ ↦ (v : ℝ) / (2 : ℝ) ^ m) := fun u v huv ↦
    Nat.cast_injective (div_left_inj₀ (by positivity : (2 : ℝ) ^ m ≠ 0) |>.mp huv)
  rw [dyadicGrid_def, Finset.sum_image fun u _ v _ huv ↦ hinj huv]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
    let j₀ : ℕ := Nat.log 2 k
    have hj₀_lt : j₀ < m := Nat.log_lt_of_lt_pow hk0 hk
    have hdig_ne : QMC.digit 2 k j₀ ≠ 0 := QMC.digit_log_ne_zero (by norm_num) hk0
    have hdig_lt : QMC.digit 2 k j₀ < 2 := QMC.digit_lt (by norm_num) k j₀
    have hdig1 : QMC.digit 2 k j₀ = 1 := by omega
    let ξ : ℕ → ℕ := fun a ↦ if a = j₀ then 1 else 0
    let τ : ℝ := ∑ r ∈ Finset.range m, (ξ r : ℝ) / (2 : ℝ) ^ (r + 1)
    have hτ_dig : ∀ a, QMC.realDigit 2 τ a = ξ a :=
      QMC.realDigit_sum_b_adic (b := 2) (M := m) (by norm_num) ξ
        (fun a _ ↦ by dsimp only [ξ]; split_ifs <;> norm_num)
        (fun a ha ↦ by dsimp only [ξ]; exact ite_eq_right_iff.mpr fun h ↦ by omega)
    have hwal_τ : dyadicWalsh k τ = -1 := by
      rw [dyadicWalsh_eq_pow_sum_of_lt_pow hk]
      have hsum : ∑ j ∈ Finset.range m, QMC.digit 2 k j * QMC.realDigit 2 τ j = 1 := by
        rw [Finset.sum_eq_single j₀]
        · rw [hτ_dig, show ξ j₀ = 1 by simp [ξ], mul_one, hdig1]
        · intro j _ hne; rw [hτ_dig, show ξ j = 0 by simp [ξ, hne], mul_zero]
        · intro hmem; exact absurd (Finset.mem_range.mpr hj₀_lt) hmem
      rw [hsum, pow_one]
    rw [show ∑ v ∈ Finset.range (2 ^ m), dyadicWalsh k ((v : ℝ) / (2 : ℝ) ^ m) =
        ∑ u ∈ dyadicGrid m, dyadicWalsh k u from
      (Finset.sum_image fun u _ v _ huv ↦ hinj huv).symm]
    have hneg : ∑ u ∈ dyadicGrid m, dyadicWalsh k u =
        -(∑ u ∈ dyadicGrid m, dyadicWalsh k u) := by
      conv_lhs =>
        rw [← Finset.sum_nbij' (fun u ↦ digitalShift m u τ) (fun u ↦ digitalShift m u τ)
          (fun u hu ↦ digitalShift_mem_dyadicGrid hu τ)
          (fun u hu ↦ digitalShift_mem_dyadicGrid hu τ)
          (fun u hu ↦ digitalShift_involutive_right (mem_Ico_of_mem_dyadicGrid hu) τ)
          (fun u hu ↦ digitalShift_involutive_right (mem_Ico_of_mem_dyadicGrid hu) τ)
          (fun u hu ↦ by
            rw [dyadicWalsh_digitalShift hk (mem_Ico_of_mem_dyadicGrid hu) τ, hwal_τ, mul_neg_one])]
      rw [Finset.sum_neg_distrib]
    linarith

/-- Character orthogonality of `dyadicWalshMulti` over the finite dyadic grid
$\mathbb{Q}_{2^m}^s$. -/
theorem sum_dyadicWalshMulti_dyadicGridCube {m s : ℕ} {k : Fin s → ℕ} (hk : k ∈ freqCube m s) :
    (1 / (2 : ℝ) ^ (m * s)) * (∑ σ ∈ dyadicGridCube m s, dyadicWalshMulti k σ) =
      if k = 0 then 1 else 0 := by
  have hprod : ∑ σ ∈ dyadicGridCube m s, dyadicWalshMulti k σ =
      ∏ j : Fin s, ∑ u ∈ dyadicGrid m, dyadicWalsh (k j) u := by
    simp_rw [dyadicGridCube_def, dyadicWalshMulti_def]
    exact Finset.sum_prod_piFinset (dyadicGrid m) fun j u ↦ dyadicWalsh (k j) u
  rw [hprod]
  have hcoord : ∀ j : Fin s,
      ∑ u ∈ dyadicGrid m, dyadicWalsh (k j) u = if k j = 0 then (2 : ℝ) ^ m else 0 :=
    fun j ↦ sum_dyadicWalsh_dyadicGrid (mem_freqCube_iff.mp hk j)
  simp_rw [hcoord]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Pi.zero_apply, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul]
    exact one_div_mul_cancel (by positivity)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
    have hex : ∃ j : Fin s, k j ≠ 0 := by
      by_contra hall; push Not at hall; exact hk0 (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hj₀),
      mul_zero]

end Papers.arxiv_2509_15877
