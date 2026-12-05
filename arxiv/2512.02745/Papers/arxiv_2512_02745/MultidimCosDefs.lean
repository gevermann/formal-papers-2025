module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinling Wang, Xiaoyu Shen, Fang Fang, "A
   Note on the Conditions for COS Convergence", arXiv:2512.02745 (v1),
   https://arxiv.org/abs/2512.02745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2512_02745.CosMethod1D

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Multidimensional COS Truncation Boxes, Tail Energy, and Lattice Epstein Sum

This module formalizes the multidimensional definitions and lattice series prerequisites from
Section 4 of Wang, Shen, and Fang (`arXiv:2512.02745v1`): symmetric cubes $[-L, L]^d$ and
axis-aligned boxes in `EuclideanSpace ℝ (Fin d)`, the cubic and rectangular tail cosine energies
$B_d(L)$ and $B_d(L_1, \dots, L_d)$, $d$-dimensional COS-admissibility (with modewise summability
and `ℝ≥0∞` series equivalence), consistency with the one-dimensional definitions at $d = 1$, and
convergence and positivity of the lattice Epstein sum
$S_{d,p} = \sum_{m \in \mathbb{Z}^d \setminus \{0\}} |m|^{-p}$ and constant
$C_{d,p} = 2^{d-1}(1 + d^{p/2}) S_{d,p}$ for $p > d \ge 1$.

## Main declarations

* `symmCube`, `latticeCube`, `rectBox`, `rectSymmBox`, `rectLatticeBox`: symmetric and
  lattice-shifted cubes and rectangular boxes in `EuclideanSpace ℝ (Fin d)`.
* `cosTailEnergy`, `SummableCosTailEnergy`, `IsCosAdmissible`, `isCosAdmissible_iff_ennreal`,
  `cosTailEnergyRect`, `SummableCosTailEnergyRect`: cubic and rectangular tail cosine energies,
  modewise summability predicates, and $d$-dimensional COS-admissibility.
* `cosTailEnergy_one_comp`, `isCosAdmissible_one_comp_iff`: identification of the $d = 1$
  multidimensional definitions with `cosTailEnergy1D` and `IsCosAdmissible1D`.
* `latticeZetaSum`, `cosMomentConst`, `summable_latticeZetaSum`, `latticeZetaSum_pos`,
  `cosMomentConst_pos`: the lattice sum $S_{d,p}$ and constant $C_{d,p}$ for $p > d \ge 1$.

## Source correspondence

* `main.tex` (`arXiv:2512.02745v1`, Section 4):
  * Unlabelled definitions (lines 277–286): `symmCube`, `cosTailEnergy`, `SummableCosTailEnergy`,
    `IsCosAdmissible`, `isCosAdmissible_iff_ennreal`.
  * Proposition 2 (`\label{prop:moment-d}`, lines 310–327, 366–369, 474–477): `latticeCube`,
    `latticeZetaSum`, `cosMomentConst`, `summable_latticeZetaSum`, `latticeZetaSum_pos`,
    `cosMomentConst_pos`.
  * Remark 2 (lines 490–503): `rectSymmBox`, `rectLatticeBox`, `cosTailEnergyRect`,
    `SummableCosTailEnergyRect`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_2512_02745

section Definitions

/-- Symmetric $d$-dimensional cube $[-L, L]^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def symmCube (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Icc (-L) L}

/-- Unfolding lemma for `symmCube`. -/
lemma symmCube_def (d : ℕ) (L : ℝ) :
    symmCube d L = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (-L) L} :=
  (rfl)

/-- Membership characterization for `symmCube`. -/
@[simp, grind =]
lemma mem_symmCube_iff {d : ℕ} {L : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ symmCube d L ↔ ∀ i, x i ∈ Icc (-L) L :=
  Iff.rfl

/-- Lattice-shifted cube $Q_m = \prod_{i=1}^d [(2m_i - 1)L, (2m_i + 1)L]$ of side length $2L$. -/
def latticeCube (d : ℕ) (L : ℝ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Icc ((2 * (m i : ℝ) - 1) * L) ((2 * (m i : ℝ) + 1) * L)}

/-- Unfolding lemma for `latticeCube`. -/
lemma latticeCube_def (d : ℕ) (L : ℝ) (m : Fin d → ℤ) :
    latticeCube d L m =
      {x : EuclideanSpace ℝ (Fin d) |
        ∀ i, x i ∈ Icc ((2 * (m i : ℝ) - 1) * L) ((2 * (m i : ℝ) + 1) * L)} :=
  (rfl)

/-- Membership characterization for `latticeCube`. -/
@[simp, grind =]
lemma mem_latticeCube_iff {d : ℕ} {L : ℝ} {m : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ latticeCube d L m ↔
      ∀ i, x i ∈ Icc ((2 * (m i : ℝ) - 1) * L) ((2 * (m i : ℝ) + 1) * L) :=
  Iff.rfl

/-- The central lattice cube $Q_0$ equals $[-L, L]^d$. -/
@[simp]
lemma latticeCube_zero (d : ℕ) (L : ℝ) : latticeCube d L 0 = symmCube d L := by
  ext x
  simp only [mem_latticeCube_iff, mem_symmCube_iff, Pi.zero_apply, Int.cast_zero]
  refine forall_congr' fun i ↦ ?_
  have h1 : (2 * (0 : ℝ) - 1) * L = -L := by ring
  have h2 : (2 * (0 : ℝ) + 1) * L = L := by ring
  rw [h1, h2]

/-- Axis-aligned box $\prod_{i=1}^d [a_i, a_i + 2 L_i]$ in `EuclideanSpace ℝ (Fin d)`. -/
def rectBox {d : ℕ} (a L : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Icc (a i) (a i + 2 * L i)}

/-- Unfolding lemma for `rectBox`. -/
lemma rectBox_def {d : ℕ} (a L : Fin d → ℝ) :
    rectBox a L = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (a i) (a i + 2 * L i)} :=
  (rfl)

/-- Membership characterization for `rectBox`. -/
@[simp, grind =]
lemma mem_rectBox_iff {d : ℕ} {a L : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ rectBox a L ↔ ∀ i, x i ∈ Icc (a i) (a i + 2 * L i) :=
  Iff.rfl

/-- Symmetric rectangular box $\prod_{i=1}^d [-L_i, L_i]$ in `EuclideanSpace ℝ (Fin d)`. -/
def rectSymmBox {d : ℕ} (L : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Icc (-L i) (L i)}

/-- Unfolding lemma for `rectSymmBox`. -/
lemma rectSymmBox_def {d : ℕ} (L : Fin d → ℝ) :
    rectSymmBox L = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (-L i) (L i)} :=
  (rfl)

/-- Membership characterization for `rectSymmBox`. -/
@[simp, grind =]
lemma mem_rectSymmBox_iff {d : ℕ} {L : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ rectSymmBox L ↔ ∀ i, x i ∈ Icc (-L i) (L i) :=
  Iff.rfl

/-- Specialization of `rectSymmBox` to equal half-widths $L$. -/
@[simp]
lemma rectSymmBox_const (d : ℕ) (L : ℝ) : rectSymmBox (fun _ : Fin d ↦ L) = symmCube d L := by
  ext x; simp

/-- Lattice-shifted rectangular box $\prod_{i=1}^d [(2m_i - 1)L_i, (2m_i + 1)L_i]$. -/
def rectLatticeBox {d : ℕ} (L : Fin d → ℝ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Icc ((2 * (m i : ℝ) - 1) * L i) ((2 * (m i : ℝ) + 1) * L i)}

/-- Unfolding lemma for `rectLatticeBox`. -/
lemma rectLatticeBox_def {d : ℕ} (L : Fin d → ℝ) (m : Fin d → ℤ) :
    rectLatticeBox L m =
      {x : EuclideanSpace ℝ (Fin d) |
        ∀ i, x i ∈ Icc ((2 * (m i : ℝ) - 1) * L i) ((2 * (m i : ℝ) + 1) * L i)} :=
  (rfl)

/-- Membership characterization for `rectLatticeBox`. -/
@[simp, grind =]
lemma mem_rectLatticeBox_iff {d : ℕ} {L : Fin d → ℝ} {m : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ rectLatticeBox L m ↔
      ∀ i, x i ∈ Icc ((2 * (m i : ℝ) - 1) * L i) ((2 * (m i : ℝ) + 1) * L i) :=
  Iff.rfl

/-- Specialization of `rectLatticeBox` to equal half-widths $L$. -/
@[simp]
lemma rectLatticeBox_const (d : ℕ) (L : ℝ) (m : Fin d → ℤ) :
    rectLatticeBox (fun _ : Fin d ↦ L) m = latticeCube d L m := by
  ext x; simp

/-- Every lattice-shifted rectangular box is a `rectBox` with base corner $(2m_i - 1)L_i$. -/
lemma rectLatticeBox_eq_rectBox {d : ℕ} (L : Fin d → ℝ) (m : Fin d → ℤ) :
    rectLatticeBox L m = rectBox (fun i ↦ (2 * (m i : ℝ) - 1) * L i) L := by
  ext x
  simp only [mem_rectLatticeBox_iff, mem_rectBox_iff]
  refine forall_congr' fun i ↦ ?_
  have h : (2 * (m i : ℝ) + 1) * L i = (2 * (m i : ℝ) - 1) * L i + 2 * L i := by ring
  rw [h]

/-- The central lattice-shifted rectangular box equals `rectSymmBox L`. -/
@[simp]
lemma rectLatticeBox_zero {d : ℕ} (L : Fin d → ℝ) : rectLatticeBox L 0 = rectSymmBox L := by
  ext x
  simp only [mem_rectLatticeBox_iff, mem_rectSymmBox_iff, Pi.zero_apply, Int.cast_zero]
  refine forall_congr' fun i ↦ ?_
  have h1 : (2 * (0 : ℝ) - 1) * L i = -L i := by ring
  have h2 : (2 * (0 : ℝ) + 1) * L i = L i := by ring
  rw [h1, h2]

/-- Measurability of `rectBox a L`. -/
lemma measurableSet_rectBox {d : ℕ} (a L : Fin d → ℝ) : MeasurableSet (rectBox a L) := by
  have heq : rectBox a L = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
      Icc (a i) (a i + 2 * L i) := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable

/-- Measurability of `rectSymmBox L`. -/
lemma measurableSet_rectSymmBox {d : ℕ} (L : Fin d → ℝ) : MeasurableSet (rectSymmBox L) := by
  rw [← rectLatticeBox_zero, rectLatticeBox_eq_rectBox]
  exact measurableSet_rectBox _ _

/-- Measurability of `symmCube d L`. -/
lemma measurableSet_symmCube (d : ℕ) (L : ℝ) : MeasurableSet (symmCube d L) := by
  rw [← rectSymmBox_const]
  exact measurableSet_rectSymmBox _

/-- Measurability of `rectLatticeBox L m`. -/
lemma measurableSet_rectLatticeBox {d : ℕ} (L : Fin d → ℝ) (m : Fin d → ℤ) :
    MeasurableSet (rectLatticeBox L m) := by
  rw [rectLatticeBox_eq_rectBox]
  exact measurableSet_rectBox _ _

/-- $d$-dimensional tail cosine energy $B_d(L)$ for symmetric cubic truncation $[-L, L]^d$. -/
def cosTailEnergy (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) : ℝ :=
  ∑' k : Fin d → ℕ, (1 / L ^ d) *
    (∫ x in (symmCube d L)ᶜ,
      f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L) / (2 * L))) ^ 2

/-- Unfolding lemma for `cosTailEnergy`. -/
lemma cosTailEnergy_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    cosTailEnergy d f L =
      ∑' k : Fin d → ℕ, (1 / L ^ d) *
        (∫ x in (symmCube d L)ᶜ,
          f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L) / (2 * L))) ^ 2 :=
  (rfl)

/-- Nonnegativity of `cosTailEnergy` for `0 ≤ L`. -/
lemma cosTailEnergy_nonneg (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ cosTailEnergy d f L := by
  rw [cosTailEnergy_def]
  exact tsum_nonneg fun _ ↦ mul_nonneg (one_div_nonneg.mpr (pow_nonneg hL d)) (sq_nonneg _)

/-- Modewise summability of the $d$-dimensional tail cosine energy series $B_d(L)$. -/
def SummableCosTailEnergy (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) : Prop :=
  Summable fun k : Fin d → ℕ ↦ (1 / L ^ d) *
    (∫ x in (symmCube d L)ᶜ,
      f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L) / (2 * L))) ^ 2

/-- Characterization of `SummableCosTailEnergy`. -/
@[simp, grind =]
lemma summableCosTailEnergy_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} :
    SummableCosTailEnergy d f L ↔
      Summable fun k : Fin d → ℕ ↦ (1 / L ^ d) *
        (∫ x in (symmCube d L)ᶜ,
          f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L) / (2 * L))) ^ 2 :=
  Iff.rfl

/-- $d$-dimensional COS-admissibility: $f \in L^1(\mathbb{R}^d)$, the tail cosine energy series
$B_d(L)$ is eventually summable for large $L$, and $\lim_{L \to \infty} B_d(L) = 0$. -/
def IsCosAdmissible (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Integrable f volume ∧
    (∀ᶠ L in atTop, SummableCosTailEnergy d f L) ∧
    Tendsto (cosTailEnergy d f) atTop (𝓝 0)

/-- Characterization of `IsCosAdmissible`. -/
@[simp, grind =]
lemma isCosAdmissible_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsCosAdmissible d f ↔
      Integrable f volume ∧
        (∀ᶠ L in atTop, SummableCosTailEnergy d f L) ∧
        Tendsto (cosTailEnergy d f) atTop (𝓝 0) :=
  Iff.rfl

/-- Equivalence of `IsCosAdmissible d f` with convergence to $0$ in `ℝ≥0∞` of the extended-real
multidimensional tail cosine energy series, preventing non-summable series from defaulting to
`0`. -/
theorem isCosAdmissible_iff_ennreal {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsCosAdmissible d f ↔
      Integrable f volume ∧
        Tendsto (fun L : ℝ ↦ ∑' k : Fin d → ℕ, ENNReal.ofReal ((1 / L ^ d) *
          (∫ x in (symmCube d L)ᶜ,
            f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L) / (2 * L))) ^ 2))
          atTop (𝓝 0) := by
  rw [isCosAdmissible_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hsumm, htend⟩
    have heq : (fun L : ℝ ↦ ENNReal.ofReal (cosTailEnergy d f L)) =ᶠ[atTop]
        fun L : ℝ ↦ ∑' k : Fin d → ℕ, ENNReal.ofReal ((1 / L ^ d) *
          (∫ x in (symmCube d L)ᶜ,
            f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L) / (2 * L))) ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hsumm] with L hL hL_sum
      rw [cosTailEnergy_def]
      exact ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (one_div_nonneg.mpr (pow_nonneg hL.le d)) (sq_nonneg _))
        (summableCosTailEnergy_iff.mp hL_sum)
    have hofReal : Tendsto (fun L : ℝ ↦ ENNReal.ofReal (cosTailEnergy d f L)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp htend
    exact hofReal.congr' heq
  · intro htend
    have hlt_top : ∀ᶠ L : ℝ in atTop,
        (∑' k : Fin d → ℕ, ENNReal.ofReal ((1 / L ^ d) *
          (∫ x in (symmCube d L)ᶜ,
            f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L) / (2 * L))) ^ 2)) <
          (1 : ℝ≥0∞) :=
      htend.eventually (Iio_mem_nhds zero_lt_one)
    have hsumm : ∀ᶠ L : ℝ in atTop, SummableCosTailEnergy d f L := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hlt_top] with L hL hlt
      rw [summableCosTailEnergy_iff]
      have hne : (∑' k : Fin d → ℕ, (((1 / L ^ d) *
          (∫ x in (symmCube d L)ᶜ,
            f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L) / (2 * L))) ^ 2).toNNReal :
            ℝ≥0∞)) ≠ ⊤ := by
        refine ne_of_lt (lt_of_le_of_lt ?_ (lt_trans hlt ENNReal.one_lt_top))
        simp [ENNReal.ofReal]
      have hnn := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hne
      exact hnn.congr fun k ↦
        Real.coe_toNNReal _ (mul_nonneg (one_div_nonneg.mpr (pow_nonneg hL.le d)) (sq_nonneg _))
    refine ⟨hsumm, ?_⟩
    have htoReal : Tendsto (fun L : ℝ ↦ (∑' k : Fin d → ℕ, ENNReal.ofReal ((1 / L ^ d) *
        (∫ x in (symmCube d L)ᶜ,
          f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L) / (2 * L))) ^ 2)).toReal)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
    refine htoReal.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsumm] with L hL hL_sum
    rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (one_div_nonneg.mpr (pow_nonneg hL.le d)) (sq_nonneg _))
        (summableCosTailEnergy_iff.mp hL_sum),
      ← cosTailEnergy_def, ENNReal.toReal_ofReal (cosTailEnergy_nonneg d f hL.le)]

/-- Rectangular $d$-dimensional tail cosine energy $B_d(L_1, \dots, L_d)$ on
$\prod_{i=1}^d [-L_i, L_i]$. -/
def cosTailEnergyRect (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin d → ℝ) : ℝ :=
  ∑' k : Fin d → ℕ, (∏ i : Fin d, L i)⁻¹ *
    (∫ x in (rectSymmBox L)ᶜ,
      f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L i) / (2 * L i))) ^ 2

/-- Unfolding lemma for `cosTailEnergyRect`. -/
lemma cosTailEnergyRect_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin d → ℝ) :
    cosTailEnergyRect d f L =
      ∑' k : Fin d → ℕ, (∏ i : Fin d, L i)⁻¹ *
        (∫ x in (rectSymmBox L)ᶜ,
          f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L i) / (2 * L i))) ^ 2 :=
  (rfl)

/-- Nonnegativity of `cosTailEnergyRect` when all half-widths are nonnegative. -/
lemma cosTailEnergyRect_nonneg (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) {L : Fin d → ℝ}
    (hL : ∀ i, 0 ≤ L i) :
    0 ≤ cosTailEnergyRect d f L := by
  rw [cosTailEnergyRect_def]
  exact tsum_nonneg fun _ ↦
    mul_nonneg (inv_nonneg.mpr (Finset.prod_nonneg fun i _ ↦ hL i)) (sq_nonneg _)

/-- Modewise summability of the rectangular tail cosine energy series $B_d(L_1, \dots, L_d)$. -/
def SummableCosTailEnergyRect (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin d → ℝ) : Prop :=
  Summable fun k : Fin d → ℕ ↦ (∏ i : Fin d, L i)⁻¹ *
    (∫ x in (rectSymmBox L)ᶜ,
      f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L i) / (2 * L i))) ^ 2

/-- Characterization of `SummableCosTailEnergyRect`. -/
@[simp, grind =]
lemma summableCosTailEnergyRect_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : Fin d → ℝ} :
    SummableCosTailEnergyRect d f L ↔
      Summable fun k : Fin d → ℕ ↦ (∏ i : Fin d, L i)⁻¹ *
        (∫ x in (rectSymmBox L)ᶜ,
          f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L i) / (2 * L i))) ^ 2 :=
  Iff.rfl

/-- Specialization of `cosTailEnergyRect` to equal half-widths recovers `cosTailEnergy`. -/
@[simp]
lemma cosTailEnergyRect_const (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    cosTailEnergyRect d f (fun _ ↦ L) = cosTailEnergy d f L := by
  rw [cosTailEnergyRect_def, cosTailEnergy_def]
  simp only [rectSymmBox_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div]

/-- Specialization of `SummableCosTailEnergyRect` to equal half-widths. -/
lemma summableCosTailEnergyRect_const (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    SummableCosTailEnergyRect d f (fun _ ↦ L) ↔ SummableCosTailEnergy d f L := by
  rw [summableCosTailEnergyRect_iff, summableCosTailEnergy_iff]
  simp only [rectSymmBox_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div]

/-- Lattice zeta / Epstein sum $S_{d,p} = \sum_{m \in \mathbb{Z}^d \setminus \{0\}} |m|^{-p}$. -/
def latticeZetaSum (d : ℕ) (p : ℝ) : ℝ :=
  ∑' m : {m : Fin d → ℤ // m ≠ 0}, ‖WithLp.toLp 2 (fun i : Fin d ↦ (m.1 i : ℝ))‖ ^ (-p)

/-- Unfolding lemma for `latticeZetaSum`. -/
lemma latticeZetaSum_def (d : ℕ) (p : ℝ) :
    latticeZetaSum d p =
      ∑' m : {m : Fin d → ℤ // m ≠ 0},
        ‖WithLp.toLp 2 (fun i : Fin d ↦ (m.1 i : ℝ))‖ ^ (-p) :=
  (rfl)

/-- Weighted multidimensional COS constant
$C_{d,p} = 2^{d-1} (1 + d^{p/2}) S_{d,p}$. -/
def cosMomentConst (d : ℕ) (p : ℝ) : ℝ :=
  (2 : ℝ) ^ (d - 1) * (1 + (d : ℝ) ^ (p / 2)) * latticeZetaSum d p

/-- Unfolding lemma for `cosMomentConst`. -/
lemma cosMomentConst_def (d : ℕ) (p : ℝ) :
    cosMomentConst d p = (2 : ℝ) ^ (d - 1) * (1 + (d : ℝ) ^ (p / 2)) * latticeZetaSum d p :=
  (rfl)

end Definitions

section OneDimConsistency

private def finOneMeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma finOneMeasEquiv_apply (u : EuclideanSpace ℝ (Fin 1)) :
    finOneMeasEquiv u = u 0 :=
  rfl

private lemma measurePreserving_finOneMeasEquiv :
    MeasurePreserving finOneMeasEquiv volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma setIntegral_finOne_cos_eq (f : ℝ → ℝ) (L : ℝ) (k : ℕ) :
    ∫ u in (symmCube 1 L)ᶜ,
      f (u 0) * ∏ i : Fin 1, Real.cos ((k : ℝ) * Real.pi * (u i + L) / (2 * L)) =
    ∫ x in (Icc (-L) L)ᶜ,
      f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L)) := by
  have hpre : finOneMeasEquiv ⁻¹' (Icc (-L) L)ᶜ = (symmCube 1 L)ᶜ := by
    ext u
    simp only [mem_preimage, mem_compl_iff, mem_symmCube_iff, finOneMeasEquiv_apply]
    exact ⟨fun h hall ↦ h (hall 0), fun h h0 ↦ h fun i ↦ by fin_cases i; exact h0⟩
  have hfun :
      (fun u : EuclideanSpace ℝ (Fin 1) ↦
        f (u 0) * ∏ i : Fin 1, Real.cos ((k : ℝ) * Real.pi * (u i + L) / (2 * L))) =
      (fun x : ℝ ↦ f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ∘
        finOneMeasEquiv := by
    ext u
    simp [finOneMeasEquiv_apply, Finset.univ_unique]
  rw [hfun, ← hpre]
  exact measurePreserving_finOneMeasEquiv.setIntegral_preimage_emb
    finOneMeasEquiv.measurableEmbedding
    (fun x : ℝ ↦ f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) (Icc (-L) L)ᶜ

/-- At $d = 1$, the multidimensional tail cosine energy `cosTailEnergy 1` agrees with
`cosTailEnergy1D`. -/
theorem cosTailEnergy_one_comp (f : ℝ → ℝ) (L : ℝ) :
    cosTailEnergy 1 (fun u : EuclideanSpace ℝ (Fin 1) ↦ f (u 0)) L = cosTailEnergy1D f L := by
  rw [cosTailEnergy_def, cosTailEnergy1D_def]
  rw [← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have hk : ∀ i : Fin 1, (Equiv.funUnique (Fin 1) ℕ).symm k i = k := fun _ ↦ rfl
  simp_rw [hk]
  rw [pow_one, setIntegral_finOne_cos_eq f L k]

/-- At $d = 1$, multidimensional COS-admissibility of $u \mapsto f(u_0)$ is equivalent to
one-dimensional COS-admissibility of $f$. -/
theorem isCosAdmissible_one_comp_iff (f : ℝ → ℝ) :
    IsCosAdmissible 1 (fun u : EuclideanSpace ℝ (Fin 1) ↦ f (u 0)) ↔ IsCosAdmissible1D f := by
  rw [isCosAdmissible_iff, isCosAdmissible1D_iff]
  have hint :
      Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦ f (u 0)) volume ↔ Integrable f volume := by
    change Integrable (f ∘ finOneMeasEquiv) volume ↔ Integrable f volume
    exact measurePreserving_finOneMeasEquiv.integrable_comp_emb
      finOneMeasEquiv.measurableEmbedding
  have hsumm : ∀ L : ℝ,
      SummableCosTailEnergy 1 (fun u : EuclideanSpace ℝ (Fin 1) ↦ f (u 0)) L ↔
        SummableCosTailEnergy1D f L := by
    intro L
    rw [summableCosTailEnergy_iff, summableCosTailEnergy1D_iff]
    rw [← (Equiv.funUnique (Fin 1) ℕ).symm.summable_iff]
    refine summable_congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    have hk : ∀ i : Fin 1, (Equiv.funUnique (Fin 1) ℕ).symm k i = k := fun _ ↦ rfl
    simp_rw [hk]
    rw [pow_one, setIntegral_finOne_cos_eq f L k]
  have hfun :
      cosTailEnergy 1 (fun u : EuclideanSpace ℝ (Fin 1) ↦ f (u 0)) = cosTailEnergy1D f :=
    funext fun L ↦ cosTailEnergy_one_comp f L
  simp_rw [hint, hsumm, hfun]

end OneDimConsistency

section LatticeZeta

/-- Positivity of the Euclidean norm of a nonzero integer lattice vector $m \in \mathbb{Z}^d$. -/
lemma norm_zVec_pos {d : ℕ} {m : Fin d → ℤ} (hm : m ≠ 0) :
    0 < ‖WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ))‖ := by
  rw [norm_pos_iff]
  intro hzero
  apply hm
  ext i
  have hi : (WithLp.toLp 2 (fun j : Fin d ↦ (m j : ℝ))) i = (0 : EuclideanSpace ℝ (Fin d)) i :=
    congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hzero
  simpa using hi

/-- The lattice sum $\sum_{m \in \mathbb{Z}^d \setminus \{0\}} |m|^{-p}$ converges whenever
$p > d$. -/
theorem summable_latticeZetaSum {d : ℕ} {p : ℝ} (hp : (d : ℝ) < p) :
    Summable fun m : {m : Fin d → ℤ // m ≠ 0} ↦
      ‖WithLp.toLp 2 (fun i : Fin d ↦ (m.1 i : ℝ))‖ ^ (-p) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℤ (Set.range b)
  have hrank : Module.finrank ℤ Λ = d := by
    rw [ZLattice.rank ℝ Λ, finrank_euclideanSpace_fin]
  have hsumΛ : Summable fun z : Λ ↦ ‖(z : EuclideanSpace ℝ (Fin d))‖ ^ (-p) := by
    simpa only [Submodule.norm_coe] using
      (ZLattice.summable_norm_rpow (L := Λ) (-p) (by rw [hrank]; linarith))
  have hmem : ∀ m : Fin d → ℤ, WithLp.toLp 2 (fun i : Fin d ↦ (m i : ℝ)) ∈ Λ := by
    intro m
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (m i : ℝ)
    have heq : v = ∑ i : Fin d, m i • b i := by
      conv_lhs => rw [← b.sum_repr v]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrepr : b.repr v i = (m i : ℝ) := by simp [b, v]
      rw [hrepr, Int.cast_smul_eq_zsmul]
    change v ∈ Λ
    rw [heq]
    exact Submodule.sum_mem Λ fun i _ ↦
      Submodule.smul_mem Λ (m i) (Submodule.subset_span (Set.mem_range_self i))
  let φ : {m : Fin d → ℤ // m ≠ 0} → Λ :=
    fun m ↦ ⟨WithLp.toLp 2 (fun i : Fin d ↦ (m.1 i : ℝ)), hmem m.1⟩
  have hφ_inj : Function.Injective φ := by
    intro m₁ m₂ h
    ext i
    have hval : (φ m₁ : EuclideanSpace ℝ (Fin d)) i = (φ m₂ : EuclideanSpace ℝ (Fin d)) i :=
      congrArg (fun z : Λ ↦ (z : EuclideanSpace ℝ (Fin d)) i) h
    simpa [φ] using hval
  exact (hsumΛ.comp_injective hφ_inj).congr fun _ ↦ rfl

/-- Positivity of the lattice sum $S_{d,p}$ for $d \ge 1$ and $p > d$. -/
theorem latticeZetaSum_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : (d : ℝ) < p) :
    0 < latticeZetaSum d p := by
  rw [latticeZetaSum_def]
  let i0 : Fin d := ⟨0, hd⟩
  let m0 : {m : Fin d → ℤ // m ≠ 0} :=
    ⟨Pi.single i0 1, fun h ↦ by
      have h0 : (Pi.single i0 (1 : ℤ) : Fin d → ℤ) i0 = (0 : Fin d → ℤ) i0 := congrFun h i0
      simp at h0⟩
  have hnorm : ‖WithLp.toLp 2 (fun i : Fin d ↦ (m0.1 i : ℝ))‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (fun i : Fin d ↦ (m0.1 i : ℝ))‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ i : Fin d,
          ‖(WithLp.toLp 2 (fun j : Fin d ↦ (m0.1 j : ℝ))) i‖ ^ 2 =
            if i = i0 then (1 : ℝ) else 0 := by
        intro i
        by_cases hi : i = i0
        · subst hi; simp [m0]
        · have hne : m0.1 i = 0 := Pi.single_eq_of_ne hi 1
          simp [hne, hi]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin d ↦ (m0.1 i : ℝ)))]
  have hle :
      (1 : ℝ) ≤
        ∑' m : {m : Fin d → ℤ // m ≠ 0},
          ‖WithLp.toLp 2 (fun i : Fin d ↦ (m.1 i : ℝ))‖ ^ (-p) := by
    calc
      (1 : ℝ) = ‖WithLp.toLp 2 (fun i : Fin d ↦ (m0.1 i : ℝ))‖ ^ (-p) := by
        rw [hnorm, Real.one_rpow]
      _ ≤ ∑' m : {m : Fin d → ℤ // m ≠ 0},
            ‖WithLp.toLp 2 (fun i : Fin d ↦ (m.1 i : ℝ))‖ ^ (-p) :=
        (summable_latticeZetaSum hp).le_tsum m0 fun _ _ ↦ by positivity
  linarith

/-- Positivity of the weighted multidimensional COS constant $C_{d,p}$ for $d \ge 1$ and
$p > d$. -/
theorem cosMomentConst_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : (d : ℝ) < p) :
    0 < cosMomentConst d p := by
  rw [cosMomentConst_def]
  have hS : 0 < latticeZetaSum d p := latticeZetaSum_pos hd hp
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
  have h2 : (0 : ℝ) < 1 + (d : ℝ) ^ (p / 2) := by positivity
  positivity

end LatticeZeta

end Papers.arxiv_2512_02745
