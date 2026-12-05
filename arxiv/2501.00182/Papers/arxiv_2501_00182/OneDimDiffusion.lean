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

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# One-Dimensional Tiled Dynamical Systems and Deterministic Diffusion

This module formalizes Sections 1 and 2 of Irina L. Nizhnik,
*Deterministic diffusion in dynamical systems with a tiled phase space* (`arXiv:2501.00182`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2501_00182.unitInterval`, `Papers.arxiv_2501_00182.tileIndex1D`:
  Partition of `ℝ` into half-open unit intervals `I_k = [k - 1/2, k + 1/2)` (`k ∈ ℤ`) and the
  corresponding tile-index projection `⌊x + 1/2⌋`.
- `Papers.arxiv_2501_00182.tiledMap1D`,
  `Papers.arxiv_2501_00182.tiledMap1D_preimage_singleton`:
  Piecewise-linear expanding map `f(k + u) = k + (2m + 1)u` for `u ∈ [-1/2, 1/2)`, its
  `1`-periodicity with lift `f(x + n) = f(x) + n`, and the exact `(2m + 1)`-element preimage fiber.
- `Papers.arxiv_2501_00182.perronFrobenius1D`,
  `Papers.arxiv_2501_00182.map_withDensity_tiledMap1D`,
  `Papers.arxiv_2501_00182.diracKernel1D`:
  The Perron–Frobenius transfer operator `ℱ`, pushforward identity for densities with respect to
  Lebesgue measure, preservation of interval-wise constant densities, and equivalence with
  convolution against the discrete Dirac transfer measure `E = (1 / Λ) ∑_{j=-m}^m δ_j`.
- `Papers.arxiv_2501_00182.initDensity1D`, `Papers.arxiv_2501_00182.fourier_initDensity1D`,
  `Papers.arxiv_2501_00182.fourierKernel1D`, `Papers.arxiv_2501_00182.fourierKernel1D_taylor`,
  `Papers.arxiv_2501_00182.tendsto_fourier_iter_perronFrobenius1D_rescaled`,
  `Papers.arxiv_2501_00182.inverseFourier_gaussian1D`:
  Fourier transforms `ρ̃₀(λ) = (2/λ) sin(λ/2)` and `Ẽ(λ) = (1/Λ)(1 + 2 ∑_{j=1}^m cos(λ j))`,
  second-order Taylor expansion `1 - λ²(Λ² - 1)/24 + O(λ⁴)`, diffusive Fourier scaling limit
  `exp(-λ²(Λ² - 1)/24)`, and inverse Fourier Gaussian density `(h / √π) exp(-h² x²)` with
  `h² = 6 / (n(Λ² - 1))`.

## Source correspondence

- Section 1 (`Nizheq:1`–`Nizheq:2`, lines 71–118): discrete-time trajectory `x_{n+1} = f(x_n)`,
  measure pushforward `μ₁(A) = μ₀(f⁻¹(A))`, and Perron–Frobenius density formula.
- Section 2 (`Nizheq:3`, lines 119–156): interval partition `I_k`, odd expansion `Λ = 2m + 1`,
  Dirac transfer measure `E`, Fourier transform expansion, `n`-step asymptotic Gaussian Fourier
  transform, and inverse Fourier Gaussian density.

## Formalization Notes

- None affecting formalized statements. (In the intermediate display formula for `Ẽ(λ)` in
  Section 2, `1/λ` and `e^{iλx}` appear as typographical slips for `1/Λ` and `e^{iλj}` before
  the immediately following cosine formula; `fourier_diracKernel1D` formalizes the intended sum.)
-/

public section

noncomputable section

namespace Papers.arxiv_2501_00182

open MeasureTheory Filter Topology
open scoped BigOperators

/-! ### 1. Unit Interval Partition of the Real Line -/

/-- The `k`-th half-open unit interval `I_k = [k - 1/2, k + 1/2)` tiling `ℝ`. -/
@[expose]
def unitInterval (k : ℤ) : Set ℝ :=
  Set.Ico ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)

theorem unitInterval_def (k : ℤ) :
    unitInterval k = Set.Ico ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := rfl

@[simp]
theorem mem_unitInterval_iff (k : ℤ) (x : ℝ) :
    x ∈ unitInterval k ↔ (k : ℝ) - 1 / 2 ≤ x ∧ x < (k : ℝ) + 1 / 2 :=
  Iff.rfl

theorem measurableSet_unitInterval (k : ℤ) : MeasurableSet (unitInterval k) :=
  measurableSet_Ico

theorem volume_unitInterval (k : ℤ) : volume (unitInterval k) = 1 := by
  rw [unitInterval_def, Real.volume_Ico]
  norm_num

/-- The integer index `k = ⌊x + 1/2⌋` of the unique interval `I_k` containing `x : ℝ`. -/
@[expose]
def tileIndex1D (x : ℝ) : ℤ :=
  ⌊x + 1 / 2⌋

theorem tileIndex1D_def (x : ℝ) : tileIndex1D x = ⌊x + 1 / 2⌋ := rfl

@[simp]
theorem tileIndex1D_eq_iff (x : ℝ) (k : ℤ) : tileIndex1D x = k ↔ x ∈ unitInterval k := by
  rw [tileIndex1D_def, Int.floor_eq_iff, mem_unitInterval_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem mem_unitInterval_tileIndex1D (x : ℝ) : x ∈ unitInterval (tileIndex1D x) :=
  (tileIndex1D_eq_iff x (tileIndex1D x)).mp rfl

@[simp]
theorem tileIndex1D_add_int (x : ℝ) (n : ℤ) : tileIndex1D (x + n) = tileIndex1D x + n := by
  rw [tileIndex1D_def, tileIndex1D_def]
  have h : x + (n : ℝ) + 1 / 2 = (x + 1 / 2) + (n : ℝ) := by ring
  rw [h, Int.floor_add_intCast]

theorem tileIndex1D_add_unit (k : ℤ) {u : ℝ} (hu : u ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)) :
    tileIndex1D ((k : ℝ) + u) = k := by
  rw [tileIndex1D_eq_iff, mem_unitInterval_iff]
  rw [Set.mem_Ico] at hu
  constructor <;> linarith

theorem unitInterval_pairwiseDisjoint :
    Pairwise (fun k l ↦ Disjoint (unitInterval k) (unitInterval l)) := by
  intro k l hkl
  rw [Set.disjoint_left]
  intro x hxk hxl
  exact hkl (((tileIndex1D_eq_iff x k).mpr hxk).symm.trans ((tileIndex1D_eq_iff x l).mpr hxl))

theorem iUnion_unitInterval_eq_univ : (⋃ k : ℤ, unitInterval k) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨tileIndex1D x, mem_unitInterval_tileIndex1D x⟩

@[fun_prop]
theorem measurable_tileIndex1D : Measurable tileIndex1D :=
  (Monotone.measurable Int.floor_mono).comp (measurable_id.add measurable_const)

/-! ### 2. Piecewise-Linear Tiled Expanding Map -/

/-- Piecewise-linear expanding map `f(k + u) = k + (2m + 1)u` on each tile `I_k`,
with odd expansion factor `Λ = 2m + 1`. -/
@[expose]
def tiledMap1D (m : ℕ) (x : ℝ) : ℝ :=
  let k := tileIndex1D x
  (k : ℝ) + (2 * (m : ℝ) + 1) * (x - (k : ℝ))

theorem tiledMap1D_def (m : ℕ) (x : ℝ) :
    tiledMap1D m x = (tileIndex1D x : ℝ) + (2 * (m : ℝ) + 1) * (x - (tileIndex1D x : ℝ)) := rfl

theorem tiledMap1D_eq_on_unitInterval (m : ℕ) (k : ℤ) {u : ℝ}
    (hu : u ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)) :
    tiledMap1D m ((k : ℝ) + u) = (k : ℝ) + (2 * (m : ℝ) + 1) * u := by
  rw [tiledMap1D_def, tileIndex1D_add_unit k hu]
  ring

@[simp]
theorem tiledMap1D_add_int (m : ℕ) (x : ℝ) (n : ℤ) :
    tiledMap1D m (x + n) = tiledMap1D m x + n := by
  rw [tiledMap1D_def, tiledMap1D_def, tileIndex1D_add_int]
  push_cast
  ring

@[fun_prop]
theorem measurable_tiledMap1D (m : ℕ) : Measurable (tiledMap1D m) := by
  have hk : Measurable fun x : ℝ ↦ (tileIndex1D x : ℝ) :=
    (measurable_of_countable (fun k : ℤ ↦ (k : ℝ))).comp measurable_tileIndex1D
  exact hk.add (measurable_const.mul (measurable_id.sub hk))

/-- The `j`-th preimage branch of `x` under `tiledMap1D m` for `j ∈ [-m, m]`. -/
@[expose]
def preimagePoint1D (m : ℕ) (x : ℝ) (j : ℤ) : ℝ :=
  ((tileIndex1D x - j : ℤ) : ℝ) +
    (x - ((tileIndex1D x - j : ℤ) : ℝ)) / (2 * (m : ℝ) + 1)

theorem preimagePoint1D_def (m : ℕ) (x : ℝ) (j : ℤ) :
    preimagePoint1D m x j = ((tileIndex1D x - j : ℤ) : ℝ) +
      (x - ((tileIndex1D x - j : ℤ) : ℝ)) / (2 * (m : ℝ) + 1) := rfl

private lemma oddFactor_pos (m : ℕ) : (0 : ℝ) < 2 * (m : ℝ) + 1 := by
  positivity

theorem tileIndex1D_preimagePoint1D (m : ℕ) (x : ℝ) {j : ℤ}
    (hj : j ∈ Finset.Icc (-(m : ℤ)) m) :
    tileIndex1D (preimagePoint1D m x j) = tileIndex1D x - j := by
  rw [Finset.mem_Icc] at hj
  have hx := mem_unitInterval_tileIndex1D x
  rw [mem_unitInterval_iff] at hx
  have hΛ : (0 : ℝ) < 2 * (m : ℝ) + 1 := oddFactor_pos m
  have hj1 : -(m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
  have hj2 : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj.2
  apply tileIndex1D_add_unit
  rw [Set.mem_Ico]
  push_cast
  exact ⟨(le_div_iff₀ hΛ).mpr (by linarith), (div_lt_iff₀ hΛ).mpr (by linarith)⟩

theorem tiledMap1D_preimagePoint1D (m : ℕ) (x : ℝ) {j : ℤ}
    (hj : j ∈ Finset.Icc (-(m : ℤ)) m) :
    tiledMap1D m (preimagePoint1D m x j) = x := by
  have hΛ : 2 * (m : ℝ) + 1 ≠ 0 := ne_of_gt (oddFactor_pos m)
  rw [tiledMap1D_def, tileIndex1D_preimagePoint1D m x hj, preimagePoint1D_def]
  field_simp [hΛ]
  ring

theorem preimagePoint1D_injOn (m : ℕ) (x : ℝ) :
    Set.InjOn (preimagePoint1D m x) (Finset.Icc (-(m : ℤ)) m) := by
  intro j₁ hj₁ j₂ hj₂ h
  simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
  by_cases hm : m = 0
  · subst hm; omega
  · have hΛ : 2 * (m : ℝ) + 1 ≠ 0 := ne_of_gt (oddFactor_pos m)
    simp only [preimagePoint1D_def] at h
    have hmul : (2 * (m : ℝ) + 1) * (((tileIndex1D x - j₁ : ℤ) : ℝ) +
        (x - ((tileIndex1D x - j₁ : ℤ) : ℝ)) / (2 * (m : ℝ) + 1)) =
      (2 * (m : ℝ) + 1) * (((tileIndex1D x - j₂ : ℤ) : ℝ) +
        (x - ((tileIndex1D x - j₂ : ℤ) : ℝ)) / (2 * (m : ℝ) + 1)) := by rw [h]
    field_simp [hΛ] at hmul
    have hm' : (2 * (m : ℝ)) ≠ 0 := by positivity
    have hcast : ((tileIndex1D x - j₁ : ℤ) : ℝ) = ((tileIndex1D x - j₂ : ℤ) : ℝ) :=
      mul_right_cancel₀ hm' (by linarith)
    have hint : tileIndex1D x - j₁ = tileIndex1D x - j₂ := Int.cast_injective hcast
    omega

theorem tiledMap1D_preimage_singleton (m : ℕ) (x : ℝ) :
    tiledMap1D m ⁻¹' {x} =
      ↑((Finset.Icc (-(m : ℤ)) m).image (preimagePoint1D m x)) := by
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_image, Set.mem_image,
    Finset.mem_coe]
  constructor
  · intro hy
    refine ⟨tileIndex1D x - tileIndex1D y, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have hx := mem_unitInterval_tileIndex1D x
      have hyi := mem_unitInterval_tileIndex1D y
      rw [mem_unitInterval_iff] at hx hyi
      have hΛ : (0 : ℝ) < 2 * (m : ℝ) + 1 := oddFactor_pos m
      have hy_eq : (tileIndex1D y : ℝ) + (2 * (m : ℝ) + 1) * (y - (tileIndex1D y : ℝ)) = x := hy
      have hlow : (-(m : ℤ) : ℝ) - 1 < ((tileIndex1D x - tileIndex1D y : ℤ) : ℝ) := by
        push_cast; nlinarith
      have hhigh : ((tileIndex1D x - tileIndex1D y : ℤ) : ℝ) < (m : ℝ) + 1 := by
        push_cast; nlinarith
      have hlow' : -(m : ℤ) - 1 < tileIndex1D x - tileIndex1D y := by exact_mod_cast hlow
      have hhigh' : tileIndex1D x - tileIndex1D y < (m : ℤ) + 1 := by exact_mod_cast hhigh
      omega
    · have hΛ : 2 * (m : ℝ) + 1 ≠ 0 := ne_of_gt (oddFactor_pos m)
      rw [preimagePoint1D_def, sub_sub_self, ← hy, tiledMap1D_def]
      field_simp [hΛ]
      ring
  · rintro ⟨j, hj, rfl⟩
    exact tiledMap1D_preimagePoint1D m x hj

theorem card_tiledMap1D_preimage_singleton (m : ℕ) (x : ℝ) :
    ((Finset.Icc (-(m : ℤ)) m).image (preimagePoint1D m x)).card = 2 * m + 1 := by
  rw [Finset.card_image_of_injOn (preimagePoint1D_injOn m x), Int.card_Icc]
  omega

/-! ### 3. Perron–Frobenius Operator and Dirac Transfer Measure -/

/-- The Perron–Frobenius transfer operator `ℱ` associated with `tiledMap1D m`. -/
@[expose]
def perronFrobenius1D (m : ℕ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * (m : ℝ) + 1)) *
    ∑ j ∈ Finset.Icc (-(m : ℤ)) m, ρ (preimagePoint1D m x j)

theorem perronFrobenius1D_def (m : ℕ) (ρ : ℝ → ℝ) (x : ℝ) :
    perronFrobenius1D m ρ x = (1 / (2 * (m : ℝ) + 1)) *
      ∑ j ∈ Finset.Icc (-(m : ℤ)) m, ρ (preimagePoint1D m x j) := rfl

theorem perronFrobenius1D_eq_preimage_sum (m : ℕ) (ρ : ℝ → ℝ) (x : ℝ) :
    perronFrobenius1D m ρ x = (1 / (2 * (m : ℝ) + 1)) *
      ∑ y ∈ (Finset.Icc (-(m : ℤ)) m).image (preimagePoint1D m x), ρ y := by
  rw [perronFrobenius1D_def, Finset.sum_image (preimagePoint1D_injOn m x)]

theorem perronFrobenius1D_add (m : ℕ) (ρ₁ ρ₂ : ℝ → ℝ) (x : ℝ) :
    perronFrobenius1D m (ρ₁ + ρ₂) x =
      perronFrobenius1D m ρ₁ x + perronFrobenius1D m ρ₂ x := by
  simp only [perronFrobenius1D_def, Pi.add_apply, Finset.sum_add_distrib, mul_add]

theorem perronFrobenius1D_smul (m : ℕ) (a : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    perronFrobenius1D m (a • ρ) x = a * perronFrobenius1D m ρ x := by
  simp only [perronFrobenius1D_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem perronFrobenius1D_nonneg (m : ℕ) {ρ : ℝ → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (x : ℝ) :
    0 ≤ perronFrobenius1D m ρ x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hρ _)

@[fun_prop]
theorem measurable_perronFrobenius1D (m : ℕ) {ρ : ℝ → ℝ} (hρ : Measurable ρ) :
    Measurable (perronFrobenius1D m ρ) := by
  refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hρ.comp ?_)
  have hkj : Measurable fun x : ℝ ↦ ((tileIndex1D x - j : ℤ) : ℝ) :=
    (measurable_of_countable (fun k : ℤ ↦ (k : ℝ))).comp
      (measurable_tileIndex1D.sub measurable_const)
  exact hkj.add ((measurable_id.sub hkj).div_const _)

private lemma lintegral_affine_comp (a b : ℝ) (ha : a ≠ 0) {g : ℝ → ENNReal}
    (hg : Measurable g) :
    ∫⁻ y : ℝ, g (a * y + b) ∂volume = ENNReal.ofReal |a|⁻¹ * ∫⁻ x : ℝ, g x ∂volume := by
  have hcomp : (fun y : ℝ ↦ a * y + b) = (fun x ↦ x + b) ∘ (fun x ↦ a * x) := rfl
  have hmap : Measure.map (fun y : ℝ ↦ a * y + b) volume = ENNReal.ofReal |a|⁻¹ • volume := by
    rw [hcomp, ← Measure.map_map (measurable_add_const b) (measurable_const_mul a),
      Real.map_volume_mul_left ha, Measure.map_smul, map_add_right_eq_self, abs_inv]
    exact (measurable_add_const b).aemeasurable
  rw [← lintegral_map hg ((measurable_const_mul a).add_const b), hmap, lintegral_smul_measure,
    smul_eq_mul]

private lemma setLIntegral_finset_sum_ennreal {s : Set ℝ} {I : Finset ℤ}
    {f : ℤ → ℝ → ENNReal} (hf : ∀ j, Measurable (f j)) :
    ∫⁻ x in s, ∑ j ∈ I, f j x ∂volume = ∑ j ∈ I, ∫⁻ x in s, f j x ∂volume := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a), ih]

theorem map_withDensity_tiledMap1D (m : ℕ) {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) :
    Measure.map (tiledMap1D m) (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (perronFrobenius1D m ρ x)) := by
  have hΛ : (0 : ℝ) < 2 * (m : ℝ) + 1 := oddFactor_pos m
  have hΛ_ne : 2 * (m : ℝ) + 1 ≠ 0 := ne_of_gt hΛ
  ext s hs
  rw [Measure.map_apply (measurable_tiledMap1D m) hs,
    withDensity_apply _ ((measurable_tiledMap1D m) hs), withDensity_apply _ hs]
  have hdecomp : tiledMap1D m ⁻¹' s = ⋃ k : ℤ, (tiledMap1D m ⁻¹' s) ∩ unitInterval k := by
    rw [← Set.inter_iUnion, iUnion_unitInterval_eq_univ, Set.inter_univ]
  rw [hdecomp, lintegral_iUnion (fun k ↦ ((measurable_tiledMap1D m) hs).inter
      (measurableSet_unitInterval k))
    (fun k l hkl ↦ (unitInterval_pairwiseDisjoint hkl).mono
      Set.inter_subset_right Set.inter_subset_right)]
  have hterm : ∀ k : ℤ,
      ∫⁻ y in (tiledMap1D m ⁻¹' s) ∩ unitInterval k, ENNReal.ofReal (ρ y) ∂volume =
        ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
          ∫⁻ x in s ∩ unitInterval (k + j),
            ENNReal.ofReal (1 / (2 * (m : ℝ) + 1)) *
              ENNReal.ofReal (ρ ((k : ℝ) + (x - (k : ℝ)) / (2 * (m : ℝ) + 1))) ∂volume := by
    intro k
    let φ : ℝ → ℝ := fun y ↦ (2 * (m : ℝ) + 1) * y + (1 - (2 * (m : ℝ) + 1)) * (k : ℝ)
    let ψ : ℝ → ℝ := fun x ↦ (k : ℝ) + (x - (k : ℝ)) / (2 * (m : ℝ) + 1)
    have hφψ : ∀ x, φ (ψ x) = x := fun x ↦ by dsimp [φ, ψ]; field_simp [hΛ_ne]; ring
    have hψφ : ∀ y, ψ (φ y) = y := fun y ↦ by dsimp [φ, ψ]; field_simp [hΛ_ne]; ring
    have htile_iff : ∀ x, ψ x ∈ unitInterval k ↔ x ∈ ⋃ j ∈ Finset.Icc (-(m : ℤ)) m,
        unitInterval (k + j) := by
      intro x
      simp only [ψ, mem_unitInterval_iff, Set.mem_iUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : -(1 / 2 : ℝ) * (2 * (m : ℝ) + 1) ≤ x - k :=
          (le_div_iff₀ hΛ).mp (by linarith)
        have h2' : x - k < (1 / 2 : ℝ) * (2 * (m : ℝ) + 1) :=
          (div_lt_iff₀ hΛ).mp (by linarith)
        have hx := mem_unitInterval_tileIndex1D x
        rw [mem_unitInterval_iff] at hx
        refine ⟨tileIndex1D x - k, ⟨?_, ?_⟩, ?_⟩
        · have hlow : (-(m : ℤ) : ℝ) - 1 < ((tileIndex1D x - k : ℤ) : ℝ) := by
            push_cast; linarith
          have hlow' : -(m : ℤ) - 1 < tileIndex1D x - k := by exact_mod_cast hlow
          omega
        · have hhigh : ((tileIndex1D x - k : ℤ) : ℝ) < (m : ℝ) + 1 := by
            push_cast; linarith
          have hhigh' : tileIndex1D x - k < (m : ℤ) + 1 := by exact_mod_cast hhigh
          omega
        · push_cast; constructor <;> linarith
      · rintro ⟨j, ⟨hj1, hj2⟩, hx1, hx2⟩
        have hj1' : -(m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        have hj2' : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj2
        push_cast at hx1 hx2
        have h1' : -(1 / 2 : ℝ) ≤ (x - k) / (2 * (m : ℝ) + 1) :=
          (le_div_iff₀ hΛ).mpr (by linarith)
        have h2' : (x - k) / (2 * (m : ℝ) + 1) < 1 / 2 :=
          (div_lt_iff₀ hΛ).mpr (by linarith)
        constructor <;> linarith
    have heq_ind : ∀ y,
        ((tiledMap1D m ⁻¹' s) ∩ unitInterval k).indicator (fun z ↦ ENNReal.ofReal (ρ z)) y =
          ((s ∩ ⋃ j ∈ Finset.Icc (-(m : ℤ)) m, unitInterval (k + j)).indicator
            (fun x ↦ ENNReal.ofReal (ρ (ψ x)))) (φ y) := by
      intro y
      by_cases hyk : y ∈ unitInterval k
      · have hfy : tiledMap1D m y = φ y := by
          rw [tiledMap1D_def, (tileIndex1D_eq_iff y k).mpr hyk]
          dsimp [φ]
          ring
        have hmem : y ∈ (tiledMap1D m ⁻¹' s) ∩ unitInterval k ↔
            φ y ∈ s ∩ ⋃ j ∈ Finset.Icc (-(m : ℤ)) m, unitInterval (k + j) := by
          simp only [Set.mem_inter_iff, Set.mem_preimage, hfy, ← htile_iff, hψφ, hyk, and_true]
        by_cases h1 : y ∈ (tiledMap1D m ⁻¹' s) ∩ unitInterval k
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hmem.mp h1), hψφ]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h2 ↦ h1 (hmem.mpr h2))]
      · have hnot1 : y ∉ (tiledMap1D m ⁻¹' s) ∩ unitInterval k := fun h ↦ hyk h.2
        have hnot2 : φ y ∉ s ∩ ⋃ j ∈ Finset.Icc (-(m : ℤ)) m, unitInterval (k + j) := fun h ↦
          hyk (by have hmem := (htile_iff (φ y)).mpr h.2; rwa [hψφ] at hmem)
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
    rw [← lintegral_indicator ((measurable_tiledMap1D m hs).inter (measurableSet_unitInterval k))]
    simp_rw [heq_ind]
    have hsU : MeasurableSet (s ∩ ⋃ j ∈ Finset.Icc (-(m : ℤ)) m, unitInterval (k + j)) :=
      hs.inter (Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_unitInterval (k + j))
    have hmeas_g : Measurable ((s ∩ ⋃ j ∈ Finset.Icc (-(m : ℤ)) m, unitInterval (k + j)).indicator
        (fun x ↦ ENNReal.ofReal (ρ (ψ x)))) :=
      (ENNReal.measurable_ofReal.comp (hρ_meas.comp (measurable_const.add
        ((measurable_id.sub measurable_const).div_const _)))).indicator hsU
    rw [lintegral_affine_comp _ _ hΛ_ne hmeas_g, abs_of_pos hΛ, ← one_div,
      lintegral_indicator hsU, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hinter : s ∩ ⋃ j ∈ Finset.Icc (-(m : ℤ)) m, unitInterval (k + j) =
        ⋃ j ∈ Finset.Icc (-(m : ℤ)) m, s ∩ unitInterval (k + j) := by
      ext x; simp [and_left_comm]
    rw [hinter, lintegral_biUnion_finset
      (fun j₁ _ j₂ _ hne ↦ (unitInterval_pairwiseDisjoint (by omega)).mono
        Set.inter_subset_right Set.inter_subset_right)
      (fun j _ ↦ hs.inter (measurableSet_unitInterval (k + j)))]
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
  have hshift : ∀ j ∈ Finset.Icc (-(m : ℤ)) m,
      ∑' k : ℤ, ∫⁻ x in s ∩ unitInterval (k + j),
        ENNReal.ofReal (1 / (2 * (m : ℝ) + 1)) *
          ENNReal.ofReal (ρ ((k : ℝ) + (x - (k : ℝ)) / (2 * (m : ℝ) + 1))) ∂volume =
      ∑' r : ℤ, ∫⁻ x in s ∩ unitInterval r,
        ENNReal.ofReal (1 / (2 * (m : ℝ) + 1)) *
          ENNReal.ofReal (ρ (preimagePoint1D m x j)) ∂volume := by
    intro j _
    rw [← Equiv.tsum_eq (Equiv.subRight j)]
    refine tsum_congr fun r ↦ ?_
    simp only [Equiv.subRight_apply, sub_add_cancel]
    refine setLIntegral_congr_fun (hs.inter (measurableSet_unitInterval r)) fun x hx ↦ ?_
    have hrx : tileIndex1D x = r := (tileIndex1D_eq_iff x r).mpr hx.2
    simp only [preimagePoint1D_def, hrx]
  rw [Finset.sum_congr rfl hshift,
    ← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
  have hs_decomp : s = ⋃ r : ℤ, s ∩ unitInterval r := by
    rw [← Set.inter_iUnion, iUnion_unitInterval_eq_univ, Set.inter_univ]
  conv_rhs =>
    rw [hs_decomp, lintegral_iUnion (fun r ↦ hs.inter (measurableSet_unitInterval r))
      (fun r₁ r₂ hr ↦ (unitInterval_pairwiseDisjoint hr).mono
        Set.inter_subset_right Set.inter_subset_right)]
  refine tsum_congr fun r ↦ ?_
  have hmeas_term : ∀ j : ℤ, Measurable fun x : ℝ ↦
      ENNReal.ofReal (1 / (2 * (m : ℝ) + 1)) * ENNReal.ofReal (ρ (preimagePoint1D m x j)) := by
    intro j
    have hkj : Measurable fun x : ℝ ↦ ((tileIndex1D x - j : ℤ) : ℝ) :=
      (measurable_of_countable (fun k : ℤ ↦ (k : ℝ))).comp
        (measurable_tileIndex1D.sub measurable_const)
    exact measurable_const.mul (ENNReal.measurable_ofReal.comp
      (hρ_meas.comp (hkj.add ((measurable_id.sub hkj).div_const _))))
  rw [← setLIntegral_finset_sum_ennreal hmeas_term]
  refine setLIntegral_congr_fun (hs.inter (measurableSet_unitInterval r)) fun x _ ↦ ?_
  rw [perronFrobenius1D_def, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hρ_nonneg _), Finset.mul_sum]

/-- On a function constant on each unit tile `I_k`, `perronFrobenius1D` reduces to the discrete
averaging kernel `(1 / Λ) ∑_{j=-m}^m c(k - j)`. -/
theorem perronFrobenius1D_piecewiseConst (m : ℕ) (c : ℤ → ℝ) (x : ℝ) :
    perronFrobenius1D m (fun y ↦ c (tileIndex1D y)) x =
      (1 / (2 * (m : ℝ) + 1)) * ∑ j ∈ Finset.Icc (-(m : ℤ)) m, c (tileIndex1D x - j) := by
  rw [perronFrobenius1D_def]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [tileIndex1D_preimagePoint1D m x hj]

/-- The discrete Dirac transfer measure `E = (1 / Λ) ∑_{j=-m}^m δ_j` on `ℝ`. -/
@[expose]
def diracKernel1D (m : ℕ) : Measure ℝ :=
  (ENNReal.ofReal (1 / (2 * (m : ℝ) + 1))) •
    ∑ j ∈ Finset.Icc (-(m : ℤ)) m, Measure.dirac (j : ℝ)

theorem diracKernel1D_def (m : ℕ) :
    diracKernel1D m = (ENNReal.ofReal (1 / (2 * (m : ℝ) + 1))) •
      ∑ j ∈ Finset.Icc (-(m : ℤ)) m, Measure.dirac (j : ℝ) := rfl

private lemma integral_finset_sum_dirac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (I : Finset ℤ) (g : ℝ → E) :
    ∫ y, g y ∂(∑ j ∈ I, Measure.dirac (j : ℝ)) = ∑ j ∈ I, g (j : ℝ) := by
  have hint : ∀ J : Finset ℤ, Integrable g (∑ j ∈ J, Measure.dirac (j : ℝ)) := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | insert a J ha ih =>
      rw [Finset.sum_insert ha]
      exact (integrable_dirac (by simp)).add_measure ih
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (integrable_dirac (by simp)) (hint I), integral_dirac, ih]

theorem integral_diracKernel1D (m : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : ℝ → E) :
    ∫ y, g y ∂(diracKernel1D m) =
      (1 / (2 * (m : ℝ) + 1)) • ∑ j ∈ Finset.Icc (-(m : ℤ)) m, g (j : ℝ) := by
  have hΛ : (0 : ℝ) ≤ 1 / (2 * (m : ℝ) + 1) := by positivity
  rw [diracKernel1D_def, integral_smul_measure, ENNReal.toReal_ofReal hΛ,
    integral_finset_sum_dirac]

theorem perronFrobenius1D_piecewiseConst_eq_conv (m : ℕ) (c : ℤ → ℝ) (x : ℝ) :
    ∫ y, (fun z ↦ c (tileIndex1D z)) (x - y) ∂(diracKernel1D m) =
      perronFrobenius1D m (fun z ↦ c (tileIndex1D z)) x := by
  rw [integral_diracKernel1D, smul_eq_mul, perronFrobenius1D_piecewiseConst]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : x - (j : ℝ) = x + ((-j : ℤ) : ℝ) := by push_cast; ring
  dsimp only
  rw [hsub, tileIndex1D_add_int, ← sub_eq_add_neg]

/-! ### 4. Fourier Transforms and Gaussian Diffusion Limit -/

/-- Initial density `ρ₀ = 𝟏_{I₀}` supported on `I₀ = [-1/2, 1/2)`. -/
@[expose]
def initDensity1D : ℝ → ℝ :=
  (unitInterval 0).indicator (fun _ ↦ 1)

theorem initDensity1D_def : initDensity1D = (unitInterval 0).indicator (fun _ ↦ 1) := rfl

@[simp]
theorem initDensity1D_apply (x : ℝ) [Decidable (x ∈ unitInterval 0)] :
    initDensity1D x = if x ∈ unitInterval 0 then 1 else 0 := by
  rw [initDensity1D_def, Set.indicator_apply]

theorem initDensity1D_nonneg (x : ℝ) : 0 ≤ initDensity1D x := by
  rw [initDensity1D_def]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

@[fun_prop]
theorem measurable_initDensity1D : Measurable initDensity1D :=
  measurable_const.indicator (measurableSet_unitInterval 0)

theorem integrable_initDensity1D : Integrable initDensity1D volume := by
  rw [initDensity1D_def]
  have hfin : volume (unitInterval 0) ≠ ⊤ := by
    rw [volume_unitInterval]
    exact ENNReal.one_ne_top
  exact (integrableOn_const hfin).integrable_indicator (measurableSet_unitInterval 0)

theorem integral_initDensity1D : ∫ x : ℝ, initDensity1D x = 1 := by
  rw [initDensity1D_def, integral_indicator (measurableSet_unitInterval 0)]
  simp [Measure.real, volume_unitInterval]

theorem fourier_initDensity1D_zero :
    ∫ x : ℝ, Complex.exp (Complex.I * (0 : ℝ) * x) * initDensity1D x = 1 := by
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [integral_complex_ofReal, integral_initDensity1D, Complex.ofReal_one]

theorem fourier_initDensity1D {lam : ℝ} (hlam : lam ≠ 0) :
    ∫ x : ℝ, Complex.exp (Complex.I * lam * x) * initDensity1D x =
      (2 / (lam : ℂ)) * Complex.sin ((lam : ℂ) / 2) := by
  have heq : (fun x : ℝ ↦ Complex.exp (Complex.I * lam * x) * initDensity1D x) =
      (unitInterval 0).indicator (fun x : ℝ ↦ Complex.exp (Complex.I * lam * x)) := by
    ext x
    by_cases hx : x ∈ unitInterval 0
    · simp [initDensity1D_def, hx]
    · simp [initDensity1D_def, hx]
  rw [heq, integral_indicator (measurableSet_unitInterval 0), unitInterval_def,
    Int.cast_zero, zero_sub, zero_add, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hc : Complex.I * (lam : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlam)
  rw [integral_exp_mul_complex hc]
  have h1 : Complex.I * (lam : ℂ) * ((-(1 / 2 : ℝ) : ℝ) : ℂ) =
      -(((lam : ℂ) / 2) * Complex.I) := by
    push_cast; ring
  have h2 : Complex.I * (lam : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((lam : ℂ) / 2) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.sin]
  have hlamc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  field_simp [hc, hlamc, Complex.I_ne_zero]
  rw [Complex.I_sq]
  ring

/-- Characteristic function (Fourier transform) `Ẽ(λ) = ∫ e^{iλx} dE(x)` of the discrete transfer
measure `diracKernel1D m`. -/
@[expose]
def fourierKernel1D (m : ℕ) (lam : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * lam * x) ∂(diracKernel1D m)

theorem fourierKernel1D_def (m : ℕ) (lam : ℝ) :
    fourierKernel1D m lam = ∫ x : ℝ, Complex.exp (Complex.I * lam * x) ∂(diracKernel1D m) := rfl

theorem fourier_diracKernel1D (m : ℕ) (lam : ℝ) :
    fourierKernel1D m lam = (1 / (2 * (m : ℝ) + 1 : ℂ)) *
      ∑ j ∈ Finset.Icc (-(m : ℤ)) m, Complex.exp (Complex.I * lam * j) := by
  rw [fourierKernel1D_def, integral_diracKernel1D, Complex.real_smul]
  push_cast
  rfl

private lemma sum_Icc_neg_to_pos {α : Type*} [AddCommMonoid α] (m : ℕ) (g : ℤ → α) :
    ∑ j ∈ Finset.Icc (-(m : ℤ)) m, g j =
      g 0 + ∑ j ∈ Finset.Icc 1 m, (g (j : ℤ) + g (-(j : ℤ))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ) =
        insert ((m + 1 : ℕ) : ℤ) (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) m)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : ((m + 1 : ℕ) : ℤ) ∉
        insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) m) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : (-((m + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(m : ℤ)) m := by
      simp only [Finset.mem_Icc]; omega
    have hpos : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotpos : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, hpos,
      Finset.sum_insert hnotpos]
    abel

theorem fourier_diracKernel1D_cos (m : ℕ) (lam : ℝ) :
    fourierKernel1D m lam = (1 / (2 * (m : ℝ) + 1 : ℂ)) *
      (1 + 2 * ∑ j ∈ Finset.Icc 1 m, Complex.cos (lam * j)) := by
  rw [fourier_diracKernel1D, sum_Icc_neg_to_pos]
  congr 1
  simp only [Int.cast_zero, mul_zero, Complex.exp_zero, Int.cast_natCast, Int.cast_neg]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : Complex.I * (lam : ℂ) * (j : ℂ) = ((lam : ℂ) * (j : ℂ)) * Complex.I := by ring
  have h2 : Complex.I * (lam : ℂ) * -(j : ℂ) = (-((lam : ℂ) * (j : ℂ))) * Complex.I := by ring
  rw [h1, h2, Complex.cos]
  ring

private lemma sum_sq_Icc (m : ℕ) :
    6 * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 = (m : ℝ) * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hpos, Finset.sum_insert hnot, mul_add, ih]
    push_cast
    ring

private lemma nonneg_of_deriv_nonneg (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hf0 : 0 ≤ f 0) (hf' : ∀ t ≥ 0, 0 ≤ deriv f t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf.continuous.continuousOn
      hf.differentiableOn fun u hu ↦ hf' u (le_of_lt (by rwa [interior_Ici] at hu))
  exact hf0.trans (hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht)

private lemma real_cos_quadratic_bound (θ : ℝ) :
    |Real.cos θ - (1 - θ ^ 2 / 2)| ≤ θ ^ 4 / 24 := by
  suffices hnonneg : ∀ t ≥ 0, |Real.cos t - (1 - t ^ 2 / 2)| ≤ t ^ 4 / 24 by
    rcases le_total 0 θ with hθ | hθ
    · exact hnonneg θ hθ
    · have h := hnonneg (-θ) (neg_nonneg.mpr hθ)
      have hneg4 : (-θ) ^ 4 = θ ^ 4 := by ring
      simpa [Real.cos_neg, hneg4] using h
  intro t ht
  have h1 : ∀ u ≥ 0, 0 ≤ u - Real.sin u := fun u hu ↦
    nonneg_of_deriv_nonneg (fun w ↦ w - Real.sin w)
      (differentiable_id.sub Real.differentiable_sin) (by simp)
      (fun v _ ↦ by
        have hd : HasDerivAt (fun w : ℝ ↦ w - Real.sin w) (1 - Real.cos v) v :=
          (hasDerivAt_id v).sub (Real.hasDerivAt_sin v)
        rw [hd.deriv, sub_nonneg]; exact Real.cos_le_one v) hu
  have h2 : ∀ u ≥ 0, 0 ≤ Real.cos u - (1 - u ^ 2 / 2) := fun u hu ↦
    nonneg_of_deriv_nonneg
      (fun w ↦ Real.cos w - (1 - w ^ 2 / 2))
      (Real.differentiable_cos.sub
        ((differentiable_const (1 : ℝ)).sub ((differentiable_pow 2).div_const 2)))
      (by simp)
      (fun v hv ↦ by
        have hd : HasDerivAt (fun w : ℝ ↦ Real.cos w - (1 - w ^ 2 / 2))
            (-Real.sin v - (0 - 2 * v ^ 1 / 2)) v :=
          (Real.hasDerivAt_cos v).sub
            ((hasDerivAt_const v (1 : ℝ)).sub ((hasDerivAt_pow 2 v).div_const 2))
        rw [hd.deriv]
        have := h1 v hv
        linarith [pow_one v]) hu
  have h3 : ∀ u ≥ 0, 0 ≤ Real.sin u - (u - u ^ 3 / 6) := fun u hu ↦
    nonneg_of_deriv_nonneg
      (fun w ↦ Real.sin w - (w - w ^ 3 / 6))
      (Real.differentiable_sin.sub
        (differentiable_id.sub ((differentiable_pow 3).div_const 6)))
      (by simp)
      (fun v hv ↦ by
        have hd : HasDerivAt (fun w : ℝ ↦ Real.sin w - (w - w ^ 3 / 6))
            (Real.cos v - (1 - 3 * v ^ 2 / 6)) v :=
          (Real.hasDerivAt_sin v).sub
            ((hasDerivAt_id v).sub ((hasDerivAt_pow 3 v).div_const 6))
        rw [hd.deriv]
        have := h2 v hv
        linarith) hu
  have h4 : ∀ u ≥ 0, 0 ≤ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u := fun u hu ↦
    nonneg_of_deriv_nonneg
      (fun w ↦ (1 - w ^ 2 / 2 + w ^ 4 / 24) - Real.cos w)
      ((((differentiable_const (1 : ℝ)).sub ((differentiable_pow 2).div_const 2)).add
        ((differentiable_pow 4).div_const 24)).sub Real.differentiable_cos)
      (by simp)
      (fun v hv ↦ by
        have hd : HasDerivAt (fun w : ℝ ↦ (1 - w ^ 2 / 2 + w ^ 4 / 24) - Real.cos w)
            ((0 - 2 * v ^ 1 / 2 + 4 * v ^ 3 / 24) - (-Real.sin v)) v :=
          (((hasDerivAt_const v (1 : ℝ)).sub ((hasDerivAt_pow 2 v).div_const 2)).add
            ((hasDerivAt_pow 4 v).div_const 24)).sub (Real.hasDerivAt_cos v)
        rw [hd.deriv]
        have := h3 v hv
        linarith [pow_one v]) hu
  have hlo := h2 t ht
  have hhi := h4 t ht
  have ht4 : 0 ≤ t ^ 4 / 24 := by positivity
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

theorem fourierKernel1D_taylor (m : ℕ) :
    ∃ C > 0, ∀ lam : ℝ, |lam| ≤ 1 →
      ‖fourierKernel1D m lam -
        (1 - (lam : ℂ) ^ 2 * (((2 * (m : ℝ) + 1) ^ 2 - 1) / 24))‖ ≤ C * |lam| ^ 4 := by
  let C : ℝ := (2 / (2 * (m : ℝ) + 1)) * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 4 / 24 + 1
  refine ⟨C, by positivity, fun lam _ ↦ ?_⟩
  have hΛ : (0 : ℝ) < 2 * (m : ℝ) + 1 := oddFactor_pos m
  have hΛ_ne : 2 * (m : ℝ) + 1 ≠ 0 := ne_of_gt hΛ
  have hreal : fourierKernel1D m lam -
      (1 - (lam : ℂ) ^ 2 * (((2 * (m : ℝ) + 1) ^ 2 - 1) / 24)) =
      (((1 / (2 * (m : ℝ) + 1)) * (1 + 2 * ∑ j ∈ Finset.Icc 1 m, Real.cos (lam * j)) -
        (1 - lam ^ 2 * (((2 * (m : ℝ) + 1) ^ 2 - 1) / 24)) : ℝ) : ℂ) := by
    rw [fourier_diracKernel1D_cos]; push_cast; rfl
  rw [hreal, Complex.norm_real, Real.norm_eq_abs]
  have hsq : (((2 * (m : ℝ) + 1) ^ 2 - 1) / 24) =
      (1 / (2 * (m : ℝ) + 1)) * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 := by
    have h6 := sum_sq_Icc m; field_simp [hΛ_ne]; linarith
  have hdiff : (1 / (2 * (m : ℝ) + 1)) * (1 + 2 * ∑ j ∈ Finset.Icc 1 m, Real.cos (lam * j)) -
      (1 - lam ^ 2 * (((2 * (m : ℝ) + 1) ^ 2 - 1) / 24)) =
      (2 / (2 * (m : ℝ) + 1)) *
        ∑ j ∈ Finset.Icc 1 m, (Real.cos (lam * j) - (1 - (lam * j) ^ 2 / 2)) := by
    rw [hsq]
    have h1sum : ∑ _j ∈ Finset.Icc 1 m, (1 : ℝ) = (m : ℝ) := by simp
    simp only [Finset.sum_sub_distrib, h1sum]
    have h2sum : ∑ j ∈ Finset.Icc 1 m, (lam * (j : ℝ)) ^ 2 / 2 =
        (lam ^ 2 / 2) * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2sum]; field_simp [hΛ_ne]; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity)]
  calc (2 / (2 * (m : ℝ) + 1)) *
        |∑ j ∈ Finset.Icc 1 m, (Real.cos (lam * j) - (1 - (lam * j) ^ 2 / 2))|
      ≤ (2 / (2 * (m : ℝ) + 1)) *
          ∑ j ∈ Finset.Icc 1 m, |Real.cos (lam * j) - (1 - (lam * j) ^ 2 / 2)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (2 / (2 * (m : ℝ) + 1)) * ∑ j ∈ Finset.Icc 1 m, (lam * (j : ℝ)) ^ 4 / 24 := by
        gcongr with j _; exact real_cos_quadratic_bound (lam * (j : ℝ))
    _ = ((2 / (2 * (m : ℝ) + 1)) * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 4 / 24) * |lam| ^ 4 := by
        have hpow : |lam| ^ 4 = lam ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        rw [hpow, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ C * |lam| ^ 4 := by
        have hnonneg : 0 ≤ |lam| ^ 4 := by positivity
        dsimp [C]; nlinarith

private lemma tendsto_one_add_div_pow_exp {a : ℂ} {u : ℕ → ℂ} (hu : Tendsto u atTop (nhds a)) :
    Tendsto (fun n : ℕ ↦ (1 + u n / n) ^ n) atTop (nhds (Complex.exp a)) := by
  have hlog : Tendsto (fun w : ℂ ↦ Complex.log (1 + w) / w) (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
    have hd1 : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add 1
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w)) 1 0 := by
      have hcomp := HasDerivAt.comp (0 : ℂ)
        (Complex.hasDerivAt_log (by simp : (1 + 0 : ℂ) ∈ Complex.slitPlane)) hd1
      simpa [Function.comp_def] using hcomp
    rw [hasDerivAt_iff_tendsto_slope] at hd
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w _
    simp [slope_def_field, div_eq_inv_mul]
  have hdiv0 : Tendsto (fun n : ℕ ↦ u n / (n : ℂ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hu ⊢
    obtain ⟨N₁, hN₁⟩ := hu 1 zero_lt_one
    intro ε hε
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((‖a‖ + 1) / ε)
    refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans (le_max_right _ _) hn
      positivity
    have hu_norm : ‖u n‖ ≤ ‖a‖ + 1 := by
      have h1 := norm_sub_norm_le (u n) a
      have h2 : ‖u n - a‖ < 1 := by simpa [dist_eq_norm] using hN₁ n hn1
      linarith
    rw [dist_zero_right, norm_div, Complex.norm_natCast, div_lt_iff₀ hn_pos]
    have hN2' : (‖a‖ + 1) / ε < (n : ℝ) := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hn2)
    rw [div_lt_iff₀ hε] at hN2'
    linarith
  have hprod : Tendsto (fun n : ℕ ↦ (n : ℂ) * Complex.log (1 + u n / (n : ℂ))) atTop (nhds a) := by
    rw [Metric.tendsto_atTop] at hu hdiv0 ⊢
    rw [Metric.tendsto_nhdsWithin_nhds] at hlog
    simp only [dist_eq_norm, sub_zero] at hu hdiv0 hlog ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁, hlog'⟩ := hlog (min (ε / (2 * (‖a‖ + 1))) 1)
      (lt_min (div_pos hε (by positivity)) zero_lt_one)
    obtain ⟨N₁, hN₁⟩ := hu (min (ε / 4) 1) (lt_min (by positivity) zero_lt_one)
    obtain ⟨N₂, hN₂⟩ := hdiv0 δ₁ hδ₁
    refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_pos : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hun : u n = 0
    · simp only [hun, zero_div, add_zero, Complex.log_one, mul_zero, zero_sub, norm_neg]
      have ha1 : ‖a‖ < min (ε / 4) 1 := by simpa [hun] using hN₁ n hn1
      exact lt_of_lt_of_le ha1 (le_trans (min_le_left _ _) (by linarith))
    · have hw_ne : u n / (n : ℂ) ≠ 0 := div_ne_zero hun hn_ne
      have hq : ‖Complex.log (1 + u n / (n : ℂ)) / (u n / (n : ℂ)) - 1‖ <
          min (ε / (2 * (‖a‖ + 1))) 1 := hlog' hw_ne (hN₂ n hn2)
      have hrew : (n : ℂ) * Complex.log (1 + u n / (n : ℂ)) =
          u n * (Complex.log (1 + u n / (n : ℂ)) / (u n / (n : ℂ))) := by
        field_simp [hn_ne, hun]
      rw [hrew]
      have hu_norm : ‖u n‖ ≤ ‖a‖ + 1 := by
        have h1 := norm_sub_norm_le (u n) a
        have h2 : ‖u n - a‖ < 1 := lt_of_lt_of_le (hN₁ n hn1) (min_le_right _ _)
        linarith
      have hq_bound : ‖Complex.log (1 + u n / (n : ℂ)) / (u n / (n : ℂ)) - 1‖ <
          ε / (2 * (‖a‖ + 1)) := lt_of_lt_of_le hq (min_le_left _ _)
      have ha_bound : ‖u n - a‖ < ε / 2 :=
        lt_of_lt_of_le (hN₁ n hn1) (le_trans (min_le_left _ _) (by linarith))
      calc ‖u n * (Complex.log (1 + u n / (n : ℂ)) / (u n / (n : ℂ))) - a‖
          = ‖u n * (Complex.log (1 + u n / (n : ℂ)) / (u n / (n : ℂ)) - 1) + (u n - a)‖ := by
            ring_nf
        _ ≤ ‖u n‖ * ‖Complex.log (1 + u n / (n : ℂ)) / (u n / (n : ℂ)) - 1‖ + ‖u n - a‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ (‖a‖ + 1) * ‖Complex.log (1 + u n / (n : ℂ)) / (u n / (n : ℂ)) - 1‖ + ‖u n - a‖ := by
            gcongr
        _ < (‖a‖ + 1) * (ε / (2 * (‖a‖ + 1))) + ε / 2 := by
            have hmul := mul_lt_mul_of_pos_left hq_bound (by positivity : (0 : ℝ) < ‖a‖ + 1)
            linarith
        _ = ε := by field_simp [show (‖a‖ + 1) ≠ 0 by positivity]; ring
  have hexp := (Complex.continuous_exp.tendsto a).comp hprod
  refine hexp.congr' ?_
  rw [Metric.tendsto_atTop] at hdiv0
  obtain ⟨N, hN⟩ := hdiv0 (1 / 2) (by norm_num)
  refine Filter.eventuallyEq_of_mem (Filter.Ici_mem_atTop N) fun n hn ↦ ?_
  have hnorm : ‖u n / (n : ℂ)‖ < 1 / 2 := by simpa [dist_zero_right] using hN n hn
  have hne : 1 + u n / (n : ℂ) ≠ 0 := by
    intro h0
    have : ‖u n / (n : ℂ)‖ = 1 := by
      have : u n / (n : ℂ) = -1 := eq_neg_of_add_eq_zero_right h0
      simp [this]
    linarith
  dsimp [Function.comp_def]
  rw [Complex.exp_nat_mul, Complex.exp_log hne]

private lemma integrable_finset_sum' {E : Type*} [NormedAddCommGroup E] {ι : Type*}
    (I : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ I, Integrable (f i) volume) :
    Integrable (fun x : ℝ ↦ ∑ i ∈ I, f i x) volume := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (I : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ I, Integrable (f i) volume) :
    (∫ x : ℝ, ∑ i ∈ I, f i x) = ∑ i ∈ I, ∫ x : ℝ, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a I))
      (integrable_finset_sum' I fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_fourier_finset_piecewiseConst_zero (I : Finset ℤ) (c : ℤ → ℝ) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ,
      Complex.exp (Complex.I * t * x) *
        (∑ k ∈ I, c k * (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x))
      (nhds 0) (nhds ((∑ k ∈ I, c k : ℝ) : ℂ)) := by
  let ρ : ℝ → ℝ := fun x ↦ ∑ k ∈ I, c k * (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x
  have hρ_meas : Measurable ρ :=
    Finset.measurable_sum I fun k _ ↦ measurable_const.mul
      (measurable_const.indicator (measurableSet_unitInterval k))
  have hfin : ∀ k : ℤ, volume (unitInterval k) ≠ ⊤ := fun k ↦ by
    rw [volume_unitInterval]; exact ENNReal.one_ne_top
  have hρ_int : Integrable ρ volume :=
    integrable_finset_sum' I fun k _ ↦
      ((integrableOn_const (hfin k)).integrable_indicator
        (measurableSet_unitInterval k)).const_mul (c k)
  have hρ_abs_int : Integrable (fun x : ℝ ↦ ‖ρ x‖) volume := hρ_int.norm
  have hintegral : ∫ x : ℝ, ρ x = ∑ k ∈ I, c k := by
    dsimp [ρ]
    rw [integral_finset_sum' I fun k _ ↦
      ((integrableOn_const (hfin k)).integrable_indicator
        (measurableSet_unitInterval k)).const_mul (c k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_indicator (measurableSet_unitInterval k)]
    simp [Measure.real, volume_unitInterval]
  have h0 : ∫ x : ℝ, Complex.exp (Complex.I * (0 : ℝ) * x) * (ρ x : ℂ) =
      ((∑ k ∈ I, c k : ℝ) : ℂ) := by
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    rw [integral_complex_ofReal, hintegral]
  rw [← h0]
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.exp (Complex.I * t * x) * (ρ x : ℂ)) volume := fun t ↦
    (Complex.continuous_exp.comp
      ((continuous_const.mul continuous_const).mul
        Complex.continuous_ofReal)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hρ_meas.aestronglyMeasurable)
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖ρ x‖)
    (Eventually.of_forall hmeas)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun x ↦ ?_)
    hρ_abs_int
    (Eventually.of_forall fun x ↦ ?_)
  · rw [norm_mul, Complex.norm_real]
    have hre : (Complex.I * (t : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]
  · exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.const_mul Complex.I).mul continuous_const)).mul
      continuous_const).tendsto 0

/-- `n`-step measure pushforward equivalence (`Nizheq:2`): iterating `Measure.map (tiledMap1D m)`
`n` times on `volume.withDensity (ofReal ∘ ρ)` agrees both with `Measure.map ((tiledMap1D m)^[n])`
and with `volume.withDensity (ofReal ∘ (perronFrobenius1D m)^[n] ρ)`. -/
theorem map_withDensity_tiledMap1D_iterate (m n : ℕ) {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) :
    (Measure.map (tiledMap1D m))^[n] (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) =
      volume.withDensity (fun x ↦ ENNReal.ofReal ((perronFrobenius1D m)^[n] ρ x)) ∧
    Measure.map ((tiledMap1D m)^[n]) (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) =
      volume.withDensity (fun x ↦ ENNReal.ofReal ((perronFrobenius1D m)^[n] ρ x)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk_meas : Measurable ((perronFrobenius1D m)^[k] ρ) := by
      clear ih
      induction k with
      | zero => exact hρ_meas
      | succ r ihr =>
        rw [Function.iterate_succ_apply']
        exact measurable_perronFrobenius1D m ihr
    have hk_nonneg : ∀ x, 0 ≤ (perronFrobenius1D m)^[k] ρ x := by
      clear ih hk_meas
      induction k with
      | zero => exact hρ_nonneg
      | succ r ihr =>
        intro x
        rw [Function.iterate_succ_apply']
        exact perronFrobenius1D_nonneg m ihr x
    have hstep := map_withDensity_tiledMap1D m hk_meas hk_nonneg
    have hpf_succ : perronFrobenius1D m ((perronFrobenius1D m)^[k] ρ) =
        (perronFrobenius1D m)^[k + 1] ρ :=
      (Function.iterate_succ_apply' (perronFrobenius1D m) k ρ).symm
    constructor
    · rw [Function.iterate_succ_apply', ih.1, hstep, hpf_succ]
    · have hmeas_iter : Measurable ((tiledMap1D m)^[k]) := by
        clear ih hk_meas hk_nonneg hstep hpf_succ
        induction k with
        | zero => exact measurable_id
        | succ r ihr =>
          rw [Function.iterate_succ']
          exact (measurable_tiledMap1D m).comp ihr
      have hcomp_eq : (tiledMap1D m)^[k + 1] = tiledMap1D m ∘ (tiledMap1D m)^[k] :=
        Function.iterate_succ' (tiledMap1D m) k
      rw [hcomp_eq, ← Measure.map_map (measurable_tiledMap1D m) hmeas_iter, ih.2, hstep, hpf_succ]

private lemma perronFrobenius1D_unitIndicator (m : ℕ) (r : ℤ) :
    perronFrobenius1D m (fun x ↦ (unitInterval r).indicator (fun _ ↦ (1 : ℝ)) x) =
      fun x ↦ (1 / (2 * (m : ℝ) + 1)) *
        ∑ j ∈ Finset.Icc (-(m : ℤ)) m, (unitInterval (r + j)).indicator (fun _ ↦ (1 : ℝ)) x := by
  ext x
  have hind : (fun y : ℝ ↦ (unitInterval r).indicator (fun _ ↦ (1 : ℝ)) y) =
      fun y ↦ (fun k : ℤ ↦ if k = r then (1 : ℝ) else 0) (tileIndex1D y) := by
    ext y
    by_cases hy : y ∈ unitInterval r
    · have hk : tileIndex1D y = r := (tileIndex1D_eq_iff y r).mpr hy
      simp [hy, hk]
    · have hk : tileIndex1D y ≠ r := fun h ↦ hy ((tileIndex1D_eq_iff y r).mp h)
      simp [hy, hk]
  have hpf := perronFrobenius1D_piecewiseConst m (fun k : ℤ ↦ if k = r then (1 : ℝ) else 0) x
  rw [hind, hpf]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hx : x ∈ unitInterval (r + j)
  · have hk : tileIndex1D x = r + j := (tileIndex1D_eq_iff x (r + j)).mpr hx
    simp [hx, hk]
  · have hk : tileIndex1D x - j ≠ r := fun h ↦
      hx ((tileIndex1D_eq_iff x (r + j)).mp (by omega))
    simp [hx, hk]

private lemma integrable_exp_mul_unitIndicator (lam : ℝ) (k : ℤ) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * lam * x) *
      (((unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ)) volume := by
  have hfin : volume (unitInterval k) ≠ ⊤ := by
    rw [volume_unitInterval]; exact ENNReal.one_ne_top
  have hbd : Integrable (fun x : ℝ ↦ (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x) volume :=
    (integrableOn_const hfin).integrable_indicator (measurableSet_unitInterval k)
  have hmeas_ind : Measurable fun x : ℝ ↦
      (((unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_const.indicator (measurableSet_unitInterval k))
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp (Complex.I * lam * x) *
      (((unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ)) volume :=
    (Complex.continuous_exp.comp
      ((continuous_const.mul continuous_const).mul
        Complex.continuous_ofReal)).aestronglyMeasurable.mul hmeas_ind.aestronglyMeasurable
  refine hbd.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)]
  have hre : (Complex.I * (lam : ℂ) * (x : ℂ)).re = 0 := by simp
  rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]

private lemma fourier_perronFrobenius1D_unitIndicator (m : ℕ) (lam : ℝ) (r : ℤ) :
    ∫ x : ℝ, Complex.exp (Complex.I * lam * x) *
        ((perronFrobenius1D m (fun y ↦ (unitInterval r).indicator (fun _ ↦ (1 : ℝ)) y) x : ℝ) :
          ℂ) =
      fourierKernel1D m lam *
        ∫ x : ℝ, Complex.exp (Complex.I * lam * x) *
          (((unitInterval r).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ) := by
  have hshift : ∀ k : ℤ,
      ∫ x : ℝ, Complex.exp (Complex.I * lam * x) *
          (((unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ) =
        Complex.exp (Complex.I * lam * k) *
          ∫ x : ℝ, Complex.exp (Complex.I * lam * x) *
            (((unitInterval 0).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ) := fun k ↦ by
    let g : ℝ → ℂ := fun z : ℝ ↦
      Complex.exp (Complex.I * (lam : ℂ) * (z : ℂ)) *
        (((unitInterval 0).indicator (fun _ ↦ (1 : ℝ)) z : ℝ) : ℂ)
    have h0 : (fun x : ℝ ↦ Complex.exp (Complex.I * lam * x) *
        (((unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ)) =
        fun x : ℝ ↦ Complex.exp (Complex.I * lam * k) * g (x - (k : ℝ)) := by
      ext x
      have hx0 : x - (k : ℝ) ∈ unitInterval 0 ↔ x ∈ unitInterval k := by
        simp only [mem_unitInterval_iff, Int.cast_zero, zero_sub, zero_add]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hexp : Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) =
          Complex.exp (Complex.I * (lam : ℂ) * (k : ℂ)) *
            Complex.exp (Complex.I * (lam : ℂ) * ((x - (k : ℝ) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      dsimp [g]
      by_cases hx : x ∈ unitInterval k
      · have hx' := hx0.mpr hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
        simp [hexp]
      · have hx' : ¬ x - (k : ℝ) ∈ unitInterval 0 := fun h ↦ hx (hx0.mp h)
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
        simp
    rw [h0, integral_const_mul, integral_sub_right_eq_self g (k : ℝ)]
  rw [perronFrobenius1D_unitIndicator]
  have hcast : (fun x : ℝ ↦ Complex.exp (Complex.I * lam * x) *
      (((1 / (2 * (m : ℝ) + 1)) *
        ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
          (unitInterval (r + j)).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ)) =
      fun x : ℝ ↦ (1 / (2 * (m : ℝ) + 1 : ℂ)) *
        ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
          Complex.exp (Complex.I * lam * x) *
            (((unitInterval (r + j)).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ) := by
    ext x
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add,
      Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_sum]
    rw [mul_left_comm, Finset.mul_sum]
  rw [hcast, integral_const_mul,
    integral_finset_sum' _ fun j _ ↦ integrable_exp_mul_unitIndicator lam (r + j)]
  simp_rw [hshift (r + _), hshift r, fourier_diracKernel1D]
  rw [← Finset.sum_mul, Finset.mul_sum]
  have hsum_exp : ∑ j ∈ Finset.Icc (-(m : ℤ)) m, Complex.exp (Complex.I * lam * (r + j : ℤ)) =
      (∑ j ∈ Finset.Icc (-(m : ℤ)) m, Complex.exp (Complex.I * lam * j)) *
        Complex.exp (Complex.I * lam * r) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsum_exp, ← Finset.mul_sum]
  ring

/-- `perronFrobenius1D m` preserves compactly-supported piecewise-constant densities on unit
intervals `I_k`, spreading each tile's weight evenly across `{r - m, ..., r + m}`. -/
theorem perronFrobenius1D_finset_piecewiseConst (m : ℕ) (I : Finset ℤ) (c : ℤ → ℝ) :
    ∃ (J : Finset ℤ) (c' : ℤ → ℝ),
      perronFrobenius1D m (fun x ↦ ∑ k ∈ I, c k * (unitInterval k).indicator (fun _ ↦ 1) x) =
        (fun x ↦ ∑ k ∈ J, c' k * (unitInterval k).indicator (fun _ ↦ 1) x) ∧
      (∑ k ∈ J, c' k = ∑ k ∈ I, c k) := by
  let J : Finset ℤ := I.biUnion fun r ↦ Finset.image (fun j ↦ r + j) (Finset.Icc (-(m : ℤ)) m)
  let c' : ℤ → ℝ := fun k ↦
    (1 / (2 * (m : ℝ) + 1)) * ∑ r ∈ I, if k - r ∈ Finset.Icc (-(m : ℤ)) m then c r else 0
  refine ⟨J, c', ?_, ?_⟩
  · ext x
    have hfun : (fun y : ℝ ↦ ∑ r ∈ I, c r * (unitInterval r).indicator (fun _ ↦ (1 : ℝ)) y) =
        fun y ↦ ∑ r ∈ I, (c r • fun z ↦ (unitInterval r).indicator (fun _ ↦ (1 : ℝ)) z) y := by
      ext y; simp [smul_eq_mul]
    have hpf_sum : ∀ (S : Finset ℤ) (g : ℤ → ℝ → ℝ) (y : ℝ),
        perronFrobenius1D m (fun z ↦ ∑ r ∈ S, g r z) y =
          ∑ r ∈ S, perronFrobenius1D m (g r) y := by
      intro S g y
      induction S using Finset.induction_on with
      | empty => simp [perronFrobenius1D_def]
      | insert a S ha ih =>
        simp only [Finset.sum_insert ha]
        rw [show (fun z ↦ g a z + ∑ r ∈ S, g r z) = (g a) + (fun z ↦ ∑ r ∈ S, g r z) from rfl,
          perronFrobenius1D_add, ih]
    rw [hfun, hpf_sum]
    have hterm : ∀ r ∈ I,
        perronFrobenius1D m (c r • fun z ↦ (unitInterval r).indicator (fun _ ↦ (1 : ℝ)) z) x =
          c r * ((1 / (2 * (m : ℝ) + 1)) * ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
            (unitInterval (r + j)).indicator (fun _ ↦ (1 : ℝ)) x) := fun r _ ↦ by
      rw [perronFrobenius1D_smul, perronFrobenius1D_unitIndicator]
    rw [Finset.sum_congr rfl hterm]
    have hj_mem : ∀ r ∈ I,
        ∑ j ∈ Finset.Icc (-(m : ℤ)) m, (unitInterval (r + j)).indicator (fun _ ↦ (1 : ℝ)) x =
        ∑ k ∈ J, if k - r ∈ Finset.Icc (-(m : ℤ)) m then
          (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x else 0 := fun r hr ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ ↦ r + j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image_of_mem _ hj⟩, ?_⟩
        simpa [add_sub_cancel_left] using hj
      · intro j₁ _ j₂ _ h; omega
      · intro k hk
        rw [Finset.mem_filter] at hk
        exact ⟨k - r, hk.2, by omega⟩
      · intro j _; rfl
    calc ∑ r ∈ I, c r * ((1 / (2 * (m : ℝ) + 1)) * ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
            (unitInterval (r + j)).indicator (fun _ ↦ (1 : ℝ)) x)
        = (1 / (2 * (m : ℝ) + 1)) * ∑ r ∈ I, c r * ∑ k ∈ J,
            (if k - r ∈ Finset.Icc (-(m : ℤ)) m then
              (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [hj_mem r hr]; ring
      _ = (1 / (2 * (m : ℝ) + 1)) * ∑ r ∈ I, ∑ k ∈ J,
            (if k - r ∈ Finset.Icc (-(m : ℤ)) m then
              c r * (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x else 0) := by
          congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
      _ = (1 / (2 * (m : ℝ) + 1)) * ∑ k ∈ J, ∑ r ∈ I,
            (if k - r ∈ Finset.Icc (-(m : ℤ)) m then
              c r * (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x else 0) := by
          rw [Finset.sum_comm]
      _ = ∑ k ∈ J, c' k * (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [c']
          have hpull : ∑ r ∈ I, (if k - r ∈ Finset.Icc (-(m : ℤ)) m then
              c r * (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x else 0) =
              (∑ r ∈ I, if k - r ∈ Finset.Icc (-(m : ℤ)) m then c r else 0) *
                (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
          rw [hpull]; ring
  · dsimp [c']
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hrow : ∀ r ∈ I,
        (∑ k ∈ J, if k - r ∈ Finset.Icc (-(m : ℤ)) m then c r else 0) =
          (2 * (m : ℝ) + 1) * c r := fun r hr ↦ by
      rw [← Finset.sum_filter]
      have hcard : (J.filter fun k ↦ k - r ∈ Finset.Icc (-(m : ℤ)) m).card = 2 * m + 1 := by
        have hbij : J.filter (fun k ↦ k - r ∈ Finset.Icc (-(m : ℤ)) m) =
            (Finset.Icc (-(m : ℤ)) m).image (fun j ↦ r + j) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_image, J, Finset.mem_biUnion]
          constructor
          · rintro ⟨_, hk⟩
            exact ⟨k - r, hk, by omega⟩
          · rintro ⟨j, hj, rfl⟩
            exact ⟨⟨r, hr, j, hj, rfl⟩, by simpa [add_sub_cancel_left] using hj⟩
        rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Int.card_Icc]
        omega
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast
      ring
    rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum]
    have hΛ_ne : 2 * (m : ℝ) + 1 ≠ 0 := ne_of_gt (oddFactor_pos m)
    field_simp [hΛ_ne]

/-- Exact `n`-step Fourier conjugacy for compactly-supported piecewise-constant densities on the
1D unit-interval tiling: `FT((perronFrobenius1D m)^[n] ρ₀)(λ) = Ẽ(λ)^n * FT(ρ₀)(λ)`. -/
theorem fourier_perronFrobenius1D_iterate_finset (m n : ℕ) (lam : ℝ) (I : Finset ℤ)
    (c : ℤ → ℝ) :
    let ρ₀ : ℝ → ℝ := fun x ↦ ∑ k ∈ I, c k * (unitInterval k).indicator (fun _ ↦ 1) x
    (∫ x : ℝ, Complex.exp (Complex.I * lam * x) * (((perronFrobenius1D m)^[n] ρ₀ x : ℝ) : ℂ)) =
      (fourierKernel1D m lam) ^ n *
        (∫ x : ℝ, Complex.exp (Complex.I * lam * x) * (ρ₀ x : ℂ)) := by
  intro ρ₀
  have hstep : ∀ (J : Finset ℤ) (d : ℤ → ℝ),
      let f : ℝ → ℝ := fun x ↦ ∑ k ∈ J, d k * (unitInterval k).indicator (fun _ ↦ 1) x
      ∫ x : ℝ, Complex.exp (Complex.I * lam * x) * ((perronFrobenius1D m f x : ℝ) : ℂ) =
        fourierKernel1D m lam *
          ∫ x : ℝ, Complex.exp (Complex.I * lam * x) * (f x : ℂ) := by
    intro J d f
    have hfun : f = fun y ↦
        ∑ k ∈ J, (d k • fun z ↦ (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) z) y := by
      ext y; simp [f, smul_eq_mul]
    have hpf_sum : ∀ (S : Finset ℤ) (g : ℤ → ℝ → ℝ) (y : ℝ),
        perronFrobenius1D m (fun z ↦ ∑ k ∈ S, g k z) y =
          ∑ k ∈ S, perronFrobenius1D m (g k) y := by
      intro S g y
      induction S using Finset.induction_on with
      | empty => simp [perronFrobenius1D_def]
      | insert a S ha ih =>
        simp only [Finset.sum_insert ha]
        rw [show (fun z ↦ g a z + ∑ k ∈ S, g k z) = (g a) + (fun z ↦ ∑ k ∈ S, g k z) from rfl,
          perronFrobenius1D_add, ih]
    have hint_f : ∀ k ∈ J, Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * lam * x) *
        ((d k : ℂ) * (((unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ))) volume :=
      fun k _ ↦ ((integrable_exp_mul_unitIndicator lam k).const_mul (d k : ℂ)).congr
        (Eventually.of_forall fun x : ℝ ↦ by ring)
    have hint_pf : ∀ k ∈ J, Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * lam * x) *
        ((d k : ℂ) * ((perronFrobenius1D m
          (fun z ↦ (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) z) x : ℝ) : ℂ))) volume := by
      intro k _
      have hpf_k : (fun x : ℝ ↦ Complex.exp (Complex.I * lam * x) *
          ((d k : ℂ) * ((perronFrobenius1D m
            (fun z ↦ (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) z) x : ℝ) : ℂ))) =
          fun x : ℝ ↦ ((d k : ℂ) * (1 / (2 * (m : ℝ) + 1 : ℂ))) *
            ∑ j ∈ Finset.Icc (-(m : ℤ)) m, Complex.exp (Complex.I * lam * x) *
              (((unitInterval (k + j)).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ) := by
        ext x
        rw [perronFrobenius1D_unitIndicator]
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add,
          Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_sum]
        rw [mul_left_comm (Complex.exp (Complex.I * lam * x)) (d k : ℂ),
          mul_left_comm (Complex.exp (Complex.I * lam * x)), Finset.mul_sum, ← mul_assoc]
      rw [hpf_k]
      exact (integrable_finset_sum' _ fun j _ ↦
        integrable_exp_mul_unitIndicator lam (k + j)).const_mul _
    have hpf_eq :
        (fun x : ℝ ↦ Complex.exp (Complex.I * lam * x) * ((perronFrobenius1D m f x : ℝ) : ℂ)) =
        fun x : ℝ ↦ ∑ k ∈ J, Complex.exp (Complex.I * lam * x) *
          ((d k : ℂ) * ((perronFrobenius1D m
            (fun z ↦ (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) z) x : ℝ) : ℂ)) := by
      ext x
      conv_lhs => rw [hfun, hpf_sum]
      simp only [Complex.ofReal_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsm : perronFrobenius1D m
          (d k • fun z ↦ (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) z) x =
          d k * perronFrobenius1D m
            (fun z ↦ (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) z) x :=
        perronFrobenius1D_smul m (d k) _ x
      rw [hsm, Complex.ofReal_mul]
    have hf_eq : (fun x : ℝ ↦ Complex.exp (Complex.I * lam * x) * (f x : ℂ)) =
        fun x : ℝ ↦ ∑ k ∈ J, Complex.exp (Complex.I * lam * x) *
          ((d k : ℂ) * (((unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ)) := by
      ext x
      dsimp [f]
      push_cast
      rw [Finset.mul_sum]
    rw [hpf_eq, integral_finset_sum' _ hint_pf, hf_eq,
      integral_finset_sum' _ hint_f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : (fun x : ℝ ↦ Complex.exp (Complex.I * lam * x) *
        ((d k : ℂ) * ((perronFrobenius1D m
          (fun z ↦ (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) z) x : ℝ) : ℂ))) =
        fun x : ℝ ↦ (d k : ℂ) * (Complex.exp (Complex.I * lam * x) *
          ((perronFrobenius1D m
            (fun z ↦ (unitInterval k).indicator (fun _ ↦ (1 : ℝ)) z) x : ℝ) : ℂ)) := by
      ext x; ring
    have h2 : (fun x : ℝ ↦ Complex.exp (Complex.I * lam * x) *
        ((d k : ℂ) * (((unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ))) =
        fun x : ℝ ↦ (d k : ℂ) * (Complex.exp (Complex.I * lam * x) *
          (((unitInterval k).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ)) := by
      ext x; ring
    rw [h1, integral_const_mul, h2, integral_const_mul, fourier_perronFrobenius1D_unitIndicator]
    ring
  have hiter : ∀ k : ℕ, ∃ (J : Finset ℤ) (d : ℤ → ℝ),
      (perronFrobenius1D m)^[k] ρ₀ =
        (fun x ↦ ∑ r ∈ J, d r * (unitInterval r).indicator (fun _ ↦ 1) x) ∧
      ∫ x : ℝ, Complex.exp (Complex.I * lam * x) *
          (((perronFrobenius1D m)^[k] ρ₀ x : ℝ) : ℂ) =
        (fourierKernel1D m lam) ^ k *
          ∫ x : ℝ, Complex.exp (Complex.I * lam * x) * (ρ₀ x : ℂ) := by
    intro k
    induction k with
    | zero => exact ⟨I, c, rfl, by simp⟩
    | succ r ih =>
      rcases ih with ⟨J, d, hJ, hft⟩
      obtain ⟨J', d', hJ', _⟩ := perronFrobenius1D_finset_piecewiseConst m J d
      refine ⟨J', d', ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hJ, hJ']
      · rw [Function.iterate_succ_apply', hJ, hstep J d, ← hJ, hft, pow_succ']
        ring
  obtain ⟨_, _, _, hres⟩ := hiter n
  exact hres

/-- Exact `n`-step Fourier conjugacy for the unit-interval initial density `initDensity1D`. -/
theorem fourier_perronFrobenius1D_iterate_initDensity1D (m n : ℕ) (lam : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * lam * x) *
        (((perronFrobenius1D m)^[n] initDensity1D x : ℝ) : ℂ) =
      (fourierKernel1D m lam) ^ n *
        ∫ x : ℝ, Complex.exp (Complex.I * lam * x) * (initDensity1D x : ℂ) := by
  have hinit : initDensity1D =
      fun x ↦ ∑ k ∈ ({0} : Finset ℤ), (1 : ℝ) * (unitInterval k).indicator (fun _ ↦ 1) x := by
    ext x; simp [initDensity1D_def]
  rw [hinit]
  exact fourier_perronFrobenius1D_iterate_finset m n lam {0} (fun _ ↦ 1)

/-- General rescaled `n`-step Perron–Frobenius Central Limit Theorem (Section 1–2, `Nizheq:2`):
for any compactly-supported piecewise-constant initial density `ρ₀` on the unit-interval tiling,
the rescaled Fourier transform of `(perronFrobenius1D m)^[n] ρ₀` at `λ / √n` converges to
`exp(-λ²(Λ² - 1)/24) * ∫ ρ₀`. -/
theorem tendsto_fourier_iter_perronFrobenius1D_rescaled_finset (m : ℕ) (I : Finset ℤ)
    (c : ℤ → ℝ) (lam : ℝ) :
    let ρ₀ : ℝ → ℝ := fun x ↦ ∑ k ∈ I, c k * (unitInterval k).indicator (fun _ ↦ 1) x
    Tendsto (fun n : ℕ ↦
      ∫ x : ℝ, Complex.exp (Complex.I * (lam / Real.sqrt n) * x) *
        (((perronFrobenius1D m)^[n] ρ₀ x : ℝ) : ℂ))
      atTop
      (nhds (Complex.exp (-(lam : ℂ) ^ 2 * (((2 * (m : ℝ) + 1) ^ 2 - 1) / 24)) *
        ((∑ k ∈ I, c k : ℝ) : ℂ))) := by
  intro ρ₀
  let D : ℂ := (((2 * (m : ℝ) + 1) ^ 2 - 1) / 24)
  let a : ℂ := -(lam : ℂ) ^ 2 * D
  let u : ℕ → ℂ := fun n ↦ (n : ℂ) * (fourierKernel1D m (lam / Real.sqrt n) - 1)
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (max b 0 ^ 2), fun n hn ↦ by
      have hb : max b 0 ^ 2 ≤ (n : ℝ) := Nat.ceil_le.mp hn
      calc b ≤ max b 0 := le_max_left _ _
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hb⟩
  have hlam_n : Tendsto (fun n : ℕ ↦ lam / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have hu : Tendsto u atTop (nhds a) := by
    obtain ⟨C, _, hC⟩ := fourierKernel1D_taylor m
    rw [Metric.tendsto_atTop] at hlam_n ⊢
    obtain ⟨N₁, hN₁⟩ := hlam_n 1 zero_lt_one
    intro ε hε
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (C * |lam| ^ 4 / ε)
    refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans (le_max_right _ _) hn
      positivity
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsmall : |lam / Real.sqrt (n : ℝ)| ≤ 1 := by
      have := hN₁ n hn1
      rw [dist_zero_right, Real.norm_eq_abs] at this
      exact le_of_lt this
    have htaylor : ‖fourierKernel1D m (lam / Real.sqrt n) -
        (1 - ((lam / Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 * D)‖ ≤
        C * |lam / Real.sqrt (n : ℝ)| ^ 4 := hC (lam / Real.sqrt (n : ℝ)) hsmall
    have hsqn : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
      exact_mod_cast Real.sq_sqrt (le_of_lt hn_pos)
    have hrew : u n - a = (n : ℂ) * (fourierKernel1D m (lam / Real.sqrt n) -
        (1 - ((lam / Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 * D)) := by
      dsimp [u, a]
      rw [Complex.ofReal_div, div_pow, hsqn]
      field_simp [hn_ne]
      ring
    rw [dist_eq_norm, hrew, norm_mul, Complex.norm_natCast]
    have habs4 : |lam / Real.sqrt (n : ℝ)| ^ 4 = |lam| ^ 4 / (n : ℝ) ^ 2 := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hn_pos), div_pow,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, Real.sq_sqrt (le_of_lt hn_pos)]
    calc (n : ℝ) * ‖fourierKernel1D m (lam / Real.sqrt n) -
          (1 - ((lam / Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 * D)‖
        ≤ (n : ℝ) * (C * |lam / Real.sqrt (n : ℝ)| ^ 4) := by gcongr
      _ = C * |lam| ^ 4 / (n : ℝ) := by
          rw [habs4]; field_simp [ne_of_gt hn_pos]
      _ < ε := by
          rw [div_lt_iff₀ hn_pos]
          have hN2' : C * |lam| ^ 4 / ε < (n : ℝ) := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hn2)
          rw [div_lt_iff₀ hε] at hN2'
          linarith
  have h1 : Tendsto (fun n : ℕ ↦ (fourierKernel1D m (lam / Real.sqrt n)) ^ n)
      atTop (nhds (Complex.exp a)) := by
    refine (tendsto_one_add_div_pow_exp hu).congr' ?_
    refine Filter.eventuallyEq_of_mem (Filter.Ici_mem_atTop 1) fun n hn ↦ ?_
    have hn1 : 1 ≤ n := hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [u]
    congr 1
    field_simp [hn_ne]
    ring
  have h2 : Tendsto (fun n : ℕ ↦
      ∫ x : ℝ, Complex.exp (Complex.I * (lam / Real.sqrt n) * x) * (ρ₀ x : ℂ))
      atTop (nhds ((∑ k ∈ I, c k : ℝ) : ℂ)) := by
    simpa [Function.comp_def, ρ₀] using
      (tendsto_fourier_finset_piecewiseConst_zero I c).comp hlam_n
  refine (h1.mul h2).congr fun n ↦ ?_
  have hconj := (fourier_perronFrobenius1D_iterate_finset m n (lam / Real.sqrt n) I c).symm
  simpa [ρ₀, Complex.ofReal_div] using hconj

/-- Rescaled `n`-step Perron–Frobenius Central Limit Theorem for the initial unit-interval density
`initDensity1D` (`main.tex`, lines 132–146): the rescaled Fourier transform of
`(perronFrobenius1D m)^[n] initDensity1D` converges to `exp(-λ²(Λ² - 1)/24)`. -/
theorem tendsto_fourier_iter_perronFrobenius1D_rescaled (m : ℕ) (lam : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ x : ℝ, Complex.exp (Complex.I * (lam / Real.sqrt n) * x) *
        (((perronFrobenius1D m)^[n] initDensity1D x : ℝ) : ℂ))
      atTop (nhds (Complex.exp (-(lam : ℂ) ^ 2 * (((2 * (m : ℝ) + 1) ^ 2 - 1) / 24)))) := by
  have hinit : initDensity1D =
      fun x ↦ ∑ k ∈ ({0} : Finset ℤ), (1 : ℝ) * (unitInterval k).indicator (fun _ ↦ 1) x := by
    ext x; simp [initDensity1D_def]
  have h := tendsto_fourier_iter_perronFrobenius1D_rescaled_finset m {0} (fun _ ↦ 1) lam
  have hsum : (((∑ k ∈ ({0} : Finset ℤ), (1 : ℝ)) : ℝ) : ℂ) = 1 := by simp
  rw [hsum, mul_one] at h
  refine h.congr fun n ↦ ?_
  simp only [← hinit]

/-- Inverse Fourier transform of the asymptotic Gaussian characteristic function (`Nizheq:3`),
yielding the normal diffusion density `(h / √π) exp(-h² x²)` with `h² = 6 / (n(Λ² - 1))`. -/
theorem inverseFourier_gaussian1D (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (x : ℝ) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ lam : ℝ, Complex.exp (-Complex.I * lam * x) *
        Complex.exp (-(n : ℂ) * (lam : ℂ) ^ 2 * (((2 * (m : ℝ) + 1) ^ 2 - 1) / 24)) =
      let h := Real.sqrt (6 / ((n : ℝ) * ((2 * (m : ℝ) + 1) ^ 2 - 1)))
      ((h / Real.sqrt Real.pi * Real.exp (-h ^ 2 * x ^ 2) : ℝ) : ℂ) := by
  dsimp only
  have hm' : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hΛ2 : (0 : ℝ) < (2 * (m : ℝ) + 1) ^ 2 - 1 := by nlinarith
  have hΛ2_ne : (2 * (m : ℝ) + 1) ^ 2 - 1 ≠ 0 := ne_of_gt hΛ2
  let b : ℝ := (n : ℝ) * (((2 * (m : ℝ) + 1) ^ 2 - 1) / 24)
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have hint : (∫ lam : ℝ, Complex.exp (-Complex.I * lam * x) *
      Complex.exp (-(n : ℂ) * (lam : ℂ) ^ 2 * (((2 * (m : ℝ) + 1) ^ 2 - 1) / 24))) =
      ∫ lam : ℝ, Complex.exp (Complex.I * (-(x : ℂ)) * lam) *
        Complex.exp (-(b : ℂ) * (lam : ℂ) ^ 2) := by
    refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
    dsimp only
    have h1 : -Complex.I * (lam : ℂ) * (x : ℂ) = Complex.I * (-(x : ℂ)) * (lam : ℂ) := by ring
    have h2 : -(n : ℂ) * (lam : ℂ) ^ 2 * (((2 * (m : ℝ) + 1) ^ 2 - 1) / 24) =
        -(b : ℂ) * (lam : ℂ) ^ 2 := by
      dsimp [b]; push_cast; ring
    rw [h1, h2]
  rw [hint, fourierIntegral_gaussian (by simpa using hb_pos)]
  let h : ℝ := Real.sqrt (6 / ((n : ℝ) * ((2 * (m : ℝ) + 1) ^ 2 - 1)))
  have hh_sq : h ^ 2 = 6 / ((n : ℝ) * ((2 * (m : ℝ) + 1) ^ 2 - 1)) :=
    Real.sq_sqrt (by positivity)
  have hexp_real : -x ^ 2 / (4 * b) = -h ^ 2 * x ^ 2 := by
    rw [hh_sq]; dsimp [b]; field_simp [hb_ne, hn_ne, hΛ2_ne]; ring
  have hexp_eq : -((-(x : ℂ)) ^ 2) / (4 * (b : ℂ)) = ((-h ^ 2 * x ^ 2 : ℝ) : ℂ) := by
    rw [neg_sq]
    exact_mod_cast hexp_real
  have hpi_real : Real.pi / b = 4 * Real.pi * h ^ 2 := by
    rw [hh_sq]; dsimp [b]; field_simp [hb_ne, hn_ne, hΛ2_ne]; ring
  have hpi_div : (Real.pi : ℂ) / (b : ℂ) = ((4 * Real.pi * h ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hpi_real
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hcpow : ((4 * Real.pi * h ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (4 * Real.pi * h ^ 2) : ℝ) : ℂ) := by
    rw [hhalf, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  have hsqrt_eq : Real.sqrt (4 * Real.pi * h ^ 2) = 2 * Real.sqrt Real.pi * h := by
    have hh_nonneg : 0 ≤ h := Real.sqrt_nonneg _
    rw [show 4 * Real.pi * h ^ 2 = (2 * Real.sqrt Real.pi * h) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_nonneg]; ring,
      Real.sqrt_sq (by positivity)]
  rw [hexp_eq, hpi_div, hcpow, hsqrt_eq, ← Complex.ofReal_exp]
  have hreal_final :
      (1 / (2 * Real.pi)) * ((2 * Real.sqrt Real.pi * h) * Real.exp (-h ^ 2 * x ^ 2)) =
      h / Real.sqrt Real.pi * Real.exp (-h ^ 2 * x ^ 2) := by
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hpi_sq : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
      (Real.mul_self_sqrt Real.pi_nonneg).symm
    conv_lhs => rw [hpi_sq]
    rw [← sq, Real.sqrt_sq (Real.sqrt_nonneg _)]
    field_simp [hpi_ne]
  have hcast_final : (1 / (2 * (Real.pi : ℂ))) *
      (((2 * Real.sqrt Real.pi * h : ℝ) : ℂ) * ((Real.exp (-h ^ 2 * x ^ 2) : ℝ) : ℂ)) =
      ((h / Real.sqrt Real.pi * Real.exp (-h ^ 2 * x ^ 2) : ℝ) : ℂ) := by
    exact_mod_cast hreal_final
  exact hcast_final

end Papers.arxiv_2501_00182
