module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Daras, "Conformal
   dimensionality reduction / increase", arXiv:2512.11916 (v1),
   https://arxiv.org/abs/2512.11916. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2512_11916.DimensionalityReduction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Reduction Obstructions, Refutations of Theorem 4, and Sharp Affine Repair

Formalization of the geometric obstructions, Case-2 refutations of Theorem 4, and sharp affine
repair from Section 2 of Nicholas J. Daras, *Conformal dimensionality reduction / increase*
(`arXiv:2512.11916v1`).

## Main declarations

* `Papers.arxiv_2512_11916.nonZeroMean_injective_dataset_exists`: injective $n$-point datasets
  with nonzero empirical mean for all $n \ge 1$ and $D \ge 0$.
* `Papers.arxiv_2512_11916.stereoReduceStep_ray_collapse`,
  `Papers.arxiv_2512_11916.stereoReduce_ray_collapse`,
  `Papers.arxiv_2512_11916.not_injective_stereoReduceDataset_forall`: collapse of open rays from
  the origin and failure of dataset injectivity for `stereoReduceDataset D d` across all $d < D$.
* `Papers.arxiv_2512_11916.not_anglePreserving_stereoReduce`,
  `Papers.arxiv_2512_11916.not_anglePreserving_stereoReduce_forall`: unit-sphere
  counterexamples avoiding $0$ and $\mathsf{N}$ at every intermediate iterate of `stereoReduce`.
* `Papers.arxiv_2512_11916.not_exists_anglePreserving_reduction`,
  `Papers.arxiv_2512_11916.not_exists_centralAnglePreserving_reduction`: universal
  linear-independence obstructions for any $d < D$.
* `Papers.arxiv_2512_11916.theorem4_refutation`,
  `Papers.arxiv_2512_11916.theorem4_refutation_zeroMean`,
  `Papers.arxiv_2512_11916.theorem4_algorithm_refutation`,
  `Papers.arxiv_2512_11916.theorem4_hypotheses_nonvacuous`: Case-2 refutations and non-vacuity.
* `Papers.arxiv_2512_11916.repaired_dimensionality_reduction`: sharp repaired reduction theorem
  when `Module.finrank ℝ (vectorSpan ℝ (Set.range X)) ≤ d + 1`.
-/

public section

noncomputable section

open Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_11916

/-! ### Ray Collapse and Explicit Unit-Sphere Counterexamples -/

/-- For every sample size `1 ≤ n` and ambient dimension `D`, there exists an injective $n$-point
dataset in $\mathbb{R}^{D+1}$ with nonzero empirical mean. -/
theorem nonZeroMean_injective_dataset_exists {n D : ℕ} (hn : 1 ≤ n) :
    ∃ X : Dataset n D, Function.Injective X ∧ datasetMean n D X ≠ 0 := by
  refine ⟨fun ν ↦ ((ν.1 : ℝ) + 1) • northPole D, ?_, ?_⟩
  · intro μ ν h
    have hlast := congrArg (fun v ↦ v (Fin.last D)) h
    simp only [PiLp.smul_apply, smul_eq_mul, northPole_apply_last, mul_one,
      add_left_inj, Nat.cast_inj] at hlast
    exact Fin.ext hlast
  · intro hmean
    have hlast := congrArg (fun v ↦ v (Fin.last D)) hmean
    rw [datasetMean_apply] at hlast
    simp only [PiLp.smul_apply, smul_eq_mul, northPole_apply_last, mul_one,
      PiLp.zero_apply] at hlast
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hsum_pos : 0 < ∑ ν : Fin n, ((ν.1 : ℝ) + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      have h0 : 0 ≤ ∑ ν : Fin n, (ν.1 : ℝ) :=
        Finset.sum_nonneg fun ν _ ↦ Nat.cast_nonneg ν.1
      linarith
    have hmul : (n : ℝ)⁻¹ * ∑ ν : Fin n, ((ν.1 : ℝ) + 1) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hn_pos.ne') hsum_pos.ne'
    exact hmul hlast

/-- For every positive scalar $c > 0$ and vector $x \in \mathbb{R}^{m+1}$, `stereoReduceStep m`
collapses $c x$ and $x$ to the same image point. -/
theorem stereoReduceStep_ray_collapse (m : ℕ) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    stereoReduceStep m (c • x) = stereoReduceStep m x := by
  rw [stereoReduceStep_def, radialNormalize_smul_of_pos m hc, ← stereoReduceStep_def]

/-- Iterated reduction `stereoReduce D d` collapses open rays from the origin whenever $d < D$.
-/
theorem stereoReduce_ray_collapse {D d : ℕ} (hd : d < D) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin (D + 1))) :
    stereoReduce D d (c • x) = stereoReduce D d x := by
  have hD : D ≠ 0 := by intro h; subst h; exact Nat.not_lt_zero d hd
  obtain ⟨D', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD
  rw [stereoReduce_succ_left D' d (Nat.lt_succ_iff.mp hd),
    stereoReduce_succ_left D' d (Nat.lt_succ_iff.mp hd),
    stereoReduceStep_ray_collapse (D' + 1) hc x]

private theorem angle_eq_pi_div_three_of_inner_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (huv : ⟪u, v⟫ = 1) (hu : ‖u‖ ^ 2 = 2)
    (hv : ‖v‖ ^ 2 = 2) :
    InnerProductGeometry.angle u v = Real.pi / 3 := by
  have hmul : ‖u‖ * ‖v‖ = 2 := by
    rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_sq (norm_nonneg v), hu, hv,
      Real.mul_self_sqrt zero_le_two]
  rw [InnerProductGeometry.angle, huv, hmul, ← Real.cos_pi_div_three,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- Explicit $3$-point unit-vector dataset in $\mathbb{R}^4$ ($D = 3$) avoiding the origin and the
North Pole: $X_0 = e_0$, $X_1 = e_1$, and $X_2 = -\mathsf{N}_3$. -/
@[expose] def counterexampleDatasetReduction : Dataset 3 3 :=
  ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ), -northPole 3]

/-- Every point in `counterexampleDatasetReduction` lies on the unit hypersphere $\mathcal{S}^3$.
-/
theorem counterexampleDatasetReduction_mem_sphere (ν : Fin 3) :
    counterexampleDatasetReduction ν ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  fin_cases ν <;> simp [counterexampleDatasetReduction, norm_northPole]

/-- Every point in `counterexampleDatasetReduction` differs from `northPole 3`. -/
theorem counterexampleDatasetReduction_ne_northPole (ν : Fin 3) :
    counterexampleDatasetReduction ν ≠ northPole 3 := by
  intro h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v (Fin.last 3)) h
  fin_cases ν <;> simp [counterexampleDatasetReduction, northPole_def] at h3
  norm_num at h3

/-- In `counterexampleDatasetReduction`, the angle at vertex $X_2 = -\mathsf{N}_3$ between
$X_0 - X_2$ and $X_1 - X_2$ equals $\pi / 3$. -/
theorem angle_counterexampleDatasetReduction :
    InnerProductGeometry.angle
      (counterexampleDatasetReduction 0 - counterexampleDatasetReduction 2)
      (counterexampleDatasetReduction 1 - counterexampleDatasetReduction 2) =
      Real.pi / 3 := by
  set u := counterexampleDatasetReduction 0 - counterexampleDatasetReduction 2
  set v := counterexampleDatasetReduction 1 - counterexampleDatasetReduction 2
  have hu : ∀ i : Fin 4, u i = if i = 0 then 1 else if i = 3 then 1 else 0 := fun i ↦ by
    fin_cases i <;> simp [u, counterexampleDatasetReduction, northPole_def]
  have hv : ∀ i : Fin 4, v i = if i = 1 then 1 else if i = 3 then 1 else 0 := fun i ↦ by
    fin_cases i <;> simp [v, counterexampleDatasetReduction, northPole_def]
  refine angle_eq_pi_div_three_of_inner_norm_sq ?_ ?_ ?_
  · rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [hu, hv]
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]; simp [hu]; norm_num
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]; simp [hv]; norm_num

/-- Under `stereoReduce 3 2 : ℝ^4 → ℝ^3`, the image of `counterexampleDatasetReduction` has angle
$\pi / 2$ at the image of $X_2$. -/
theorem angle_stereoReduce_counterexampleDatasetReduction :
    InnerProductGeometry.angle
      (stereoReduce 3 2 (counterexampleDatasetReduction 0) -
        stereoReduce 3 2 (counterexampleDatasetReduction 2))
      (stereoReduce 3 2 (counterexampleDatasetReduction 1) -
        stereoReduce 3 2 (counterexampleDatasetReduction 2)) =
      Real.pi / 2 := by
  have hred : ∀ x : EuclideanSpace ℝ (Fin 4), stereoReduce 3 2 x = stereoReduceStep 3 x :=
    fun x ↦ by rw [stereoReduce_succ_left 2 2 le_rfl x, stereoReduce_self 2]
  have hx : ∀ ν : Fin 3, counterexampleDatasetReduction ν ≠ 0 := fun ν ↦
    ne_zero_of_mem_unit_sphere ⟨_, counterexampleDatasetReduction_mem_sphere ν⟩
  have hn : ∀ ν : Fin 3, ‖counterexampleDatasetReduction ν‖ = 1 := fun ν ↦
    mem_sphere_zero_iff_norm.mp (counterexampleDatasetReduction_mem_sphere ν)
  have hy0 : stereoReduce 3 2 (counterexampleDatasetReduction 0) =
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    ext i; rw [hred, stereoReduceStep_eq 3 (hx 0) i, hn 0]
    fin_cases i <;> simp [counterexampleDatasetReduction, northPole_def]
  have hy1 : stereoReduce 3 2 (counterexampleDatasetReduction 1) =
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    ext i; rw [hred, stereoReduceStep_eq 3 (hx 1) i, hn 1]
    fin_cases i <;> simp [counterexampleDatasetReduction, northPole_def]
  have hy2 : stereoReduce 3 2 (counterexampleDatasetReduction 2) = 0 := by
    ext i; rw [hred, stereoReduceStep_eq 3 (hx 2) i, hn 2]
    fin_cases i <;> simp [counterexampleDatasetReduction, northPole_def]
  rw [hy0, hy1, hy2, sub_zero, sub_zero,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    EuclideanSpace.inner_single_left]
  simp

/-- Explicit refutation of angle preservation for `stereoReduce 3 2`. -/
theorem not_anglePreserving_stereoReduce :
    InnerProductGeometry.angle
      (stereoReduce 3 2 (counterexampleDatasetReduction 0) -
        stereoReduce 3 2 (counterexampleDatasetReduction 2))
      (stereoReduce 3 2 (counterexampleDatasetReduction 1) -
        stereoReduce 3 2 (counterexampleDatasetReduction 2)) ≠
      InnerProductGeometry.angle
        (counterexampleDatasetReduction 0 - counterexampleDatasetReduction 2)
        (counterexampleDatasetReduction 1 - counterexampleDatasetReduction 2) := by
  rw [angle_stereoReduce_counterexampleDatasetReduction, angle_counterexampleDatasetReduction]
  intro h
  exact Real.pi_ne_zero (by linarith)

private def stereoLift (d : ℕ) :
    ∀ D : ℕ, EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (D + 1))
  | 0, _ => 0
  | m + 1, y =>
    if h : d = m then h ▸ stereoInvAmbient (d + 1) y
    else equatorialEmbed (m + 1) (stereoLift d m y)

private theorem stereoLift_norm {d D : ℕ} (hd : d < D) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖stereoLift d D y‖ = 1 := by
  induction D with
  | zero => omega
  | succ m ih =>
    by_cases hdm : d = m
    · rcases hdm with rfl
      simpa [stereoLift] using
        mem_sphere_zero_iff_norm.mp (stereoInvAmbient_mem_sphere (d + 1) y)
    · simp only [stereoLift, hdm, ↓reduceDIte, norm_equatorialEmbed]; exact ih (by omega)

private theorem stereoLift_ne_northPole {d D : ℕ} (hd : d < D)
    (y : EuclideanSpace ℝ (Fin (d + 1))) :
    stereoLift d D y ≠ northPole D := by
  cases D with
  | zero => omega
  | succ m =>
    by_cases hdm : d = m
    · rcases hdm with rfl
      simpa [stereoLift] using stereoInvAmbient_ne_northPole (d + 1) y
    · simp only [stereoLift, hdm, ↓reduceDIte]
      intro h; have hlast := congrArg (fun v ↦ v (Fin.last (m + 1))) h; simp at hlast

private theorem stereoReduce_stereoLift {d D : ℕ} (hd : d < D)
    (y : EuclideanSpace ℝ (Fin (d + 1))) :
    stereoReduce D d (stereoLift d D y) = y := by
  induction D with
  | zero => omega
  | succ m ih =>
    rw [stereoReduce_succ_left m d (by omega)]
    by_cases hdm : d = m
    · rcases hdm with rfl; simp [stereoLift, stereoReduceStep_stereoInvAmbient]
    · have hm : d < m := by omega
      simp only [stereoLift, hdm, ↓reduceDIte]
      rw [← stereoInvAmbient_of_mem_sphere (m + 1) (stereoLift_norm hm y),
        stereoReduceStep_stereoInvAmbient]
      exact ih hm

private theorem stereoReduce_stereoLift_of_lt {d D m : ℕ} (hdm : d < m) (hmD : m ≤ D)
    (y : EuclideanSpace ℝ (Fin (d + 1))) :
    stereoReduce D m (stereoLift d D y) = stereoLift d m y := by
  induction D with
  | zero => omega
  | succ D' ih =>
    by_cases hm : m = D' + 1
    · subst hm; exact stereoReduce_self _ _
    · have hmD' : m ≤ D' := by omega
      have hdD' : d < D' := lt_of_lt_of_le hdm hmD'
      rw [stereoReduce_succ_left D' m hmD']
      simp only [stereoLift, hdD'.ne, ↓reduceDIte]
      rw [← stereoInvAmbient_of_mem_sphere (D' + 1) (stereoLift_norm hdD' y),
        stereoReduceStep_stereoInvAmbient]
      exact ih hmD'

private theorem stereoLift_coord_lt {d D : ℕ} (hd : d < D)
    (y : EuclideanSpace ℝ (Fin (d + 1))) {k : ℕ} (hk : k < d + 1) :
    stereoLift d D y ⟨k, by omega⟩ = 2 * y ⟨k, hk⟩ / (‖y‖ ^ 2 + 1) := by
  induction D with
  | zero => omega
  | succ m ih =>
    by_cases hdm : d = m
    · rcases hdm with rfl
      have hidx : (⟨k, by omega⟩ : Fin (d + 2)) = Fin.castSucc ⟨k, hk⟩ := rfl
      simp only [stereoLift, ↓reduceDIte, hidx, stereoInvAmbient_apply_castSucc]
    · have hidx : (⟨k, by omega⟩ : Fin (m + 2)) = Fin.castSucc ⟨k, by omega⟩ := rfl
      simp only [stereoLift, hdm, ↓reduceDIte, hidx, equatorialEmbed_apply_castSucc]
      exact ih (by omega)

private theorem angle_stereoLift {d D : ℕ} (hd : d < D)
    (y₀ y₁ y₂ : EuclideanSpace ℝ (Fin (d + 1))) :
    InnerProductGeometry.angle
      (stereoLift d D y₀ - stereoLift d D y₁)
      (stereoLift d D y₂ - stereoLift d D y₁) =
    InnerProductGeometry.angle
      (stereoInvAmbient (d + 1) y₀ - stereoInvAmbient (d + 1) y₁)
      (stereoInvAmbient (d + 1) y₂ - stereoInvAmbient (d + 1) y₁) := by
  induction D with
  | zero => omega
  | succ m ih =>
    by_cases hdm : d = m
    · rcases hdm with rfl; simp [stereoLift]
    · simp only [stereoLift, hdm, ↓reduceDIte, ← map_sub, (equatorialEmbed (m + 1)).angle_map]
      exact ih (by omega)

/-- For all `d < D`, there exists a singularity-free injective $2$-point dataset in
$\mathbb{R}^{D+1}$ with nonzero mean (avoiding $0$ and the positive North-Pole ray at every
intermediate iterate) on which `stereoReduceDataset D d` fails to be injective. -/
theorem not_injective_stereoReduceDataset_forall {D d : ℕ} (hd : d < D) :
    ∃ X : Dataset 2 D,
      Function.Injective X ∧
      datasetMean 2 D X ≠ 0 ∧
      (∀ ν, X ν ≠ 0) ∧
      (∀ ν, ∀ c : ℝ, 0 < c → X ν ≠ c • northPole D) ∧
      (∀ (ν : Fin 2) (k : ℕ), k < D - d →
        stereoReduce D (D - k) (X ν) ≠ 0 ∧
        radialNormalize (D - k) (stereoReduce D (D - k) (X ν)) ≠ northPole (D - k)) ∧
      ¬ Function.Injective (stereoReduceDataset D d X) := by
  let z : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)
  let y : EuclideanSpace ℝ (Fin (D + 1)) := stereoLift d D z
  let X : Dataset 2 D := ![y, (2 : ℝ) • y]
  have hy_norm : ‖y‖ = 1 := stereoLift_norm hd z
  have hy_ne : y ≠ 0 := fun h ↦ by rw [h, norm_zero] at hy_norm; exact zero_ne_one hy_norm
  have hX_inj : Function.Injective X := by
    intro μ ν h
    fin_cases μ <;> fin_cases ν
    · rfl
    · have h' : (1 : ℝ) • y = (2 : ℝ) • y := by simpa [X] using h
      have h12 : (1 : ℝ) = 2 := smul_left_injective ℝ hy_ne h'
      norm_num at h12
    · have h' : (2 : ℝ) • y = (1 : ℝ) • y := by simpa [X] using h
      have h21 : (2 : ℝ) = 1 := smul_left_injective ℝ hy_ne h'
      norm_num at h21
    · rfl
  have hX_mean : datasetMean 2 D X ≠ 0 := by
    intro hmean
    have hmean_eq : datasetMean 2 D X = ((3 / 2 : ℝ)) • y := by
      ext i
      rw [datasetMean_apply, Fin.sum_univ_two]
      simp only [X, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hmean_eq, smul_eq_zero] at hmean
    rcases hmean with h32 | hy0
    · norm_num at h32
    · exact hy_ne hy0
  have hX_ne0 : ∀ ν : Fin 2, X ν ≠ 0 := by
    intro ν
    fin_cases ν
    · exact hy_ne
    · exact smul_ne_zero two_ne_zero hy_ne
  have hX_ray : ∀ ν : Fin 2, ∀ c : ℝ, 0 < c → X ν ≠ c • northPole D := by
    intro ν c hc heq
    have hc_eq : c = ‖X ν‖ := by
      have hn := congrArg norm heq
      rw [norm_smul, Real.norm_of_nonneg hc.le, norm_northPole, mul_one] at hn
      exact hn.symm
    fin_cases ν
    · have hnorm0 : ‖X 0‖ = 1 := hy_norm
      have hc1 : c = 1 := hc_eq.trans hnorm0
      rw [hc1, one_smul] at heq
      exact stereoLift_ne_northPole hd z heq
    · have hnorm1 : ‖X 1‖ = 2 := by
        simp [X, norm_smul, hy_norm]
      have hc2 : c = 2 := hc_eq.trans hnorm1
      rw [hc2] at heq
      have h2y : (2 : ℝ) • y = (2 : ℝ) • northPole D := heq
      have hy_np : y = northPole D := by
        ext i
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin (D + 1)) ↦ v i) h2y
        simp only [PiLp.smul_apply, smul_eq_mul] at hi
        exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hi
      exact stereoLift_ne_northPole hd z hy_np
  have hX_inter : ∀ (ν : Fin 2) (k : ℕ), k < D - d →
      stereoReduce D (D - k) (X ν) ≠ 0 ∧
      radialNormalize (D - k) (stereoReduce D (D - k) (X ν)) ≠ northPole (D - k) := by
    intro ν k hk
    have hdk_lt : d < D - k := by omega
    have hdk_le : D - k ≤ D := Nat.sub_le D k
    fin_cases ν
    · change stereoReduce D (D - k) y ≠ 0 ∧
        radialNormalize (D - k) (stereoReduce D (D - k) y) ≠ northPole (D - k)
      rw [stereoReduce_stereoLift_of_lt hdk_lt hdk_le z]
      have hn_dk : ‖stereoLift d (D - k) z‖ = 1 := stereoLift_norm hdk_lt z
      have hne_dk : stereoLift d (D - k) z ≠ 0 := fun h ↦ by
        rw [h, norm_zero] at hn_dk; exact zero_ne_one hn_dk
      refine ⟨hne_dk, ?_⟩
      rw [radialNormalize_def, hn_dk, inv_one, one_smul]
      exact stereoLift_ne_northPole hdk_lt z
    · cases k with
      | zero =>
        change stereoReduce D (D - 0) ((2 : ℝ) • y) ≠ 0 ∧
          radialNormalize (D - 0) (stereoReduce D (D - 0) ((2 : ℝ) • y)) ≠ northPole (D - 0)
        simp only [Nat.sub_zero, stereoReduce_self]
        refine ⟨smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hy_ne, ?_⟩
        rw [radialNormalize_smul_of_pos D zero_lt_two, radialNormalize_def, hy_norm, inv_one,
          one_smul]
        exact stereoLift_ne_northPole hd z
      | succ k' =>
        have hltD : D - (k' + 1) < D := by omega
        change stereoReduce D (D - (k' + 1)) ((2 : ℝ) • y) ≠ 0 ∧
          radialNormalize (D - (k' + 1)) (stereoReduce D (D - (k' + 1)) ((2 : ℝ) • y)) ≠
            northPole (D - (k' + 1))
        rw [stereoReduce_ray_collapse hltD zero_lt_two,
          stereoReduce_stereoLift_of_lt hdk_lt hdk_le z]
        have hn_dk : ‖stereoLift d (D - (k' + 1)) z‖ = 1 := stereoLift_norm hdk_lt z
        have hne_dk : stereoLift d (D - (k' + 1)) z ≠ 0 := fun h ↦ by
          rw [h, norm_zero] at hn_dk; exact zero_ne_one hn_dk
        refine ⟨hne_dk, ?_⟩
        rw [radialNormalize_def, hn_dk, inv_one, one_smul]
        exact stereoLift_ne_northPole hdk_lt z
  refine ⟨X, hX_inj, hX_mean, hX_ne0, hX_ray, hX_inter, ?_⟩
  intro hinj
  have h01 : stereoReduceDataset D d X 0 = stereoReduceDataset D d X 1 := by
    simp only [stereoReduceDataset_apply, X, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (stereoReduce_ray_collapse hd zero_lt_two y).symm
  have hne01 : (0 : Fin 2) = 1 := hinj h01
  exact Fin.zero_ne_one hne01

/-- For all `1 ≤ d` and `d < D`, there exists an injective $3$-point dataset on the unit
hypersphere $\mathcal{S}^D \setminus \{\mathsf{N}\}$ with nonzero mean, whose intermediate iterates
under `stereoReduce` all lie on $\mathcal{S}^{D-k} \setminus \{\mathsf{N}_{D-k}\}$ (avoiding $0$
and the positive North-Pole ray), and whose angle $\pi / 3$ is distorted to $\pi / 2$ under
`stereoReduceDataset D d`. -/
theorem not_anglePreserving_stereoReduce_forall {D d : ℕ} (hd1 : 1 ≤ d) (hd : d < D) :
    ∃ X : Dataset 3 D,
      Function.Injective X ∧
      datasetMean 3 D X ≠ 0 ∧
      (∀ ν, X ν ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1) ∧
      (∀ ν, X ν ≠ northPole D) ∧
      (∀ (ν : Fin 3) (k : ℕ), k < D - d →
        ‖stereoReduce D (D - k) (X ν)‖ = 1 ∧
        stereoReduce D (D - k) (X ν) ≠ northPole (D - k)) ∧
      InnerProductGeometry.angle (X 0 - X 1) (X 2 - X 1) = Real.pi / 3 ∧
      InnerProductGeometry.angle
        (stereoReduceDataset D d X 0 - stereoReduceDataset D d X 1)
        (stereoReduceDataset D d X 2 - stereoReduceDataset D d X 1) = Real.pi / 2 := by
  let i₀ : Fin (d + 1) := ⟨0, by omega⟩
  let i₁ : Fin (d + 1) := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let y₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single i₀ (1 : ℝ)
  let y₁ : EuclideanSpace ℝ (Fin (d + 1)) := 0
  let y₂ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single i₁ (1 : ℝ)
  let Y : Fin 3 → EuclideanSpace ℝ (Fin (d + 1)) := ![y₀, y₁, y₂]
  have hn0 : ‖y₀‖ = 1 := by simp [y₀, PiLp.norm_single]
  have hn2 : ‖y₂‖ = 1 := by simp [y₂, PiLp.norm_single]
  refine ⟨fun ν ↦ stereoLift d D (Y ν), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν h
    have hY : Y μ = Y ν := by
      simpa [stereoReduce_stereoLift hd] using congrArg (stereoReduce D d) h
    have h01 : y₀ ≠ y₁ := fun e ↦ by simpa [y₀, y₁, i₀] using congrArg (fun v ↦ v i₀) e
    have h02 : y₀ ≠ y₂ := fun e ↦ by simpa [y₀, y₂, hi01.symm] using congrArg (fun v ↦ v i₀) e
    have h12 : y₁ ≠ y₂ := fun e ↦ by simpa [y₁, y₂, i₁] using congrArg (fun v ↦ v i₁) e
    fin_cases μ <;> fin_cases ν <;> simp_all [Y]
  · intro hmean
    have hc := congrArg (fun v ↦ v ⟨0, by omega⟩) hmean
    rw [datasetMean_apply, Fin.sum_univ_three] at hc
    simp only [Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    rw [stereoLift_coord_lt hd y₀ (by omega), stereoLift_coord_lt hd y₁ (by omega),
      stereoLift_coord_lt hd y₂ (by omega), hn0, hn2] at hc
    have hy00 : y₀ ⟨0, by omega⟩ = 1 := by simp [y₀, i₀]
    have hy10 : y₁ ⟨0, by omega⟩ = 0 := by simp [y₁]
    have hy20 : y₂ ⟨0, by omega⟩ = 0 := by
      change (EuclideanSpace.single i₁ (1 : ℝ)) i₀ = 0; simp [hi01]
    rw [hy00, hy10, hy20] at hc
    norm_num at hc
  · intro ν; rw [mem_sphere_zero_iff_norm]; exact stereoLift_norm hd (Y ν)
  · intro ν; exact stereoLift_ne_northPole hd (Y ν)
  · intro ν k hk
    rw [stereoReduce_stereoLift_of_lt (by omega) (Nat.sub_le D k) (Y ν)]
    exact ⟨stereoLift_norm (by omega) (Y ν), stereoLift_ne_northPole (by omega) (Y ν)⟩
  · dsimp only [Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [angle_stereoLift hd y₀ y₁ y₂, stereoInvAmbient_of_mem_sphere (d + 1) hn0,
      stereoInvAmbient_zero, stereoInvAmbient_of_mem_sphere (d + 1) hn2]
    have hy02 : ⟪y₀, y₂⟫ = 0 := by simp [y₀, y₂, EuclideanSpace.inner_single_left, hi01]
    have h0n : ⟪equatorialEmbed (d + 1) y₀, northPole (d + 1)⟫ = 0 := by
      rw [northPole_def, EuclideanSpace.inner_single_right]; simp
    have h2n : ⟪equatorialEmbed (d + 1) y₂, northPole (d + 1)⟫ = 0 := by
      rw [northPole_def, EuclideanSpace.inner_single_right]; simp
    have hn0n : ⟪northPole (d + 1), equatorialEmbed (d + 1) y₀⟫ = 0 := by
      rw [real_inner_comm, h0n]
    have hn2n : ⟪northPole (d + 1), equatorialEmbed (d + 1) y₂⟫ = 0 := by
      rw [real_inner_comm, h2n]
    have hnn : ⟪northPole (d + 1), northPole (d + 1)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_northPole, one_pow]
    simp only [sub_neg_eq_add]
    refine angle_eq_pi_div_three_of_inner_norm_sq ?_ ?_ ?_
    · rw [inner_add_left, inner_add_right, inner_add_right, inner_equatorialEmbed, hy02, h0n,
        hn2n, hnn]; ring
    · rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, norm_equatorialEmbed, h0n, hn0n, hnn, hn0]; norm_num
    · rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, norm_equatorialEmbed, h2n, hn2n, hnn, hn2]; norm_num
  · simp only [stereoReduceDataset_apply, Y, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, stereoReduce_stereoLift hd]
    rw [sub_zero, sub_zero, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [y₀, y₂, EuclideanSpace.inner_single_left, hi01]

/-! ### Universal Linear-Independence Obstructions and Case-2 Refutations of Theorem 4 -/

/-- Standard orthogonal simplex dataset of $D + 2$ points in $\mathbb{R}^{D+1}$: $X_0 = 0$ and
$X_{i+1} = e_i$ for $i \in \mathrm{Fin}(D + 1)$. -/
@[expose] def simplexOrthogonalDataset (D : ℕ) : Dataset (D + 2) D :=
  Fin.cases 0 (fun i : Fin (D + 1) ↦ EuclideanSpace.single i (1 : ℝ))

/-- The base vertex `simplexOrthogonalDataset D 0` is the origin. -/
@[simp]
theorem simplexOrthogonalDataset_zero (D : ℕ) :
    simplexOrthogonalDataset D 0 = 0 :=
  rfl

/-- The $(i + 1)$-th vertex `simplexOrthogonalDataset D i.succ` is $e_i \in \mathbb{R}^{D+1}$. -/
@[simp]
theorem simplexOrthogonalDataset_succ (D : ℕ) (i : Fin (D + 1)) :
    simplexOrthogonalDataset D i.succ = EuclideanSpace.single i (1 : ℝ) :=
  rfl

/-- All $D + 2$ points of `simplexOrthogonalDataset D` are pairwise distinct. -/
theorem simplexOrthogonalDataset_injective (D : ℕ) :
    Function.Injective (simplexOrthogonalDataset D) := by
  intro μ ν h
  induction μ using Fin.cases with
  | zero => induction ν using Fin.cases with
    | zero => rfl
    | succ j =>
      exact absurd (congrArg (fun v : EuclideanSpace ℝ (Fin (D + 1)) ↦ v j) h) (by simp)
  | succ i => induction ν using Fin.cases with
    | zero =>
      exact absurd (congrArg (fun v : EuclideanSpace ℝ (Fin (D + 1)) ↦ v i) h) (by simp)
    | succ j =>
      congr 1; by_contra hij
      exact absurd (congrArg (fun v : EuclideanSpace ℝ (Fin (D + 1)) ↦ v i) h) (by simp [hij])

/-- Any two distinct basis vertices of `simplexOrthogonalDataset D` form a right angle $\pi / 2$
at $X_0 = 0$. -/
theorem simplexOrthogonalDataset_angle (D : ℕ) {i j : Fin (D + 1)} (hij : i ≠ j) :
    InnerProductGeometry.angle
      (simplexOrthogonalDataset D i.succ - simplexOrthogonalDataset D 0)
      (simplexOrthogonalDataset D j.succ - simplexOrthogonalDataset D 0) = Real.pi / 2 := by
  simp only [simplexOrthogonalDataset_succ, simplexOrthogonalDataset_zero, sub_zero]
  rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    EuclideanSpace.inner_single_left]
  simp [hij]

private theorem not_exists_pairwise_orthogonal_ne_zero {D d : ℕ} (hd : d < D)
    (w : Fin (D + 1) → EuclideanSpace ℝ (Fin (d + 1)))
    (hne : ∀ i : Fin (D + 1), w i ≠ 0)
    (horth : ∀ {i j : Fin (D + 1)}, i ≠ j →
      InnerProductGeometry.angle (w i) (w j) = Real.pi / 2) :
    False := by
  have hinner : Pairwise fun i j : Fin (D + 1) ↦ ⟪w i, w j⟫ = 0 := fun i j hij ↦
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (w i) (w j)).mpr (horth hij)
  have hli : LinearIndependent ℝ w := linearIndependent_of_ne_zero_of_inner_eq_zero hne hinner
  have hcard : Fintype.card (Fin (D + 1)) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
    hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  omega

private theorem not_exists_anglePreserving_translate {D d : ℕ} (hd : d < D)
    (v : EuclideanSpace ℝ (Fin (D + 1))) :
    ¬ ∃ Y : Dataset (D + 2) d,
      Function.Injective Y ∧
      ∀ ν μ κ : Fin (D + 2),
        InnerProductGeometry.angle (Y ν - Y μ) (Y κ - Y μ) =
          InnerProductGeometry.angle
            ((simplexOrthogonalDataset D ν - v) - (simplexOrthogonalDataset D μ - v))
            ((simplexOrthogonalDataset D κ - v) - (simplexOrthogonalDataset D μ - v)) := by
  rintro ⟨Y, hY_inj, hY_ang⟩
  refine not_exists_pairwise_orthogonal_ne_zero hd (fun i ↦ Y i.succ - Y 0)
    (fun i ↦ sub_ne_zero.mpr (hY_inj.ne (Fin.succ_ne_zero i))) (fun {i j} hij ↦ ?_)
  rw [hY_ang i.succ 0 j.succ, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
    simplexOrthogonalDataset_angle D hij]

/-- Universal impossibility of angle-preserving dimensionality reduction into $\mathbb{R}^{d+1}$
for $d < D$. -/
theorem not_exists_anglePreserving_reduction {D d : ℕ} (hd : d < D)
    (f : EuclideanSpace ℝ (Fin (D + 1)) → EuclideanSpace ℝ (Fin (d + 1))) :
    ¬ ((∀ i : Fin (D + 1),
          f (simplexOrthogonalDataset D i.succ) ≠ f (simplexOrthogonalDataset D 0)) ∧
        (∀ i j : Fin (D + 1),
          InnerProductGeometry.angle
            (f (simplexOrthogonalDataset D i.succ) - f (simplexOrthogonalDataset D 0))
            (f (simplexOrthogonalDataset D j.succ) - f (simplexOrthogonalDataset D 0)) =
          InnerProductGeometry.angle
            (simplexOrthogonalDataset D i.succ - simplexOrthogonalDataset D 0)
            (simplexOrthogonalDataset D j.succ - simplexOrthogonalDataset D 0))) := by
  rintro ⟨hdist, hang⟩
  refine not_exists_pairwise_orthogonal_ne_zero hd
    (fun i ↦ f (simplexOrthogonalDataset D i.succ) - f (simplexOrthogonalDataset D 0))
    (fun i ↦ sub_ne_zero.mpr (hdist i))
    (fun {i j} hij ↦ ?_)
  rw [hang i j, simplexOrthogonalDataset_angle D hij]

/-- Universal impossibility of central-angle-preserving dimensionality reduction into
$\mathbb{R}^{d+1}$ for $d < D$. -/
theorem not_exists_centralAnglePreserving_reduction {D d : ℕ} (hd : d < D)
    (f : EuclideanSpace ℝ (Fin (D + 1)) → EuclideanSpace ℝ (Fin (d + 1))) :
    ¬ ((∀ i : Fin (D + 1), f (EuclideanSpace.single i (1 : ℝ)) ≠ 0) ∧
        (∀ i j : Fin (D + 1),
          InnerProductGeometry.angle
            (f (EuclideanSpace.single i (1 : ℝ)))
            (f (EuclideanSpace.single j (1 : ℝ))) =
          InnerProductGeometry.angle
            (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ)))) := by
  rintro ⟨hne, hang⟩
  refine not_exists_pairwise_orthogonal_ne_zero hd
    (fun i ↦ f (EuclideanSpace.single i (1 : ℝ))) hne (fun {i j} hij ↦ ?_)
  rw [hang i j, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    EuclideanSpace.inner_single_left]
  simp [hij]

/-- Disproof of universal angle-preserving dimensionality reduction under the full hypotheses
$d < D$: translating the orthogonal simplex by $-3 \mathsf{N}_D$ yields an injective
dataset $X$ in $\mathbb{R}^{D+1}$ with nonzero mean, avoiding $0$ and the entire positive
North-Pole ray, such that no injective dataset $Y$ in $\mathbb{R}^{d+1}$ preserves all pairwise
vertex angles. -/
theorem theorem4_refutation {D d : ℕ} (hd : d < D) :
    ∃ (n : ℕ) (X : Dataset n D),
      Function.Injective X ∧
      datasetMean n D X ≠ 0 ∧
      (∀ ν, X ν ≠ 0) ∧
      (∀ ν, ∀ c : ℝ, 0 < c → X ν ≠ c • northPole D) ∧
      ¬ ∃ Y : Dataset n d,
        Function.Injective Y ∧
        ∀ ν μ κ : Fin n,
          InnerProductGeometry.angle (Y ν - Y μ) (Y κ - Y μ) =
            InnerProductGeometry.angle (X ν - X μ) (X κ - X μ) := by
  let X : Dataset (D + 2) D := fun ν ↦ simplexOrthogonalDataset D ν - (3 : ℝ) • northPole D
  have hlast_le : ∀ ν : Fin (D + 2), X ν (Fin.last D) ≤ -2 := fun ν ↦ by
    have hsimp : simplexOrthogonalDataset D ν (Fin.last D) ≤ 1 := by
      induction ν using Fin.cases with
      | zero => simp
      | succ i => simp only [simplexOrthogonalDataset_succ,
        PiLp.single_apply]; split_ifs <;> norm_num
    have hX : X ν (Fin.last D) = simplexOrthogonalDataset D ν (Fin.last D) - 3 := by
      simp [X, northPole_apply_last]
    linarith
  refine ⟨D + 2, X, sub_left_injective.comp (simplexOrthogonalDataset_injective D), ?_, ?_, ?_,
    not_exists_anglePreserving_translate hd ((3 : ℝ) • northPole D)⟩
  · intro hmean
    have hlast := congrArg (fun v ↦ v (Fin.last D)) hmean
    rw [datasetMean_apply] at hlast
    simp only [PiLp.zero_apply] at hlast
    have hD2 : (2 : ℝ) ≤ (D : ℝ) + 2 := by exact_mod_cast (by omega : 2 ≤ D + 2)
    have hsum : ∑ ν : Fin (D + 2), X ν (Fin.last D) ≤ -(((D : ℝ) + 2) * 2) := by
      calc ∑ ν : Fin (D + 2), X ν (Fin.last D)
          ≤ ∑ _ν : Fin (D + 2), (-2 : ℝ) := Finset.sum_le_sum fun ν _ ↦ hlast_le ν
        _ = -(((D : ℝ) + 2) * 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have hmul : ((D + 2 : ℕ) : ℝ)⁻¹ * ∑ ν : Fin (D + 2), X ν (Fin.last D) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    rw [hlast] at hmul
    exact lt_irrefl 0 hmul
  · intro ν h0
    have h := hlast_le ν; rw [h0, PiLp.zero_apply] at h; norm_num at h
  · intro ν c hc heq
    have h := hlast_le ν
    rw [heq, PiLp.smul_apply, smul_eq_mul, northPole_apply_last, mul_one] at h; linarith

/-- Disproof of universal angle-preserving dimensionality reduction even when the dataset is
centered to have zero mean: translating `simplexOrthogonalDataset D` by its empirical mean yields
an injective zero-mean dataset in $\mathbb{R}^{D+1}$ admitting no angle-preserving injective
representation in $\mathbb{R}^{d+1}$ for $d < D$. -/
theorem theorem4_refutation_zeroMean {D d : ℕ} (hd : d < D) :
    ∃ (n : ℕ) (X : Dataset n D),
      Function.Injective X ∧
      datasetMean n D X = 0 ∧
      ¬ ∃ Y : Dataset n d,
        Function.Injective Y ∧
        ∀ ν μ κ : Fin n,
          InnerProductGeometry.angle (Y ν - Y μ) (Y κ - Y μ) =
            InnerProductGeometry.angle (X ν - X μ) (X κ - X μ) := by
  let m := datasetMean (D + 2) D (simplexOrthogonalDataset D)
  refine ⟨D + 2, fun ν ↦ simplexOrthogonalDataset D ν - m,
    sub_left_injective.comp (simplexOrthogonalDataset_injective D), ?_,
    not_exists_anglePreserving_translate hd m⟩
  have hD2 : (2 : ℝ) ≤ (D : ℝ) + 2 := by exact_mod_cast (by omega : 2 ≤ D + 2)
  have hne : ((D + 2 : ℕ) : ℝ) ≠ 0 := by push_cast; linarith
  dsimp only [m]
  rw [datasetMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, datasetMean_def, smul_smul,
    mul_inv_cancel₀ hne, one_smul, sub_self, smul_zero]

/-- Disproof of angle preservation specifically for the iterated radial-stereographic algorithm
`stereoReduceDataset D d` across all `1 ≤ d` and `d < D`, with every intermediate iterate staying
on $\mathcal{S}^{D-k} \setminus \{\mathsf{N}_{D-k}\}$. -/
theorem theorem4_algorithm_refutation {D d : ℕ} (hd1 : 1 ≤ d) (hd : d < D) :
    ∃ X : Dataset 3 D,
      Function.Injective X ∧
      datasetMean 3 D X ≠ 0 ∧
      (∀ ν, X ν ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1) ∧
      (∀ ν, X ν ≠ northPole D) ∧
      (∀ (ν : Fin 3) (k : ℕ), k < D - d →
        ‖stereoReduce D (D - k) (X ν)‖ = 1 ∧
        stereoReduce D (D - k) (X ν) ≠ northPole (D - k)) ∧
      ¬ (Function.Injective (stereoReduceDataset D d X) ∧
        ∀ ν μ κ : Fin 3,
          InnerProductGeometry.angle
            (stereoReduceDataset D d X ν - stereoReduceDataset D d X μ)
            (stereoReduceDataset D d X κ - stereoReduceDataset D d X μ) =
          InnerProductGeometry.angle (X ν - X μ) (X κ - X μ)) := by
  obtain ⟨X, hX_inj, hX_mean, hX_sph, hX_np, hX_inter, hX_ang, hY_ang⟩ :=
    not_anglePreserving_stereoReduce_forall hd1 hd
  refine ⟨X, hX_inj, hX_mean, hX_sph, hX_np, hX_inter, ?_⟩
  rintro ⟨_, hang⟩
  have h012 := hang 0 1 2
  rw [hY_ang, hX_ang] at h012
  exact Real.pi_ne_zero (by linarith)

/-- Non-vacuity witness showing that the dimensionality-reduction hypotheses (`2 ≤ d`, `d < D`,
injectivity, and nonzero mean) are jointly satisfiable on a non-degenerate dataset. -/
theorem theorem4_hypotheses_nonvacuous :
    ∃ (D d n : ℕ) (X : Dataset n D),
      2 ≤ d ∧ d < D ∧ Function.Injective X ∧ datasetMean n D X ≠ 0 := by
  refine ⟨3, 2, 3, counterexampleDatasetReduction, le_rfl, by omega, ?_, ?_⟩
  · intro μ ν h
    have h01 : counterexampleDatasetReduction 0 ≠ counterexampleDatasetReduction 1 := fun e ↦ by
      simpa [counterexampleDatasetReduction] using congrArg (fun v ↦ v 0) e
    have h02 : counterexampleDatasetReduction 0 ≠ counterexampleDatasetReduction 2 := fun e ↦ by
      simpa [counterexampleDatasetReduction, northPole_def] using congrArg (fun v ↦ v 0) e
    have h12 : counterexampleDatasetReduction 1 ≠ counterexampleDatasetReduction 2 := fun e ↦ by
      simpa [counterexampleDatasetReduction, northPole_def] using congrArg (fun v ↦ v 1) e
    fin_cases μ <;> fin_cases ν <;> simp_all
  · intro hmean
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hmean
    rw [datasetMean_apply, Fin.sum_univ_three] at h0
    simp [counterexampleDatasetReduction, northPole_def] at h0

/-! ### Sharp Repaired Dimensionality Reduction on Low-Dimensional Affine Subspaces -/

/-- Sharp repaired dimensionality reduction theorem: for any dataset `X : Dataset n D` whose
affine direction submodule `vectorSpan ℝ (Set.range X)` has dimension at most $d + 1$, orthogonal
projection onto that subspace yields a linear map
$T : \mathbb{R}^{D+1} \to_{\mathbb{R}} \mathbb{R}^{d+1}$ that is injective on `Set.range X` and
preserves all pairwise Euclidean distances and all Euclidean angles between dataset points. -/
theorem repaired_dimensionality_reduction (n D d : ℕ) (X : Dataset n D)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range X)) ≤ d + 1) :
    ∃ T : EuclideanSpace ℝ (Fin (D + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      Set.InjOn T (Set.range X) ∧
      (∀ ν μ : Fin n, dist (T (X ν)) (T (X μ)) = dist (X ν) (X μ)) ∧
      (∀ ν μ κ : Fin n,
        InnerProductGeometry.angle (T (X ν) - T (X μ)) (T (X κ) - T (X μ)) =
          InnerProductGeometry.angle (X ν - X μ) (X κ - X μ)) := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin (D + 1))) := vectorSpan ℝ (Set.range X)
  let k : ℕ := Module.finrank ℝ S
  let b : OrthonormalBasis (Fin k) ℝ S := stdOrthonormalBasis ℝ S
  let T : EuclideanSpace ℝ (Fin (D + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun j : Fin (d + 1) ↦
        if hj : j.1 < k then
          ⟪(b ⟨j.1, hj⟩ : EuclideanSpace ℝ (Fin (D + 1))), z⟫
        else 0)
      map_add' := fun z₁ z₂ ↦ by
        ext j; simp only [PiLp.add_apply]; split_ifs <;> simp [inner_add_right]
      map_smul' := fun r z ↦ by
        ext j; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp [inner_smul_right] }
  have hnorm_mem : ∀ u ∈ S, ‖T u‖ = ‖u‖ := by
    intro u hu
    let uS : S := ⟨u, hu⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    let f : ℕ → ℝ := fun j ↦
      if hj : j < k then ⟪(b ⟨j, hj⟩ : EuclideanSpace ℝ (Fin (D + 1))), u⟫ ^ 2 else 0
    have hterm : ∀ j : Fin (d + 1), (T u j) ^ 2 = f j.1 := fun j ↦ by
      change (if hj : j.1 < k then
        ⟪(b ⟨j.1, hj⟩ : EuclideanSpace ℝ (Fin (D + 1))), u⟫ else 0) ^ 2 = f j.1
      by_cases hj : j.1 < k <;> simp [f, hj]
    simp_rw [hterm, Fin.sum_univ_eq_sum_range]
    have hsub : ∑ j ∈ Finset.range (d + 1), f j = ∑ j ∈ Finset.range k, f j := by
      refine (Finset.sum_subset (Finset.range_mono hdim) fun j _ hj_not ↦ ?_).symm
      rw [Finset.mem_range] at hj_not
      have hjk : ¬ j < k := hj_not
      exact dite_eq_right_iff.mpr fun h ↦ absurd h hjk
    rw [hsub, ← Fin.sum_univ_eq_sum_range]
    have hmap : ∑ i : Fin k, f i.1 = ∑ i : Fin k, ⟪b i, uS⟫ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [f, i.2]; rfl
    rw [hmap, b.sum_sq_inner_right uS]
    rfl
  let T₀ : S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    { toLinearMap := T.comp S.subtype
      norm_map' := fun u ↦ hnorm_mem u.1 u.2 }
  refine ⟨T, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hsub : (⟨x - y, vsub_mem_vectorSpan ℝ hx hy⟩ : S) = 0 := by
      apply T₀.injective
      rw [map_zero]
      change T (x - y) = 0
      rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (congrArg Subtype.val hsub)
  · intro ν μ
    have hmem : X ν - X μ ∈ S :=
      vsub_mem_vectorSpan ℝ (Set.mem_range_self ν) (Set.mem_range_self μ)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub T (X ν) (X μ)]
    exact T₀.norm_map ⟨X ν - X μ, hmem⟩
  · intro ν μ κ
    have h1 : X ν - X μ ∈ S :=
      vsub_mem_vectorSpan ℝ (Set.mem_range_self ν) (Set.mem_range_self μ)
    have h2 : X κ - X μ ∈ S :=
      vsub_mem_vectorSpan ℝ (Set.mem_range_self κ) (Set.mem_range_self μ)
    have h := T₀.angle_map ⟨X ν - X μ, h1⟩ ⟨X κ - X μ, h2⟩
    change InnerProductGeometry.angle (T (X ν - X μ)) (T (X κ - X μ)) =
      InnerProductGeometry.angle (X ν - X μ) (X κ - X μ) at h
    simpa only [map_sub] using h

end Papers.arxiv_2512_11916
