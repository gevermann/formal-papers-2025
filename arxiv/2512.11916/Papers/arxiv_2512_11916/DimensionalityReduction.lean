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

public import Mathlib.Analysis.Calculus.Conformal.NormedSpace
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2512_11916.Stereographic

import Mathlib.Analysis.Calculus.Conformal.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Conformal

/-!
# Radial-Stereographic Dimensionality Reduction and Tangential Conformality

This module formalizes the radial-stereographic dimensionality reduction algorithm from the
Introduction (Remark 1) and Section 2 of Nicholas J. Daras, *Conformal dimensionality reduction /
increase* (`arXiv:2512.11916v1`), together with its polynomial operation count and tangential
conformality on orthogonal complements.

## Main declarations

* `Papers.arxiv_2512_11916.nonZeroMean_dataset_exists`: finite datasets without zero-mean
  restriction (Remark 1).
* `Papers.arxiv_2512_11916.radialNormalize_mem_sphere`,
  `Papers.arxiv_2512_11916.radialNormalize_smul_of_pos`,
  `Papers.arxiv_2512_11916.angle_radialNormalize`,
  `Papers.arxiv_2512_11916.radialNormalize_eq_northPole_iff`: radial normalization onto
  $\mathcal{S}^m$ and central angle preservation.
* `Papers.arxiv_2512_11916.norm_sub_last_pos`,
  `Papers.arxiv_2512_11916.stereoReduceStep_eq`,
  `Papers.arxiv_2512_11916.stereoReduceStep_stereoInvAmbient`,
  `Papers.arxiv_2512_11916.stereoInvAmbient_of_mem_sphere`,
  `Papers.arxiv_2512_11916.stereoReduce_self`,
  `Papers.arxiv_2512_11916.stereoReduce_succ_left`: single-step and iterated reduction lemmas.
* `Papers.arxiv_2512_11916.reductionOpsCount_eq`,
  `Papers.arxiv_2512_11916.reductionOpsCount_Icc_eq`,
  `Papers.arxiv_2512_11916.reductionOpsCount_le`: closed-form and $O(n D^2)$ operation counts.
* `Papers.arxiv_2512_11916.inner_fderiv_stereoReduceStep_orthogonal`,
  `Papers.arxiv_2512_11916.isConformalMap_fderiv_stereoReduceStep_orthogonal`,
  `Papers.arxiv_2512_11916.angle_fderiv_stereoReduceStep_orthogonal`: tangential conformality and
  angle preservation of `stereoReduceStep m` on $\{x\}^\perp$.
-/

public section

noncomputable section

open Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_11916

/-! ### Datasets and Non-Zero-Mean Generality -/

/-- Datasets need not be centered at the origin: for every dimension $D$, there exists a
$1$-point dataset in $\mathbb{R}^{D+1}$ with nonzero mean. -/
theorem nonZeroMean_dataset_exists (D : ℕ) :
    ∃ X : Dataset 1 D, datasetMean 1 D X ≠ 0 := by
  refine ⟨fun _ ↦ northPole D, ?_⟩
  have hmean : datasetMean 1 D (fun _ ↦ northPole D) = northPole D := by
    simp [datasetMean_def]
  rw [hmean]
  intro hzero
  have hnorm := norm_northPole D
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-! ### Radial Normalization and Stereographic Dimensionality Reduction -/

/-- Every nonzero vector $x \in \mathbb{R}^{m+1}$ is mapped by `radialNormalize m` onto the unit
hypersphere $\mathcal{S}^m$. -/
theorem radialNormalize_mem_sphere (m : ℕ) {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ≠ 0) :
    radialNormalize m x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
  simp [radialNormalize_def, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Radial normalization is invariant under positive scalar dilation. -/
theorem radialNormalize_smul_of_pos (m : ℕ) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    radialNormalize m (c • x) = radialNormalize m x := by
  rw [radialNormalize_def, radialNormalize_def, norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev,
    smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- Radial normalization preserves central angles from the origin between nonzero vectors in
$\mathbb{R}^{m+1}$. -/
theorem angle_radialNormalize (m : ℕ) {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    InnerProductGeometry.angle (radialNormalize m x) (radialNormalize m y) =
      InnerProductGeometry.angle x y := by
  rw [radialNormalize_def, radialNormalize_def,
    InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hx)),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr hy))]

/-- A nonzero vector $x \in \mathbb{R}^{m+1}$ normalizes to `northPole m` if and only if $x$ is
a positive scalar multiple of `northPole m`. -/
theorem radialNormalize_eq_northPole_iff (m : ℕ) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ≠ 0) :
    radialNormalize m x = northPole m ↔ ∃ c : ℝ, 0 < c ∧ x = c • northPole m := by
  constructor
  · intro h
    refine ⟨‖x‖, norm_pos_iff.mpr hx, ?_⟩
    rw [← h, radialNormalize_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  · rintro ⟨c, hc, rfl⟩
    rw [radialNormalize_smul_of_pos m hc, radialNormalize_def, norm_northPole, inv_one, one_smul]

/-- For any nonzero vector $x \in \mathbb{R}^{m+1}$ not lying on the positive North-Pole ray, the
denominator $\|x\| - x_{m+1}$ is strictly positive. -/
theorem norm_sub_last_pos (m : ℕ) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ≠ 0) (hne : radialNormalize m x ≠ northPole m) :
    0 < ‖x‖ - x (Fin.last m) := by
  have hpos1 : 0 < 1 - radialNormalize m x (Fin.last m) :=
    one_sub_last_pos m (radialNormalize_mem_sphere m hx) hne
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hid : ‖x‖ * (1 - radialNormalize m x (Fin.last m)) = ‖x‖ - x (Fin.last m) := by
    rw [radialNormalize_apply, mul_sub, mul_one, ← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]
  rw [← hid]
  exact mul_pos hnorm hpos1

/-- Explicit coordinate formula
$\mathrm{stereoReduceStep}_m(x)_i = x_i / (\|x\| - x_{m+1})$ for nonzero $x \in \mathbb{R}^{m+1}$.
-/
theorem stereoReduceStep_eq (m : ℕ) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ≠ 0) (i : Fin m) :
    stereoReduceStep m x i = x (Fin.castSucc i) / (‖x‖ - x (Fin.last m)) := by
  rw [stereoReduceStep_def, stereoProjAmbient_apply, radialNormalize_apply, radialNormalize_apply]
  have hinv : ‖x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hx)
  have hden : 1 - ‖x‖⁻¹ * x (Fin.last m) = ‖x‖⁻¹ * (‖x‖ - x (Fin.last m)) := by
    rw [mul_sub, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  rw [hden, mul_div_mul_left _ _ hinv]

/-- Single-step radial-stereographic reduction is a left inverse to `stereoInvAmbient m`. -/
theorem stereoReduceStep_stereoInvAmbient (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    stereoReduceStep m (stereoInvAmbient m x) = x := by
  have hnorm : ‖stereoInvAmbient m x‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (stereoInvAmbient_mem_sphere m x)
  rw [stereoReduceStep_def, radialNormalize_def, hnorm, inv_one, one_smul,
    stereoProjAmbient_stereoInvAmbient]

/-- On the unit hypersphere $\mathcal{S}^{D-1} \subset \mathbb{R}^D$, `stereoInvAmbient D`
coincides with the equatorial embedding `equatorialEmbed D`. -/
theorem stereoInvAmbient_of_mem_sphere (D : ℕ) {z : EuclideanSpace ℝ (Fin D)} (hz : ‖z‖ = 1) :
    stereoInvAmbient D z = equatorialEmbed D z := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [hz]
  · intro j
    simp [hz]
    ring

/-- Iterated stereographic reduction from dimension $d + 1$ to itself is the identity map. -/
@[simp]
theorem stereoReduce_self (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    stereoReduce d d x = x := by
  cases d with
  | zero =>
    change (if h : (0 : ℕ) = 0 then _ else 0) = x
    split_ifs <;> first | contradiction | (ext i; rfl)
  | succ D' =>
    change (if h : D' + 1 = D' + 1 then _ else _) = x
    split_ifs <;> first | contradiction | (ext i; rfl)

/-- Recursion relation peeling off the first radial-stereographic step of `stereoReduce` when
$d \le D$. -/
theorem stereoReduce_succ_left (D d : ℕ) (hd : d ≤ D)
    (x : EuclideanSpace ℝ (Fin (D + 2))) :
    stereoReduce (D + 1) d x = stereoReduce D d (stereoReduceStep (D + 1) x) := by
  change (if h : d = D + 1 then _ else if d ≤ D then _ else _) = _
  split_ifs <;> first | omega | rfl

/-! ### Operation Complexity of Iterated Stereographic Reduction -/

private theorem sum_range_ops_int (D m : ℕ) (hm : m ≤ D) :
    ((∑ k ∈ Finset.range m, (4 * (D - k) + 5) : ℕ) : ℤ) =
      (m : ℤ) * (4 * (D : ℤ) + 7 - 2 * (m : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ D := Nat.le_of_succ_le hm
    rw [Finset.sum_range_succ, Nat.cast_add, ih hm', Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub hm']
    push_cast
    ring

/-- Closed-form polynomial expression $n (D - d)(2 D + 2 d + 7)$ for `reductionOpsCount n D d`
whenever $d \le D$. -/
theorem reductionOpsCount_eq (n D d : ℕ) (hd : d ≤ D) :
    reductionOpsCount n D d = n * ((D - d) * (2 * D + 2 * d + 7)) := by
  rw [reductionOpsCount_def]
  congr 1
  have hint : ((∑ k ∈ Finset.range (D - d), (4 * (D - k) + 5) : ℕ) : ℤ) =
      ((D - d : ℕ) : ℤ) * (2 * (D : ℤ) + 2 * (d : ℤ) + 7) := by
    rw [sum_range_ops_int D (D - d) (Nat.sub_le D d), Nat.cast_sub hd]
    ring
  exact_mod_cast hint

/-- Inclusive index-sum identity
$n \sum_{m=d+1}^{D} (4m + 5) = \mathrm{reductionOpsCount}(n, D, d)$ for $d \le D$. -/
theorem reductionOpsCount_Icc_eq (n D d : ℕ) (hd : d ≤ D) :
    n * ∑ m ∈ Finset.Icc (d + 1) D, (4 * m + 5) = reductionOpsCount n D d := by
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, reductionOpsCount_eq n D d hd]
  induction D, hd using Nat.le_induction with
  | base => simp
  | succ D' hd' ih =>
    rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih]
    have hsub : D' + 1 - d = (D' - d) + 1 := by omega
    rw [hsub]
    zify [hd']
    ring

/-- Upper bound `reductionOpsCount n D d ≤ 9 * n * (D + 1) ^ 2`, establishing $O(n D^2)$
polynomial operation complexity. -/
theorem reductionOpsCount_le (n D d : ℕ) :
    reductionOpsCount n D d ≤ 9 * n * (D + 1) ^ 2 := by
  by_cases hd : d ≤ D
  · rw [reductionOpsCount_eq n D d hd]
    have h1 : D - d ≤ D + 1 := Nat.le_trans (Nat.sub_le D d) (Nat.le_succ D)
    have h2 : 2 * D + 2 * d + 7 ≤ 9 * (D + 1) := by omega
    calc
      n * ((D - d) * (2 * D + 2 * d + 7))
          ≤ n * ((D + 1) * (9 * (D + 1))) := Nat.mul_le_mul_left n (Nat.mul_le_mul h1 h2)
      _ = 9 * n * (D + 1) ^ 2 := by ring
  · have hzero : D - d = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hd)
    simp [reductionOpsCount_def, hzero]

/-! ### Tangential Conformality of the Radial-Stereographic Step -/

private theorem fderiv_stereoReduceStep_apply (m : ℕ)
    {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ≠ 0) (hne : radialNormalize m x ≠ northPole m)
    (w : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    fderiv ℝ (stereoReduceStep m) x w i =
      (w (Fin.castSucc i) * (‖x‖ - x (Fin.last m)) -
        x (Fin.castSucc i) * ((1 / (2 * ‖x‖)) * (2 * ⟪x, w⟫) - w (Fin.last m))) /
        (‖x‖ - x (Fin.last m)) ^ 2 := by
  let g : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m) :=
    fun y ↦ WithLp.toLp 2 (fun j : Fin m ↦ y (Fin.castSucc j) / (‖y‖ - y (Fin.last m)))
  have hU : {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < ‖y‖ - y (Fin.last m)} ∈ nhds x :=
    (isOpen_Ioi.preimage (continuous_norm.sub
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Fin.last m)))).mem_nhds
      (norm_sub_last_pos m hx hne)
  have hfg : stereoReduceStep m =ᶠ[nhds x] g := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hU, fun y hy ↦ ?_⟩
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy
    ext j; exact stereoReduceStep_eq m hy0 j
  have hproj : ∀ j : Fin (m + 1),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ y j)
        (PiLp.proj 2 (fun _ : Fin (m + 1) ↦ ℝ) j) x :=
    fun j ↦ PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin (m + 1) ↦ ℝ) 2 x j
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖y‖)
      ((1 / (2 * ‖x‖)) • (2 • innerSL ℝ x)) x := by
    have hs := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
    simp_rw [Real.sqrt_sq (norm_nonneg _)] at hs
    exact hs
  have hs_ne : ‖x‖ - x (Fin.last m) ≠ 0 := (norm_sub_last_pos m hx hne).ne'
  have hinv := (hasDerivAt_inv hs_ne).comp_hasFDerivAt x (hnorm.sub (hproj (Fin.last m)))
  have hg : HasFDerivAt g _ x :=
    (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) (E := fun _ : Fin m ↦ ℝ) 2 _).comp x
      (hasFDerivAt_pi.mpr fun j ↦
        ((hproj (Fin.castSucc j)).mul hinv).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm))
  rw [(hg.congr_of_eventuallyEq hfg).fderiv]
  simp [innerSL_apply_apply, smul_eq_mul]
  field_simp
  ring

/-- On the orthogonal complement $\{x\}^\perp$ of a nonzero vector $x \in \mathbb{R}^{m+1}$ not
on the positive North-Pole ray, the Fréchet derivative of `stereoReduceStep m` scales inner
products conformally by $(\|x\| - x_{m+1})^{-2}$. -/
theorem inner_fderiv_stereoReduceStep_orthogonal (m : ℕ)
    {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ≠ 0) (hne : radialNormalize m x ≠ northPole m)
    {u v : EuclideanSpace ℝ (Fin (m + 1))}
    (hu : ⟪x, u⟫ = 0) (hv : ⟪x, v⟫ = 0) :
    ⟪fderiv ℝ (stereoReduceStep m) x u, fderiv ℝ (stereoReduceStep m) x v⟫ =
      (1 / (‖x‖ - x (Fin.last m)) ^ 2) * ⟪u, v⟫ := by
  set s : ℝ := ‖x‖ - x (Fin.last m)
  have hs_ne : s ≠ 0 := (norm_sub_last_pos m hx hne).ne'
  have hstep : ∀ w : EuclideanSpace ℝ (Fin (m + 1)), ⟪x, w⟫ = 0 → ∀ i : Fin m,
      fderiv ℝ (stereoReduceStep m) x w i =
        (w (Fin.castSucc i) * s + x (Fin.castSucc i) * w (Fin.last m)) / s ^ 2 := by
    intro w hw i
    rw [fderiv_stereoReduceStep_apply m hx hne w i, hw]
    ring
  rw [PiLp.inner_apply]
  simp_rw [hstep u hu, hstep v hv, RCLike.inner_apply, conj_trivial]
  have hsplit : ∀ w : EuclideanSpace ℝ (Fin (m + 1)), ⟪x, w⟫ = 0 →
      ∑ i : Fin m, x (Fin.castSucc i) * w (Fin.castSucc i) =
        -(x (Fin.last m) * w (Fin.last m)) := by
    intro w hw
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc] at hw
    simp only [RCLike.inner_apply, conj_trivial, mul_comm (w _)] at hw
    linarith
  have hx_sq : ∑ i : Fin m, x (Fin.castSucc i) ^ 2 = ‖x‖ ^ 2 - x (Fin.last m) ^ 2 := by
    have hsq := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_castSucc] at hsq
    linarith
  have huv_split : ⟪u, v⟫ =
      (∑ i : Fin m, u (Fin.castSucc i) * v (Fin.castSucc i)) +
        u (Fin.last m) * v (Fin.last m) := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm (v _)]
  have hnum :
      ∑ i : Fin m,
        ((v (Fin.castSucc i) * s + x (Fin.castSucc i) * v (Fin.last m)) / s ^ 2) *
          ((u (Fin.castSucc i) * s + x (Fin.castSucc i) * u (Fin.last m)) / s ^ 2) =
        (∑ i : Fin m,
          (s ^ 2 * (u (Fin.castSucc i) * v (Fin.castSucc i)) +
            s * u (Fin.last m) * (x (Fin.castSucc i) * v (Fin.castSucc i)) +
            s * v (Fin.last m) * (x (Fin.castSucc i) * u (Fin.castSucc i)) +
            u (Fin.last m) * v (Fin.last m) * x (Fin.castSucc i) ^ 2)) / s ^ 4 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp
    ring
  rw [hnum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    hsplit v hv, hsplit u hu, hx_sq, huv_split]
  have hs_sq : ‖x‖ ^ 2 - x (Fin.last m) ^ 2 = s ^ 2 + 2 * s * x (Fin.last m) := by
    dsimp only [s]; ring
  rw [hs_sq]
  field_simp
  ring

/-- The restriction of `fderiv ℝ (stereoReduceStep m) x` to the orthogonal complement `(ℝ ∙ x)ᗮ`
is a conformal linear map whenever $x \neq 0$ does not lie on the positive North-Pole ray. -/
theorem isConformalMap_fderiv_stereoReduceStep_orthogonal (m : ℕ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ≠ 0)
    (hne : radialNormalize m x ≠ northPole m) :
    IsConformalMap ((fderiv ℝ (stereoReduceStep m) x).comp (ℝ ∙ x)ᗮ.subtypeL) := by
  have hpos : 0 < 1 / (‖x‖ - x (Fin.last m)) ^ 2 :=
    one_div_pos.mpr (sq_pos_of_pos (norm_sub_last_pos m hx hne))
  rw [isConformalMap_iff]
  refine ⟨1 / (‖x‖ - x (Fin.last m)) ^ 2, hpos, fun u v ↦ ?_⟩
  simpa [Submodule.coe_inner] using inner_fderiv_stereoReduceStep_orthogonal m hx hne
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2)
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2)

/-- The differential of `stereoReduceStep m` at any nonzero vector $x$ off the positive
North-Pole ray preserves Euclidean angles between vectors orthogonal to $x$. -/
theorem angle_fderiv_stereoReduceStep_orthogonal (m : ℕ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ≠ 0)
    (hne : radialNormalize m x ≠ northPole m)
    {u v : EuclideanSpace ℝ (Fin (m + 1))} (hu : ⟪x, u⟫ = 0) (hv : ⟪x, v⟫ = 0) :
    InnerProductGeometry.angle (fderiv ℝ (stereoReduceStep m) x u)
        (fderiv ℝ (stereoReduceStep m) x v) =
      InnerProductGeometry.angle u v := by
  let u' : (ℝ ∙ x)ᗮ := ⟨u, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hu⟩
  let v' : (ℝ ∙ x)ᗮ := ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv⟩
  have h := InnerProductGeometry.IsConformalMap.preserves_angle
    (isConformalMap_fderiv_stereoReduceStep_orthogonal m hx hne) u' v'
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at h
  rw [h, ← (ℝ ∙ x)ᗮ.subtypeₗᵢ.angle_map u' v']
  rfl

end Papers.arxiv_2512_11916
