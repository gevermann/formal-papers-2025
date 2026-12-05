module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Sara-Viola Kuntz, "The
   Influence of the Memory Capacity of Neural DDEs on the Universal Approximation Property",
   arXiv:2505.07244 (v2), https://arxiv.org/abs/2505.07244. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2505_07244.HypersurfaceSeparation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Separation of the Phase Space by Level Sets and Target Bands

Formalization of the second part of Section 5.4 (`\label{sec:levelsets}`: phase-space separation of
$\mathcal{K}_1$, readout separating hypersurfaces $\mathcal{H}_z$, boundary intersection, and
target-band separation) of Christian Kuehn and Sara-Viola Kuntz, *The Influence of the Memory
Capacity of Neural DDEs on the Universal Approximation Property*, `arXiv:2505.07244v2`, proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_07244.affineMap`, `Papers.arxiv_2505_07244.euclidClosedBall`,
  `Papers.arxiv_2505_07244.khypersurface_separation`,
  `Papers.arxiv_2505_07244.khypersurface_counterexample_dim_one`.
- `Papers.arxiv_2505_07244.affineReadoutCoord`,
  `Papers.arxiv_2505_07244.separatingHypersurface`,
  `Papers.arxiv_2505_07244.separatingHalfSpaceLt`,
  `Papers.arxiv_2505_07244.separatingHalfSpaceGt`,
  `Papers.arxiv_2505_07244.separatingHalfSpaceLe`,
  `Papers.arxiv_2505_07244.separatingHalfSpaceGe`,
  `Papers.arxiv_2505_07244.separatingHypersurface_separation`,
  `Papers.arxiv_2505_07244.separatingHypersurface_unbounded`,
  `Papers.arxiv_2505_07244.separatingHypersurface_bounded_dim_one`.
- `Papers.arxiv_2505_07244.exists_frontier_mem_separatingHalfSpaceLe`,
  `Papers.arxiv_2505_07244.targetBandY3`, `Papers.arxiv_2505_07244.targetBandZ3`,
  `Papers.arxiv_2505_07244.targetBandY3Delta`, `Papers.arxiv_2505_07244.targetBandZ3Delta`,
  `Papers.arxiv_2505_07244.delayTailError`,
  `Papers.arxiv_2505_07244.exists_tau3_targetBand_separation`.

## Source correspondence

- `\label{lem:Khypersurface}`: `Papers.arxiv_2505_07244.affineMap`,
  `Papers.arxiv_2505_07244.euclidClosedBall`,
  `Papers.arxiv_2505_07244.khypersurface_separation`,
  `Papers.arxiv_2505_07244.khypersurface_counterexample_dim_one`.
- `\label{eq:lambdai_preimage1}`, `\label{lem:hypersurface}`:
  `Papers.arxiv_2505_07244.affineReadoutCoord`,
  `Papers.arxiv_2505_07244.separatingHypersurface`,
  `Papers.arxiv_2505_07244.separatingHalfSpaceLt`,
  `Papers.arxiv_2505_07244.separatingHalfSpaceGt`,
  `Papers.arxiv_2505_07244.separatingHalfSpaceLe`,
  `Papers.arxiv_2505_07244.separatingHalfSpaceGe`,
  `Papers.arxiv_2505_07244.separatingHypersurface_separation`,
  `Papers.arxiv_2505_07244.separatingHypersurface_unbounded`,
  `Papers.arxiv_2505_07244.separatingHypersurface_bounded_dim_one`.
- `\label{lem:intersectionpoint}`:
  `Papers.arxiv_2505_07244.exists_frontier_mem_separatingHalfSpaceLe`.
- `\label{eq:lambdai_preimage2}`, `\label{lem:distance}`:
  `Papers.arxiv_2505_07244.readoutPreimageIoo`, `Papers.arxiv_2505_07244.targetBandY3`,
  `Papers.arxiv_2505_07244.targetBandZ3`, `Papers.arxiv_2505_07244.targetBandY3Delta`,
  `Papers.arxiv_2505_07244.targetBandZ3Delta`,
  `Papers.arxiv_2505_07244.targetBandY3Delta_eq_minkowski_sum`,
  `Papers.arxiv_2505_07244.delayTailError`,
  `Papers.arxiv_2505_07244.exists_tau3_targetBand_separation`.

## Formalization Notes

- `\label{lem:Khypersurface}` (`paper.tex:1904-1906`): connectedness of $\partial \mathcal{K}_1$
  and $\mathbb{R}^n \setminus \mathcal{K}_1$ requires $n \ge 2$ (`khypersurface_separation`); for
  $n = 1$, $\mathbb{R}^1 \setminus \mathcal{K}_1$ is disconnected
  (`khypersurface_counterexample_dim_one`).
- `\label{lem:hypersurface}` (`paper.tex:1960-1966`): unboundedness of $\mathcal{H}_z$ requires
  $m \ge 2$ (`separatingHypersurface_unbounded`), as in $m = 1$ $\mathcal{H}_z$ is a singleton
  (`separatingHypersurface_bounded_dim_one`); two-component separation of
  $\mathbb{R}^m \setminus \mathcal{H}_z$ into unbounded half-spaces holds for all $m \ge 1$
  (`separatingHypersurface_separation`), as does `\label{lem:intersectionpoint}`
  (`exists_frontier_mem_separatingHalfSpaceLe`).
-/

public section

namespace Papers.arxiv_2505_07244

open Set Filter
open scoped ContDiff Topology

private noncomputable def toEuclid {m : ℕ} : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm

private lemma toEuclid_norm_sq {m : ℕ} (u : Fin m → ℝ) : ‖toEuclid u‖ ^ 2 = dotProduct u u := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [toEuclid, dotProduct, sq]

private lemma dotProduct_self_pos {m : ℕ} {g : Fin m → ℝ} (hg : g ≠ 0) : 0 < dotProduct g g :=
  let ⟨i, hi⟩ := Function.ne_iff.mp hg
  Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (g j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-! ### 3. Phase-Space Separation of $\mathcal{K}_1$ and the $n = 1$ Counterexample -/

section Khypersurface

/-- Affine transformation $\lambda(x) = W x + b$ from $\mathbb{R}^n$ to $\mathbb{R}^m$. -/
def affineMap {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    Fin m → ℝ :=
  W.mulVec x + b

theorem affineMap_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    affineMap W b = fun x ↦ W.mulVec x + b := by unfold affineMap; rfl

@[simp, grind =]
theorem affineMap_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    affineMap W b x = W.mulVec x + b := by unfold affineMap; rfl

/-- Closed Euclidean ball $K_r(v) = \{x \in \mathbb{R}^n \mid \sqrt{\sum_i (x_i - v_i)^2} \le r\}$.
-/
noncomputable def euclidClosedBall {n : ℕ} (v : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  {x | √(∑ i, (x i - v i) ^ 2) ≤ r}

theorem euclidClosedBall_def {n : ℕ} (v : Fin n → ℝ) (r : ℝ) :
    euclidClosedBall v r = {x | √(∑ i, (x i - v i) ^ 2) ≤ r} := by unfold euclidClosedBall; rfl

@[simp, grind =]
theorem mem_euclidClosedBall {n : ℕ} {v x : Fin n → ℝ} {r : ℝ} :
    x ∈ euclidClosedBall v r ↔ √(∑ i, (x i - v i) ^ 2) ≤ r := by unfold euclidClosedBall; rfl

/-- Equivalence between `euclidClosedBall 0 r₀` on `Fin n → ℝ` and `Metric.closedBall 0 r₀` on
`EuclideanSpace ℝ (Fin n)` via `WithLp.toLp 2` and `WithLp.ofLp`. -/
theorem euclidClosedBall_zero_eq {n : ℕ} (r₀ : ℝ) :
    euclidClosedBall (0 : Fin n → ℝ) r₀ =
      (WithLp.toLp 2) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ ∧
    WithLp.ofLp '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ =
      euclidClosedBall (0 : Fin n → ℝ) r₀ := by
  have hpre : euclidClosedBall (0 : Fin n → ℝ) r₀ =
      (WithLp.toLp 2) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
    ext x; simp [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine ⟨hpre, ?_⟩
  rw [hpre]; ext x; exact ⟨fun ⟨y, hy, hx⟩ ↦ hx ▸ hy, fun hx ↦ ⟨WithLp.toLp 2 x, hx, rfl⟩⟩

/-- A square real matrix $W \in \mathbb{R}^{n \times n}$ has full rank $n$ iff $\det W$ is a unit.
-/
theorem matrix_rank_eq_iff_isUnit_det {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    W.rank = n ↔ IsUnit W.det := by
  refine ⟨fun hr ↦ ?_, fun hu ↦ by
    simpa using Matrix.rank_mul_eq_left_of_isUnit_det W (1 : Matrix (Fin n) (Fin n) ℝ) hu⟩
  have htop : LinearMap.range W.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simp [Matrix.rank] at hr; simp [hr])
  choose col hcol using fun j : Fin n ↦ LinearMap.mem_range.mp (htop.symm ▸ Submodule.mem_top
    (x := Pi.single j (1 : ℝ)))
  refine Matrix.isUnit_det_of_right_inverse (B := Matrix.of fun i j ↦ col j i) ?_
  ext i j; by_cases hij : i = j <;>
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, hij] using
      congr_fun (hcol j) i

private lemma contDiff_affineMap {m n : ℕ} (k : WithTop ℕ∞)
    (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : ContDiff ℝ k (affineMap W b) := by
  classical
  refine contDiff_pi.mpr fun i ↦ ?_
  have htot : ContDiff ℝ k (fun x : Fin n → ℝ ↦ (∑ j : Fin n, W i j * x j) + b i) :=
    (ContDiff.sum fun j (_ : j ∈ Finset.univ) ↦
      (contDiff_const (c := W i j)).mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j)).add
      (contDiff_const (c := b i))
  convert htot using 1; ext x; simp [Matrix.mulVec, dotProduct]

private lemma isOrientable_of_global_levelSet {m k : ℕ} (hk : 1 ≤ k) {M U : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hMU : M ⊆ U) {φ : (Fin m → ℝ) → ℝ} (hφ : ContDiffOn ℝ k φ U)
    (hgrad : ∀ y ∈ U, euclideanGrad φ y ≠ 0) {z : ℝ} (hz : {y ∈ U | φ y = z} = M) :
    IsOrientableCkHypersurface k M := by
  have hM_surf : IsCkHypersurface k M := isCkHypersurface_iff.mpr ⟨hk, fun x hx ↦
    ⟨U, hU, hMU hx, φ, hφ, hgrad, z, by rw [hz, inter_eq_self_of_subset_left hMU]⟩⟩
  have hφ1 := hφ.of_le (Nat.one_le_cast.mpr hk)
  have hg_c : ContinuousOn (euclideanGrad φ) U := continuousOn_pi.mpr fun j ↦ by
    simp_rw [euclideanGrad_apply]
    exact (hφ1.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  let v : (Fin m → ℝ) → (Fin m → ℝ) := fun y ↦ ‖euclideanGrad φ y‖⁻¹ • euclideanGrad φ y
  refine isOrientableCkHypersurface_iff.mpr ⟨hM_surf, v,
    ((hg_c.norm.inv₀ fun y hy ↦ norm_ne_zero_iff.mpr (hgrad y hy)).smul hg_c).mono hMU,
    fun x hx ↦ ?_⟩
  have hgx : ‖euclideanGrad φ x‖ ≠ 0 := norm_ne_zero_iff.mpr (hgrad x (hMU hx))
  refine ⟨by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hgx], ?_⟩
  have hn := isNormalToHypersurfaceAt_euclideanGrad hM_surf hx hU (hMU hx)
    (hφ1.differentiableOn one_ne_zero) (by rw [hz, inter_eq_self_of_subset_left hMU])
  exact hn.smul ‖euclideanGrad φ x‖⁻¹

/-- Phase-space separation by $\mathcal{K}_1 = \lambda(\mu(K_{r_0}(0)))$ in dimension $n \ge 2$:
$\partial \mathcal{K}_1$ is a compact connected orientable $C^1$-hypersurface splitting
$\mathbb{R}^n \setminus \partial \mathcal{K}_1$ into bounded open connected
$\mathrm{int}(\mathcal{K}_1) = \mathcal{K}_1 \setminus \partial \mathcal{K}_1$ and unbounded open
connected $\mathbb{R}^n \setminus \mathcal{K}_1$. -/
theorem khypersurface_separation {n : ℕ} (hn : 2 ≤ n) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hBU : euclidClosedBall 0 r₀ ⊆ U)
    {μ μ_inv : (Fin n → ℝ) → (Fin n → ℝ)} (hμ : ContDiffOn ℝ 1 μ U)
    (hμ_open : IsOpen (μ '' U)) (hμ_inv : ContDiffOn ℝ 1 μ_inv (μ '' U))
    (hμ_left : ∀ x ∈ U, μ_inv (μ x) = x)
    {W : Matrix (Fin n) (Fin n) ℝ} (b : Fin n → ℝ) (hW : W.rank = n) :
    let K₁ := affineMap W b '' (μ '' euclidClosedBall 0 r₀)
    IsCompact K₁ ∧ IsCompact (frontier K₁) ∧ IsConnected (frontier K₁) ∧
      IsOrientableCkHypersurface 1 (frontier K₁) ∧
      interior K₁ = K₁ \ frontier K₁ ∧ IsOpen (interior K₁) ∧ IsConnected (interior K₁) ∧
      Bornology.IsBounded (interior K₁) ∧ IsOpen K₁ᶜ ∧ IsConnected K₁ᶜ ∧
      ¬ Bornology.IsBounded K₁ᶜ ∧ Disjoint (interior K₁) K₁ᶜ ∧
      interior K₁ ∪ K₁ᶜ = (frontier K₁)ᶜ := by
  intro K₁; have hu := (matrix_rank_eq_iff_isUnit_det W).mp hW
  let lam := affineMap W b; let lam_inv := affineMap W⁻¹ (-W⁻¹.mulVec b)
  have hlam_left : ∀ x, lam_inv (lam x) = x := fun x ↦ by
    dsimp [lam, lam_inv, affineMap]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    abel
  have hlam_right : ∀ y, lam (lam_inv y) = y := fun y ↦ by
    dsimp [lam, lam_inv, affineMap]
    rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, Matrix.one_mulVec]; abel
  let F := lam ∘ μ; let F_inv := μ_inv ∘ lam_inv; let V₀ := F '' U
  have hF_left : ∀ x ∈ U, F_inv (F x) = x := fun x hx ↦ by simp [F, F_inv, hlam_left, hμ_left x hx]
  have hF_right : ∀ y ∈ V₀, F (F_inv y) = y := by rintro _ ⟨x, hx, rfl⟩; rw [hF_left x hx]
  have hV₀_eq : V₀ = lam_inv ⁻¹' (μ '' U) := by
    ext y; refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, ?_⟩⟩
    · rw [← hy]; change lam_inv (lam (μ x)) ∈ μ '' U; rw [hlam_left]; exact mem_image_of_mem _ hx
    · change lam (μ x) = y; rw [hxy, hlam_right]
  have hV₀_o : IsOpen V₀ := by
    have hp : IsOpen (lam_inv ⁻¹' (μ '' U)) :=
      hμ_open.preimage (contDiff_affineMap ⊤ W⁻¹ (-W⁻¹.mulVec b)).continuous
    rwa [← hV₀_eq] at hp
  have hF_cd : ContDiffOn ℝ 1 F U := (contDiff_affineMap 1 W b).comp_contDiffOn hμ
  have hF_inv_cd : ContDiffOn ℝ 1 F_inv V₀ := hμ_inv.comp
    (contDiff_affineMap 1 W⁻¹ (-W⁻¹.mulVec b)).contDiffOn
    (fun _ hy ↦ by rwa [← mem_preimage, ← hV₀_eq])
  have hF_open : ∀ O ⊆ U, IsOpen O → IsOpen (F '' O) := fun O hOU hO ↦ by
    have heq : F '' O = V₀ ∩ F_inv ⁻¹' O := by
      ext y; exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨⟨x, hOU hx, hy⟩,
        show F_inv y ∈ O by rw [← hy, hF_left x (hOU hx)]; exact hx⟩,
        fun ⟨hyV, hyO⟩ ↦ ⟨F_inv y, hyO, hF_right y hyV⟩⟩
    rw [heq]; exact hF_inv_cd.continuousOn.isOpen_inter_preimage hV₀_o hO
  set B := euclidClosedBall (0 : Fin n → ℝ) r₀
  have hB_eq : B = toEuclid ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
    ext x; simp [B, euclidClosedBall, toEuclid, EuclideanSpace.norm_eq]
  have hpre_img : ∀ S : Set (EuclideanSpace ℝ (Fin n)), toEuclid ⁻¹' S = toEuclid.symm '' S :=
    fun S ↦ by ext x; exact ⟨fun hx ↦ ⟨toEuclid x, hx, toEuclid.symm_apply_apply x⟩,
      fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by simpa using hy⟩
  have hB_c : IsCompact B :=
    (hB_eq.trans (hpre_img _)) ▸ (isCompact_closedBall 0 r₀).image toEuclid.symm.continuous
  have hK₁_eq : K₁ = F '' B := by change affineMap W b '' (μ '' B) = F '' B; rw [image_image]; rfl
  have hK₁_c : IsCompact K₁ := hK₁_eq ▸ hB_c.image_of_continuousOn (hF_cd.continuousOn.mono hBU)
  have hK₁_cl : IsClosed K₁ := hK₁_c.isClosed
  have hn_pos : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨0, toEuclid (Pi.single ⟨0, hn_pos⟩ 1), fun h ↦ by
      have h0 := congr_fun (congr_arg WithLp.ofLp h) ⟨0, hn_pos⟩; simp [toEuclid] at h0⟩⟩
  have hintB : interior B = toEuclid ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
    rw [hB_eq]; change interior (toEuclid.toHomeomorph ⁻¹' _) = _
    rw [← toEuclid.toHomeomorph.preimage_interior, interior_closedBall 0 hr₀.ne']; rfl
  have hfrB : frontier B = toEuclid ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
    rw [hB_eq]; change frontier (toEuclid.toHomeomorph ⁻¹' _) = _
    rw [← toEuclid.toHomeomorph.preimage_frontier, frontier_closedBall 0 hr₀.ne']; rfl
  have hintK₁ : interior K₁ = F '' interior B := by
    refine Subset.antisymm (fun y hy ↦ ?_)
      (interior_maximal (hK₁_eq ▸ image_mono interior_subset)
        (hF_open _ (interior_subset.trans hBU) isOpen_interior))
    rcases (hK₁_eq ▸ interior_subset hy : y ∈ F '' B) with ⟨x, hxB, hy_eq⟩
    refine ⟨x, mem_interior_iff_mem_nhds.mpr ?_, hy_eq⟩
    filter_upwards [hU.mem_nhds (hBU hxB),
      (hF_cd.continuousOn.continuousAt (hU.mem_nhds (hBU hxB))).eventually
        (isOpen_interior.mem_nhds (hy_eq ▸ hy))] with z hzU hzF
    rcases (hK₁_eq ▸ interior_subset hzF : F z ∈ F '' B) with ⟨w, hwB, hw_eq⟩
    exact (by rw [← hF_left z hzU, ← hw_eq, hF_left w (hBU hwB)] : z = w) ▸ hwB
  have hfrK₁ : frontier K₁ = F '' frontier B := by
    rw [hK₁_cl.frontier_eq, hB_c.isClosed.frontier_eq, hintK₁, hK₁_eq]
    ext y; refine ⟨fun ⟨⟨x, hxB, hy_eq⟩, hy_not⟩ ↦
        ⟨x, ⟨hxB, fun hxI ↦ hy_not ⟨x, hxI, hy_eq⟩⟩, hy_eq⟩,
      fun ⟨x, ⟨hxB, hxI⟩, hy_eq⟩ ↦ ⟨⟨x, hxB, hy_eq⟩, fun ⟨w, hwI, hw_eq⟩ ↦ hxI ?_⟩⟩
    exact (by rw [← hF_left x (hBU hxB), hy_eq, ← hw_eq, hF_left w (hBU (interior_subset hwI))] :
      x = w) ▸ hwI
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← toEuclid.toLinearEquiv.rank_eq, ← Module.finrank_eq_rank, Module.finrank_fin_fun]
    exact_mod_cast hn
  have hfr_conn : IsConnected (frontier K₁) :=
    hfrK₁ ▸ ((hfrB.trans (hpre_img _)) ▸ (isConnected_sphere hrank 0 hr₀.le).image _
      toEuclid.symm.continuous.continuousOn).image F
      (hF_cd.continuousOn.mono (hB_c.isClosed.frontier_eq ▸ Set.sdiff_subset.trans hBU))
  have hint_conn : IsConnected (interior K₁) := hintK₁ ▸ ((hintB ▸ hpre_img _ ▸
    ⟨⟨toEuclid.symm 0, ⟨0, Metric.mem_ball_self hr₀, rfl⟩⟩,
      (convex_ball (0 : EuclideanSpace ℝ (Fin n)) r₀).isPreconnected.image _
        toEuclid.symm.continuous.continuousOn⟩ : IsConnected (interior B)).image F
    (hF_cd.continuousOn.mono (interior_subset.trans hBU)))
  have h0U : (0 : Fin n → ℝ) ∈ U := hBU (interior_subset (by simp [hintB, hr₀]))
  let V := V₀ \ {F 0}; have hV_o : IsOpen V := hV₀_o.sdiff isClosed_singleton
  have hfr_sub_V : frontier K₁ ⊆ V := by
    rw [hfrK₁]; rintro _ ⟨x, hxS, rfl⟩
    have hxU : x ∈ U := hBU (hB_c.isClosed.frontier_eq ▸ hxS).1
    refine ⟨⟨x, hxU, rfl⟩, fun h0 ↦ hr₀.ne ?_⟩
    have hx0 : x = 0 := by rw [← hF_left x hxU, mem_singleton_iff.mp h0, hF_left 0 h0U]
    simpa [hfrB, hx0] using hxS
  let sqN : (Fin n → ℝ) → ℝ := fun z ↦ ∑ i, z i * z i
  have hsq_cd : ContDiff ℝ 1 sqN := by
    classical
    exact ContDiff.sum fun i (_ : i ∈ Finset.univ) ↦
      (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i)
  let φ := sqN ∘ F_inv
  have hφ_cd : ContDiffOn ℝ 1 φ V := hsq_cd.comp_contDiffOn (hF_inv_cd.mono Set.sdiff_subset)
  have hφ_grad : ∀ y ∈ V, euclideanGrad φ y ≠ 0 := fun y hyV ↦ by
    set u := F_inv y
    have huU : u ∈ U := by rcases hyV.1 with ⟨x, hxU, rfl⟩; simpa [u, hF_left x hxU] using hxU
    have hu_ne : u ≠ 0 := fun h0 ↦ hyV.2 (by rw [mem_singleton_iff, ← hF_right y hyV.1, ← h0])
    have hφ_at := (hφ_cd.differentiableOn one_ne_zero).differentiableAt (hV_o.mem_nhds hyV)
    have hF_at := (hF_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds huU)
    rw [euclideanGrad_ne_zero_iff hφ_at]; intro hf0
    let ray : ℝ → Fin n → ℝ := fun t ↦ u + t • u
    have hray_d : HasDerivAt ray u 0 := by
      simpa [ray] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add u
    have hev : (φ ∘ F ∘ ray) =ᶠ[𝓝 0] (sqN ∘ ray) := by
      have hU0 : U ∈ 𝓝 (ray 0) := by rw [show ray 0 = u by simp [ray]]; exact hU.mem_nhds huU
      filter_upwards [hray_d.continuousAt.eventually hU0] with t htU
      simp [φ, hF_left _ htU]
    have hd1 : HasDerivAt (φ ∘ F ∘ ray) ((fderiv ℝ φ y) ((fderiv ℝ F u) u)) 0 :=
      (show HasFDerivAt φ (fderiv ℝ φ y) (F (ray 0)) by
        simpa [ray, u, hF_right y hyV.1] using hφ_at.hasFDerivAt).comp_hasDerivAt 0
        ((show HasFDerivAt F (fderiv ℝ F u) (ray 0) by
          simpa [ray] using hF_at.hasFDerivAt).comp_hasDerivAt 0 hray_d)
    have hd2 : HasDerivAt (sqN ∘ ray) (2 * dotProduct u u) 0 := by
      have hform : sqN ∘ ray = fun t ↦ (1 + t) * (1 + t) * dotProduct u u := by
        ext t; simp only [Function.comp_apply, sqN, ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hform]; have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
      exact ((h1.mul h1).mul_const (dotProduct u u)).congr_deriv (by ring)
    have heq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
    rw [hf0, zero_apply] at heq; linarith [dotProduct_self_pos hu_ne]
  have hφ_lvl : {y ∈ V | φ y = r₀ ^ 2} = frontier K₁ := by
    refine Subset.antisymm (fun y ⟨hyV, hφy⟩ ↦ ?_) (fun y hyF ↦ ⟨hfr_sub_V hyF, ?_⟩)
    · rcases hyV.1 with ⟨x, hxU, rfl⟩; rw [hfrK₁]; refine ⟨x, ?_, rfl⟩
      rw [hfrB, mem_preimage, Metric.mem_sphere, dist_zero_right]
      have hsq : ‖toEuclid x‖ ^ 2 = r₀ ^ 2 := by
        rw [toEuclid_norm_sq]; simpa [φ, sqN, dotProduct, hF_left x hxU] using hφy
      nlinarith [norm_nonneg (toEuclid x), hr₀]
    · rcases (hfrK₁ ▸ hyF : y ∈ F '' frontier B) with ⟨x, hxS, rfl⟩
      have hxU : x ∈ U := hBU (hB_c.isClosed.frontier_eq ▸ hxS).1
      rw [hfrB, mem_preimage, Metric.mem_sphere, dist_zero_right] at hxS
      have hsq : dotProduct x x = r₀ ^ 2 := by rw [← toEuclid_norm_sq, hxS]
      simpa [φ, sqN, dotProduct, hF_left x hxU] using hsq
  have hfr_orient := isOrientable_of_global_levelSet le_rfl hV_o hfr_sub_V hφ_cd hφ_grad hφ_lvl
  have hint_diff : interior K₁ = K₁ \ frontier K₁ := by
    rw [hK₁_cl.frontier_eq]; ext y
    exact ⟨fun hy ↦ ⟨interior_subset hy, fun h ↦ h.2 hy⟩,
      fun ⟨hyK, hnot⟩ ↦ by_contra fun hyI ↦ hnot ⟨hyK, hyI⟩⟩
  have hsplit_compl : interior K₁ ∪ K₁ᶜ = (frontier K₁)ᶜ := by
    classical
    rw [hK₁_cl.frontier_eq]; ext y
    exact ⟨fun h ⟨hyK, hyI⟩ ↦ h.elim (fun hI ↦ hyI hI) (fun hc ↦ hc hyK),
      fun h ↦ if hyK : y ∈ K₁ then Or.inl (by_contra fun hyI ↦ h ⟨hyK, hyI⟩) else Or.inr hyK⟩
  have hdisj_int_compl : Disjoint (interior K₁) K₁ᶜ :=
    Set.disjoint_left.mpr fun _ hyI hyc ↦ hyc (interior_subset hyI)
  rcases jordan_brouwer_orientable_hypersurface hfr_conn isClosed_frontier hfr_orient with
    ⟨M₁, M₂, hM₁_o, hM₂_o, hM₁_c, hM₂_c, hM₁₂_d, hM₁₂_u, _, _⟩
  have hK₁c_conn : IsConnected K₁ᶜ := by
    have hmatch : ∀ {A B : Set (Fin n → ℝ)}, IsConnected A → IsConnected B → Disjoint A B →
        A ∪ B = (frontier K₁)ᶜ → interior K₁ ⊆ A → K₁ᶜ = B := fun {A B} hAc _ hABd hABu hIA ↦ by
      have hAI : A ⊆ interior K₁ :=
        (isPreconnected_iff_subset_of_disjoint.mp hAc.isPreconnected (interior K₁) K₁ᶜ
          isOpen_interior hK₁_cl.isOpen_compl
          (fun _ hy ↦ hsplit_compl.symm.subset (hABu.subset (Or.inl hy)))
          (Set.eq_empty_of_subset_empty fun _ ⟨_, h1, h2⟩ ↦
            Set.disjoint_left.mp hdisj_int_compl h1 h2)).resolve_right fun hAKc ↦ by
          rcases hint_conn.nonempty with ⟨z, hz⟩
          exact Set.disjoint_left.mp hdisj_int_compl hz (hAKc (hIA hz))
      have hA_eq := Subset.antisymm hAI hIA; ext y
      exact ⟨fun hyKc ↦ (hABu.symm.subset (hsplit_compl.subset (Or.inr hyKc))).resolve_left
        fun hyA ↦ Set.disjoint_left.mp hdisj_int_compl (hA_eq ▸ hyA) hyKc,
        fun hyB ↦ (hsplit_compl.symm.subset (hABu.subset (Or.inr hyB))).resolve_left
          fun hyI ↦ Set.disjoint_left.mp hABd (hA_eq.symm ▸ hyI) hyB⟩
    rcases isPreconnected_iff_subset_of_disjoint.mp hint_conn.isPreconnected M₁ M₂ hM₁_o hM₂_o
      (fun _ hy ↦ hM₁₂_u.symm.subset (hsplit_compl.subset (Or.inl hy)))
      (Set.eq_empty_of_subset_empty fun _ ⟨_, h1, h2⟩ ↦ Set.disjoint_left.mp hM₁₂_d h1 h2)
      with h1 | h2
    · exact hmatch hM₁_c hM₂_c hM₁₂_d hM₁₂_u h1 ▸ hM₂_c
    · exact hmatch hM₂_c hM₁_c hM₁₂_d.symm (union_comm M₁ M₂ ▸ hM₁₂_u) h2 ▸ hM₁_c
  have hK₁c_unbd : ¬ Bornology.IsBounded K₁ᶜ := fun hbd ↦ by
    rcases Metric.isBounded_iff.mp (hK₁_c.isBounded.union hbd) with ⟨C, hC⟩
    have h0K₁ : F 0 ∈ K₁ := hK₁_eq ▸ ⟨0, interior_subset (by simp [hintB, hr₀]), rfl⟩
    let pt : Fin n → ℝ := fun _ ↦ |F 0 ⟨0, hn_pos⟩| + |C| + 1
    have hle : ‖F 0 - pt‖ ≤ C := by
      rw [← dist_eq_norm]; exact hC (mem_union_left K₁ᶜ h0K₁) (em (pt ∈ K₁))
    have hcoord := (norm_le_pi_norm (F 0 - pt) ⟨0, hn_pos⟩).trans hle
    simp only [Pi.sub_apply, pt, Real.norm_eq_abs] at hcoord
    linarith [abs_nonneg (F 0 ⟨0, hn_pos⟩), le_abs_self (F 0 ⟨0, hn_pos⟩), abs_nonneg C,
      le_abs_self C, neg_abs_le (F 0 ⟨0, hn_pos⟩ - (|F 0 ⟨0, hn_pos⟩| + |C| + 1))]
  exact ⟨hK₁_c, hK₁_c.of_isClosed_subset isClosed_frontier (hK₁_cl.frontier_eq ▸ Set.sdiff_subset),
    hfr_conn, hfr_orient, hint_diff, isOpen_interior, hint_conn,
    hK₁_c.isBounded.subset interior_subset, hK₁_cl.isOpen_compl, hK₁c_conn, hK₁c_unbd,
    hdisj_int_compl, hsplit_compl⟩

/-- In dimension $n = 1$, all hypotheses for $\mathcal{K}_1 = \lambda(\mu(K_{r_0}(0)))$ hold at
$r_0 = 1$, $\mu = \mathrm{id}$, $W = 1$, $b = 0$, yet $\mathbb{R}^1 \setminus \mathcal{K}_1 =
(-\infty, -1) \cup (1, \infty)$ is disconnected. -/
theorem khypersurface_counterexample_dim_one :
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := 0
    let K₁ : Set (Fin 1 → ℝ) := affineMap W b '' ((id : (Fin 1 → ℝ) → (Fin 1 → ℝ)) ''
      euclidClosedBall 0 1)
    W.rank = 1 ∧ IsCompact K₁ ∧ IsCompact (frontier K₁) ∧ ¬ IsConnected K₁ᶜ := by
  intro W b K₁
  have hK₁_eq : K₁ = {x : Fin 1 → ℝ | |x 0| ≤ 1} := by
    ext x; simp [K₁, W, b, affineMap, euclidClosedBall, Real.sqrt_sq_eq_abs]
  have hK₁_c : IsCompact K₁ :=
    (show K₁ = Metric.closedBall (0 : Fin 1 → ℝ) 1 by
      ext x; rw [hK₁_eq, Metric.mem_closedBall, dist_zero_right,
        pi_norm_le_iff_of_nonneg zero_le_one]; simp [Fin.forall_fin_one]) ▸ isCompact_closedBall 0 1
  refine ⟨(matrix_rank_eq_iff_isUnit_det W).mpr (by simp [W]), hK₁_c,
    hK₁_c.of_isClosed_subset isClosed_frontier (hK₁_c.isClosed.frontier_eq ▸ Set.sdiff_subset),
    fun hconn ↦ ?_⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected
    {x : Fin 1 → ℝ | x 0 < -1} {x : Fin 1 → ℝ | 1 < x 0}
    (isOpen_lt (continuous_apply 0) continuous_const)
    (isOpen_lt continuous_const (continuous_apply 0))
    (fun x hx ↦ by
      rw [hK₁_eq, mem_compl_iff, Set.mem_ofPred_eq, not_le, lt_abs] at hx
      rcases hx with h | h
      · exact Or.inr h
      · exact Or.inl (show x 0 < -1 by linarith))
    (Set.eq_empty_of_subset_empty fun _ ⟨_, h1, h2⟩ ↦ by
      change _ < (-1 : ℝ) at h1; change (1 : ℝ) < _ at h2; linarith) with h1 | h2
  · have hm : (fun _ : Fin 1 ↦ (2 : ℝ)) ∈ {x : Fin 1 → ℝ | x 0 < -1} :=
      h1 (by rw [hK₁_eq, mem_compl_iff, Set.mem_ofPred_eq]; norm_num)
    change (2 : ℝ) < -1 at hm; linarith
  · have hm : (fun _ : Fin 1 ↦ (-2 : ℝ)) ∈ {x : Fin 1 → ℝ | 1 < x 0} :=
      h2 (by rw [hK₁_eq, mem_compl_iff, Set.mem_ofPred_eq]; norm_num)
    change (1 : ℝ) < -2 at hm; linarith

end Khypersurface

/-! ### 4. Readout Separating Hypersurfaces $\mathcal{H}_z$ and Half-Spaces -/

section SeparatingHypersurface

/-- $i$-th scalar component $\tilde{\lambda}_i(y) = [\widetilde{W} y]_i + \tilde{b}_i$ of the
output affine readout map. -/
def affineReadoutCoord {q m : ℕ} (Wtilde : Matrix (Fin q) (Fin m) ℝ) (btilde : Fin q → ℝ)
    (i : Fin q) (y : Fin m → ℝ) : ℝ :=
  (Wtilde.mulVec y + btilde) i

theorem affineReadoutCoord_apply {q m : ℕ} (Wtilde : Matrix (Fin q) (Fin m) ℝ)
    (btilde : Fin q → ℝ) (i : Fin q) (y : Fin m → ℝ) :
    affineReadoutCoord Wtilde btilde i y = (Wtilde.mulVec y + btilde) i := by
  unfold affineReadoutCoord; rfl

/-- Separating hypersurface $\mathcal{H}_z = \overline{I}^{-1}(\tilde{\lambda}_i^{-1}(z))$. -/
def separatingHypersurface {q m : ℕ} (Ibar : (Fin m → ℝ) → (Fin m → ℝ))
    (Wtilde : Matrix (Fin q) (Fin m) ℝ) (btilde : Fin q → ℝ) (i : Fin q) (z : ℝ) :
    Set (Fin m → ℝ) :=
  {y | affineReadoutCoord Wtilde btilde i (Ibar y) = z}

@[simp, grind =]
theorem mem_separatingHypersurface {q m : ℕ} {Ibar : (Fin m → ℝ) → (Fin m → ℝ)}
    {Wtilde : Matrix (Fin q) (Fin m) ℝ} {btilde : Fin q → ℝ} {i : Fin q} {z : ℝ}
    {y : Fin m → ℝ} :
    y ∈ separatingHypersurface Ibar Wtilde btilde i z ↔
      affineReadoutCoord Wtilde btilde i (Ibar y) = z := by
  unfold separatingHypersurface; rfl

/-- Lower open separating half-space $\mathcal{H}_z^<$. -/
def separatingHalfSpaceLt {q m : ℕ} (Ibar : (Fin m → ℝ) → (Fin m → ℝ))
    (Wtilde : Matrix (Fin q) (Fin m) ℝ) (btilde : Fin q → ℝ) (i : Fin q) (z : ℝ) :
    Set (Fin m → ℝ) :=
  {y | affineReadoutCoord Wtilde btilde i (Ibar y) < z}

@[simp, grind =]
theorem mem_separatingHalfSpaceLt {q m : ℕ} {Ibar : (Fin m → ℝ) → (Fin m → ℝ)}
    {Wtilde : Matrix (Fin q) (Fin m) ℝ} {btilde : Fin q → ℝ} {i : Fin q} {z : ℝ}
    {y : Fin m → ℝ} :
    y ∈ separatingHalfSpaceLt Ibar Wtilde btilde i z ↔
      affineReadoutCoord Wtilde btilde i (Ibar y) < z := by
  unfold separatingHalfSpaceLt; rfl

/-- Upper open separating half-space $\mathcal{H}_z^>$. -/
def separatingHalfSpaceGt {q m : ℕ} (Ibar : (Fin m → ℝ) → (Fin m → ℝ))
    (Wtilde : Matrix (Fin q) (Fin m) ℝ) (btilde : Fin q → ℝ) (i : Fin q) (z : ℝ) :
    Set (Fin m → ℝ) :=
  {y | z < affineReadoutCoord Wtilde btilde i (Ibar y)}

@[simp, grind =]
theorem mem_separatingHalfSpaceGt {q m : ℕ} {Ibar : (Fin m → ℝ) → (Fin m → ℝ)}
    {Wtilde : Matrix (Fin q) (Fin m) ℝ} {btilde : Fin q → ℝ} {i : Fin q} {z : ℝ}
    {y : Fin m → ℝ} :
    y ∈ separatingHalfSpaceGt Ibar Wtilde btilde i z ↔
      z < affineReadoutCoord Wtilde btilde i (Ibar y) := by
  unfold separatingHalfSpaceGt; rfl

/-- Lower closed separating half-space $\mathcal{H}_z^{\le}$. -/
def separatingHalfSpaceLe {q m : ℕ} (Ibar : (Fin m → ℝ) → (Fin m → ℝ))
    (Wtilde : Matrix (Fin q) (Fin m) ℝ) (btilde : Fin q → ℝ) (i : Fin q) (z : ℝ) :
    Set (Fin m → ℝ) :=
  {y | affineReadoutCoord Wtilde btilde i (Ibar y) ≤ z}

@[simp, grind =]
theorem mem_separatingHalfSpaceLe {q m : ℕ} {Ibar : (Fin m → ℝ) → (Fin m → ℝ)}
    {Wtilde : Matrix (Fin q) (Fin m) ℝ} {btilde : Fin q → ℝ} {i : Fin q} {z : ℝ}
    {y : Fin m → ℝ} :
    y ∈ separatingHalfSpaceLe Ibar Wtilde btilde i z ↔
      affineReadoutCoord Wtilde btilde i (Ibar y) ≤ z := by
  unfold separatingHalfSpaceLe; rfl

/-- Upper closed separating half-space $\mathcal{H}_z^{\ge}$. -/
def separatingHalfSpaceGe {q m : ℕ} (Ibar : (Fin m → ℝ) → (Fin m → ℝ))
    (Wtilde : Matrix (Fin q) (Fin m) ℝ) (btilde : Fin q → ℝ) (i : Fin q) (z : ℝ) :
    Set (Fin m → ℝ) :=
  {y | z ≤ affineReadoutCoord Wtilde btilde i (Ibar y)}

@[simp, grind =]
theorem mem_separatingHalfSpaceGe {q m : ℕ} {Ibar : (Fin m → ℝ) → (Fin m → ℝ)}
    {Wtilde : Matrix (Fin q) (Fin m) ℝ} {btilde : Fin q → ℝ} {i : Fin q} {z : ℝ}
    {y : Fin m → ℝ} :
    y ∈ separatingHalfSpaceGe Ibar Wtilde btilde i z ↔
      z ≤ affineReadoutCoord Wtilde btilde i (Ibar y) := by
  unfold separatingHalfSpaceGe; rfl

private lemma affineReadoutCoord_add {q m : ℕ} (Wtilde : Matrix (Fin q) (Fin m) ℝ)
    (btilde : Fin q → ℝ) (i : Fin q) (y u : Fin m → ℝ) :
    affineReadoutCoord Wtilde btilde i (y + u) =
      affineReadoutCoord Wtilde btilde i y + ∑ j, Wtilde i j * u j := by
  simp [affineReadoutCoord, Matrix.mulVec_add, Matrix.mulVec, dotProduct]; ring

private lemma affineReadoutCoord_single {q m : ℕ} (Wtilde : Matrix (Fin q) (Fin m) ℝ)
    (btilde : Fin q → ℝ) (i : Fin q) (y : Fin m → ℝ) (j : Fin m) (t : ℝ) :
    affineReadoutCoord Wtilde btilde i (y + t • Pi.single j 1) =
      affineReadoutCoord Wtilde btilde i y + t * Wtilde i j := by
  rw [affineReadoutCoord_add]; simp [Pi.single_apply, mul_comm]

private lemma exists_affineReadoutCoord_eq {q m : ℕ} (Wtilde : Matrix (Fin q) (Fin m) ℝ)
    (btilde : Fin q → ℝ) (i : Fin q) {j₀ : Fin m} (hj₀ : Wtilde i j₀ ≠ 0) (c : ℝ) :
    ∃ u : Fin m → ℝ, affineReadoutCoord Wtilde btilde i u = c :=
  ⟨((c - btilde i) / Wtilde i j₀) • Pi.single j₀ 1, by
    have h0 := affineReadoutCoord_single Wtilde btilde i 0 j₀ ((c - btilde i) / Wtilde i j₀)
    rw [zero_add, show affineReadoutCoord Wtilde btilde i 0 = btilde i by
      simp [affineReadoutCoord], div_mul_cancel₀ _ hj₀] at h0; linarith⟩

private lemma exists_small_ray_mem {m : ℕ} {Ibar Ibar_inv : (Fin m → ℝ) → (Fin m → ℝ)}
    (hI_inv : Continuous Ibar_inv) (hleft : Function.LeftInverse Ibar_inv Ibar)
    (y dir : Fin m → ℝ) {S : Set (Fin m → ℝ)} (hS : S ∈ 𝓝 y) :
    ∃ η : ℝ, 0 < η ∧ Ibar_inv (Ibar y + (η / 2) • dir) ∈ S := by
  have h0 : Ibar_inv (Ibar y + (0 : ℝ) • dir) = y := by simp [hleft y]
  have ht : Tendsto (fun t : ℝ ↦ Ibar_inv (Ibar y + t • dir)) (𝓝 0)
      (𝓝 (Ibar_inv (Ibar y + (0 : ℝ) • dir))) := (hI_inv.continuousAt.comp
    (continuousAt_const.add (continuousAt_id.smul continuousAt_const))).tendsto
  rcases Metric.mem_nhds_iff.mp ((h0 ▸ ht) hS) with ⟨η, hη, hsub⟩
  exact ⟨η, hη, hsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]; exact half_lt_self hη)⟩

/-- Separation of $\mathbb{R}^m$ by $\mathcal{H}_z = \overline{I}^{-1}(\tilde{\lambda}_i^{-1}(z))$
for any global $C^k$-diffeomorphism $\overline{I}$ ($k \ge 1$) and nonzero row
$[\widetilde{W}^\top]_i$. -/
theorem separatingHypersurface_separation {q m k : ℕ} (hk : 1 ≤ k)
    {Ibar Ibar_inv : (Fin m → ℝ) → (Fin m → ℝ)}
    (hI : ContDiff ℝ k Ibar) (hI_inv : ContDiff ℝ k Ibar_inv)
    (hleft : Function.LeftInverse Ibar_inv Ibar) (hright : Function.RightInverse Ibar_inv Ibar)
    (Wtilde : Matrix (Fin q) (Fin m) ℝ) (btilde : Fin q → ℝ) (i : Fin q)
    (hW_row : ∃ j : Fin m, Wtilde i j ≠ 0) (z : ℝ) :
    let Hz := separatingHypersurface Ibar Wtilde btilde i z
    let Hlt := separatingHalfSpaceLt Ibar Wtilde btilde i z
    let Hgt := separatingHalfSpaceGt Ibar Wtilde btilde i z
    let Hle := separatingHalfSpaceLe Ibar Wtilde btilde i z
    let Hge := separatingHalfSpaceGe Ibar Wtilde btilde i z
    IsClosed Hz ∧ IsConnected Hz ∧ IsOrientableCkHypersurface k Hz ∧
      IsOpen Hlt ∧ IsOpen Hgt ∧ IsConnected Hlt ∧ IsConnected Hgt ∧
      ¬ Bornology.IsBounded Hlt ∧ ¬ Bornology.IsBounded Hgt ∧
      Disjoint Hlt Hgt ∧ Hlt ∪ Hgt = Hzᶜ ∧ frontier Hlt = Hz ∧ frontier Hgt = Hz ∧
      closure Hlt = Hle ∧ closure Hgt = Hge ∧ Hle = Hlt ∪ Hz ∧ Hge = Hgt ∪ Hz := by
  intro Hz Hlt Hgt Hle Hge; rcases hW_row with ⟨j₀, hj₀⟩
  let L := affineReadoutCoord Wtilde btilde i; let φ := L ∘ Ibar
  have hφ_cd : ContDiff ℝ k φ := ((contDiff_apply ℝ (fun _ : Fin q ↦ ℝ) i).comp
    (contDiff_affineMap ⊤ Wtilde btilde)).of_le le_top |>.comp hI
  have hφ_cont := hφ_cd.continuous
  have hconv_conn : ∀ S : Set ℝ, S.Nonempty → Convex ℝ S → IsConnected (φ ⁻¹' S) :=
    fun S ⟨c, hc⟩ hS ↦ by
      rcases exists_affineReadoutCoord_eq Wtilde btilde i hj₀ c with ⟨u₀, hu₀⟩
      have hpre_conv : Convex ℝ (L ⁻¹' S) := fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ by
        rw [mem_preimage, show L (a • u₁ + b • u₂) = a * L u₁ + b * L u₂ by
          calc L (a • u₁ + b • u₂) = (Wtilde.mulVec (a • u₁ + b • u₂) + (a + b) • btilde) i := by
                rw [hab, one_smul]; rfl
            _ = a * L u₁ + b * L u₂ := by
                simp [L, affineReadoutCoord, Matrix.mulVec_add, Matrix.mulVec_smul]; ring]
        exact hS hu₁ hu₂ ha hb hab
      rw [show φ ⁻¹' S = Ibar_inv '' (L ⁻¹' S) by
        ext y; exact ⟨fun hy ↦ ⟨Ibar y, hy, hleft y⟩,
          fun ⟨u, hu, hy⟩ ↦ by rw [← hy]; simpa [φ, hright u] using hu⟩]
      exact IsConnected.image ⟨⟨u₀, by simp [L, hu₀, hc]⟩, hpre_conv.isPreconnected⟩ _
        hI_inv.continuous.continuousOn
  have hφ_grad : ∀ y : Fin m → ℝ, euclideanGrad φ y ≠ 0 := fun y ↦ by
    have hφ_at := (hφ_cd.of_le (Nat.one_le_cast.mpr hk)).differentiable one_ne_zero y
    have hIi_at := (hI_inv.of_le (Nat.one_le_cast.mpr hk)).differentiable one_ne_zero (Ibar y)
    rw [euclideanGrad_ne_zero_iff hφ_at]; intro hf0
    let ray : ℝ → Fin m → ℝ := fun t ↦ Ibar_inv (Ibar y + t • Pi.single j₀ 1)
    have hray_d : HasDerivAt ray ((fderiv ℝ Ibar_inv (Ibar y)) (Pi.single j₀ 1)) 0 :=
      (show HasFDerivAt Ibar_inv (fderiv ℝ Ibar_inv (Ibar y))
          (Ibar y + (0 : ℝ) • Pi.single j₀ 1) by simpa using hIi_at.hasFDerivAt).comp_hasDerivAt 0
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (Pi.single j₀ (1 : ℝ))).const_add (Ibar y))
    have hd1 := (show HasFDerivAt φ (fderiv ℝ φ y) (ray 0) by
      rw [show ray 0 = y by simp [ray, hleft y]]; exact hφ_at.hasFDerivAt).comp_hasDerivAt 0 hray_d
    have hd2 : HasDerivAt (φ ∘ ray) (Wtilde i j₀) 0 := by
      rw [show φ ∘ ray = fun t ↦ L (Ibar y) + t * Wtilde i j₀ by
        ext t; dsimp [φ, ray, L]; rw [hright, affineReadoutCoord_single]]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Wtilde i j₀)).const_add (L (Ibar y))
    have heq := hd1.unique hd2; rw [hf0, zero_apply] at heq; exact hj₀ heq.symm
  have hunbd : ∀ sgn : ℝ, |sgn| = 1 → ¬ Bornology.IsBounded {y | 0 < sgn * (z - φ y)} :=
    fun sgn hsgn hbd ↦ by
      have hK := (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hbd.closure⟩).image
        hI.continuous |>.isBounded
      rcases Metric.isBounded_iff_subset_closedBall (0 : Fin m → ℝ) |>.mp hK with ⟨R, hR⟩
      rcases exists_affineReadoutCoord_eq Wtilde btilde i hj₀ z with ⟨u₀, hu₀⟩
      set sw : ℝ := if 0 < Wtilde i j₀ then 1 else -1
      have hsw_m : sw * Wtilde i j₀ = |Wtilde i j₀| := by
        dsimp [sw]; split_ifs with hp <;>
          [simp [abs_of_pos hp]; simp [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hj₀)]]
      have hsw_a : |sw| = 1 := by dsimp [sw]; split_ifs <;> norm_num
      set t := -sgn * (|R| + ‖u₀‖ + 1) * sw; let u := u₀ + t • Pi.single j₀ 1
      have hu_in : Ibar_inv u ∈ {y | 0 < sgn * (z - φ y)} := by
        dsimp [φ]; rw [hright u, show L u = z + t * Wtilde i j₀ by
          rw [← hu₀]; exact affineReadoutCoord_single Wtilde btilde i u₀ j₀ t]
        have hs2 : sgn * sgn = 1 := by rw [← abs_mul_abs_self, hsgn, mul_one]
        rw [show sgn * (z - (z + t * Wtilde i j₀)) = (|R| + ‖u₀‖ + 1) * |Wtilde i j₀| by
          calc sgn * (z - (z + t * Wtilde i j₀))
              = (sgn * sgn) * (|R| + ‖u₀‖ + 1) * (sw * Wtilde i j₀) := by dsimp [t]; ring
            _ = (|R| + ‖u₀‖ + 1) * |Wtilde i j₀| := by rw [hs2, hsw_m, one_mul]]
        exact mul_pos (by positivity) (abs_pos.mpr hj₀)
      have hu_ball : ‖u‖ ≤ R := by
        have hm := hR (mem_image_of_mem Ibar (subset_closure hu_in))
        rwa [hright u, Metric.mem_closedBall, dist_zero_right] at hm
      have ht_le : |t| ≤ ‖u‖ + ‖u₀‖ := by
        simpa [u, norm_smul, Pi.norm_single] using norm_sub_le u u₀
      have ht_abs : |t| = |R| + ‖u₀‖ + 1 := by
        dsimp [t]; rw [abs_mul, abs_mul, abs_neg, hsgn, hsw_a, one_mul, mul_one,
          abs_of_pos (by positivity : 0 < |R| + ‖u₀‖ + 1)]
      linarith [le_abs_self R]
  have hHz_cl : ∀ sgn : ℝ, |sgn| = 1 → Hz ⊆ closure {y | 0 < sgn * (φ y - z)} :=
    fun sgn hsgn y hy ↦ Metric.mem_closure_iff.mpr fun δ hδ ↦ by
      let dir := (sgn * Wtilde i j₀) • Pi.single j₀ (1 : ℝ)
      rcases exists_small_ray_mem hI_inv.continuous hleft y dir
        (Metric.ball_mem_nhds y hδ) with ⟨η, hη, hball⟩
      refine ⟨_, ?_, by rwa [Metric.mem_ball, dist_comm] at hball⟩
      dsimp [φ, dir]; rw [hright]
      change 0 < sgn * (affineReadoutCoord Wtilde btilde i
        (Ibar y + (η / 2) • ((sgn * Wtilde i j₀) • Pi.single j₀ 1)) - z)
      rw [smul_smul, affineReadoutCoord_single,
        show affineReadoutCoord Wtilde btilde i (Ibar y) = z from hy, add_sub_cancel_left,
        show sgn * (η / 2 * (sgn * Wtilde i j₀) * Wtilde i j₀) =
          (η / 2) * (sgn * sgn) * (Wtilde i j₀ * Wtilde i j₀) by ring,
        show sgn * sgn = 1 by rw [← abs_mul_abs_self, hsgn, mul_one], mul_one]
      exact mul_pos (half_pos hη) (mul_self_pos.mpr hj₀)
  have hle_eq : Hle = Hlt ∪ Hz := by
    ext y; simp [Hle, Hlt, Hz, separatingHalfSpaceLe, separatingHalfSpaceLt,
      separatingHypersurface, le_iff_lt_or_eq]
  have hge_eq : Hge = Hgt ∪ Hz := by
    ext y; simp [Hge, Hgt, Hz, separatingHalfSpaceGe, separatingHalfSpaceGt,
      separatingHypersurface, le_iff_lt_or_eq, eq_comm]
  have hcl_lt : closure Hlt = Hle := Subset.antisymm
    (closure_minimal (fun _ (h : φ _ < z) ↦ (le_of_lt h : φ _ ≤ z))
      (isClosed_le hφ_cont continuous_const)) (hle_eq ▸ union_subset subset_closure
        ((hHz_cl (-1) (by norm_num)).trans (closure_mono fun _ hy ↦ by
          change L (Ibar _) < z; change 0 < -1 * (L (Ibar _) - z) at hy; linarith)))
  have hcl_gt : closure Hgt = Hge := Subset.antisymm
    (closure_minimal (fun _ (h : z < φ _) ↦ (le_of_lt h : z ≤ φ _))
      (isClosed_le continuous_const hφ_cont)) (hge_eq ▸ union_subset subset_closure
        ((hHz_cl 1 (by norm_num)).trans (closure_mono fun _ hy ↦ by
          change z < L (Ibar _); change 0 < 1 * (L (Ibar _) - z) at hy; linarith)))
  have hHlt_o : IsOpen Hlt := isOpen_lt hφ_cont continuous_const
  have hHgt_o : IsOpen Hgt := isOpen_lt continuous_const hφ_cont
  exact ⟨isClosed_eq hφ_cont continuous_const, hconv_conn {z} ⟨z, rfl⟩ (convex_singleton z),
    isOrientable_of_global_levelSet hk isOpen_univ (subset_univ _) hφ_cd.contDiffOn
      (fun y _ ↦ hφ_grad y) (z := z) (by ext y; simp [Hz, separatingHypersurface, φ, L]),
    hHlt_o, hHgt_o, hconv_conn (Iio z) ⟨z - 1, by simp⟩ (convex_Iio z),
    hconv_conn (Ioi z) ⟨z + 1, by simp⟩ (convex_Ioi z),
    by rw [show Hlt = {y | 0 < (1 : ℝ) * (z - φ y)} by
         ext y; change L (Ibar y) < z ↔ 0 < 1 * (z - L (Ibar y))
         constructor <;> intro <;> linarith]
       exact hunbd 1 (by norm_num),
    by rw [show Hgt = {y | 0 < (-1 : ℝ) * (z - φ y)} by
         ext y; change z < L (Ibar y) ↔ 0 < (-1) * (z - L (Ibar y))
         constructor <;> intro <;> linarith]
       exact hunbd (-1) (by norm_num),
    Set.disjoint_left.mpr fun _ (h1 : φ _ < z) (h2 : z < φ _) ↦ lt_asymm h1 h2,
    by ext y; change L (Ibar y) < z ∨ z < L (Ibar y) ↔ L (Ibar y) ≠ z; exact ne_iff_lt_or_gt.symm,
    by rw [frontier, hcl_lt, hHlt_o.interior_eq, hle_eq]
       ext y; exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_left hn,
         fun (hy : φ y = z) ↦ ⟨Or.inr hy, fun (hlt : φ y < z) ↦ by linarith⟩⟩,
    by rw [frontier, hcl_gt, hHgt_o.interior_eq, hge_eq]
       ext y; exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_left hn,
         fun (hy : φ y = z) ↦ ⟨Or.inr hy, fun (hgt : z < φ y) ↦ by linarith⟩⟩,
    hcl_lt, hcl_gt, hle_eq, hge_eq⟩

/-- In dimension $m \ge 2$, the separating hypersurface $\mathcal{H}_z$ is unbounded. -/
theorem separatingHypersurface_unbounded {q m : ℕ} (hm : 2 ≤ m)
    {Ibar Ibar_inv : (Fin m → ℝ) → (Fin m → ℝ)} (hI : Continuous Ibar)
    (hright : Function.RightInverse Ibar_inv Ibar)
    (Wtilde : Matrix (Fin q) (Fin m) ℝ) (btilde : Fin q → ℝ) (i : Fin q)
    (hW_row : ∃ j : Fin m, Wtilde i j ≠ 0) (z : ℝ) :
    ¬ Bornology.IsBounded (separatingHypersurface Ibar Wtilde btilde i z) := by
  rcases hW_row with ⟨j₀, hj₀⟩
  obtain ⟨j₁, hj₁₀⟩ : ∃ j₁ : Fin m, j₁ ≠ j₀ :=
    if h0 : j₀ = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, fun h ↦ by simp [h0, Fin.ext_iff] at h⟩
    else ⟨⟨0, by omega⟩, Ne.symm h0⟩
  intro hbd
  have hK := (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hbd.closure⟩).image
    hI |>.isBounded
  rcases Metric.isBounded_iff_subset_closedBall (0 : Fin m → ℝ) |>.mp hK with ⟨R, hR⟩
  rcases exists_affineReadoutCoord_eq Wtilde btilde i hj₀ z with ⟨u₀, hu₀⟩
  set t := (|R| + ‖u₀‖ + 1) / |Wtilde i j₀|
  let d : Fin m → ℝ := t • (Wtilde i j₀ • Pi.single j₁ 1 - Wtilde i j₁ • Pi.single j₀ 1)
  have hu_Hz : Ibar_inv (u₀ + d) ∈ separatingHypersurface Ibar Wtilde btilde i z := by
    change affineReadoutCoord Wtilde btilde i (Ibar (Ibar_inv (u₀ + d))) = z
    rw [hright, affineReadoutCoord_add, hu₀]
    have hsum0 : ∑ j : Fin m, Wtilde i j * d j = 0 := by
      simp only [d, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, mul_sub, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hsum0, add_zero]
  have hball : ‖u₀ + d‖ ≤ R := by
    have hm := hR (mem_image_of_mem Ibar (subset_closure hu_Hz))
    rwa [hright, Metric.mem_closedBall, dist_zero_right] at hm
  have hd_norm : |R| + ‖u₀‖ + 1 ≤ ‖d‖ := by
    have hcoord := norm_le_pi_norm d j₁; have hd1 : d j₁ = t * Wtilde i j₀ := by simp [d, hj₁₀]
    rw [hd1, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (by positivity) (abs_pos.mpr hj₀)),
      div_mul_cancel₀ _ (abs_ne_zero.mpr hj₀)] at hcoord; exact hcoord
  have htri : ‖d‖ ≤ ‖u₀ + d‖ + ‖u₀‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (u₀ + d) u₀
  linarith [le_abs_self R]

/-- In dimension $m = 1$, $\mathcal{H}_0 = \{0\}$ is bounded even though the readout row is
nonzero. -/
theorem separatingHypersurface_bounded_dim_one :
    let Wtilde : Matrix (Fin 1) (Fin 1) ℝ := 1
    let btilde : Fin 1 → ℝ := 0
    let Hz := separatingHypersurface id Wtilde btilde 0 0
    (∃ j : Fin 1, Wtilde 0 j ≠ 0) ∧ Hz = {0} ∧ Bornology.IsBounded Hz := by
  have heq : separatingHypersurface id (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 = {0} := by
    ext y; simp only [separatingHypersurface, affineReadoutCoord, id_eq,
      Matrix.one_mulVec, add_zero, Set.mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h ↦ by ext j; fin_cases j; exact h, fun h ↦ by rw [h]; rfl⟩
  exact ⟨⟨0, by simp⟩, heq, heq ▸ Bornology.isBounded_singleton⟩

end SeparatingHypersurface

/-! ### 5. Intersection of $\partial \mathcal{K}_1$ with $\mathcal{H}_z^{\le}$ -/

section IntersectionPoint

/-- For every dimension $m \ge 1$, if $\mathcal{K}_1 \subset \mathbb{R}^m$ is compact,
$\overline{I}$ is a global homeomorphism, the $i$-th row of $\widetilde{W}$ is nonzero, and
$\mathcal{K}_1$ meets $\mathcal{H}_z^<$, then $\partial \mathcal{K}_1$ meets $\mathcal{H}_z^{\le}$.
-/
theorem exists_frontier_mem_separatingHalfSpaceLe {q m : ℕ} {K₁ : Set (Fin m → ℝ)}
    (hK₁ : IsCompact K₁) {Ibar Ibar_inv : (Fin m → ℝ) → (Fin m → ℝ)}
    (hI : Continuous Ibar) (hI_inv : Continuous Ibar_inv)
    (hleft : Function.LeftInverse Ibar_inv Ibar) (hright : Function.RightInverse Ibar_inv Ibar)
    (Wtilde : Matrix (Fin q) (Fin m) ℝ) (btilde : Fin q → ℝ) (i : Fin q)
    (hW_row : ∃ j : Fin m, Wtilde i j ≠ 0) {z : ℝ}
    (hex : ∃ y₁ ∈ K₁, y₁ ∈ separatingHalfSpaceLt Ibar Wtilde btilde i z) :
    ∃ y₁_star ∈ frontier K₁, y₁_star ∈ separatingHalfSpaceLe Ibar Wtilde btilde i z := by
  rcases hW_row with ⟨j₀, hj₀⟩; rcases hex with ⟨y₁, hy₁K, hy₁Lt⟩
  let φ : (Fin m → ℝ) → ℝ := affineReadoutCoord Wtilde btilde i ∘ Ibar
  have hφ_c : Continuous φ :=
    ((continuous_apply i).comp (contDiff_affineMap ⊤ Wtilde btilde).continuous).comp hI
  rcases hK₁.exists_isMinOn ⟨y₁, hy₁K⟩ hφ_c.continuousOn with ⟨y_star, hyK, hmin⟩
  refine ⟨y_star, ?_, (hmin hy₁K).trans (le_of_lt hy₁Lt)⟩
  rw [hK₁.isClosed.frontier_eq]; refine ⟨hyK, fun hy_int ↦ ?_⟩
  let dir := (-Wtilde i j₀) • Pi.single j₀ (1 : ℝ)
  rcases exists_small_ray_mem hI_inv hleft y_star dir (isOpen_interior.mem_nhds hy_int) with
    ⟨η, hη, hmem_int⟩
  have hle := hmin (interior_subset hmem_int)
  dsimp [φ, dir] at hle; rw [hright, smul_smul, affineReadoutCoord_single] at hle
  nlinarith [half_pos hη, mul_self_pos.mpr hj₀]

end IntersectionPoint

/-! ### 6. Target Bands $\mathcal{Y}_{3,\delta}$, $\mathcal{Z}_{3,\delta}$ and Delay Separation -/

section TargetBandSeparation

/-- Open-interval preimage $\tilde{\lambda}_i^{-1}((c, d))$. -/
def readoutPreimageIoo {q m : ℕ} (Wtilde : Matrix (Fin q) (Fin m) ℝ) (btilde : Fin q → ℝ)
    (i : Fin q) (c d : ℝ) : Set (Fin m → ℝ) :=
  {y | affineReadoutCoord Wtilde btilde i y ∈ Ioo c d}

@[simp, grind =]
theorem mem_readoutPreimageIoo {q m : ℕ} {Wtilde : Matrix (Fin q) (Fin m) ℝ}
    {btilde : Fin q → ℝ} {i : Fin q} {c d : ℝ} {y : Fin m → ℝ} :
    y ∈ readoutPreimageIoo Wtilde btilde i c d ↔
      affineReadoutCoord Wtilde btilde i y ∈ Ioo c d := by
  unfold readoutPreimageIoo; rfl

/-- Target readout band $\mathcal{Y}_3 = \tilde{\lambda}_i^{-1}((\Psi_i(p) - \varepsilon,
\Psi_i(p) + \varepsilon))$. -/
def targetBandY3 {q m : ℕ} (Wtilde : Matrix (Fin q) (Fin m) ℝ) (btilde : Fin q → ℝ)
    (i : Fin q) (ψp ε : ℝ) : Set (Fin m → ℝ) :=
  readoutPreimageIoo Wtilde btilde i (ψp - ε) (ψp + ε)

@[simp, grind =]
theorem mem_targetBandY3 {q m : ℕ} {Wtilde : Matrix (Fin q) (Fin m) ℝ}
    {btilde : Fin q → ℝ} {i : Fin q} {ψp ε : ℝ} {y : Fin m → ℝ} :
    y ∈ targetBandY3 Wtilde btilde i ψp ε ↔
      affineReadoutCoord Wtilde btilde i y ∈ Ioo (ψp - ε) (ψp + ε) := by
  unfold targetBandY3 readoutPreimageIoo; rfl

/-- Target readout band $\mathcal{Z}_3 = \tilde{\lambda}_i^{-1}((\Psi_i(p) + r_0^2 - \varepsilon,
\Psi_i(p) + r_0^2 + \varepsilon))$. -/
def targetBandZ3 {q m : ℕ} (Wtilde : Matrix (Fin q) (Fin m) ℝ) (btilde : Fin q → ℝ)
    (i : Fin q) (ψp r₀ ε : ℝ) : Set (Fin m → ℝ) :=
  readoutPreimageIoo Wtilde btilde i (ψp + r₀ ^ 2 - ε) (ψp + r₀ ^ 2 + ε)

@[simp, grind =]
theorem mem_targetBandZ3 {q m : ℕ} {Wtilde : Matrix (Fin q) (Fin m) ℝ}
    {btilde : Fin q → ℝ} {i : Fin q} {ψp r₀ ε : ℝ} {y : Fin m → ℝ} :
    y ∈ targetBandZ3 Wtilde btilde i ψp r₀ ε ↔
      affineReadoutCoord Wtilde btilde i y ∈ Ioo (ψp + r₀ ^ 2 - ε) (ψp + r₀ ^ 2 + ε) := by
  unfold targetBandZ3 readoutPreimageIoo; rfl

/-- Thickened readout band $\mathcal{Y}_{3,\delta}$. -/
def targetBandY3Delta {q m : ℕ} (Wtilde : Matrix (Fin q) (Fin m) ℝ) (btilde : Fin q → ℝ)
    (i : Fin q) (ψp ε δ : ℝ) : Set (Fin m → ℝ) :=
  readoutPreimageIoo Wtilde btilde i (ψp - ε - δ) (ψp + ε + δ)

@[simp, grind =]
theorem mem_targetBandY3Delta {q m : ℕ} {Wtilde : Matrix (Fin q) (Fin m) ℝ}
    {btilde : Fin q → ℝ} {i : Fin q} {ψp ε δ : ℝ} {y : Fin m → ℝ} :
    y ∈ targetBandY3Delta Wtilde btilde i ψp ε δ ↔
      affineReadoutCoord Wtilde btilde i y ∈ Ioo (ψp - ε - δ) (ψp + ε + δ) := by
  unfold targetBandY3Delta readoutPreimageIoo; rfl

/-- Thickened readout band $\mathcal{Z}_{3,\delta}$. -/
def targetBandZ3Delta {q m : ℕ} (Wtilde : Matrix (Fin q) (Fin m) ℝ) (btilde : Fin q → ℝ)
    (i : Fin q) (ψp r₀ ε δ : ℝ) : Set (Fin m → ℝ) :=
  readoutPreimageIoo Wtilde btilde i (ψp + r₀ ^ 2 - ε - δ) (ψp + r₀ ^ 2 + ε + δ)

@[simp, grind =]
theorem mem_targetBandZ3Delta {q m : ℕ} {Wtilde : Matrix (Fin q) (Fin m) ℝ}
    {btilde : Fin q → ℝ} {i : Fin q} {ψp r₀ ε δ : ℝ} {y : Fin m → ℝ} :
    y ∈ targetBandZ3Delta Wtilde btilde i ψp r₀ ε δ ↔
      affineReadoutCoord Wtilde btilde i y ∈ Ioo (ψp + r₀ ^ 2 - ε - δ) (ψp + r₀ ^ 2 + ε + δ) := by
  unfold targetBandZ3Delta readoutPreimageIoo; rfl

/-- Exact Minkowski-sum representation of $\mathcal{Y}_{3,\delta}$ under the $\ell^\infty$ ball of
radius $\delta / \sum_j |\widetilde{W}_{i,j}|$. -/
theorem targetBandY3Delta_eq_minkowski_sum {q m : ℕ} (Wtilde : Matrix (Fin q) (Fin m) ℝ)
    (btilde : Fin q → ℝ) (i : Fin q) (hW_row : ∃ j : Fin m, Wtilde i j ≠ 0)
    (ψp : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let rowNorm := ∑ j : Fin m, |Wtilde i j|
    targetBandY3Delta Wtilde btilde i ψp ε δ =
      {y | ∃ z ∈ targetBandY3 Wtilde btilde i ψp ε,
        ∃ α ∈ Metric.ball (0 : Fin m → ℝ) (δ / rowNorm), z + α = y} := by
  intro rowNorm; rcases hW_row with ⟨j₀, hj₀⟩
  have hrow_pos : 0 < rowNorm :=
    Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨j₀, Finset.mem_univ j₀, abs_pos.mpr hj₀⟩
  ext y; simp only [targetBandY3Delta, targetBandY3, readoutPreimageIoo, Set.mem_ofPred_eq,
    mem_Ioo, Metric.mem_ball, dist_zero_right]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun ⟨z, ⟨hz1, hz2⟩, α, hα, hzy⟩ ↦ ?_⟩
  · set s := affineReadoutCoord Wtilde btilde i y - ψp
    have hs_lt : |s| < ε + δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    by_cases hs_in : |s| < ε
    · exact ⟨y, ⟨by linarith [(abs_lt.mp hs_in).1], by linarith [(abs_lt.mp hs_in).2]⟩,
        0, by simp [div_pos hδ hrow_pos], add_zero y⟩
    · have hs_pos : 0 < |s| := hε.trans_le (not_lt.mp hs_in)
      set a := max (|s| - δ) (0 : ℝ); set b := min |s| ε; set t := (a + b) / 2
      have hab : a < b := max_lt (lt_min (by linarith) (by linarith)) (lt_min hs_pos hε)
      have ht_lo : |s| - δ < t := (le_max_left (|s| - δ) 0).trans_lt (by dsimp [t]; linarith)
      have ht_nn : 0 ≤ t := (le_max_right (|s| - δ) 0).trans (by dsimp [t]; linarith)
      have ht_s : t < |s| := (by dsimp [t]; linarith : t < b).trans_le (min_le_left |s| ε)
      have ht_e : t < ε := (by dsimp [t]; linarith : t < b).trans_le (min_le_right |s| ε)
      let sgnS : ℝ := if 0 ≤ s then 1 else -1
      have hsgnS_m : sgnS * |s| = s := by
        dsimp [sgnS]; split_ifs with hp <;>
          [rw [one_mul, abs_of_nonneg hp]; rw [neg_one_mul, abs_of_neg (not_le.mp hp), neg_neg]]
      have hsgnS_a : |sgnS| = 1 := by dsimp [sgnS]; split_ifs <;> norm_num
      let α : Fin m → ℝ := fun j ↦
        ((|s| - t) / rowNorm) * sgnS * (if 0 ≤ Wtilde i j then 1 else -1)
      have hα_n : ‖α‖ < δ / rowNorm :=
        (pi_norm_le_iff_of_nonneg (div_nonneg (sub_nonneg.mpr ht_s.le) hrow_pos.le)).mpr (fun j ↦ by
          have hw1 : |(if 0 ≤ Wtilde i j then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
          change |α j| ≤ (|s| - t) / rowNorm
          dsimp [α]; rw [abs_mul, abs_mul, hsgnS_a, hw1, mul_one, mul_one,
            abs_of_nonneg (div_nonneg (sub_nonneg.mpr ht_s.le) hrow_pos.le)]) |>.trans_lt
          ((div_lt_div_iff_of_pos_right hrow_pos).mpr (by linarith))
      have hα_sum : ∑ j, Wtilde i j * α j = sgnS * (|s| - t) := by
        have ht : ∀ j : Fin m, Wtilde i j * α j = ((|s| - t) / rowNorm) * sgnS * |Wtilde i j| :=
          fun j ↦ by dsimp [α]; split_ifs with hp <;>
            [rw [abs_of_nonneg hp]; rw [abs_of_neg (not_le.mp hp)]] <;> ring
        simp_rw [ht, ← Finset.mul_sum]; rw [mul_comm (((|s| - t) / rowNorm) * sgnS) rowNorm,
          ← mul_assoc, mul_comm rowNorm _, div_mul_cancel₀ _ hrow_pos.ne', mul_comm _ sgnS]
      refine ⟨y - α, ?_, α, hα_n, sub_add_cancel y α⟩
      have hLz : affineReadoutCoord Wtilde btilde i (y - α) = ψp + sgnS * t := by
        have hadd := affineReadoutCoord_add Wtilde btilde i (y - α) α
        rw [sub_add_cancel, hα_sum] at hadd
        have hs_def : affineReadoutCoord Wtilde btilde i y = ψp + s := by dsimp [s]; ring
        linarith [hsgnS_m]
      rw [hLz]; have hbt : |sgnS * t| < ε := by
        rw [abs_mul, hsgnS_a, one_mul, abs_of_nonneg ht_nn]; exact ht_e
      exact ⟨by linarith [(abs_lt.mp hbt).1], by linarith [(abs_lt.mp hbt).2]⟩
  · subst hzy; rw [affineReadoutCoord_add]
    have hsum_le : |∑ j, Wtilde i j * α j| < δ := calc
      |∑ j, Wtilde i j * α j| ≤ ∑ j, |Wtilde i j * α j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |Wtilde i j| * ‖α‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm α j) (abs_nonneg _)
      _ = rowNorm * ‖α‖ := by rw [← Finset.sum_mul]
      _ < rowNorm * (δ / rowNorm) := mul_lt_mul_of_pos_left hα hrow_pos
      _ = δ := mul_div_cancel₀ δ hrow_pos.ne'
    exact ⟨by linarith [(abs_lt.mp hsum_le).1], by linarith [(abs_lt.mp hsum_le).2]⟩

/-- Exponential delay-tail error $\delta_{3,\tau} = C_2 e^{-T / \tau}$ for $\tau > 0$ (and $0$ at
$\tau \le 0$). -/
noncomputable def delayTailError (C₂ T τ : ℝ) : ℝ :=
  if τ ≤ 0 then 0 else C₂ * Real.exp (-T / τ)

theorem delayTailError_apply (C₂ T τ : ℝ) :
    delayTailError C₂ T τ = if τ ≤ 0 then 0 else C₂ * Real.exp (-T / τ) := by
  unfold delayTailError; rfl

/-- Monotonicity of `delayTailError` on $\tau \ge 0$ when $C_2, T > 0$. -/
theorem delayTailError_mono {C₂ T τ₁ τ₂ : ℝ} (hC₂ : 0 < C₂) (hT : 0 < T)
    (_hτ₁ : 0 ≤ τ₁) (hle : τ₁ ≤ τ₂) :
    delayTailError C₂ T τ₁ ≤ delayTailError C₂ T τ₂ := by
  dsimp [delayTailError]; split_ifs with h1 h2 h2
  · exact le_rfl
  · positivity
  · linarith
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hT.le (not_le.mp h1) hle)) hC₂.le

/-- Positive distance and level-set separation between $\mathcal{Y}_{3,\delta_{3,\tau}}$ and
$\mathcal{Z}_{3,\delta_{3,\tau}}$ for all $\tau \in [0, \tau_3]$ when $0 < 2 \varepsilon < r_0^2$.
-/
theorem exists_tau3_targetBand_separation {q m : ℕ} {ε r₀ T C₂ : ℝ}
    (hε : 0 < ε) (hr₀ : 2 * ε < r₀ ^ 2) (hT : 0 < T) (hC₂ : 0 < C₂) (ψp : ℝ)
    (Ibar : (Fin m → ℝ) → (Fin m → ℝ)) (Wtilde : Matrix (Fin q) (Fin m) ℝ)
    (btilde : Fin q → ℝ) (i : Fin q) (hW_row : ∃ j : Fin m, Wtilde i j ≠ 0) :
    ∃ τ₃ > 0, ∃ δ_star > 0,
      δ_star = r₀ ^ 2 - 2 * ε - 2 * delayTailError C₂ T τ₃ ∧
      (∀ τ ∈ Icc (0 : ℝ) τ₃,
        (targetBandY3Delta Wtilde btilde i ψp ε (delayTailError C₂ T τ)).Nonempty ∧
        (targetBandZ3Delta Wtilde btilde i ψp r₀ ε (delayTailError C₂ T τ)).Nonempty ∧
        targetBandY3Delta Wtilde btilde i ψp ε (delayTailError C₂ T τ) ⊆
          targetBandY3Delta Wtilde btilde i ψp ε (delayTailError C₂ T τ₃) ∧
        targetBandZ3Delta Wtilde btilde i ψp r₀ ε (delayTailError C₂ T τ) ⊆
          targetBandZ3Delta Wtilde btilde i ψp r₀ ε (delayTailError C₂ T τ₃) ∧
        Disjoint (targetBandY3Delta Wtilde btilde i ψp ε (delayTailError C₂ T τ))
          (targetBandZ3Delta Wtilde btilde i ψp r₀ ε (delayTailError C₂ T τ)) ∧
        ∀ y₃ ∈ targetBandY3Delta Wtilde btilde i ψp ε (delayTailError C₂ T τ),
          ∀ z₃ ∈ targetBandZ3Delta Wtilde btilde i ψp r₀ ε (delayTailError C₂ T τ),
            δ_star ≤ |affineReadoutCoord Wtilde btilde i y₃ -
              affineReadoutCoord Wtilde btilde i z₃|) ∧
      ∀ y₂ ∈ separatingHalfSpaceLe Ibar Wtilde btilde i
          (ψp + ε + delayTailError C₂ T τ₃),
        ∀ z₂ ∈ separatingHalfSpaceGe Ibar Wtilde btilde i
            (ψp + r₀ ^ 2 - ε - delayTailError C₂ T τ₃),
          δ_star ≤ |affineReadoutCoord Wtilde btilde i (Ibar y₂) -
            affineReadoutCoord Wtilde btilde i (Ibar z₂)| := by
  rcases hW_row with ⟨j₀, hj₀⟩
  set gap := r₀ ^ 2 - 2 * ε; have hgap : 0 < gap := sub_pos.mpr hr₀
  set η := min (gap / 4) (C₂ / 2); have hη : 0 < η := lt_min (by positivity) (by positivity)
  set τ₃ := T / Real.log (C₂ / η)
  have hlog : 0 < Real.log (C₂ / η) :=
    Real.log_pos ((one_lt_div hη).mpr (by linarith [min_le_right (gap / 4) (C₂ / 2)]))
  have hτ₃_pos : 0 < τ₃ := div_pos hT hlog
  have htail_τ₃ : delayTailError C₂ T τ₃ = η := by
    rw [delayTailError, ite_eq_right_iff.mpr fun h ↦ False.elim (hτ₃_pos.not_ge h),
      show -T / τ₃ = -Real.log (C₂ / η) by dsimp [τ₃]; rw [neg_div, div_div_cancel₀ hT.ne'],
      Real.exp_neg, Real.exp_log (div_pos hC₂ hη), inv_div, mul_div_cancel₀ _ hC₂.ne']
  set δ_cand := gap - 2 * η
  have hδ_cand : 0 < δ_cand := by linarith [min_le_left (gap / 4) (C₂ / 2)]
  refine ⟨τ₃, hτ₃_pos, δ_cand, hδ_cand, by rw [htail_τ₃], fun τ hτ ↦ ?_, fun y₂ hy₂ z₂ hz₂ ↦ ?_⟩
  · have hmono := delayTailError_mono hC₂ hT hτ.1 hτ.2
    have htnn : 0 ≤ delayTailError C₂ T τ :=
      (show delayTailError C₂ T 0 = 0 by simp [delayTailError]) ▸
        delayTailError_mono hC₂ hT le_rfl hτ.1
    rcases exists_affineReadoutCoord_eq Wtilde btilde i hj₀ ψp with ⟨uY, huY⟩
    rcases exists_affineReadoutCoord_eq Wtilde btilde i hj₀ (ψp + r₀ ^ 2) with ⟨uZ, huZ⟩
    have hsubY : targetBandY3Delta Wtilde btilde i ψp ε (delayTailError C₂ T τ) ⊆
        targetBandY3Delta Wtilde btilde i ψp ε (delayTailError C₂ T τ₃) :=
      fun _ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
    have hsubZ : targetBandZ3Delta Wtilde btilde i ψp r₀ ε (delayTailError C₂ T τ) ⊆
        targetBandZ3Delta Wtilde btilde i ψp r₀ ε (delayTailError C₂ T τ₃) :=
      fun _ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
    have hsep : ∀ y₃ ∈ targetBandY3Delta Wtilde btilde i ψp ε (delayTailError C₂ T τ),
        ∀ z₃ ∈ targetBandZ3Delta Wtilde btilde i ψp r₀ ε (delayTailError C₂ T τ),
          δ_cand ≤ |affineReadoutCoord Wtilde btilde i y₃ -
            affineReadoutCoord Wtilde btilde i z₃| := fun y₃ hy₃ z₃ hz₃ ↦ by
      have hy' := hsubY hy₃; have hz' := hsubZ hz₃
      simp only [targetBandY3Delta, targetBandZ3Delta, readoutPreimageIoo, Set.mem_ofPred_eq,
        mem_Ioo] at hy' hz'
      let diff := affineReadoutCoord Wtilde btilde i z₃ - affineReadoutCoord Wtilde btilde i y₃
      exact (by linarith [hy'.2, hz'.1, htail_τ₃] : δ_cand ≤ diff).trans
        (by simpa [diff, abs_sub_comm] using le_abs_self diff)
    have hneY : (targetBandY3Delta Wtilde btilde i ψp ε (delayTailError C₂ T τ)).Nonempty :=
      ⟨uY, by simp only [targetBandY3Delta, readoutPreimageIoo, Set.mem_ofPred_eq, mem_Ioo, huY]
              exact ⟨by linarith, by linarith⟩⟩
    have hneZ : (targetBandZ3Delta Wtilde btilde i ψp r₀ ε (delayTailError C₂ T τ)).Nonempty :=
      ⟨uZ, by simp only [targetBandZ3Delta, readoutPreimageIoo, Set.mem_ofPred_eq, mem_Ioo, huZ]
              exact ⟨by linarith, by linarith⟩⟩
    refine ⟨hneY, hneZ, hsubY, hsubZ, Set.disjoint_left.mpr fun w hwY hwZ ↦ by
      have h0 := hsep w hwY w hwZ; rw [sub_self, abs_zero] at h0; linarith, hsep⟩
  · simp only [separatingHalfSpaceLe, separatingHalfSpaceGe, Set.mem_ofPred_eq] at hy₂ hz₂
    exact (by linarith [htail_τ₃] :
      δ_cand ≤ affineReadoutCoord Wtilde btilde i (Ibar z₂) -
        affineReadoutCoord Wtilde btilde i (Ibar y₂)).trans
      (by simpa [abs_sub_comm] using
        le_abs_self (affineReadoutCoord Wtilde btilde i (Ibar z₂) -
          affineReadoutCoord Wtilde btilde i (Ibar y₂)))

end TargetBandSeparation

end Papers.arxiv_2505_07244
