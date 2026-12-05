module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Wenyi Su, Anastasios
   Kyrillidis, "Provable Model-Parallel Distributed Principal Component Analysis with Parallel
   Deflation", arXiv:2502.17615 (v1), https://arxiv.org/abs/2502.17615. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PaperLib.NumericalAnalysis.LinearAlgebra.GapBound
public import Papers.arxiv_2502_17615.Algorithms
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Davis-Kahan Perturbation Bounds for Deflated Covariance Matrices

Spectral perturbation bounds for symmetric and deflated positive semidefinite matrices under
standard Lean axioms: Davis-Kahan $\sin\Theta$ bounds, Courant-Fischer deflated eigenvalue lower
bounds, homogeneous and unit-vector quadratic Rayleigh perturbation bounds with hemisphere
alignment, and counterexamples for largest-magnitude or unoriented local solvers.

## Main declarations

* `Papers.arxiv_2502_17615.sin_angle_eigenvector_le`, `sin_angle_top_eigenvector_le`: additive
  symmetric $\sin\Theta$ bounds.
* `Papers.arxiv_2502_17615.lamStar_le_rayleighForm_deflated`,
  `lamStar_le_deflated_leading_eigenvalue`: Courant-Fischer deflated eigenvalue lower bounds.
* `Papers.arxiv_2502_17615.norm_deflated_top_eigenvector_sub_le`,
  `norm_deflated_top_eigenvector_sub_le_of_top_eq_one`,
  `norm_deflated_eigenvector_sub_le_of_unit`: deflated eigenvector perturbation bounds and
  acute-angle hemisphere alignment.
* `Papers.arxiv_2502_17615.largest_abs_eigenvalue_deflation_counterexample`,
  `unaligned_sign_top1_counterexample`: counterexamples for unoriented solvers.

## Source correspondence

* Section 4 and Appendix B (`main.tex`, lines 306–312, 472–478,
  506–518, 649–693, `arXiv:2502.17615v1`): `\label{asump:conv_top1}`,
  `\label{eq:davis-kahan-app-result}`.

## Formalization Notes

* In `\label{asump:conv_top1}` (`main.tex:308`) and `\label{lem:davis-kahan-app}`
  (`main.tex:506–518`, `arXiv:2502.17615v1`), an inexactly deflated matrix can acquire a negative
  eigenvalue dominating all positive eigenvalues in magnitude with eigenvector orthogonal to
  $\mathbf{u}_k^\star$ (`largest_abs_eigenvalue_deflation_counterexample`), and an unoriented
  contractive solver can stay at distance $2$ from $+\mathbf{u}_1^\star$
  (`unaligned_sign_top1_counterexample`). Also, `main.tex:667–686` uses $\lambda_1^\star = 1$;
  our Rayleigh proof holds homogeneously for `IsLeadingUnitEigenvector`.
-/

public section

open scoped InnerProductSpace BigOperators Matrix

namespace Papers.arxiv_2502_17615

private theorem norm_residual_add_le {d : ℕ} {MStar H : Matrix (Fin d) (Fin d) ℝ}
    {aStar : EuclideanSpace ℝ (Fin d)} (haStar : ‖aStar‖ = 1) {σStar : ℝ}
    (hEigen : Matrix.toEuclideanLin MStar aStar = σStar • aStar) :
    ‖Matrix.toEuclideanLin (MStar + H) aStar - σStar • aStar‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) H‖ := by
  rw [map_add, LinearMap.add_apply, hEigen, add_sub_cancel_left, ← Matrix.toEuclideanCLM_apply]
  simpa [haStar] using (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) H).le_opNorm aStar

/-- Additive symmetric Davis-Kahan $\sin\Theta$ bound for a unit eigenvector `aStar` of `MStar`
with eigenvalue `σStar` and positive eigengap `0 < hM.eigengap σStar i`. -/
theorem sin_angle_eigenvector_le {d : ℕ} [Nontrivial (Fin d)]
    {MStar H : Matrix (Fin d) (Fin d) ℝ} (hM : (MStar + H).IsHermitian)
    {aStar : EuclideanSpace ℝ (Fin d)} (haStar : ‖aStar‖ = 1) {σStar : ℝ}
    (hEigen : Matrix.toEuclideanLin MStar aStar = σStar • aStar)
    (i : Fin d) (hGap : 0 < hM.eigengap σStar i) :
    Real.sin (InnerProductGeometry.angle aStar (hM.eigenvectorBasis i)) ≤
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) H‖ / hM.eigengap σStar i :=
  (hM.sin_angle_le_norm_residual_div_eigengap haStar σStar i hGap).trans
    (div_le_div_of_nonneg_right (norm_residual_add_le haStar hEigen) hGap.le)

/-- Top-eigenvector specialization of the Davis-Kahan $\sin\Theta$ bound for
`orderedEigenvectorBasis hM` under positive separation `δ` from non-leading eigenvalues. -/
theorem sin_angle_top_eigenvector_le {d : ℕ} (hd : 0 < d)
    {MStar H : Matrix (Fin d) (Fin d) ℝ} (hM : (MStar + H).IsHermitian)
    {aStar : EuclideanSpace ℝ (Fin d)} (haStar : ‖aStar‖ = 1) {σStar δ : ℝ}
    (hEigen : Matrix.toEuclideanLin MStar aStar = σStar • aStar) (hδ_pos : 0 < δ)
    (hδ : ∀ j : Fin d, j ≠ ⟨0, hd⟩ → δ ≤ |σStar - orderedEigenvalue hM j|) :
    Real.sin (InnerProductGeometry.angle aStar (orderedEigenvectorBasis hM ⟨0, hd⟩)) ≤
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) H‖ / δ := by
  rw [Submodule.sin_innerProductGeometry_angle_eq_sin_vecAngle
    (fun h0 ↦ by simp [h0] at haStar) ((orderedEigenvectorBasis hM).orthonormal.ne_zero ⟨0, hd⟩)]
  exact (Matrix.sin_vecAngle_le_norm_sub_smul_div_of_orthonormal (MStar + H)
    (orderedEigenvectorBasis hM) (orderedEigenvalue hM)
    (toEuclideanLin_orderedEigenvectorBasis hM) haStar ⟨0, hd⟩ σStar δ hδ_pos hδ).trans
    (div_le_div_of_nonneg_right (norm_residual_add_le haStar hEigen) hδ_pos.le)

private theorem sum_inner_sq_eq_one {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) : ∑ j : Fin d, ⟪b j, x⟫_ℝ ^ 2 = 1 := by
  simpa only [Real.norm_eq_abs, sq_abs, hx, one_pow] using b.sum_sq_norm_inner_right x

private theorem rayleighForm_eq_of_eig {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (hu : ‖u‖ = 1)
    (hμ : Matrix.toEuclideanLin M u = μ • u) : rayleighForm M u = μ := by
  rw [rayleighForm_def, hμ, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]; ring

private theorem rayleighForm_sub_sum_deflationTerm {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (k : Fin K) (v : Fin K → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    rayleighForm (S - ∑ k' ∈ Finset.univ.filter (· < k), deflationTerm S (v k')) x =
      rayleighForm S x -
        ∑ k' ∈ Finset.univ.filter (· < k), rayleighForm S (v k') * ⟪v k', x⟫_ℝ ^ 2 := by
  rw [rayleighForm_def, map_sub, LinearMap.sub_apply, inner_sub_right, ← rayleighForm_def,
    map_sum, LinearMap.coe_sum, Finset.sum_apply, inner_sum]
  congr 1; refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [toEuclideanLin_deflationTerm_apply, real_inner_smul_right, real_inner_comm x (v k')]; ring

/-- Courant-Fischer Rayleigh lower bound: for any `k : Fin K`, deflation vectors `v`, and leading
unit eigenvector `u` of the deflated matrix, the Rayleigh quotient of `u` is at least
`lamStar (Fin.castLE hKd k)`. -/
theorem lamStar_le_rayleighForm_deflated {d K : ℕ} (hKd : K ≤ d) {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hAnti : Antitone lamStar)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (k : Fin K) (v : Fin K → EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)}
    (hu : IsLeadingUnitEigenvector
      (S - ∑ k' ∈ Finset.univ.filter (· < k), deflationTerm S (v k')) u) :
    lamStar (Fin.castLE hKd k) ≤
      rayleighForm (S - ∑ k' ∈ Finset.univ.filter (· < k), deflationTerm S (v k')) u := by
  let g : Fin (k.1 + 1) → Fin d := fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_trans k.2 hKd)⟩
  have hg : Function.Injective g := fun _ _ h ↦ Fin.ext (by simpa [g] using congrArg Fin.val h)
  let W := Submodule.span ℝ (Set.range (uStar ∘ g))
  have hdimW : Module.finrank ℝ W = k.1 + 1 := by
    rw [finrank_span_eq_card (uStar.orthonormal.linearIndependent.comp g hg), Fintype.card_fin]
  let L : W →ₗ[ℝ] (Fin k.1 → ℝ) :=
    { toFun := fun w i ↦ ⟪v ⟨i.1, Nat.lt_trans i.2 k.2⟩, w.1⟫_ℝ
      map_add' := fun x y ↦ by ext i; simp [inner_add_right]
      map_smul' := fun c x ↦ by ext i; simp [real_inner_smul_right] }
  have hker : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hle := Submodule.finrank_le (LinearMap.range L)
    rw [Module.finrank_fin_fun] at hle; omega
  have hex : ∃ w : W, w ∈ LinearMap.ker L ∧ w ≠ 0 := by
    by_contra! h0; have hb : LinearMap.ker L = ⊥ := eq_bot_iff.mpr fun w hw ↦ by simp [h0 w hw]
    rw [hb, finrank_bot] at hker; omega
  rcases hex with ⟨w, hw_ker, hw_ne⟩; let w₀ : EuclideanSpace ℝ (Fin d) := normalizeVec w.1
  have hw₀_norm : ‖w₀‖ = 1 := norm_normalizeVec fun h0 ↦ hw_ne (Subtype.ext h0)
  have hw₀_mem : w₀ ∈ W := by
    change normalizeVec w.1 ∈ W; rw [normalizeVec_def]; exact W.smul_mem _ w.2
  have hw₀_v : ∀ k' : Fin K, k' < k → ⟪v k', w₀⟫_ℝ = 0 := fun k' hk' ↦ by
    have hk'0 : ⟪v k', w.1⟫_ℝ = 0 := by
      simpa [L] using congr_fun (LinearMap.mem_ker.mp hw_ker) ⟨k'.1, hk'⟩
    change ⟪v k', normalizeVec w.1⟫_ℝ = 0
    rw [normalizeVec_def, real_inner_smul_right, hk'0, mul_zero]
  have hw₀_tail : ∀ j : Fin d, k.1 + 1 ≤ j.1 → ⟪uStar j, w₀⟫_ℝ = 0 := fun j hj ↦ by
    refine Submodule.span_induction (p := fun x _ ↦ ⟪uStar j, x⟫_ℝ = 0) ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hw₀_mem
    rintro _ ⟨i, rfl⟩
    exact uStar.inner_eq_zero fun hEq ↦ by have := congrArg Fin.val hEq; dsimp [g] at this; omega
  have hw₀_le : lamStar (Fin.castLE hKd k) ≤
      rayleighForm (S - ∑ k' ∈ Finset.univ.filter (· < k), deflationTerm S (v k')) w₀ := by
    rw [rayleighForm_sub_sum_deflationTerm, Finset.sum_eq_zero fun k' hk' ↦ by
        rw [hw₀_v k' (Finset.mem_filter.mp hk').2]; ring,
      sub_zero, rayleighForm_eq_sum_eigenbasis uStar lamStar hEigen w₀]
    refine (?_ : _ = ∑ j : Fin d, lamStar (Fin.castLE hKd k) * ⟪uStar j, w₀⟫_ℝ ^ 2).trans_le
      (Finset.sum_le_sum fun j _ ↦ ?_)
    · rw [← Finset.mul_sum, sum_inner_sq_eq_one uStar hw₀_norm, mul_one]
    · by_cases hj : j.1 ≤ k.1
      · exact mul_le_mul_of_nonneg_right (hAnti (Fin.mk_le_mk.mpr hj)) (sq_nonneg _)
      · rw [hw₀_tail j (by omega)]; simp
  rcases (isLeadingUnitEigenvector_def _ _).mp hu with ⟨hu_norm, μ, hμ, hmax⟩
  exact hw₀_le.trans ((hmax w₀).trans_eq
    (by rw [hw₀_norm, one_pow, mul_one, rayleighForm_eq_of_eig hu_norm hμ]))

/-- Courant-Fischer deflated leading eigenvalue lower bound: any leading unit eigenvector `u` of
`S - ∑ k' < k, deflationTerm S (v k')` with eigenvalue `μ` satisfies
`lamStar (Fin.castLE hKd k) ≤ μ`. -/
theorem lamStar_le_deflated_leading_eigenvalue {d K : ℕ} (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hAnti : Antitone lamStar)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (k : Fin K) (v : Fin K → EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)} {μ : ℝ}
    (hu : IsLeadingUnitEigenvector
      (S - ∑ k' ∈ Finset.univ.filter (· < k), deflationTerm S (v k')) u)
    (hμ : Matrix.toEuclideanLin
      (S - ∑ k' ∈ Finset.univ.filter (· < k), deflationTerm S (v k')) u = μ • u) :
    lamStar (Fin.castLE hKd k) ≤ μ :=
  rayleighForm_eq_of_eig ((isLeadingUnitEigenvector_def _ _).mp hu).1 hμ ▸
    lamStar_le_rayleighForm_deflated hKd uStar lamStar hAnti hEigen k v hu

private theorem extEigenvalue_nonneg {d : ℕ} {lamStar : Fin d → ℝ}
    (hNonneg : ∀ j, 0 ≤ lamStar j) (i : ℕ) : 0 ≤ extEigenvalue lamStar i := by
  rw [extEigenvalue_def]; split_ifs with hlt; exacts [hNonneg ⟨i, hlt⟩, le_rfl]

private theorem unit_sub_sq_le_two_sum_erase {d : ℕ}
    {uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (k₀ : Fin d) (hAlign : 0 ≤ ⟪uStar k₀, u⟫_ℝ) :
    ‖u - uStar k₀‖ ^ 2 ≤ 2 * ∑ j ∈ Finset.univ.erase k₀, ⟪uStar j, u⟫_ℝ ^ 2 := by
  have hsum := sum_inner_sq_eq_one uStar hu
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ ⟪uStar j, u⟫_ℝ ^ 2)
    (Finset.mem_univ k₀)
  have hβ2 : ⟪uStar k₀, u⟫_ℝ ^ 2 ≤ 1 := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase k₀) ↦ sq_nonneg ⟪uStar j, u⟫_ℝ]
  have h1 : ‖u - uStar k₀‖ ^ 2 = 2 * (1 - ⟪uStar k₀, u⟫_ℝ) := by
    rw [norm_sub_sq_real, hu, uStar.orthonormal.1 k₀, real_inner_comm]; ring
  nlinarith

private theorem mode_quad_lb {L lamk gap c δ r y b rv : ℝ} (hL0 : 0 ≤ L) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hgap_pos : 0 < gap) (hlam_ge : lamk ≤ L) (hδ_pos : 0 < δ)
    (hδc : δ ≤ L * c ^ 2 - (L - lamk + gap / 2)) (hray : L * c ^ 2 ≤ rv)
    (hb2 : b ^ 2 ≤ (y + r) ^ 2) :
    (gap / 2) * b ^ 2 - (1 / δ) * (L * r) ^ 2 ≤ (lamk - L) * b ^ 2 + rv * y ^ 2 := by
  have hAB : 0 < L * c ^ 2 - (L - lamk + gap / 2) := lt_of_lt_of_le hδ_pos hδc
  have hAL : L * c ^ 2 ≤ L := mul_le_of_le_one_right hL0 (by nlinarith)
  have hB0 : 0 ≤ L - lamk + gap / 2 := by linarith
  have hBL : L - lamk + gap / 2 ≤ L := by linarith
  have hquad : -(L * c ^ 2 * (L - lamk + gap / 2) * r ^ 2) / (L * c ^ 2 - (L - lamk + gap / 2)) ≤
      L * c ^ 2 * y ^ 2 - (L - lamk + gap / 2) * b ^ 2 := by
    rw [div_le_iff₀ hAB]
    have hstep := mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hb2 hB0) (L * c ^ 2 * y ^ 2)) hAB.le
    have hid : (L * c ^ 2 * y ^ 2 - (L - lamk + gap / 2) * (y + r) ^ 2) *
        (L * c ^ 2 - (L - lamk + gap / 2)) + L * c ^ 2 * (L - lamk + gap / 2) * r ^ 2 =
        ((L * c ^ 2 - (L - lamk + gap / 2)) * y - (L - lamk + gap / 2) * r) ^ 2 := by ring
    linarith [sq_nonneg ((L * c ^ 2 - (L - lamk + gap / 2)) * y - (L - lamk + gap / 2) * r)]
  have hnum : L * c ^ 2 * (L - lamk + gap / 2) * r ^ 2 ≤ (L * r) ^ 2 := by
    simpa [sq, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right (mul_le_mul hAL hBL hB0 hL0) (sq_nonneg r)
  have hfrac : L * c ^ 2 * (L - lamk + gap / 2) * r ^ 2 / (L * c ^ 2 - (L - lamk + gap / 2)) ≤
      (1 / δ) * (L * r) ^ 2 := ((div_le_div_of_nonneg_right hnum hAB.le).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) hδ_pos hδc)).trans_eq (by ring)
  linarith [neg_div (L * c ^ 2 - (L - lamk + gap / 2))
    (L * c ^ 2 * (L - lamk + gap / 2) * r ^ 2), mul_le_mul_of_nonneg_right hray (sq_nonneg y)]

private theorem sum_erase_inner_sq_le_of_inner_lb {d K : ℕ} (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    {uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))} {lamStar : Fin d → ℝ}
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar) (hNonneg : ∀ j, 0 ≤ lamStar j) (k : Fin K)
    (hGap : extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE hKd k))
    {v : Fin K → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)}
    (hu : IsLeadingUnitEigenvector
      (S - ∑ k' ∈ Finset.univ.filter (· < k), deflationTerm S (v k')) u) (δ : ℝ) (hδ_pos : 0 < δ)
    (hMode : ∀ k' : Fin K, k' < k → ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
      c ≤ ⟪uStar (Fin.castLE hKd k'), v k'⟫_ℝ ∧ δ ≤ lamStar (Fin.castLE hKd k') * c ^ 2 -
        (lamStar (Fin.castLE hKd k') - lamStar (Fin.castLE hKd k) +
          (lamStar (Fin.castLE hKd k) - extEigenvalue lamStar (k.1 + 1)) / 2)) :
    ∑ j ∈ Finset.univ.erase (Fin.castLE hKd k), ⟪uStar j, u⟫_ℝ ^ 2 ≤
      (2 / ((lamStar (Fin.castLE hKd k) - extEigenvalue lamStar (k.1 + 1)) * δ)) *
        ∑ k' ∈ Finset.univ.filter (· < k),
          (lamStar (Fin.castLE hKd k') * ‖uStar (Fin.castLE hKd k') - v k'‖) ^ 2 := by
  let k₀ : Fin d := Fin.castLE hKd k; let gap : ℝ := lamStar k₀ - extEigenvalue lamStar (k.1 + 1)
  let fk : Finset (Fin K) := Finset.univ.filter (· < k)
  have hgap_pos : 0 < gap := sub_pos.mpr hGap
  have hu_norm : ‖u‖ = 1 := ((isLeadingUnitEigenvector_def _ _).mp hu).1
  have hray_ge := lamStar_le_rayleighForm_deflated hKd uStar lamStar hAnti hEigen k v hu
  rw [rayleighForm_sub_sum_deflationTerm,
    rayleighForm_eq_sum_eigenbasis uStar lamStar hEigen u] at hray_ge
  have hbal : ∑ j ∈ Finset.univ.erase k₀, (lamStar k₀ - lamStar j) * ⟪uStar j, u⟫_ℝ ^ 2 +
      ∑ k' ∈ fk, rayleighForm S (v k') * ⟪v k', u⟫_ℝ ^ 2 ≤ 0 := by
    have hfull : ∑ j : Fin d, (lamStar k₀ - lamStar j) * ⟪uStar j, u⟫_ℝ ^ 2 =
        lamStar k₀ - ∑ j : Fin d, lamStar j * ⟪uStar j, u⟫_ℝ ^ 2 := by
      simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_inner_sq_eq_one uStar hu_norm, mul_one]
    have herase := Finset.add_sum_erase Finset.univ
      (fun j ↦ (lamStar k₀ - lamStar j) * ⟪uStar j, u⟫_ℝ ^ 2) (Finset.mem_univ k₀)
    simp only [sub_self, zero_mul, zero_add] at herase; dsimp only [fk]; linarith
  let sLt := Finset.univ.filter (fun j : Fin d ↦ j.1 < k.1)
  let sGt := Finset.univ.filter (fun j : Fin d ↦ k.1 + 1 ≤ j.1)
  have hdisj : Disjoint sLt sGt := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hunion : Finset.univ.erase k₀ = sLt ∪ sGt := by ext j; simp [sLt, sGt, k₀, Fin.ext_iff]
  have hbij : ∀ g : Fin d → ℝ, ∑ j ∈ sLt, g j = ∑ k' ∈ fk, g (Fin.castLE hKd k') := fun g ↦
    Finset.sum_bij (fun j hj ↦ ⟨j.1, Nat.lt_trans (Finset.mem_filter.mp hj).2 k.2⟩)
      (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun k' hk' ↦ ⟨Fin.castLE hKd k',
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hgt : (gap / 2) * ∑ j ∈ sGt, ⟪uStar j, u⟫_ℝ ^ 2 ≤
      ∑ j ∈ sGt, (lamStar k₀ - lamStar j) * ⟪uStar j, u⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_ge : k.1 + 1 ≤ j.1 := (Finset.mem_filter.mp hj).2
    have hle : lamStar j ≤ extEigenvalue lamStar (k.1 + 1) := by
      rw [extEigenvalue_of_lt lamStar (Nat.lt_of_le_of_lt hj_ge j.2)]
      exact hAnti (Fin.mk_le_mk.mpr hj_ge)
    exact mul_le_mul_of_nonneg_right (by dsimp [gap, k₀]; linarith) (sq_nonneg _)
  let S2 := ∑ k' ∈ fk, (lamStar (Fin.castLE hKd k') * ‖uStar (Fin.castLE hKd k') - v k'‖) ^ 2
  have hlt : (gap / 2) * ∑ j ∈ sLt, ⟪uStar j, u⟫_ℝ ^ 2 - (1 / δ) * S2 ≤
      ∑ j ∈ sLt, (lamStar k₀ - lamStar j) * ⟪uStar j, u⟫_ℝ ^ 2 +
        ∑ k' ∈ fk, rayleighForm S (v k') * ⟪v k', u⟫_ℝ ^ 2 := by
    rw [hbij (fun j ↦ ⟪uStar j, u⟫_ℝ ^ 2),
      hbij (fun j ↦ (lamStar k₀ - lamStar j) * ⟪uStar j, u⟫_ℝ ^ 2),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k' hk' ↦ ?_
    have hk'_lt : k' < k := (Finset.mem_filter.mp hk').2
    rcases hMode k' hk'_lt with ⟨c, hc0, hc1, hc_in, hδc⟩; let k'₀ : Fin d := Fin.castLE hKd k'
    have hray : lamStar k'₀ * c ^ 2 ≤ rayleighForm S (v k') := by
      rw [rayleighForm_eq_sum_eigenbasis uStar lamStar hEigen (v k')]
      exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hc0 (hc0.trans hc_in)).mpr hc_in)
        (hNonneg k'₀)).trans (Finset.single_le_sum
          (f := fun j ↦ lamStar j * ⟪uStar j, v k'⟫_ℝ ^ 2)
          (fun j _ ↦ mul_nonneg (hNonneg j) (sq_nonneg _)) (Finset.mem_univ k'₀))
    have hb2 : ⟪uStar k'₀, u⟫_ℝ ^ 2 ≤ (|⟪v k', u⟫_ℝ| + ‖uStar k'₀ - v k'‖) ^ 2 := by
      have hdec : ⟪uStar k'₀, u⟫_ℝ = ⟪v k', u⟫_ℝ + ⟪uStar k'₀ - v k', u⟫_ℝ := by
        rw [← inner_add_left, add_sub_cancel]
      have hcs : |⟪uStar k'₀ - v k', u⟫_ℝ| ≤ ‖uStar k'₀ - v k'‖ := by
        simpa [hu_norm] using abs_real_inner_le_norm (uStar k'₀ - v k') u
      rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
        (by rw [hdec]; linarith [abs_add_le ⟪v k', u⟫_ℝ ⟪uStar k'₀ - v k', u⟫_ℝ])
    simpa only [sq_abs] using mode_quad_lb (hNonneg k'₀) hc0 hc1 hgap_pos
      (hAnti (show k'₀ ≤ k₀ from hk'_lt.le)) hδ_pos hδc hray hb2
  have htot : (gap / 2) * ∑ j ∈ Finset.univ.erase k₀, ⟪uStar j, u⟫_ℝ ^ 2 ≤ (1 / δ) * S2 := by
    rw [hunion, Finset.sum_union hdisj, mul_add]
    rw [hunion, Finset.sum_union hdisj] at hbal; linarith
  rw [← le_div_iff₀' (show 0 < gap / 2 by linarith)] at htot
  exact htot.trans_eq (by dsimp [gap, k₀, fk, S2]; field_simp [hgap_pos.ne', hδ_pos.ne'])

private theorem norm_sub_le_of_erase_sq_le {d K : ℕ} (hKd : K ≤ d)
    {uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))} {lamStar : Fin d → ℝ}
    (hNonneg : ∀ j, 0 ≤ lamStar j) (k : Fin K) {gap Kcoef C : ℝ} (hgap : 0 < gap) (hC : 0 ≤ C)
    (hKC : 2 * Kcoef ≤ C ^ 2) (hK0 : 0 ≤ Kcoef) {v : Fin K → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hAlign : 0 ≤ ⟪uStar (Fin.castLE hKd k), u⟫_ℝ)
    (herase : ∑ j ∈ Finset.univ.erase (Fin.castLE hKd k), ⟪uStar j, u⟫_ℝ ^ 2 ≤
      (Kcoef / gap ^ 2) * ∑ k' ∈ Finset.univ.filter (· < k),
        (lamStar (Fin.castLE hKd k') * ‖uStar (Fin.castLE hKd k') - v k'‖) ^ 2) :
    ‖u - uStar (Fin.castLE hKd k)‖ ≤ (C / gap) * ∑ k' ∈ Finset.univ.filter (· < k),
      lamStar (Fin.castLE hKd k') * ‖uStar (Fin.castLE hKd k') - v k'‖ := by
  let E := ∑ k' ∈ Finset.univ.filter (· < k),
    lamStar (Fin.castLE hKd k') * ‖uStar (Fin.castLE hKd k') - v k'‖
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hNonneg _) (norm_nonneg _)
  have hsum_E2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ.filter (· < k))
    (f := fun k' ↦ lamStar (Fin.castLE hKd k') * ‖uStar (Fin.castLE hKd k') - v k'‖)
    fun _ _ ↦ mul_nonneg (hNonneg _) (norm_nonneg _)
  have hdist := unit_sub_sq_le_two_sum_erase hu (Fin.castLE hKd k) hAlign
  have hsq : ‖u - uStar (Fin.castLE hKd k)‖ ^ 2 ≤ ((C / gap) * E) ^ 2 := calc
    ‖u - uStar (Fin.castLE hKd k)‖ ^ 2 ≤ (2 * Kcoef) * (E ^ 2 / gap ^ 2) := by
      have := herase.trans (mul_le_mul_of_nonneg_left hsum_E2 (by positivity))
      linarith [show 2 * ((Kcoef / gap ^ 2) * E ^ 2) = (2 * Kcoef) * (E ^ 2 / gap ^ 2) by ring]
    _ ≤ C ^ 2 * (E ^ 2 / gap ^ 2) := mul_le_mul_of_nonneg_right hKC (by positivity)
    _ = ((C / gap) * E) ^ 2 := by field_simp [hgap.ne']
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Scale-homogeneous perturbation bound for the positively oriented leading eigenvector `u` of an
inexactly deflated positive semidefinite matrix under `E ≤ (c₀ - 1) / (4 * c₀) * gap`. -/
theorem norm_deflated_top_eigenvector_sub_le {d K : ℕ} (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar) (hNonneg : ∀ j, 0 ≤ lamStar j)
    (k : Fin K) (hGap : extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE hKd k))
    {c₀ : ℝ} (hc₀ : 1 < c₀) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (hCond : ∑ k' ∈ Finset.univ.filter (· < k),
        lamStar (Fin.castLE hKd k') * ‖uStar (Fin.castLE hKd k') - v k'‖ ≤
      (c₀ - 1) / (4 * c₀) * (lamStar (Fin.castLE hKd k) - extEigenvalue lamStar (k.1 + 1)))
    {u : EuclideanSpace ℝ (Fin d)}
    (hu : IsLeadingUnitEigenvector
      (S - ∑ k' ∈ Finset.univ.filter (· < k), deflationTerm S (v k')) u)
    (hAlign : 0 ≤ ⟪uStar (Fin.castLE hKd k), u⟫_ℝ) :
    ‖u - uStar (Fin.castLE hKd k)‖ ≤
      4 * c₀ / (lamStar (Fin.castLE hKd k) - extEigenvalue lamStar (k.1 + 1)) *
        ∑ k' ∈ Finset.univ.filter (· < k),
          lamStar (Fin.castLE hKd k') * ‖uStar (Fin.castLE hKd k') - v k'‖ := by
  let k₀ : Fin d := Fin.castLE hKd k; let gap : ℝ := lamStar k₀ - extEigenvalue lamStar (k.1 + 1)
  have hgap_pos : 0 < gap := sub_pos.mpr hGap; have hc₀_pos : 0 < c₀ := by linarith
  have hgap_le_k₀ : gap ≤ lamStar k₀ := by
    dsimp [gap, k₀]; linarith [extEigenvalue_nonneg hNonneg (k.1 + 1)]
  have herase := sum_erase_inner_sq_le_of_inner_lb hKd hEigen hAnti hNonneg k hGap hu
    (gap / (2 * c₀)) (div_pos hgap_pos (by linarith)) fun k' hk' ↦ by
      let k'₀ : Fin d := Fin.castLE hKd k'; let r : ℝ := ‖uStar k'₀ - v k'‖
      have hlam_ge : lamStar k₀ ≤ lamStar k'₀ := hAnti (show k'₀ ≤ k₀ from hk'.le)
      have hLr_le := (Finset.single_le_sum (f := fun i ↦ lamStar (Fin.castLE hKd i) *
          ‖uStar (Fin.castLE hKd i) - v i‖) (fun _ _ ↦ mul_nonneg (hNonneg _) (norm_nonneg _))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk'⟩)).trans hCond
      have hr0 : 0 ≤ r := norm_nonneg _
      have hr_le : r ≤ 1 / 4 := by
        have hfrac : (c₀ - 1) / (4 * c₀) ≤ 1 / 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        have := hLr_le.trans (mul_le_mul_of_nonneg_right hfrac hgap_pos.le)
        nlinarith [hgap_le_k₀.trans hlam_ge]
      have h1 : ⟪uStar k'₀, v k'⟫_ℝ = 1 - ⟪uStar k'₀, uStar k'₀ - v k'⟫_ℝ := by
        rw [inner_sub_right, uStar.inner_eq_one]; ring
      have hcs : ⟪uStar k'₀, uStar k'₀ - v k'⟫_ℝ ≤ r := by
        simpa [uStar.orthonormal.1 k'₀, r] using real_inner_le_norm (uStar k'₀) (uStar k'₀ - v k')
      refine ⟨1 - r, by linarith, by linarith, by linarith, ?_⟩
      have hexp : lamStar k'₀ - 2 * (lamStar k'₀ * r) ≤ lamStar k'₀ * (1 - r) ^ 2 := by
        nlinarith [sq_nonneg r, hNonneg k'₀]
      have hident : gap / 2 - 2 * ((c₀ - 1) / (4 * c₀) * gap) = gap / (2 * c₀) := by
        field_simp [hc₀_pos.ne']; ring
      dsimp only [gap, k₀, k'₀] at hexp hLr_le hident ⊢; linarith
  have hcoef : 2 / (gap * (gap / (2 * c₀))) = (4 * c₀) / gap ^ 2 := by
    field_simp [hgap_pos.ne', hc₀_pos.ne']; ring
  change ∑ j ∈ Finset.univ.erase k₀, ⟪uStar j, u⟫_ℝ ^ 2 ≤ (2 / (gap * (gap / (2 * c₀)))) * _
    at herase
  rw [hcoef] at herase
  exact norm_sub_le_of_erase_sq_le hKd hNonneg k hgap_pos (by linarith) (by nlinarith)
    (by linarith) ((isLeadingUnitEigenvector_def _ _).mp hu).1 hAlign herase

/-- Unit-top-eigenvalue specialization (`lamStar ⟨0, hd⟩ = 1`) of the deflated leading eigenvector
perturbation bound under `E ≤ (c₀ - 1) / (4 * c₀) * gap`. -/
theorem norm_deflated_top_eigenvector_sub_le_of_top_eq_one {d K : ℕ} (hd : 0 < d) (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar) (hNonneg : ∀ j, 0 ≤ lamStar j) (hTop : lamStar ⟨0, hd⟩ = 1)
    (k : Fin K) (hGap : extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE hKd k))
    {c₀ : ℝ} (hc₀ : 1 < c₀) (v : Fin K → EuclideanSpace ℝ (Fin d))
    (hCond : ∑ k' ∈ Finset.univ.filter (· < k),
        lamStar (Fin.castLE hKd k') * ‖uStar (Fin.castLE hKd k') - v k'‖ ≤
      (c₀ - 1) / (4 * c₀) * (lamStar (Fin.castLE hKd k) - extEigenvalue lamStar (k.1 + 1)))
    {u : EuclideanSpace ℝ (Fin d)}
    (hu : IsLeadingUnitEigenvector
      (S - ∑ k' ∈ Finset.univ.filter (· < k), deflationTerm S (v k')) u)
    (hAlign : 0 ≤ ⟪uStar (Fin.castLE hKd k), u⟫_ℝ) :
    ‖u - uStar (Fin.castLE hKd k)‖ ≤
      4 * c₀ / (lamStar (Fin.castLE hKd k) - extEigenvalue lamStar (k.1 + 1)) *
        ∑ k' ∈ Finset.univ.filter (· < k),
          lamStar (Fin.castLE hKd k') * ‖uStar (Fin.castLE hKd k') - v k'‖ := by
  rcases Nat.eq_zero_or_pos k.1 with hk0 | _
  · have hempty : Finset.univ.filter (fun k' : Fin K ↦ k' < k) = ∅ := by
      ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    have hδ0 : 0 < lamStar ⟨0, hd⟩ := by rw [hTop]; exact zero_lt_one
    have her0 := sum_erase_inner_sq_le_of_inner_lb hKd hEigen hAnti hNonneg k hGap
      (v := v) hu (lamStar ⟨0, hd⟩) hδ0 fun _ hk' ↦ absurd hk' (by omega)
    rw [hempty, Finset.sum_empty, mul_zero] at her0
    have hd0 := (unit_sub_sq_le_two_sum_erase (uStar := uStar)
      ((isLeadingUnitEigenvector_def _ _).mp hu).1 _ hAlign).trans
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two her0)
    rw [hempty, Finset.sum_empty, mul_zero, sq_eq_zero_iff.mp (le_antisymm hd0 (sq_nonneg _))]
  · exact norm_deflated_top_eigenvector_sub_le hKd uStar lamStar hEigen hAnti hNonneg
      k hGap hc₀ v hCond hu hAlign

/-- Sharp perturbation bound for unit deflation vectors (`∀ k' < k, ‖v k'‖ = 1`) under
`E ≤ (2 / 5) * gap`: bounds orthogonal-complement energy by `(6 / gap ^ 2)` times squared weighted
errors, proves acute-angle hemisphere alignment, and yields `(4 / gap) * E` recovery error. -/
theorem norm_deflated_eigenvector_sub_le_of_unit {d K : ℕ} (hKd : K ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar) (hNonneg : ∀ j, 0 ≤ lamStar j)
    (k : Fin K) (hGap : extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE hKd k))
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (hv : ∀ k' < k, ‖v k'‖ = 1)
    (hCond : ∑ k' ∈ Finset.univ.filter (· < k),
        lamStar (Fin.castLE hKd k') * ‖uStar (Fin.castLE hKd k') - v k'‖ ≤
      (2 / 5 : ℝ) * (lamStar (Fin.castLE hKd k) - extEigenvalue lamStar (k.1 + 1)))
    {u : EuclideanSpace ℝ (Fin d)}
    (hu : IsLeadingUnitEigenvector
      (S - ∑ k' ∈ Finset.univ.filter (· < k), deflationTerm S (v k')) u) :
    let gap := lamStar (Fin.castLE hKd k) - extEigenvalue lamStar (k.1 + 1)
    let E := ∑ k' ∈ Finset.univ.filter (· < k),
      lamStar (Fin.castLE hKd k') * ‖uStar (Fin.castLE hKd k') - v k'‖
    (∑ j ∈ Finset.univ.erase (Fin.castLE hKd k), ⟪uStar j, u⟫_ℝ ^ 2 ≤
        (6 / gap ^ 2) * ∑ k' ∈ Finset.univ.filter (· < k),
          (lamStar (Fin.castLE hKd k') * ‖uStar (Fin.castLE hKd k') - v k'‖) ^ 2) ∧
      (((k.1 ≤ 1 ∧ E ≤ (1 / 4 : ℝ) * gap) ∨
          (2 ≤ k.1 ∧ ∀ k' < k,
            lamStar (Fin.castLE hKd k') * ‖uStar (Fin.castLE hKd k') - v k'‖ ≤
              (2 / 5 : ℝ) * gap / (k.1 : ℝ))) →
        1 < Real.sqrt 2 * |⟪uStar (Fin.castLE hKd k), u⟫_ℝ|) ∧
      (0 ≤ ⟪uStar (Fin.castLE hKd k), u⟫_ℝ →
        ‖u - uStar (Fin.castLE hKd k)‖ ≤ (4 / gap) * E) := by
  intro gap E; let k₀ : Fin d := Fin.castLE hKd k
  let fk := Finset.univ.filter (· < k)
  let S2 := ∑ k' ∈ fk, (lamStar (Fin.castLE hKd k') * ‖uStar (Fin.castLE hKd k') - v k'‖) ^ 2
  have hgap_pos : 0 < gap := sub_pos.mpr hGap
  have hgap_le_k₀ : gap ≤ lamStar k₀ := by
    dsimp [gap, k₀]; linarith [extEigenvalue_nonneg hNonneg (k.1 + 1)]
  have hpartA : ∑ j ∈ Finset.univ.erase k₀, ⟪uStar j, u⟫_ℝ ^ 2 ≤ (6 / gap ^ 2) * S2 := by
    have herase := sum_erase_inner_sq_le_of_inner_lb hKd hEigen hAnti hNonneg k hGap hu
      (gap / 3) (by linarith) fun k' hk' ↦ by
        let k'₀ : Fin d := Fin.castLE hKd k'; let r : ℝ := ‖uStar k'₀ - v k'‖
        have hlam_ge : lamStar k₀ ≤ lamStar k'₀ := hAnti (show k'₀ ≤ k₀ from hk'.le)
        have hLr_le := (Finset.single_le_sum (f := fun i ↦ lamStar (Fin.castLE hKd i) *
            ‖uStar (Fin.castLE hKd i) - v i‖) (fun _ _ ↦ mul_nonneg (hNonneg _) (norm_nonneg _))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk'⟩)).trans hCond
        have hr0 : 0 ≤ r := norm_nonneg _
        have hr_le : r ≤ 2 / 5 := by
          nlinarith [mul_le_mul_of_nonneg_right (hgap_le_k₀.trans hlam_ge) hr0]
        have hsq : r ^ 2 = 2 - 2 * ⟪uStar k'₀, v k'⟫_ℝ := by
          dsimp [r]; rw [norm_sub_sq_real, uStar.orthonormal.1 k'₀, hv k' hk']; ring
        refine ⟨1 - r ^ 2 / 2, by nlinarith, by nlinarith [sq_nonneg r], by linarith, ?_⟩
        have hquad_lb : lamStar k'₀ * (1 - r ^ 2) ≤ lamStar k'₀ * (1 - r ^ 2 / 2) ^ 2 := by
          nlinarith [sq_nonneg (r ^ 2), hNonneg k'₀]
        have hLr2 : lamStar k'₀ * r ^ 2 ≤ (4 / 25 : ℝ) * gap := by
          have : lamStar k'₀ * r ^ 2 = (lamStar k'₀ * r) * r := by ring
          nlinarith
        dsimp only [gap, k₀, k'₀] at hquad_lb hLr2 ⊢; linarith
    have hcoef : 2 / (gap * (gap / 3)) = 6 / gap ^ 2 := by field_simp [hgap_pos.ne']; ring
    change ∑ j ∈ Finset.univ.erase k₀, ⟪uStar j, u⟫_ℝ ^ 2 ≤ (2 / (gap * (gap / 3))) * S2 at herase
    rwa [hcoef] at herase
  have hu_norm : ‖u‖ = 1 := ((isLeadingUnitEigenvector_def _ _).mp hu).1
  have hsum_sq := sum_inner_sq_eq_one uStar hu_norm
  have hE_nonneg : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hNonneg _) (norm_nonneg _)
  refine ⟨hpartA, fun hcases ↦ ?_, fun hAlign ↦ norm_sub_le_of_erase_sq_le hKd hNonneg k
    hgap_pos (by norm_num) (by norm_num) (by norm_num) hu_norm hAlign hpartA⟩
  have herase_lt_half : ∑ j ∈ Finset.univ.erase k₀, ⟪uStar j, u⟫_ℝ ^ 2 < 1 / 2 := by
    rcases hcases with ⟨_, hE_quarter⟩ | ⟨hk2, hcomp⟩
    · have hsum_le_E2 : S2 ≤ E ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := fk)
        (f := fun k' ↦ lamStar (Fin.castLE hKd k') * ‖uStar (Fin.castLE hKd k') - v k'‖)
        fun _ _ ↦ mul_nonneg (hNonneg _) (norm_nonneg _)
      have hE2 : E ^ 2 ≤ (1 / 16 : ℝ) * gap ^ 2 := by nlinarith
      have h1 := hpartA.trans (mul_le_mul_of_nonneg_left (hsum_le_E2.trans hE2) (by positivity))
      linarith [show (6 / gap ^ 2) * ((1 / 16 : ℝ) * gap ^ 2) = 3 / 8 by
        field_simp [hgap_pos.ne']; ring]
    · have hcard : fk.card = k.1 := by
        rw [← Fintype.card_fin k.1]
        exact Finset.card_bij (fun k' hk' ↦ ⟨k'.1, (Finset.mem_filter.mp hk').2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ ↦ ⟨⟨i.1, Nat.lt_trans i.2 k.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
      have hk_pos : (0 : ℝ) < (k.1 : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum_comp : S2 ≤ (2 / 25 : ℝ) * gap ^ 2 := calc
        S2 ≤ ∑ _ ∈ fk, ((2 / 5 : ℝ) * gap / (k.1 : ℝ)) ^ 2 := Finset.sum_le_sum fun k' hk' ↦
          (sq_le_sq₀ (mul_nonneg (hNonneg _) (norm_nonneg _)) (by positivity)).mpr
            (hcomp k' (Finset.mem_filter.mp hk').2)
        _ = (4 / 25 : ℝ) * gap ^ 2 / (k.1 : ℝ) := by simp [hcard]; field_simp [hk_pos.ne']; ring
        _ ≤ (4 / 25 : ℝ) * gap ^ 2 / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hk2)
        _ = (2 / 25 : ℝ) * gap ^ 2 := by ring
      have h1 := hpartA.trans (mul_le_mul_of_nonneg_left hsum_comp (by positivity))
      linarith [show (6 / gap ^ 2) * ((2 / 25 : ℝ) * gap ^ 2) = 12 / 25 by
        field_simp [hgap_pos.ne']; ring]
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ ⟪uStar j, u⟫_ℝ ^ 2)
    (Finset.mem_univ k₀)
  have hsq_gt : 1 < (Real.sqrt 2 * |⟪uStar k₀, u⟫_ℝ|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]; linarith
  nlinarith [show 0 ≤ Real.sqrt 2 * |⟪uStar k₀, u⟫_ℝ| by positivity]

private theorem diagonal_empiricalCov_eigen {d : ℕ} (lam : Fin d → ℝ) (h0 : ∀ j, 0 ≤ lam j) :
    ∀ j : Fin d,
      Matrix.toEuclideanLin (empiricalCov (Matrix.diagonal fun i ↦ Real.sqrt (lam i)))
        (EuclideanSpace.basisFun (Fin d) ℝ j) = lam j • EuclideanSpace.basisFun (Fin d) ℝ j := by
  have hdiag :
      empiricalCov (Matrix.diagonal fun j ↦ Real.sqrt (lam j)) = Matrix.diagonal lam := by
    rw [empiricalCov_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext j; exact Real.mul_self_sqrt (h0 j)
  intro j; ext i; rw [hdiag]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]

private theorem isLeadingUnitEigenvector_of_top {d : ℕ} (hd : 0 < d)
    {M : Matrix (Fin d) (Fin d) ℝ}
    {b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))} {lam : Fin d → ℝ}
    (hEigen : ∀ j, Matrix.toEuclideanLin M (b j) = lam j • b j) (hAnti : Antitone lam)
    {u : EuclideanSpace ℝ (Fin d)} (hu_norm : ‖u‖ = 1)
    (hu_eig : Matrix.toEuclideanLin M u = lam ⟨0, hd⟩ • u) : IsLeadingUnitEigenvector M u := by
  rw [isLeadingUnitEigenvector_def]; refine ⟨hu_norm, lam ⟨0, hd⟩, hu_eig, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · have hscale : x = ‖x‖ • normalizeVec x := by
      rw [normalizeVec_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    conv_lhs => rw [hscale, rayleighForm_smul_right, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((rayleighForm_le_top_and_eq hd b lam hEigen hAnti).2 _ (norm_normalizeVec hx))
      (sq_nonneg _)

/-- Concrete $3 \times 3$ empirical covariance counterexample showing that under unit deflation
vectors and the small-perturbation condition with $c_0 = 2$, the deflated matrix admits a unit
eigenvector `uNeg` whose negative eigenvalue `μNeg < 0` dominates every positive eigenvalue in
magnitude and is orthogonal to `uStar 2`, violating recovery for both signs. -/
theorem largest_abs_eigenvalue_deflation_counterexample :
    let Y := Matrix.diagonal ![1, Real.sqrt (51 / 100000), Real.sqrt (50 / 100000)]
    let S : Matrix (Fin 3) (Fin 3) ℝ := empiricalCov Y
    let uStar := EuclideanSpace.basisFun (Fin 3) ℝ
    let lamStar : Fin 3 → ℝ := ![1, 51 / 100000, 50 / 100000]
    let k : Fin 3 := ⟨2, by decide⟩; let c₀ : ℝ := 2
    let v : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![uStar 0, WithLp.toLp 2 ![(3 / 50 : ℝ), Real.sqrt (2491 / 2500), 0], uStar 2]
    let M := S - ∑ k' ∈ Finset.univ.filter (· < k), deflationTerm S (v k')
    let E := ∑ k' ∈ Finset.univ.filter (· < k), lamStar k' * ‖uStar k' - v k'‖
    (∀ j : Fin 3, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j) ∧
      lamStar 0 = 1 ∧ StrictAnti lamStar ∧ (∀ j : Fin 3, 0 < lamStar j) ∧
      ‖v 0‖ = 1 ∧ ‖v 1‖ = 1 ∧ 1 < c₀ ∧
      E ≤ (c₀ - 1) / (4 * c₀) * (lamStar 2 - extEigenvalue lamStar 3) ∧
      ∃ (uNeg : EuclideanSpace ℝ (Fin 3)) (μNeg : ℝ),
        ‖uNeg‖ = 1 ∧ Matrix.toEuclideanLin M uNeg = μNeg • uNeg ∧
        μNeg < 0 ∧ lamStar 2 < |μNeg| ∧
        (∀ μ : ℝ, (∃ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 ∧ Matrix.toEuclideanLin M w = μ • w) →
          |μ| ≤ |μNeg|) ∧
        min ‖uNeg - uStar 2‖ ‖uNeg + uStar 2‖ = Real.sqrt 2 ∧
        4 * c₀ / (lamStar 2 - extEigenvalue lamStar 3) * E <
          min ‖uNeg - uStar 2‖ ‖uNeg + uStar 2‖ := by
  intro Y S uStar lamStar k c₀ v M E
  have hPos : ∀ j : Fin 3, 0 < lamStar j := fun j ↦ by fin_cases j <;> simp [lamStar]
  have hStrictAnti : StrictAnti lamStar := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lamStar] at hij ⊢ <;> norm_num
  have hY_eq : Y = Matrix.diagonal (fun j ↦ Real.sqrt (lamStar j)) := by
    dsimp [Y]; congr 1; ext j; fin_cases j <;> simp [lamStar]
  have hEigen : ∀ j : Fin 3, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j := by
    simpa [S, uStar, hY_eq] using diagonal_empiricalCov_eigen lamStar fun j ↦ (hPos j).le
  have hv1_norm : ‖v 1‖ = 1 := by
    have hsq : ‖v 1‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      have h0 : (v 1).ofLp 0 = 3 / 50 := rfl; have h2 : (v 1).ofLp 2 = 0 := rfl
      have h1 : (v 1).ofLp 1 = Real.sqrt (2491 / 2500) := rfl
      simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2491 / 2500)]; norm_num
    nlinarith [norm_nonneg (v 1)]
  have hfilter : Finset.univ.filter (fun k' : Fin 3 ↦ k' < k) = {0, 1} := by decide
  have hE_eq : E = (51 / 100000 : ℝ) * ‖uStar 1 - v 1‖ := by
    dsimp [E]; rw [hfilter, Finset.sum_pair (by decide)]
    have h0 : v 0 = uStar 0 := rfl; simp [h0, lamStar]
  have hdist1 : ‖uStar 1 - v 1‖ ≤ 31 / 500 := by
    have hlb : (499 / 500 : ℝ) ≤ Real.sqrt (2491 / 2500) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 499 / 500)) ▸ Real.sqrt_le_sqrt (by norm_num)
    have hub : Real.sqrt (2491 / 2500) ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    have hc0 : (uStar 1 - v 1).ofLp 0 = -(3 / 50 : ℝ) := by simp [uStar, v]
    have hc1 : (uStar 1 - v 1).ofLp 1 = 1 - Real.sqrt (2491 / 2500) := by simp [uStar, v]
    have hc2 : (uStar 1 - v 1).ofLp 2 = 0 := by simp [uStar, v]
    simp only [Real.norm_eq_abs, sq_abs, hc0, hc1, hc2]; nlinarith
  have hext3 : extEigenvalue lamStar 3 = 0 := extEigenvalue_of_ge lamStar (by decide)
  have hCond : E ≤ (c₀ - 1) / (4 * c₀) * (lamStar 2 - extEigenvalue lamStar 3) := by
    rw [hE_eq, hext3]; dsimp [c₀, lamStar]; nlinarith [norm_nonneg (uStar 1 - v 1)]
  have hM_eq : M = S - deflationTerm S (v 0) - deflationTerm S (v 1) := by
    dsimp [M]; rw [hfilter, Finset.sum_pair (by decide), sub_sub]
  have hM_herm : M.IsHermitian := hM_eq ▸
    ((isHermitian_empiricalCov Y).sub (isHermitian_deflationTerm S (v 0))).sub
      (isHermitian_deflationTerm S (v 1))
  let uNeg := orderedEigenvectorBasis hM_herm 2; let μNeg := orderedEigenvalue hM_herm 2
  have huNeg_norm : ‖uNeg‖ = 1 := (orderedEigenvectorBasis hM_herm).orthonormal.1 2
  have huNeg_eig := toEuclideanLin_orderedEigenvectorBasis hM_herm 2
  have hray_lb : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → μNeg ≤ rayleighForm M x :=
    fun x hx ↦ by
      rw [rayleighForm_eq_sum_eigenbasis (orderedEigenvectorBasis hM_herm)
        (orderedEigenvalue hM_herm) (toEuclideanLin_orderedEigenvectorBasis hM_herm) x]
      refine (?_ : _ = ∑ j : Fin 3, μNeg * ⟪orderedEigenvectorBasis hM_herm j, x⟫_ℝ ^ 2).trans_le
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (orderedEigenvalue_antitone hM_herm (Fin.le_last j)) (sq_nonneg _))
      rw [← Finset.mul_sum, sum_inner_sq_eq_one _ hx, mul_one]
  have hray_v0 : rayleighForm S (v 0) = 1 := by
    simpa [v, lamStar] using
      (rayleighForm_le_top_and_eq (by decide) uStar lamStar hEigen hStrictAnti.antitone).1
  have hray_v1 : rayleighForm M (v 1) = -(9 / 2500 : ℝ) := by
    rw [show M = S - ∑ k' ∈ Finset.univ.filter (· < k), deflationTerm S (v k') from rfl,
      rayleighForm_sub_sum_deflationTerm, hfilter, Finset.sum_pair (by decide)]
    have h01 : ⟪v 0, v 1⟫_ℝ = 3 / 50 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [v, uStar]
    have h11 : ⟪v 1, v 1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv1_norm, one_pow]
    rw [hray_v0, h01, h11]; ring
  have hμNeg_le : μNeg ≤ -(9 / 2500 : ℝ) := by linarith [hray_lb (v 1) hv1_norm, hray_v1]
  have hμNeg_neg : μNeg < 0 := by linarith
  have hray_ub : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → rayleighForm M x ≤ 51 / 100000 :=
    fun x hx ↦ by
      rw [show M = S - ∑ k' ∈ Finset.univ.filter (· < k), deflationTerm S (v k') from rfl,
        rayleighForm_sub_sum_deflationTerm, hfilter, Finset.sum_pair (by decide),
        rayleighForm_eq_sum_eigenbasis uStar lamStar hEigen x, Fin.sum_univ_three]
      have hrv1 : 0 ≤ rayleighForm S (v 1) := by
        rw [rayleighForm_eq_sum_eigenbasis uStar lamStar hEigen (v 1)]
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hPos j).le (sq_nonneg _)
      have hsum1 := sum_inner_sq_eq_one uStar hx; rw [Fin.sum_univ_three] at hsum1
      rw [hray_v0, show v 0 = uStar 0 from rfl]; dsimp [lamStar]
      nlinarith [sq_nonneg ⟪v 1, x⟫_ℝ, sq_nonneg ⟪uStar 1, x⟫_ℝ, sq_nonneg ⟪uStar 2, x⟫_ℝ]
  have hdom : ∀ μ : ℝ,
      (∃ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 ∧ Matrix.toEuclideanLin M w = μ • w) →
        |μ| ≤ |μNeg| := by
    rintro μ ⟨w, hw_ne, hw_eig⟩; have hw₀_norm : ‖normalizeVec w‖ = 1 := norm_normalizeVec hw_ne
    have hw₀_ray := rayleighForm_eq_of_eig hw₀_norm
      (by rw [normalizeVec_def, map_smul, hw_eig, smul_comm])
    rw [abs_of_neg hμNeg_neg, abs_le]
    exact ⟨by linarith [hray_lb _ hw₀_norm, hw₀_ray], by linarith [hray_ub _ hw₀_norm, hw₀_ray]⟩
  have Me2 : Matrix.toEuclideanLin M (uStar 2) = (50 / 100000 : ℝ) • uStar 2 := by
    rw [hM_eq, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, hEigen 2,
      toEuclideanLin_deflationTerm_apply, toEuclideanLin_deflationTerm_apply]
    have h02 : ⟪v 0, uStar 2⟫_ℝ = 0 := uStar.inner_eq_zero (by decide)
    have h12 : ⟪v 1, uStar 2⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [v, uStar]
    simp [h02, h12, lamStar]
  have horth2 : ⟪uNeg, uStar 2⟫_ℝ = 0 := by
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM_herm) uNeg (uStar 2)
    rw [huNeg_eig, Me2, real_inner_smul_left, real_inner_smul_right] at hsym; nlinarith
  have hmin_sqrt2 : min ‖uNeg - uStar 2‖ ‖uNeg + uStar 2‖ = Real.sqrt 2 := by
    have hm : ‖uNeg - uStar 2‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, huNeg_norm, uStar.orthonormal.1 2,
        horth2]; norm_num
    have hp : ‖uNeg + uStar 2‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, huNeg_norm, uStar.orthonormal.1 2,
        horth2]; norm_num
    rw [hm, hp, min_self]
  refine ⟨hEigen, rfl, hStrictAnti, hPos, by simp [v], hv1_norm, by norm_num, hCond,
    uNeg, μNeg, huNeg_norm, huNeg_eig, hμNeg_neg, ?_, hdom, hmin_sqrt2, ?_⟩
  · rw [abs_of_neg hμNeg_neg]; dsimp [lamStar]; linarith
  · rw [hmin_sqrt2, hext3]
    have hle1 : 4 * c₀ / (lamStar 2 - 0) * E ≤ 1 := by
      rw [hext3] at hCond; dsimp [c₀, lamStar] at hCond ⊢; linarith
    linarith [show (1 : ℝ) < Real.sqrt 2 from
      Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) one_lt_two]

/-- Concrete $2 \times 2$ empirical covariance counterexample showing that an unoriented
contractive local solver returning `-uStar 0` on `S` under valid start schedule `s _ := 1` and
rate `1 / 2` remains at distance `2` from `uStar 0` at round `ℓ = 5`. -/
theorem unaligned_sign_top1_counterexample :
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![Real.sqrt 2, 1]
    let S : Matrix (Fin 2) (Fin 2) ℝ := empiricalCov Y
    let uStar := EuclideanSpace.basisFun (Fin 2) ℝ
    let lamStar : Fin 2 → ℝ := ![2, 1]
    let uTop : Matrix (Fin 2) (Fin 2) ℝ → EuclideanSpace ℝ (Fin 2) := fun M ↦
      if M = S then -uStar 0
      else if hH : M.IsHermitian then orderedEigenvectorBasis hH 0
      else 0
    let top1 : Matrix (Fin 2) (Fin 2) ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun M _ ↦ uTop M
    let F : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun _ ↦ 1 / 2
    let s : Fin 1 → ℕ := fun _ ↦ 1
    (∀ j : Fin 2, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j) ∧
      StrictAnti lamStar ∧ (∀ j : Fin 2, 0 < lamStar j) ∧
      IsContractiveTop1Solver top1 uTop F ∧
      IsValidStartSchedule lamStar (fun _ : Fin 1 ↦ 1 / 2) s ∧
      ‖parallelDeflationVec S top1 (fun _ : Fin 1 ↦ uStar 0) 5 0 - uStar 0‖ = 2 ∧
      6 * ((5 : ℝ) - 1 + 2) * (1 / 2 : ℝ) ^ (5 - 1 + 1) <
        ‖parallelDeflationVec S top1 (fun _ : Fin 1 ↦ uStar 0) 5 0 - uStar 0‖ := by
  classical
  intro Y S uStar lamStar uTop top1 F s
  have hPos : ∀ j : Fin 2, 0 < lamStar j := fun j ↦ by fin_cases j <;> simp [lamStar]
  have hStrictAnti : StrictAnti lamStar := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lamStar] at hij ⊢
  have hY_eq : Y = Matrix.diagonal (fun j ↦ Real.sqrt (lamStar j)) := by
    dsimp [Y]; congr 1; ext j; fin_cases j <;> simp [lamStar]
  have hEigen : ∀ j : Fin 2, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j := by
    simpa [S, uStar, hY_eq] using diagonal_empiricalCov_eigen lamStar fun j ↦ (hPos j).le
  have hLead : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.IsHermitian →
      IsLeadingUnitEigenvector M (uTop M) := by
    intro M hM; by_cases hMS : M = S
    · subst hMS; rw [show uTop S = -uStar 0 by simp [uTop]]
      exact isLeadingUnitEigenvector_of_top (by decide) hEigen hStrictAnti.antitone
        (by rw [norm_neg]; exact uStar.orthonormal.1 0)
        (by rw [map_neg, hEigen 0, smul_neg]; rfl)
    · rw [show uTop M = orderedEigenvectorBasis hM 0 by
        simp only [uTop, hMS, ↓reduceIte, hM, ↓reduceDIte]]
      exact isLeadingUnitEigenvector_of_top (by decide)
        (toEuclideanLin_orderedEigenvectorBasis hM) (orderedEigenvalue_antitone hM)
        ((orderedEigenvectorBasis hM).orthonormal.1 0)
        (toEuclideanLin_orderedEigenvectorBasis hM 0)
  have hContr : IsContractiveTop1Solver top1 uTop F := by
    rw [isContractiveTop1Solver_def]; intro M hM
    refine ⟨hLead M hM, by simp [F]; norm_num,
      fun _ _ ↦ ((isLeadingUnitEigenvector_def _ _).mp (hLead M hM)).1, fun x₀ ↦ ?_⟩
    simp only [top1, sub_self, norm_zero, F]; exact mul_nonneg (by norm_num) (norm_nonneg _)
  have hSched : IsValidStartSchedule lamStar (fun _ : Fin 1 ↦ 1 / 2) s := by
    rw [isValidStartSchedule_def]; exact ⟨fun _ ↦ rfl, fun k _ hk1 _ ↦ by omega⟩
  have hVec5 : parallelDeflationVec S top1 (fun _ : Fin 1 ↦ uStar 0) 5 0 = -uStar 0 := by
    change parallelDeflationVec S top1 (fun _ : Fin 1 ↦ uStar 0) 5 ⟨0, by decide⟩ = -uStar 0
    rw [parallelDeflationVec_of_ge S top1 (fun _ : Fin 1 ↦ uStar 0) ⟨0, by decide⟩ (by decide),
      parallelDeflationMatrix_worker_zero S top1 (fun _ : Fin 1 ↦ uStar 0) (by decide) 5]
    simp [top1, uTop]
  have hDist : ‖parallelDeflationVec S top1 (fun _ : Fin 1 ↦ uStar 0) 5 0 - uStar 0‖ = 2 := by
    rw [hVec5, show -uStar 0 - uStar 0 = (-2 : ℝ) • uStar 0 by module, norm_smul,
      uStar.orthonormal.1 0]; norm_num
  refine ⟨hEigen, hStrictAnti, hPos, hContr, hSched, hDist, ?_⟩; rw [hDist]; norm_num

end Papers.arxiv_2502_17615
