module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Battistoni, Aris Daniilidis,
   Carlo Alberto De Bernardi, Enrico Miglierina, "Characterization of regularity via variational
   stability of alternating projections sequences", arXiv:2511.07953,
   https://arxiv.org/abs/2511.07953. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2511_07953.ForwardRegularity

import Papers.arxiv_2511_07953.MainResults

/-!
# Unbounded-Intersection Counterexample and Infinite-Dimensional Witnesses

Explicit counterexample in `EuclideanSpace ℝ (Fin 3)` and intended-domain infinite-dimensional
witnesses in `lp (fun _ : ℕ ↦ ℝ) 2`, formalized under standard Lean axioms:

1. **Unbounded-intersection counterexample ($\mathbb{R}^3$)**: `lorentzConeSet` and
   `lowerHalfSpaceR3` have nonempty interior intersection (`0 ∈ interior (A - B)`), are boundedly
   regular and $d$-stable (`IsDStablePair`), yet fail global regularity (`¬ IsRegularPair`).
2. **Regular and $d$-stable pair ($\ell_2$)**: unbounded `l2CoordZeroHyperplane` and
   `l2CoordZeroLine` have best approximation sets `{0}` and satisfy `IsRegularPair` and
   `IsDStablePair`.
3. **Separated non-regular pair ($\ell_2$)**: `l2RotatedCone` and `l2SeparatedHalfSpace` satisfy
   `setDist = 1`, nonempty disjoint best approximation sets, and `¬ IsRegularPair`.
4. **Intersecting non-regular pair ($\ell_2$)**: `l2RotatedCone` and `l2ZeroHalfSpace` have
   unbounded nonempty intersection, `0 ∉ interior (A - B)`, and `¬ IsRegularPair`.

## Main declarations

- `Papers.arxiv_2511_07953.lorentzConeSet`, `Papers.arxiv_2511_07953.lowerHalfSpaceR3`,
  `Papers.arxiv_2511_07953.exists_isDStablePair_inter_nonempty_and_not_isRegularPair`
- `Papers.arxiv_2511_07953.l2CoordZeroHyperplane`, `Papers.arxiv_2511_07953.l2CoordZeroLine`,
  `Papers.arxiv_2511_07953.isRegularPair_l2CoordZeroHyperplane_l2CoordZeroLine`,
  `Papers.arxiv_2511_07953.isDStablePair_l2CoordZeroHyperplane_l2CoordZeroLine`
- `Papers.arxiv_2511_07953.l2RotatedCone`, `Papers.arxiv_2511_07953.l2SeparatedHalfSpace`,
  `Papers.arxiv_2511_07953.not_isRegularPair_l2RotatedCone_l2SeparatedHalfSpace`
- `Papers.arxiv_2511_07953.l2ZeroHalfSpace`,
  `Papers.arxiv_2511_07953.zero_notMem_interior_sub_l2RotatedCone_l2ZeroHalfSpace`,
  `Papers.arxiv_2511_07953.not_isRegularPair_l2RotatedCone_l2ZeroHalfSpace`

## Source correspondence

Anchored to `arXiv:2511.07953` (`alternatingBDDM-arxivmay2026.tex`): Part 1 examines the
unbounded-intersection boundary regime of Theorem A (`\ref{main theorem}`) and Theorem 3.7
(`\ref{th: general case}`); Part 2 provides infinite-dimensional witnesses on $\ell_2(\mathbb{N})$
for Corollary 1.3 (`\ref{main corollary}`), Theorem 2.7, Lemma 3.3 (`\ref{lem: separated case}`),
Theorem 3.4 (`\ref{th: separated case}`), and repaired Theorem 3.7 (`\ref{th: general case}`).

## Formalization Notes

In the proof of Theorem 3.7 (`\ref{th: general case}`) in `arXiv:2511.07953`, Corollary 4.5 of
Bauschke and Borwein (1993) is invoked to infer $0 \notin \mathrm{int}(A - B)$ from failure of
global regularity. When $A \cap B$ is unbounded, $0 \in \mathrm{int}(A - B)$ ensures bounded
regularity rather than global regularity; Part 1 exhibits a closed convex pair in $\mathbb{R}^3$
with nonempty interior intersection that is boundedly regular and $d$-stable yet not globally
regular. See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Function Metric Set Topology Bornology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_07953

private theorem sub_singleton_zero {G : Type*} [AddGroup G] (S : Set G) :
    S - {(0 : G)} = S := by ext x; simp

/-! ### 1. Unbounded-Intersection Counterexample in `EuclideanSpace ℝ (Fin 3)` -/

/-- Shifted Lorentz cone in `EuclideanSpace ℝ (Fin 3)`:
`{u | 0 ≤ u 0 + 1 ∧ 0 ≤ u 2 + 1 ∧ √(4 (u 1)² + (u 0 - u 2)²) ≤ u 0 + u 2 + 2}`. -/
def lorentzConeSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | 0 ≤ u 0 + 1 ∧ 0 ≤ u 2 + 1 ∧
    Real.sqrt (4 * (u 1) ^ 2 + (u 0 - u 2) ^ 2) ≤ u 0 + u 2 + 2}
/-- Definitional unfolding of `lorentzConeSet`. -/
theorem lorentzConeSet_def :
    lorentzConeSet =
      {u | 0 ≤ u 0 + 1 ∧ 0 ≤ u 2 + 1 ∧
        Real.sqrt (4 * (u 1) ^ 2 + (u 0 - u 2) ^ 2) ≤ u 0 + u 2 + 2} := rfl
/-- Membership characterization of `lorentzConeSet`. -/
@[simp, grind =] theorem mem_lorentzConeSet_iff {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ lorentzConeSet ↔
      0 ≤ u 0 + 1 ∧ 0 ≤ u 2 + 1 ∧
        Real.sqrt (4 * (u 1) ^ 2 + (u 0 - u 2) ^ 2) ≤ u 0 + u 2 + 2 := Iff.rfl

/-- Quadratic characterization of membership in `lorentzConeSet`:
`0 ≤ u 0 + 1 ∧ 0 ≤ u 2 + 1 ∧ (u 1) ^ 2 ≤ (u 0 + 1) * (u 2 + 1)`. -/
theorem mem_lorentzConeSet_iff_sq {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ lorentzConeSet ↔
      0 ≤ u 0 + 1 ∧ 0 ≤ u 2 + 1 ∧ (u 1) ^ 2 ≤ (u 0 + 1) * (u 2 + 1) := by
  rw [mem_lorentzConeSet_iff]
  refine and_congr_right fun hu0 ↦ and_congr_right fun hu2 ↦ ?_
  rw [Real.sqrt_le_left (by linarith)]
  have hid : (u 0 + u 2 + 2) ^ 2 - (4 * (u 1) ^ 2 + (u 0 - u 2) ^ 2) =
      4 * ((u 0 + 1) * (u 2 + 1) - (u 1) ^ 2) := by ring
  constructor <;> intro h <;> linarith

/-- Closed lower half-space `{u | u 2 ≤ 0}` in `EuclideanSpace ℝ (Fin 3)`. -/
def lowerHalfSpaceR3 : Set (EuclideanSpace ℝ (Fin 3)) := {u | u 2 ≤ 0}
/-- Definitional unfolding of `lowerHalfSpaceR3`. -/
theorem lowerHalfSpaceR3_def :
    lowerHalfSpaceR3 = {u : EuclideanSpace ℝ (Fin 3) | u 2 ≤ 0} := rfl
/-- Membership characterization of `lowerHalfSpaceR3`. -/
@[simp, grind =] theorem mem_lowerHalfSpaceR3_iff {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ lowerHalfSpaceR3 ↔ u 2 ≤ 0 := Iff.rfl

/-- The origin belongs to `lorentzConeSet`. -/
theorem zero_mem_lorentzConeSet : (0 : EuclideanSpace ℝ (Fin 3)) ∈ lorentzConeSet := by
  rw [mem_lorentzConeSet_iff_sq]; simp
/-- `lorentzConeSet` is nonempty. -/
theorem lorentzConeSet_nonempty : lorentzConeSet.Nonempty := ⟨0, zero_mem_lorentzConeSet⟩
/-- `lorentzConeSet` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_lorentzConeSet : IsClosed lorentzConeSet := by
  have heq : lorentzConeSet =
      {u : EuclideanSpace ℝ (Fin 3) | 0 ≤ u 0 + 1} ∩
      ({u | 0 ≤ u 2 + 1} ∩ {u | (u 1) ^ 2 ≤ (u 0 + 1) * (u 2 + 1)}) := by
    ext u; exact mem_lorentzConeSet_iff_sq
  rw [heq]
  have hc0 : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) := PiLp.continuous_apply 2 _ 1
  have hc2 : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) := PiLp.continuous_apply 2 _ 2
  exact (isClosed_le continuous_const (hc0.add continuous_const)).inter
    ((isClosed_le continuous_const (hc2.add continuous_const)).inter
      (isClosed_le (hc1.pow 2) ((hc0.add continuous_const).mul (hc2.add continuous_const))))

private noncomputable def lorentzVec2 (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2 * u 1, u 0 - u 2]

private theorem norm_lorentzVec2 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖lorentzVec2 u‖ = Real.sqrt (4 * (u 1) ^ 2 + (u 0 - u 2) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : lorentzVec2 u 0 = 2 * u 1 := rfl
  have h1 : lorentzVec2 u 1 = u 0 - u 2 := rfl
  rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; congr 1; ring

/-- `lorentzConeSet` is convex in `EuclideanSpace ℝ (Fin 3)`. -/
theorem convex_lorentzConeSet : Convex ℝ lorentzConeSet := by
  intro u hu v hv a b ha hb hab
  obtain ⟨hu0, hu2, hun⟩ := mem_lorentzConeSet_iff.1 hu
  obtain ⟨hv0, hv2, hvn⟩ := mem_lorentzConeSet_iff.1 hv
  have hlin : lorentzVec2 (a • u + b • v) = a • lorentzVec2 u + b • lorentzVec2 v := by
    ext i; fin_cases i <;> simp [lorentzVec2] <;> ring
  refine mem_lorentzConeSet_iff.2 ⟨?_, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc (0 : ℝ) ≤ a * (u 0 + 1) + b * (v 0 + 1) := by positivity
      _ = a * u 0 + b * v 0 + (a + b) := by ring
      _ = a * u 0 + b * v 0 + 1 := by rw [hab]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc (0 : ℝ) ≤ a * (u 2 + 1) + b * (v 2 + 1) := by positivity
      _ = a * u 2 + b * v 2 + (a + b) := by ring
      _ = a * u 2 + b * v 2 + 1 := by rw [hab]
  · rw [← norm_lorentzVec2, hlin]
    calc ‖a • lorentzVec2 u + b • lorentzVec2 v‖
        ≤ ‖a • lorentzVec2 u‖ + ‖b • lorentzVec2 v‖ := norm_add_le _ _
      _ = a * ‖lorentzVec2 u‖ + b * ‖lorentzVec2 v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (u 0 + u 2 + 2) + b * (v 0 + v 2 + 2) := by
          rw [norm_lorentzVec2, norm_lorentzVec2]
          exact add_le_add (mul_le_mul_of_nonneg_left hun ha) (mul_le_mul_of_nonneg_left hvn hb)
      _ = (a * u 0 + b * v 0) + (a * u 2 + b * v 2) + 2 * (a + b) := by ring
      _ = (a • u + b • v) 0 + (a • u + b • v) 2 + 2 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hab]; ring

/-- `lowerHalfSpaceR3` is nonempty. -/
theorem lowerHalfSpaceR3_nonempty : lowerHalfSpaceR3.Nonempty := ⟨0, by simp⟩
/-- `lowerHalfSpaceR3` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_lowerHalfSpaceR3 : IsClosed lowerHalfSpaceR3 :=
  isClosed_le (PiLp.continuous_apply 2 _ 2) continuous_const
/-- `lowerHalfSpaceR3` is convex in `EuclideanSpace ℝ (Fin 3)`. -/
theorem convex_lowerHalfSpaceR3 : Convex ℝ lowerHalfSpaceR3 := by
  intro u hu v hv a b ha hb _; rw [mem_lowerHalfSpaceR3_iff] at hu hv ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu) (mul_nonpos_of_nonneg_of_nonpos hb hv)
/-- `lorentzConeSet ∩ lowerHalfSpaceR3` is nonempty. -/
theorem inter_lorentzConeSet_lowerHalfSpaceR3_nonempty :
    (lorentzConeSet ∩ lowerHalfSpaceR3).Nonempty := ⟨0, zero_mem_lorentzConeSet, by simp⟩

private noncomputable def interiorCenterR3 : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, -1 / 2]

private theorem ball_interiorCenterR3_subset_inter :
    Metric.ball interiorCenterR3 (1 / 10) ⊆ lorentzConeSet ∩ lowerHalfSpaceR3 := by
  intro u hu; rw [Metric.mem_ball, dist_eq_norm] at hu
  have hc0 : ‖(u - interiorCenterR3) 0‖ ≤ ‖u - interiorCenterR3‖ := PiLp.norm_apply_le _ 0
  have hc1 : ‖(u - interiorCenterR3) 1‖ ≤ ‖u - interiorCenterR3‖ := PiLp.norm_apply_le _ 1
  have hc2 : ‖(u - interiorCenterR3) 2‖ ≤ ‖u - interiorCenterR3‖ := PiLp.norm_apply_le _ 2
  have hq0 : interiorCenterR3 0 = 0 := rfl
  have hq1 : interiorCenterR3 1 = 0 := rfl
  have hq2 : interiorCenterR3 2 = -1 / 2 := rfl
  simp only [PiLp.sub_apply, hq0, hq1, hq2, sub_zero, Real.norm_eq_abs] at hc0 hc1 hc2
  have hu0 := abs_lt.1 (hc0.trans_lt hu)
  have hu1 := abs_lt.1 (hc1.trans_lt hu)
  have hu2 := abs_lt.1 (hc2.trans_lt hu)
  exact ⟨mem_lorentzConeSet_iff_sq.2 ⟨by linarith, by linarith, by nlinarith⟩,
    mem_lowerHalfSpaceR3_iff.2 (by linarith)⟩

/-- The intersection `lorentzConeSet ∩ lowerHalfSpaceR3` has nonempty interior in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem interior_inter_lorentzConeSet_lowerHalfSpaceR3_nonempty :
    (interior (lorentzConeSet ∩ lowerHalfSpaceR3)).Nonempty :=
  ⟨interiorCenterR3, mem_interior_iff_mem_nhds.2
    (Metric.mem_nhds_iff.2 ⟨1 / 10, by norm_num, ball_interiorCenterR3_subset_inter⟩)⟩

/-- The origin belongs to `interior (lorentzConeSet - lowerHalfSpaceR3)`. -/
theorem zero_mem_interior_sub_lorentzConeSet_lowerHalfSpaceR3 :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (lorentzConeSet - lowerHalfSpaceR3) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 10, by norm_num, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hq_mem := ball_interiorCenterR3_subset_inter (Metric.mem_ball_self (by norm_num))
  have hqx_mem := ball_interiorCenterR3_subset_inter (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hx)
  exact ⟨interiorCenterR3 + x, hqx_mem.1, interiorCenterR3, hq_mem.2,
    add_sub_cancel_left interiorCenterR3 x⟩

private theorem isBoundedlyRegularPair_of_interior_inter_nonempty
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A B : Set H} (hAcl : IsClosed A) (hAconv : Convex ℝ A)
    (hBcl : IsClosed B) (hBconv : Convex ℝ B) (hint : (interior (A ∩ B)).Nonempty) :
    IsBoundedlyRegularPair A B := by
  obtain ⟨q₀, hq₀⟩ := hint
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hq₀)
  let ρ : ℝ := ε₀ / 2
  have hρ : 0 < ρ := half_pos hε₀
  have hcb : Metric.closedBall q₀ ρ ⊆ A ∩ B :=
    (Metric.closedBall_subset_ball (half_lt_self hε₀)).trans hball
  have hAB : (A ∩ B).Nonempty := ⟨q₀, hcb (Metric.mem_closedBall_self hρ.le)⟩
  have hAne : A.Nonempty := hAB.mono Set.inter_subset_left
  have hBne : B.Nonempty := hAB.mono Set.inter_subset_right
  have hEeq : bestApproxLeft A B = A ∩ B := bestApproxLeft_eq_inter_of_nonempty hAB hBcl
  have hFeq : bestApproxRight A B = A ∩ B := bestApproxRight_eq_inter_of_nonempty hAB hAcl
  have hv : displacementVec A B = 0 := displacementVec_eq_zero_of_inter_nonempty hAB hAconv hBconv
  refine isBoundedlyRegularPair_iff.2
    ⟨hAne, hAcl, hAconv, hBne, hBcl, hBconv, hEeq ▸ hAB, hFeq ▸ hAB, fun r hr ε hε ↦ ?_⟩
  let R : ℝ := r + ‖q₀‖ + 1
  have hR_pos : 0 < R := by positivity
  let t : ℝ := min (ε / R) (1 / 2)
  have ht_pos : 0 < t := lt_min (div_pos hε hR_pos) (by norm_num)
  have ht1_nn : 0 ≤ 1 - t := sub_nonneg.2 ((min_le_right _ _).trans (by norm_num))
  refine ⟨t * ρ, mul_pos ht_pos hρ, fun x hxr hx ↦ ?_⟩
  rw [hv, sub_singleton_zero] at hx
  let y : H := (1 - t) • x + t • q₀
  have hmem_of : ∀ S : Set H, S.Nonempty → IsClosed S → Convex ℝ S →
      Metric.closedBall q₀ ρ ⊆ S → infDist x S ≤ t * ρ → y ∈ S := by
    intro S hSne hScl hSconv hSball hdS
    let s := metricProj S x
    have hs_mem : s ∈ S := metricProj_mem hSne hScl hSconv x
    have hxs : ‖x - s‖ ≤ t * ρ := (norm_sub_metricProj_eq_infDist hSne hScl hSconv x).trans_le hdS
    let z : H := q₀ + (t⁻¹ * (1 - t)) • (x - s)
    have hz_ball : z ∈ Metric.closedBall q₀ ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 ht_pos.le) ht1_nn)]
      have h1 : t⁻¹ * (1 - t) * ‖x - s‖ ≤ t⁻¹ * (t * ρ) :=
        calc t⁻¹ * (1 - t) * ‖x - s‖ ≤ t⁻¹ * 1 * (t * ρ) := by gcongr; linarith
          _ = t⁻¹ * (t * ρ) := by ring
      rwa [inv_mul_cancel_left₀ ht_pos.ne'] at h1
    have hy_eq : y = (1 - t) • s + t • z := by
      dsimp only [y, z]; rw [smul_add, smul_smul, mul_inv_cancel_left₀ ht_pos.ne', smul_sub]; abel
    exact hy_eq ▸ hSconv hs_mem (hSball hz_ball) ht1_nn ht_pos.le (sub_add_cancel 1 t)
  have hy_AB : y ∈ A ∩ B :=
    ⟨hmem_of A hAne hAcl hAconv (hcb.trans Set.inter_subset_left) ((le_max_left _ _).trans hx),
      hmem_of B hBne hBcl hBconv (hcb.trans Set.inter_subset_right) ((le_max_right _ _).trans hx)⟩
  rw [hEeq]
  refine (infDist_le_dist_of_mem hy_AB).trans ?_
  have hxy : x - y = t • (x - q₀) := by dsimp only [y]; rw [sub_smul, one_smul, smul_sub]; abel
  rw [dist_eq_norm, hxy, norm_smul, Real.norm_of_nonneg ht_pos.le]
  rw [Metric.mem_closedBall, dist_zero_right] at hxr
  have hxq : ‖x - q₀‖ ≤ R := (norm_sub_le x q₀).trans (by dsimp [R]; linarith)
  calc t * ‖x - q₀‖ ≤ (ε / R) * R :=
      mul_le_mul (min_le_left _ _) hxq (norm_nonneg _) (div_pos hε hR_pos).le
    _ = ε := div_mul_cancel₀ ε hR_pos.ne'

/-- `(lorentzConeSet, lowerHalfSpaceR3)` is boundedly regular. -/
theorem isBoundedlyRegularPair_lorentzConeSet_lowerHalfSpaceR3 :
    IsBoundedlyRegularPair lorentzConeSet lowerHalfSpaceR3 :=
  isBoundedlyRegularPair_of_interior_inter_nonempty isClosed_lorentzConeSet convex_lorentzConeSet
    isClosed_lowerHalfSpaceR3 convex_lowerHalfSpaceR3
    interior_inter_lorentzConeSet_lowerHalfSpaceR3_nonempty

/-- `(lorentzConeSet, lowerHalfSpaceR3)` is $d$-stable (`IsDStablePair`). -/
theorem isDStablePair_lorentzConeSet_lowerHalfSpaceR3 :
    IsDStablePair lorentzConeSet lowerHalfSpaceR3 :=
  isDStablePair_of_interior_inter_nonempty isClosed_lorentzConeSet convex_lorentzConeSet
    isClosed_lowerHalfSpaceR3 convex_lowerHalfSpaceR3
    interior_inter_lorentzConeSet_lowerHalfSpaceR3_nonempty

/-- `(lorentzConeSet, lowerHalfSpaceR3)` is not globally regular (`¬ IsRegularPair`). -/
theorem not_isRegularPair_lorentzConeSet_lowerHalfSpaceR3 :
    ¬ IsRegularPair lorentzConeSet lowerHalfSpaceR3 := by
  intro hreg
  obtain ⟨_, _, _, _, _, _, _, _, hmod⟩ := isRegularPair_iff.1 hreg
  obtain ⟨δ, hδ, hδ_imp⟩ := hmod (1 / 3) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt ((3 / δ) ^ 2)
  let s : ℝ := Real.sqrt ((n : ℝ) + 1)
  have hs_ge_one : 1 ≤ s := Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hs_sq : s ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have h3_le : 3 / δ ≤ s := by rw [Real.le_sqrt (by positivity) (by positivity)]; linarith
  have hδs : 3 ≤ s * δ := (div_le_iff₀ hδ).1 h3_le
  let t : ℝ := (2 * s + 1) / ((n : ℝ) + 1)
  have ht_nn : 0 ≤ t := by positivity
  have ht_le_δ : t ≤ δ := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1), ← hs_sq]; nlinarith
  let w : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![(n : ℝ), s + 1, 0]
  let a : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![(n : ℝ), s + 1, t]
  have hwB : w ∈ lowerHalfSpaceR3 := by simp [w]
  have haA : a ∈ lorentzConeSet := by
    rw [mem_lorentzConeSet_iff_sq]
    have ha0 : a 0 = (n : ℝ) := rfl
    have ha1 : a 1 = s + 1 := rfl
    have ha2 : a 2 = t := rfl
    rw [ha0, ha1, ha2]
    refine ⟨by positivity, by positivity, ?_⟩
    have hmul : ((n : ℝ) + 1) * (t + 1) = 2 * s + 1 + ((n : ℝ) + 1) := by
      dsimp only [t]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
    nlinarith [hs_sq]
  have hwa_norm : dist w a ≤ δ := by
    rw [dist_eq_norm]
    have hsq : ‖w - a‖ ^ 2 = t ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have hw0 : (w - a) 0 = 0 := sub_self _
      have hw1 : (w - a) 1 = 0 := sub_self _
      have hw2 : (w - a) 2 = -t := zero_sub t
      rw [hw0, hw1, hw2]; ring
    have hle : ‖w - a‖ ^ 2 ≤ δ ^ 2 := hsq ▸ pow_le_pow_left₀ ht_nn ht_le_δ 2
    nlinarith [norm_nonneg (w - a)]
  have hv : displacementVec lorentzConeSet lowerHalfSpaceR3 = 0 :=
    displacementVec_eq_zero_of_inter_nonempty inter_lorentzConeSet_lowerHalfSpaceR3_nonempty
      convex_lorentzConeSet convex_lowerHalfSpaceR3
  have hEeq : bestApproxLeft lorentzConeSet lowerHalfSpaceR3 =
      lorentzConeSet ∩ lowerHalfSpaceR3 :=
    bestApproxLeft_eq_inter_of_nonempty inter_lorentzConeSet_lowerHalfSpaceR3_nonempty
      isClosed_lowerHalfSpaceR3
  have hdA : infDist w lorentzConeSet ≤ δ := (infDist_le_dist_of_mem haA).trans hwa_norm
  have hdB : infDist w (lowerHalfSpaceR3 - {displacementVec lorentzConeSet lowerHalfSpaceR3}) ≤
      δ := by rw [hv, sub_singleton_zero, infDist_zero_of_mem hwB]; exact hδ.le
  have hub : infDist w (lorentzConeSet ∩ lowerHalfSpaceR3) ≤ 1 / 3 :=
    hEeq ▸ hδ_imp w (max_le hdA hdB)
  have hlb : 1 / 2 ≤ infDist w (lorentzConeSet ∩ lowerHalfSpaceR3) := by
    rw [Metric.le_infDist inter_lorentzConeSet_lowerHalfSpaceR3_nonempty]
    intro u ⟨huA, huB⟩
    obtain ⟨hu0, _, husq⟩ := mem_lorentzConeSet_iff_sq.1 huA
    rw [mem_lowerHalfSpaceR3_iff] at huB
    have hu1_le : u 1 ≤ Real.sqrt (u 0 + 1) :=
      (le_abs_self (u 1)).trans (Real.sqrt_sq_eq_abs (u 1) ▸ Real.sqrt_le_sqrt (by nlinarith))
    rw [dist_eq_norm]
    rcases le_or_gt (u 0) ((n : ℝ) + 1 / 2) with hle0 | hgt0
    · have hsqrt_ub : Real.sqrt (u 0 + 1) ≤ s + 1 / 4 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith [hs_sq, hs_ge_one]
      have hc1 : ‖(w - u) 1‖ ≤ ‖w - u‖ := PiLp.norm_apply_le _ 1
      have hw1 : w 1 = s + 1 := rfl
      rw [PiLp.sub_apply, hw1, Real.norm_eq_abs] at hc1
      linarith [le_abs_self (s + 1 - u 1)]
    · have hc0 : ‖(w - u) 0‖ ≤ ‖w - u‖ := PiLp.norm_apply_le _ 0
      have hw0 : w 0 = (n : ℝ) := rfl
      rw [PiLp.sub_apply, hw0, Real.norm_eq_abs] at hc0
      linarith [neg_le_abs ((n : ℝ) - u 0)]
  linarith

/-- Bundled counterexample in `EuclideanSpace ℝ (Fin 3)`: there exist nonempty closed convex sets
`A, B` with nonempty intersection, nonempty best approximation sets, `0 ∈ interior (A - B)`, and
`IsDStablePair A B`, yet `¬ IsRegularPair A B`. -/
theorem exists_isDStablePair_inter_nonempty_and_not_isRegularPair :
    ∃ A B : Set (EuclideanSpace ℝ (Fin 3)),
      A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ B.Nonempty ∧ IsClosed B ∧ Convex ℝ B ∧
      (A ∩ B).Nonempty ∧ (bestApproxLeft A B).Nonempty ∧ (bestApproxRight A B).Nonempty ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (A - B) ∧
      IsDStablePair A B ∧ ¬ IsRegularPair A B := by
  have hAB := inter_lorentzConeSet_lowerHalfSpaceR3_nonempty
  exact ⟨lorentzConeSet, lowerHalfSpaceR3,
    lorentzConeSet_nonempty, isClosed_lorentzConeSet, convex_lorentzConeSet,
    lowerHalfSpaceR3_nonempty, isClosed_lowerHalfSpaceR3, convex_lowerHalfSpaceR3, hAB,
    (bestApproxLeft_eq_inter_of_nonempty hAB isClosed_lowerHalfSpaceR3).symm ▸ hAB,
    (bestApproxRight_eq_inter_of_nonempty hAB isClosed_lorentzConeSet).symm ▸ hAB,
    zero_mem_interior_sub_lorentzConeSet_lowerHalfSpaceR3,
    isDStablePair_lorentzConeSet_lowerHalfSpaceR3,
    not_isRegularPair_lorentzConeSet_lowerHalfSpaceR3⟩

/-! ### 2. Infinite-Dimensional Separable Hilbert-Space Witnesses in `lp (fun _ : ℕ ↦ ℝ) 2` -/

private theorem abs_apply_le_norm_l2 (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using
    lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x i

private theorem norm_single_l2 (i : ℕ) (c : ℝ) :
    ‖(lp.single 2 i c : lp (fun _ : ℕ ↦ ℝ) 2)‖ = |c| := by
  rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) i c, Real.norm_eq_abs]

private theorem l2_add_apply (x y : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) : (x + y) k = x k + y k := rfl
private theorem l2_sub_apply (x y : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) : (x - y) k = x k - y k := rfl
private theorem l2_neg_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) : (-x) k = -(x k) := rfl
private theorem l2_smul_apply (c : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    (c • x) k = c * x k := rfl

private theorem l2_single_apply (i k : ℕ) (c : ℝ) :
    (lp.single 2 i c : lp (fun _ : ℕ ↦ ℝ) 2) k = if k = i then c else 0 := by
  rw [lp.single_apply, Pi.single_apply]

private theorem l2_single_apply_self (i : ℕ) (c : ℝ) :
    (lp.single 2 i c : lp (fun _ : ℕ ↦ ℝ) 2) i = c :=
  lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 i c

/-! #### 2a. Witness 1: Infinite-Dimensional Regular and $d$-Stable Pair With Bounded `E, F` -/

/-- Closed hyperplane `{x | x 0 = 0}` of codimension `1` in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def l2CoordZeroHyperplane : Set (lp (fun _ : ℕ ↦ ℝ) 2) := {x | x 0 = 0}
/-- Definitional unfolding of `l2CoordZeroHyperplane`. -/
theorem l2CoordZeroHyperplane_def :
    l2CoordZeroHyperplane = {x : lp (fun _ : ℕ ↦ ℝ) 2 | x 0 = 0} := rfl
/-- Membership characterization of `l2CoordZeroHyperplane`. -/
@[simp, grind =] theorem mem_l2CoordZeroHyperplane_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ l2CoordZeroHyperplane ↔ x 0 = 0 := Iff.rfl

/-- Closed coordinate line `{x | ∀ k, 1 ≤ k → x k = 0}` spanned by `lp.single 2 0 1` in
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
def l2CoordZeroLine : Set (lp (fun _ : ℕ ↦ ℝ) 2) := {x | ∀ k : ℕ, 1 ≤ k → x k = 0}
/-- Definitional unfolding of `l2CoordZeroLine`. -/
theorem l2CoordZeroLine_def :
    l2CoordZeroLine = {x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ k : ℕ, 1 ≤ k → x k = 0} := rfl
/-- Membership characterization of `l2CoordZeroLine`. -/
@[simp, grind =] theorem mem_l2CoordZeroLine_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ l2CoordZeroLine ↔ ∀ k : ℕ, 1 ≤ k → x k = 0 := Iff.rfl

/-- `l2CoordZeroHyperplane` is nonempty. -/
theorem l2CoordZeroHyperplane_nonempty : l2CoordZeroHyperplane.Nonempty := ⟨0, rfl⟩
/-- `l2CoordZeroHyperplane` is closed in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isClosed_l2CoordZeroHyperplane : IsClosed l2CoordZeroHyperplane :=
  isClosed_eq (lp.lipschitzWith_one_eval 2 0).continuous continuous_const
/-- `l2CoordZeroHyperplane` is convex in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem convex_l2CoordZeroHyperplane : Convex ℝ l2CoordZeroHyperplane := by
  intro x hx y hy a b _ _ _
  rw [mem_l2CoordZeroHyperplane_iff] at hx hy ⊢
  rw [l2_add_apply, l2_smul_apply, l2_smul_apply, hx, hy]; ring

/-- `l2CoordZeroLine` is nonempty. -/
theorem l2CoordZeroLine_nonempty : l2CoordZeroLine.Nonempty := ⟨0, fun _ _ ↦ rfl⟩
/-- `l2CoordZeroLine` is closed in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isClosed_l2CoordZeroLine : IsClosed l2CoordZeroLine := by
  have heq : l2CoordZeroLine =
      ⋂ k : ℕ, ⋂ (_ : 1 ≤ k), {x : lp (fun _ : ℕ ↦ ℝ) 2 | x k = 0} := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
    isClosed_eq (lp.lipschitzWith_one_eval 2 k).continuous continuous_const
/-- `l2CoordZeroLine` is convex in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem convex_l2CoordZeroLine : Convex ℝ l2CoordZeroLine := by
  intro x hx y hy a b _ _ _ k hk
  rw [l2_add_apply, l2_smul_apply, l2_smul_apply, hx k hk, hy k hk]; ring

/-- `l2CoordZeroHyperplane` is unbounded in `lp (fun _ : ℕ ↦ ℝ) 2` (witnessed along infinitely many
basis coordinates `lp.single 2 (n + 1) n`). -/
theorem not_isBounded_l2CoordZeroHyperplane :
    ¬ Bornology.IsBounded l2CoordZeroHyperplane := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 0)
  let v : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (n + 1) (n : ℝ)
  have hv_mem : v ∈ l2CoordZeroHyperplane := by
    rw [mem_l2CoordZeroHyperplane_iff, l2_single_apply, ite_eq_right_iff]
    exact fun h0 ↦ absurd h0 (Nat.zero_ne_add_one n)
  have hv_ball := hR hv_mem
  rw [Metric.mem_closedBall, dist_zero_right, norm_single_l2,
    abs_of_nonneg (Nat.cast_nonneg n)] at hv_ball
  linarith [le_max_left R 0]

/-- `l2CoordZeroHyperplane ∩ l2CoordZeroLine = {0}`. -/
theorem inter_l2CoordZeroHyperplane_l2CoordZeroLine :
    l2CoordZeroHyperplane ∩ l2CoordZeroLine = {0} := by
  ext x
  simp only [Set.mem_inter_iff, mem_l2CoordZeroHyperplane_iff, mem_l2CoordZeroLine_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hx0, hxk⟩ ↦ lp.ext (funext fun k ↦ ?_), fun h ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact hx0
    · exact hxk k hk
  · subst h; exact ⟨rfl, fun _ _ ↦ rfl⟩

/-- Left best approximation set for `(l2CoordZeroHyperplane, l2CoordZeroLine)` is `{0}`. -/
theorem bestApproxLeft_l2CoordZeroHyperplane_l2CoordZeroLine :
    bestApproxLeft l2CoordZeroHyperplane l2CoordZeroLine = {0} := by
  have hAB : (l2CoordZeroHyperplane ∩ l2CoordZeroLine).Nonempty :=
    inter_l2CoordZeroHyperplane_l2CoordZeroLine ▸ Set.singleton_nonempty 0
  rw [bestApproxLeft_eq_inter_of_nonempty hAB isClosed_l2CoordZeroLine,
    inter_l2CoordZeroHyperplane_l2CoordZeroLine]
/-- Right best approximation set for `(l2CoordZeroHyperplane, l2CoordZeroLine)` is `{0}`. -/
theorem bestApproxRight_l2CoordZeroHyperplane_l2CoordZeroLine :
    bestApproxRight l2CoordZeroHyperplane l2CoordZeroLine = {0} := by
  have hAB : (l2CoordZeroHyperplane ∩ l2CoordZeroLine).Nonempty :=
    inter_l2CoordZeroHyperplane_l2CoordZeroLine ▸ Set.singleton_nonempty 0
  rw [bestApproxRight_eq_inter_of_nonempty hAB isClosed_l2CoordZeroHyperplane,
    inter_l2CoordZeroHyperplane_l2CoordZeroLine]
/-- `bestApproxLeft l2CoordZeroHyperplane l2CoordZeroLine` is bounded. -/
theorem isBounded_bestApproxLeft_l2CoordZeroHyperplane_l2CoordZeroLine :
    Bornology.IsBounded (bestApproxLeft l2CoordZeroHyperplane l2CoordZeroLine) := by
  rw [bestApproxLeft_l2CoordZeroHyperplane_l2CoordZeroLine]; exact Bornology.isBounded_singleton
/-- `bestApproxRight l2CoordZeroHyperplane l2CoordZeroLine` is bounded. -/
theorem isBounded_bestApproxRight_l2CoordZeroHyperplane_l2CoordZeroLine :
    Bornology.IsBounded (bestApproxRight l2CoordZeroHyperplane l2CoordZeroLine) := by
  rw [bestApproxRight_l2CoordZeroHyperplane_l2CoordZeroLine]; exact Bornology.isBounded_singleton

/-- `(l2CoordZeroHyperplane, l2CoordZeroLine)` is a regular pair in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isRegularPair_l2CoordZeroHyperplane_l2CoordZeroLine :
    IsRegularPair l2CoordZeroHyperplane l2CoordZeroLine := by
  have hAB : (l2CoordZeroHyperplane ∩ l2CoordZeroLine).Nonempty :=
    inter_l2CoordZeroHyperplane_l2CoordZeroLine ▸ Set.singleton_nonempty 0
  have hv : displacementVec l2CoordZeroHyperplane l2CoordZeroLine = 0 :=
    displacementVec_eq_zero_of_inter_nonempty hAB
      convex_l2CoordZeroHyperplane convex_l2CoordZeroLine
  refine isRegularPair_iff.2
    ⟨l2CoordZeroHyperplane_nonempty, isClosed_l2CoordZeroHyperplane, convex_l2CoordZeroHyperplane,
      l2CoordZeroLine_nonempty, isClosed_l2CoordZeroLine, convex_l2CoordZeroLine,
      bestApproxLeft_l2CoordZeroHyperplane_l2CoordZeroLine ▸ Set.singleton_nonempty 0,
      bestApproxRight_l2CoordZeroHyperplane_l2CoordZeroLine ▸ Set.singleton_nonempty 0,
      fun ε hε ↦ ⟨ε / 2, half_pos hε, fun x hx ↦ ?_⟩⟩
  rw [hv, sub_singleton_zero] at hx
  rw [bestApproxLeft_l2CoordZeroHyperplane_l2CoordZeroLine, Metric.infDist_singleton,
    dist_zero_right]
  let pB : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (x 0)
  let pA : lp (fun _ : ℕ ↦ ℝ) 2 := x - pB
  have hpA0 : pA 0 = 0 := by rw [l2_sub_apply, l2_single_apply_self, sub_self]
  have horth_c : ∀ c : ℝ, ⟪(lp.single 2 0 c : lp (fun _ : ℕ ↦ ℝ) 2), pA⟫ = 0 := fun c ↦ by
    rw [lp.inner_single_left, hpA0, inner_zero_right]
  have hx_pyth : ‖x‖ ^ 2 = ‖pB‖ ^ 2 + ‖pA‖ ^ 2 := by
    have hsq := norm_add_sq_real pB pA
    rw [add_sub_cancel pB x, horth_c (x 0)] at hsq; linarith
  have hpB_le : ‖pB‖ ≤ infDist x l2CoordZeroHyperplane := by
    rw [Metric.le_infDist l2CoordZeroHyperplane_nonempty]
    intro a ha; rw [mem_l2CoordZeroHyperplane_iff] at ha
    rw [dist_eq_norm, norm_single_l2]
    have hc0 := abs_apply_le_norm_l2 (x - a) 0
    rwa [l2_sub_apply, ha, sub_zero] at hc0
  have hpA_le : ‖pA‖ ≤ infDist x l2CoordZeroLine := by
    rw [Metric.le_infDist l2CoordZeroLine_nonempty]
    intro b hb; rw [mem_l2CoordZeroLine_iff] at hb
    have hb_eq : b = lp.single 2 0 (b 0) := by
      refine lp.ext (funext fun k ↦ ?_)
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact (l2_single_apply_self 0 (b 0)).symm
      · rw [hb k hk, lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 0 (b 0) (Nat.ne_of_gt hk)]
    have hxb : x - b = lp.single 2 0 (x 0 - b 0) + pA := by
      conv_lhs => rw [hb_eq]
      change x - lp.single 2 0 (b 0) = lp.single 2 0 (x 0 - b 0) + (x - lp.single 2 0 (x 0))
      rw [lp.single_sub]; abel
    have hsq := norm_add_sq_real (lp.single 2 0 (x 0 - b 0) : lp (fun _ : ℕ ↦ ℝ) 2) pA
    rw [← hxb, horth_c (x 0 - b 0)] at hsq; rw [dist_eq_norm]
    have hle_sq : ‖pA‖ ^ 2 ≤ ‖x - b‖ ^ 2 := by
      linarith [sq_nonneg ‖(lp.single 2 0 (x 0 - b 0) : lp (fun _ : ℕ ↦ ℝ) 2)‖]
    nlinarith [norm_nonneg pA, norm_nonneg (x - b)]
  have hd1 : ‖pB‖ ≤ ε / 2 := hpB_le.trans ((le_max_left _ _).trans hx)
  have hd2 : ‖pA‖ ≤ ε / 2 := hpA_le.trans ((le_max_right _ _).trans hx)
  have hnorm_sq : ‖x‖ ^ 2 ≤ ε ^ 2 := by nlinarith [norm_nonneg pB, norm_nonneg pA]
  nlinarith [norm_nonneg x]

/-- `(l2CoordZeroHyperplane, l2CoordZeroLine)` is $d$-stable in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isDStablePair_l2CoordZeroHyperplane_l2CoordZeroLine :
    IsDStablePair l2CoordZeroHyperplane l2CoordZeroLine :=
  isDStablePair_of_isRegularPair_of_isBounded
    isRegularPair_l2CoordZeroHyperplane_l2CoordZeroLine
    isBounded_bestApproxLeft_l2CoordZeroHyperplane_l2CoordZeroLine
    isBounded_bestApproxRight_l2CoordZeroHyperplane_l2CoordZeroLine

/-! #### 2b. Witness 2: Infinite-Dimensional Separated Non-Regular Pair (`A ∩ B = ∅`) -/

/-- Shifted rotated second-order cone in `lp (fun _ : ℕ ↦ ℝ) 2`:
`{x | 0 ≤ x 0 + 1 ∧ 0 ≤ x 2 ∧ √(4 (x 1)² + (x 0 + 1 - x 2)²) ≤ x 0 + 1 + x 2}`. -/
def l2RotatedCone : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {x | 0 ≤ x 0 + 1 ∧ 0 ≤ x 2 ∧
    Real.sqrt (4 * (x 1) ^ 2 + (x 0 + 1 - x 2) ^ 2) ≤ x 0 + 1 + x 2}
/-- Definitional unfolding of `l2RotatedCone`. -/
theorem l2RotatedCone_def :
    l2RotatedCone =
      {x : lp (fun _ : ℕ ↦ ℝ) 2 | 0 ≤ x 0 + 1 ∧ 0 ≤ x 2 ∧
        Real.sqrt (4 * (x 1) ^ 2 + (x 0 + 1 - x 2) ^ 2) ≤ x 0 + 1 + x 2} := rfl
/-- Membership characterization of `l2RotatedCone`. -/
@[simp, grind =] theorem mem_l2RotatedCone_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ l2RotatedCone ↔
      0 ≤ x 0 + 1 ∧ 0 ≤ x 2 ∧
        Real.sqrt (4 * (x 1) ^ 2 + (x 0 + 1 - x 2) ^ 2) ≤ x 0 + 1 + x 2 := Iff.rfl

/-- Quadratic characterization of `l2RotatedCone`:
`0 ≤ x 0 + 1 ∧ 0 ≤ x 2 ∧ (x 1) ^ 2 ≤ (x 0 + 1) * x 2`. -/
theorem mem_l2RotatedCone_iff_sq {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ l2RotatedCone ↔
      0 ≤ x 0 + 1 ∧ 0 ≤ x 2 ∧ (x 1) ^ 2 ≤ (x 0 + 1) * x 2 := by
  rw [mem_l2RotatedCone_iff]
  refine and_congr_right fun hx0 ↦ and_congr_right fun hx2 ↦ ?_
  rw [Real.sqrt_le_left (by linarith)]
  have hid : (x 0 + 1 + x 2) ^ 2 - (4 * (x 1) ^ 2 + (x 0 + 1 - x 2) ^ 2) =
      4 * ((x 0 + 1) * x 2 - (x 1) ^ 2) := by ring
  constructor <;> intro h <;> linarith

/-- Closed half-space `{x | x 2 ≤ -1}` in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def l2SeparatedHalfSpace : Set (lp (fun _ : ℕ ↦ ℝ) 2) := {x | x 2 ≤ -1}
/-- Definitional unfolding of `l2SeparatedHalfSpace`. -/
theorem l2SeparatedHalfSpace_def :
    l2SeparatedHalfSpace = {x : lp (fun _ : ℕ ↦ ℝ) 2 | x 2 ≤ -1} := rfl
/-- Membership characterization of `l2SeparatedHalfSpace`. -/
@[simp, grind =] theorem mem_l2SeparatedHalfSpace_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ l2SeparatedHalfSpace ↔ x 2 ≤ -1 := Iff.rfl

/-- The origin belongs to `l2RotatedCone`. -/
theorem zero_mem_l2RotatedCone : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ l2RotatedCone := by
  rw [mem_l2RotatedCone_iff_sq]; simp
/-- `l2RotatedCone` is nonempty. -/
theorem l2RotatedCone_nonempty : l2RotatedCone.Nonempty := ⟨0, zero_mem_l2RotatedCone⟩
/-- `l2RotatedCone` is closed in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isClosed_l2RotatedCone : IsClosed l2RotatedCone := by
  have heq : l2RotatedCone =
      {x : lp (fun _ : ℕ ↦ ℝ) 2 | 0 ≤ x 0 + 1} ∩
      ({x | 0 ≤ x 2} ∩ {x | (x 1) ^ 2 ≤ (x 0 + 1) * x 2}) := by
    ext x; exact mem_l2RotatedCone_iff_sq
  have hc (i : ℕ) : Continuous (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x i) :=
    (lp.lipschitzWith_one_eval 2 i).continuous
  exact heq ▸ (isClosed_le continuous_const ((hc 0).add continuous_const)).inter
    ((isClosed_le continuous_const (hc 2)).inter
      (isClosed_le ((hc 1).pow 2) (((hc 0).add continuous_const).mul (hc 2))))

private noncomputable def l2RotatedVec2 (x : lp (fun _ : ℕ ↦ ℝ) 2) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2 * x 1, x 0 + 1 - x 2]

private theorem norm_l2RotatedVec2 (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖l2RotatedVec2 x‖ = Real.sqrt (4 * (x 1) ^ 2 + (x 0 + 1 - x 2) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : l2RotatedVec2 x 0 = 2 * x 1 := rfl
  have h1 : l2RotatedVec2 x 1 = x 0 + 1 - x 2 := rfl
  rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; congr 1; ring

/-- `l2RotatedCone` is convex in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem convex_l2RotatedCone : Convex ℝ l2RotatedCone := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx2, hxn⟩ := mem_l2RotatedCone_iff.1 hx
  obtain ⟨hy0, hy2, hyn⟩ := mem_l2RotatedCone_iff.1 hy
  have haff : l2RotatedVec2 (a • x + b • y) = a • l2RotatedVec2 x + b • l2RotatedVec2 y := by
    ext i; fin_cases i
    · change 2 * (a • x + b • y) 1 = a * (2 * x 1) + b * (2 * y 1)
      rw [l2_add_apply, l2_smul_apply, l2_smul_apply]; ring
    · change (a • x + b • y) 0 + 1 - (a • x + b • y) 2 =
        a * (x 0 + 1 - x 2) + b * (y 0 + 1 - y 2)
      rw [l2_add_apply, l2_add_apply, l2_smul_apply, l2_smul_apply, l2_smul_apply, l2_smul_apply]
      calc a * x 0 + b * y 0 + 1 - (a * x 2 + b * y 2)
          = a * x 0 + b * y 0 + (a + b) - (a * x 2 + b * y 2) := by rw [hab]
        _ = a * (x 0 + 1 - x 2) + b * (y 0 + 1 - y 2) := by ring
  refine mem_l2RotatedCone_iff.2 ⟨?_, ?_, ?_⟩
  · rw [l2_add_apply, l2_smul_apply, l2_smul_apply]
    calc (0 : ℝ) ≤ a * (x 0 + 1) + b * (y 0 + 1) := by positivity
      _ = a * x 0 + b * y 0 + (a + b) := by ring
      _ = a * x 0 + b * y 0 + 1 := by rw [hab]
  · rw [l2_add_apply, l2_smul_apply, l2_smul_apply]; positivity
  · rw [← norm_l2RotatedVec2, haff]
    calc ‖a • l2RotatedVec2 x + b • l2RotatedVec2 y‖
        ≤ ‖a • l2RotatedVec2 x‖ + ‖b • l2RotatedVec2 y‖ := norm_add_le _ _
      _ = a * ‖l2RotatedVec2 x‖ + b * ‖l2RotatedVec2 y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (x 0 + 1 + x 2) + b * (y 0 + 1 + y 2) := by
          rw [norm_l2RotatedVec2, norm_l2RotatedVec2]
          exact add_le_add (mul_le_mul_of_nonneg_left hxn ha) (mul_le_mul_of_nonneg_left hyn hb)
      _ = (a * x 0 + b * y 0) + (a + b) + (a * x 2 + b * y 2) := by ring
      _ = (a • x + b • y) 0 + 1 + (a • x + b • y) 2 := by
          rw [hab, l2_add_apply, l2_add_apply, l2_smul_apply, l2_smul_apply,
            l2_smul_apply, l2_smul_apply]

private theorem neg_single_two_mem_l2SeparatedHalfSpace :
    -(lp.single 2 2 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) ∈ l2SeparatedHalfSpace := by
  rw [mem_l2SeparatedHalfSpace_iff, l2_neg_apply, l2_single_apply_self]

/-- `l2SeparatedHalfSpace` is nonempty. -/
theorem l2SeparatedHalfSpace_nonempty : l2SeparatedHalfSpace.Nonempty :=
  ⟨-lp.single 2 2 (1 : ℝ), neg_single_two_mem_l2SeparatedHalfSpace⟩
/-- `l2SeparatedHalfSpace` is closed in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isClosed_l2SeparatedHalfSpace : IsClosed l2SeparatedHalfSpace :=
  isClosed_le (lp.lipschitzWith_one_eval 2 2).continuous continuous_const
/-- `l2SeparatedHalfSpace` is convex in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem convex_l2SeparatedHalfSpace : Convex ℝ l2SeparatedHalfSpace := by
  intro x hx y hy a b ha hb hab
  rw [mem_l2SeparatedHalfSpace_iff] at hx hy ⊢
  rw [l2_add_apply, l2_smul_apply, l2_smul_apply]
  calc a * x 2 + b * y 2 ≤ a * (-1) + b * (-1) :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = -(a + b) := by ring
    _ = -1 := by rw [hab]

/-- `l2RotatedCone ∩ l2SeparatedHalfSpace` is empty. -/
theorem inter_l2RotatedCone_l2SeparatedHalfSpace_eq_empty :
    l2RotatedCone ∩ l2SeparatedHalfSpace = ∅ := by
  ext x; simp only [Set.mem_inter_iff, mem_l2RotatedCone_iff_sq, mem_l2SeparatedHalfSpace_iff,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, hx2, _⟩, hxle⟩; linarith

/-- The set-to-set distance between `l2RotatedCone` and `l2SeparatedHalfSpace` equals `1`. -/
theorem setDist_l2RotatedCone_l2SeparatedHalfSpace :
    setDist l2RotatedCone l2SeparatedHalfSpace = 1 := by
  refine le_antisymm ?_ ?_
  · refine (setDist_le_dist zero_mem_l2RotatedCone
      neg_single_two_mem_l2SeparatedHalfSpace).trans_eq ?_
    rw [dist_zero_left, norm_neg, norm_single_l2, abs_one]
  · rw [setDist_eq_infDist_zero_sub l2RotatedCone_nonempty l2SeparatedHalfSpace_nonempty,
      Metric.le_infDist (l2SeparatedHalfSpace_nonempty.sub l2RotatedCone_nonempty)]
    rintro z ⟨b, hb, a, ha, rfl⟩
    rw [mem_l2SeparatedHalfSpace_iff] at hb
    obtain ⟨_, ha2, _⟩ := mem_l2RotatedCone_iff_sq.1 ha
    have hc2 := abs_apply_le_norm_l2 (b - a) 2
    rw [dist_zero_left]; rw [l2_sub_apply] at hc2
    linarith [neg_le_abs (b 2 - a 2)]

/-- Explicit characterization of `bestApproxLeft l2RotatedCone l2SeparatedHalfSpace`:
`{x | 0 ≤ x 0 + 1 ∧ x 1 = 0 ∧ x 2 = 0}`. -/
theorem bestApproxLeft_l2RotatedCone_l2SeparatedHalfSpace :
    bestApproxLeft l2RotatedCone l2SeparatedHalfSpace =
      {x | 0 ≤ x 0 + 1 ∧ x 1 = 0 ∧ x 2 = 0} := by
  ext x; rw [mem_bestApproxLeft_iff, setDist_l2RotatedCone_l2SeparatedHalfSpace, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hxA, hdist⟩
    obtain ⟨hx0, hx2, hxsq⟩ := mem_l2RotatedCone_iff_sq.1 hxA
    have hx2_le : x 2 + 1 ≤ infDist x l2SeparatedHalfSpace := by
      rw [Metric.le_infDist l2SeparatedHalfSpace_nonempty]
      intro b hb; rw [mem_l2SeparatedHalfSpace_iff] at hb; rw [dist_eq_norm]
      have hc2 := abs_apply_le_norm_l2 (x - b) 2; rw [l2_sub_apply] at hc2
      linarith [le_abs_self (x 2 - b 2)]
    have hx2_zero : x 2 = 0 := by linarith
    exact ⟨hx0, by rw [hx2_zero, mul_zero] at hxsq; nlinarith, hx2_zero⟩
  · rintro ⟨hx0, hx1, hx2⟩
    refine ⟨mem_l2RotatedCone_iff_sq.2 ⟨hx0, hx2.ge, by rw [hx1, hx2]; simp⟩, le_antisymm ?_ ?_⟩
    · let b : lp (fun _ : ℕ ↦ ℝ) 2 := x - lp.single 2 2 (1 : ℝ)
      have hb : b ∈ l2SeparatedHalfSpace := by
        rw [mem_l2SeparatedHalfSpace_iff, l2_sub_apply, hx2, l2_single_apply_self]; norm_num
      refine (infDist_le_dist_of_mem hb).trans_eq ?_
      rw [dist_eq_norm, sub_sub_cancel, norm_single_l2, abs_one]
    · rw [Metric.le_infDist l2SeparatedHalfSpace_nonempty]
      intro b hb; rw [mem_l2SeparatedHalfSpace_iff] at hb; rw [dist_eq_norm]
      have hc2 := abs_apply_le_norm_l2 (x - b) 2
      rw [l2_sub_apply, hx2, zero_sub, abs_neg] at hc2
      linarith [neg_le_abs (b 2)]

/-- `bestApproxLeft l2RotatedCone l2SeparatedHalfSpace` is nonempty (`0` belongs to it). -/
theorem bestApproxLeft_l2RotatedCone_l2SeparatedHalfSpace_nonempty :
    (bestApproxLeft l2RotatedCone l2SeparatedHalfSpace).Nonempty := by
  rw [bestApproxLeft_l2RotatedCone_l2SeparatedHalfSpace]; exact ⟨0, by simp⟩
/-- `bestApproxRight l2RotatedCone l2SeparatedHalfSpace` is nonempty
(`-lp.single 2 2 1` belongs to it). -/
theorem bestApproxRight_l2RotatedCone_l2SeparatedHalfSpace_nonempty :
    (bestApproxRight l2RotatedCone l2SeparatedHalfSpace).Nonempty := by
  refine ⟨-lp.single 2 2 (1 : ℝ), mem_bestApproxRight_iff.2
    ⟨neg_single_two_mem_l2SeparatedHalfSpace, ?_⟩⟩
  rw [setDist_l2RotatedCone_l2SeparatedHalfSpace]
  refine le_antisymm ?_ ?_
  · refine (infDist_le_dist_of_mem zero_mem_l2RotatedCone).trans_eq ?_
    rw [dist_zero_right, norm_neg, norm_single_l2, abs_one]
  · rw [Metric.le_infDist l2RotatedCone_nonempty]
    intro a ha; obtain ⟨_, ha2, _⟩ := mem_l2RotatedCone_iff_sq.1 ha; rw [dist_eq_norm]
    have hc2 := abs_apply_le_norm_l2 (-(lp.single 2 2 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) - a) 2
    rw [l2_sub_apply, l2_neg_apply, l2_single_apply_self] at hc2
    linarith [neg_le_abs (-1 - a 2)]
/-- `bestApproxLeft` and `bestApproxRight` for `(l2RotatedCone, l2SeparatedHalfSpace)` are
disjoint. -/
theorem disjoint_bestApprox_l2RotatedCone_l2SeparatedHalfSpace :
    Disjoint (bestApproxLeft l2RotatedCone l2SeparatedHalfSpace)
      (bestApproxRight l2RotatedCone l2SeparatedHalfSpace) :=
  (disjoint_bestApprox_iff_inter_eq_empty
    isClosed_l2RotatedCone isClosed_l2SeparatedHalfSpace).2
    inter_l2RotatedCone_l2SeparatedHalfSpace_eq_empty

private theorem displacementVec_l2RotatedCone_l2SeparatedHalfSpace :
    displacementVec l2RotatedCone l2SeparatedHalfSpace = -lp.single 2 2 (1 : ℝ) := by
  have h0E : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ bestApproxLeft l2RotatedCone l2SeparatedHalfSpace := by
    rw [bestApproxLeft_l2RotatedCone_l2SeparatedHalfSpace]; simp
  have hproj := metricProj_right_of_mem_bestApproxLeft l2RotatedCone_nonempty convex_l2RotatedCone
    l2SeparatedHalfSpace_nonempty isClosed_l2SeparatedHalfSpace convex_l2SeparatedHalfSpace h0E
  rw [zero_add] at hproj; rw [← hproj]; symm
  refine (eq_metricProj_iff_inner_le_zero l2SeparatedHalfSpace_nonempty
    isClosed_l2SeparatedHalfSpace convex_l2SeparatedHalfSpace).2
    ⟨neg_single_two_mem_l2SeparatedHalfSpace, fun b hb ↦ ?_⟩
  rw [mem_l2SeparatedHalfSpace_iff] at hb
  let e₂ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 2 1
  change ⟪0 - (-e₂), b - (-e₂)⟫ ≤ 0
  rw [zero_sub, neg_neg, sub_neg_eq_add, lp.inner_single_left]
  change (b + e₂) 2 * 1 ≤ 0
  rw [l2_add_apply, l2_single_apply_self, mul_one]; linarith

private noncomputable def l2RotatedTestPt (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (n : ℝ) • lp.single 2 0 (1 : ℝ) + lp.single 2 1 (1 : ℝ)

private theorem l2RotatedTestPt_coords_and_infDist {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, l2RotatedTestPt n 1 = 1 ∧ l2RotatedTestPt n 2 = 0 ∧
      infDist (l2RotatedTestPt n) l2RotatedCone ≤ δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have ht_pos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  have ht_le_δ : ((n : ℝ) + 1)⁻¹ ≤ δ := by
    rw [inv_le_comm₀ (by positivity) hδ, ← one_div]; linarith
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 1
  let e₂ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 2 1
  let w := l2RotatedTestPt n
  let a : lp (fun _ : ℕ ↦ ℝ) 2 := w + ((n : ℝ) + 1)⁻¹ • e₂
  have hw (k : ℕ) : w k = (n : ℝ) * (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) := by
    change ((n : ℝ) • e₀ + e₁) k = _
    rw [l2_add_apply, l2_smul_apply, l2_single_apply, l2_single_apply]
  have ha (k : ℕ) : a k = w k + ((n : ℝ) + 1)⁻¹ * (if k = 2 then 1 else 0) := by
    change (w + ((n : ℝ) + 1)⁻¹ • e₂) k = _
    rw [l2_add_apply, l2_smul_apply, l2_single_apply]
  have ha_mem : a ∈ l2RotatedCone := by
    rw [mem_l2RotatedCone_iff_sq]
    have ha0 : a 0 = (n : ℝ) := by rw [ha 0, hw 0]; norm_num
    have ha1 : a 1 = 1 := by rw [ha 1, hw 1]; norm_num
    have ha2 : a 2 = ((n : ℝ) + 1)⁻¹ := by rw [ha 2, hw 2]; norm_num
    rw [ha0, ha1, ha2]
    exact ⟨by positivity, ht_pos.le, by rw [one_pow, mul_inv_cancel₀ (by positivity)]⟩
  refine ⟨n, by rw [hw 1]; norm_num, by rw [hw 2]; norm_num,
    (infDist_le_dist_of_mem ha_mem).trans ?_⟩
  have hdiff : w - a = -(((n : ℝ) + 1)⁻¹ • e₂) := by
    change w - (w + ((n : ℝ) + 1)⁻¹ • e₂) = -(((n : ℝ) + 1)⁻¹ • e₂); abel
  rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_single_l2,
    abs_one, mul_one]
  exact ht_le_δ

/-- `(l2RotatedCone, l2SeparatedHalfSpace)` is not regular in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem not_isRegularPair_l2RotatedCone_l2SeparatedHalfSpace :
    ¬ IsRegularPair l2RotatedCone l2SeparatedHalfSpace := by
  intro hreg
  obtain ⟨_, _, _, _, _, _, _, _, hmod⟩ := isRegularPair_iff.1 hreg
  obtain ⟨δ, hδ, hδ_imp⟩ := hmod (1 / 2) (by norm_num)
  obtain ⟨n, hw1, hw2, hdA⟩ := l2RotatedTestPt_coords_and_infDist hδ
  let w := l2RotatedTestPt n
  let e₂ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 2 1
  have hw_Bv : w ∈ l2SeparatedHalfSpace -
      {displacementVec l2RotatedCone l2SeparatedHalfSpace} := by
    rw [displacementVec_l2RotatedCone_l2SeparatedHalfSpace]
    refine ⟨w - e₂, ?_, -e₂, Set.mem_singleton _, by change (w - e₂) - (-e₂) = w; abel⟩
    rw [mem_l2SeparatedHalfSpace_iff, l2_sub_apply, hw2, l2_single_apply_self]; norm_num
  have hdBv : infDist w (l2SeparatedHalfSpace -
      {displacementVec l2RotatedCone l2SeparatedHalfSpace}) ≤ δ :=
    (infDist_zero_of_mem hw_Bv).trans_le hδ.le
  have hub : infDist w (bestApproxLeft l2RotatedCone l2SeparatedHalfSpace) ≤ 1 / 2 :=
    hδ_imp w (max_le hdA hdBv)
  have hlb : 1 ≤ infDist w (bestApproxLeft l2RotatedCone l2SeparatedHalfSpace) := by
    rw [Metric.le_infDist bestApproxLeft_l2RotatedCone_l2SeparatedHalfSpace_nonempty]
    intro e he; rw [bestApproxLeft_l2RotatedCone_l2SeparatedHalfSpace, Set.mem_ofPred_eq] at he
    have hc1 := abs_apply_le_norm_l2 (w - e) 1
    rw [l2_sub_apply, hw1, he.2.1, sub_zero, abs_one] at hc1; rwa [dist_eq_norm]
  linarith

/-! #### 2c. Witness 3: Infinite-Dimensional Intersecting Non-Regular Pair (`0 ∉ int(A - B)`) -/

/-- Closed half-space `{x | x 2 ≤ 0}` in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def l2ZeroHalfSpace : Set (lp (fun _ : ℕ ↦ ℝ) 2) := {x | x 2 ≤ 0}
/-- Definitional unfolding of `l2ZeroHalfSpace`. -/
theorem l2ZeroHalfSpace_def :
    l2ZeroHalfSpace = {x : lp (fun _ : ℕ ↦ ℝ) 2 | x 2 ≤ 0} := rfl
/-- Membership characterization of `l2ZeroHalfSpace`. -/
@[simp, grind =] theorem mem_l2ZeroHalfSpace_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ l2ZeroHalfSpace ↔ x 2 ≤ 0 := Iff.rfl
/-- `l2ZeroHalfSpace` is nonempty. -/
theorem l2ZeroHalfSpace_nonempty : l2ZeroHalfSpace.Nonempty := ⟨0, by simp⟩
/-- `l2ZeroHalfSpace` is closed in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isClosed_l2ZeroHalfSpace : IsClosed l2ZeroHalfSpace :=
  isClosed_le (lp.lipschitzWith_one_eval 2 2).continuous continuous_const
/-- `l2ZeroHalfSpace` is convex in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem convex_l2ZeroHalfSpace : Convex ℝ l2ZeroHalfSpace := by
  intro x hx y hy a b ha hb _; rw [mem_l2ZeroHalfSpace_iff] at hx hy ⊢
  rw [l2_add_apply, l2_smul_apply, l2_smul_apply]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
/-- `l2RotatedCone ∩ l2ZeroHalfSpace` is nonempty (`0` belongs to it). -/
theorem inter_l2RotatedCone_l2ZeroHalfSpace_nonempty :
    (l2RotatedCone ∩ l2ZeroHalfSpace).Nonempty := ⟨0, zero_mem_l2RotatedCone, by simp⟩

/-- Explicit characterization of `l2RotatedCone ∩ l2ZeroHalfSpace`:
`{x | 0 ≤ x 0 + 1 ∧ x 1 = 0 ∧ x 2 = 0}`. -/
theorem inter_l2RotatedCone_l2ZeroHalfSpace :
    l2RotatedCone ∩ l2ZeroHalfSpace = {x | 0 ≤ x 0 + 1 ∧ x 1 = 0 ∧ x 2 = 0} := by
  ext x; simp only [Set.mem_inter_iff, mem_l2RotatedCone_iff_sq, mem_l2ZeroHalfSpace_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx0, hx2, hxsq⟩, hxle⟩
    have hx2_zero : x 2 = 0 := le_antisymm hxle hx2
    exact ⟨hx0, by rw [hx2_zero, mul_zero] at hxsq; nlinarith, hx2_zero⟩
  · rintro ⟨hx0, hx1, hx2⟩
    exact ⟨⟨hx0, hx2.ge, by rw [hx1, hx2]; simp⟩, hx2.le⟩

/-- `l2RotatedCone ∩ l2ZeroHalfSpace` is unbounded in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem not_isBounded_inter_l2RotatedCone_l2ZeroHalfSpace :
    ¬ Bornology.IsBounded (l2RotatedCone ∩ l2ZeroHalfSpace) := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 0)
  have hv_mem : (lp.single 2 0 (n : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) ∈
      l2RotatedCone ∩ l2ZeroHalfSpace := by
    rw [inter_l2RotatedCone_l2ZeroHalfSpace, Set.mem_ofPred_eq]
    exact ⟨by rw [l2_single_apply_self]; positivity,
      by rw [l2_single_apply]; norm_num, by rw [l2_single_apply]; norm_num⟩
  have hv_ball := hR hv_mem
  rw [Metric.mem_closedBall, dist_zero_right, norm_single_l2,
    abs_of_nonneg (Nat.cast_nonneg n)] at hv_ball
  linarith [le_max_left R 0]

/-- `0` does not belong to `interior (l2RotatedCone - l2ZeroHalfSpace)` in `lp (fun _ : ℕ ↦ ℝ) 2`.
-/
theorem zero_notMem_interior_sub_l2RotatedCone_l2ZeroHalfSpace :
    (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∉ interior (l2RotatedCone - l2ZeroHalfSpace) := by
  intro h0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  let e₂ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 2 1
  let z : lp (fun _ : ℕ ↦ ℝ) 2 := -(r / 2) • e₂
  have hz_ball : z ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]; change ‖-(r / 2) • e₂‖ < r
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr), norm_single_l2, abs_one,
      mul_one]
    exact half_lt_self hr
  obtain ⟨a, ha, b, hb, hab⟩ := hball hz_ball
  obtain ⟨_, ha2, _⟩ := mem_l2RotatedCone_iff_sq.1 ha
  rw [mem_l2ZeroHalfSpace_iff] at hb
  have hz2 : (a - b) 2 = -(r / 2) := by
    have heq : a - b = z := hab
    rw [heq]; change (-(r / 2) • e₂) 2 = -(r / 2)
    rw [l2_smul_apply, l2_single_apply_self, mul_one]
  rw [l2_sub_apply] at hz2; linarith

/-- `(l2RotatedCone, l2ZeroHalfSpace)` is not regular in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem not_isRegularPair_l2RotatedCone_l2ZeroHalfSpace :
    ¬ IsRegularPair l2RotatedCone l2ZeroHalfSpace := by
  intro hreg
  obtain ⟨_, _, _, _, _, _, _, _, hmod⟩ := isRegularPair_iff.1 hreg
  obtain ⟨δ, hδ, hδ_imp⟩ := hmod (1 / 2) (by norm_num)
  obtain ⟨n, hw1, hw2, hdA⟩ := l2RotatedTestPt_coords_and_infDist hδ
  let w := l2RotatedTestPt n
  have hwB : w ∈ l2ZeroHalfSpace := by rw [mem_l2ZeroHalfSpace_iff, hw2]
  have hv : displacementVec l2RotatedCone l2ZeroHalfSpace = 0 :=
    displacementVec_eq_zero_of_inter_nonempty inter_l2RotatedCone_l2ZeroHalfSpace_nonempty
      convex_l2RotatedCone convex_l2ZeroHalfSpace
  have hEeq : bestApproxLeft l2RotatedCone l2ZeroHalfSpace =
      l2RotatedCone ∩ l2ZeroHalfSpace :=
    bestApproxLeft_eq_inter_of_nonempty inter_l2RotatedCone_l2ZeroHalfSpace_nonempty
      isClosed_l2ZeroHalfSpace
  have hdB : infDist w (l2ZeroHalfSpace -
      {displacementVec l2RotatedCone l2ZeroHalfSpace}) ≤ δ := by
    rw [hv, sub_singleton_zero, infDist_zero_of_mem hwB]; exact hδ.le
  have hub : infDist w (l2RotatedCone ∩ l2ZeroHalfSpace) ≤ 1 / 2 :=
    hEeq ▸ hδ_imp w (max_le hdA hdB)
  have hlb : 1 ≤ infDist w (l2RotatedCone ∩ l2ZeroHalfSpace) := by
    rw [Metric.le_infDist inter_l2RotatedCone_l2ZeroHalfSpace_nonempty]
    intro e he; rw [inter_l2RotatedCone_l2ZeroHalfSpace, Set.mem_ofPred_eq] at he
    have hc1 := abs_apply_le_norm_l2 (w - e) 1
    rw [l2_sub_apply, hw1, he.2.1, sub_zero, abs_one] at hc1; rwa [dist_eq_norm]
  linarith

/-- End-to-end application of the separated converse theorem: the infinite-dimensional disjoint pair
`(l2RotatedCone, l2SeparatedHalfSpace)` in `lp (fun _ : ℕ ↦ ℝ) 2` is not $d$-stable. -/
theorem not_isDStablePair_l2RotatedCone_l2SeparatedHalfSpace :
    ¬ IsDStablePair l2RotatedCone l2SeparatedHalfSpace :=
  not_isDStablePair_of_not_isRegularPair_of_disjoint
    l2RotatedCone_nonempty isClosed_l2RotatedCone convex_l2RotatedCone
    l2SeparatedHalfSpace_nonempty isClosed_l2SeparatedHalfSpace convex_l2SeparatedHalfSpace
    bestApproxLeft_l2RotatedCone_l2SeparatedHalfSpace_nonempty
    bestApproxRight_l2RotatedCone_l2SeparatedHalfSpace_nonempty
    disjoint_bestApprox_l2RotatedCone_l2SeparatedHalfSpace
    not_isRegularPair_l2RotatedCone_l2SeparatedHalfSpace

/-- End-to-end application of the intersecting converse theorem: the infinite-dimensional
intersecting pair `(l2RotatedCone, l2ZeroHalfSpace)` in `lp (fun _ : ℕ ↦ ℝ) 2` is not $d$-stable. -/
theorem not_isDStablePair_l2RotatedCone_l2ZeroHalfSpace :
    ¬ IsDStablePair l2RotatedCone l2ZeroHalfSpace :=
  not_isDStablePair_of_not_isRegularPair_of_zero_notMem_interior_sub
    isClosed_l2RotatedCone convex_l2RotatedCone
    isClosed_l2ZeroHalfSpace convex_l2ZeroHalfSpace
    inter_l2RotatedCone_l2ZeroHalfSpace_nonempty
    not_isRegularPair_l2RotatedCone_l2ZeroHalfSpace
    zero_notMem_interior_sub_l2RotatedCone_l2ZeroHalfSpace

end Papers.arxiv_2511_07953
