module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "On a
   geometric extremum problem for convex cones", arXiv:2502.19381,
   https://arxiv.org/abs/2502.19381. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19381.BoundarySegment

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Vanishing Boundary Infimum and Supporting-Hyperplane Helpers

Formalization in Lean with standard axioms of the shared normal-shift / determinant / Hahn–Banach
supporting-hyperplane helpers and Proposition 5(i) (vanishing infimal cross-section volume when no
hyperplane contains a boundary point $A \in \partial K \setminus \{0\}$ in the relative interior of
$\partial K \cap T$).

## Main declarations

* `coercive_of_sphere_lowerBound`, `exists_shift_lowerBound_on_sphere`, `det_sub_inner_smul`,
  `exists_unit_inwardNormal_eq_orthogonal`: shared boundary-normal, sphere-coercivity, and
  rank-one perturbation determinant helpers.
* `infSectionVolume_eq_zero_of_not_exists_boundaryHyperplane`,
  `not_exists_isMinOn_of_not_exists_boundaryHyperplane`: vanishing of $m_A$ and nonexistence of a
  minimizer when no hyperplane $T$ contains $A \in \partial K \setminus \{0\}$ in the relative
  interior of $\partial K \cap T$.

## Source correspondence

Formalizes Proposition 5(i) (`\label{geom5}`) of Section 2 of:
* Oleg Mushkarov and Nikolai Nikolov, *On a geometric extremum problem for convex cones*,
  arXiv:2502.19381 (`cone.tex`, lines 306–373).
-/

@[expose] public section

namespace Papers.arxiv_2502_19381

open MeasureTheory Measure Metric Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### Shared boundary-normal and sphere-coercivity helpers -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Conic coercivity `c * ‖x‖ ≤ ⟪b, x⟫` on `K` follows from a uniform lower bound `c ≤ ⟪b, y⟫`
on the unit sphere slice `(K : Set E) ∩ Metric.sphere (0 : E) 1`. -/
lemma coercive_of_sphere_lowerBound {K : ProperCone ℝ E} {b : E} {c : ℝ}
    (h : ∀ y ∈ (K : Set E) ∩ Metric.sphere (0 : E) 1, c ≤ ⟪b, y⟫) :
    ∀ x ∈ K, c * ‖x‖ ≤ ⟪b, x⟫ := by
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let y : E := ‖x‖⁻¹ • x
    have hy_sph : y ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
    have hby := h y ⟨K.smul_mem hx (inv_nonneg.mpr hnx.le), hy_sph⟩
    rw [real_inner_smul_right] at hby
    have hmul := mul_le_mul_of_nonneg_left hby hnx.le
    rw [← mul_assoc, mul_inv_cancel₀ hnx.ne', one_mul] at hmul
    linarith [mul_comm c ‖x‖]

/-- If `n ∈ ProperCone.innerDual (K : Set E)` and `⟪b₀, y⟫ ≥ δ > 0` on the intersection of
`K ∩ sphere 0 1` with `nᗮ`, then shifting `b₀ + C • n` achieves `⟪b₀ + C • n, y⟫ ≥ δ / 2`
uniformly on all of `K ∩ sphere 0 1` for sufficiently large `C`. -/
lemma exists_shift_lowerBound_on_sphere [FiniteDimensional ℝ E] {K : ProperCone ℝ E}
    {b₀ n : E} {δ : ℝ} (hδ : 0 < δ) (hn_dual : n ∈ ProperCone.innerDual (K : Set E))
    (hbound : ∀ y ∈ (K : Set E) ∩ Metric.sphere (0 : E) 1, ⟪n, y⟫ = 0 → δ ≤ ⟪b₀, y⟫) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      ∀ y ∈ (K : Set E) ∩ Metric.sphere (0 : E) 1, δ / 2 ≤ ⟪b₀ + C • n, y⟫ := by
  let S : Set E := (K : Set E) ∩ Metric.sphere (0 : E) 1 ∩ {y : E | ⟪b₀, y⟫ ≤ δ / 2}
  have hS_comp : IsCompact S := by
    have hcl : IsClosed S :=
      (K.isClosed.inter isClosed_sphere).inter
        (isClosed_le (continuous_const.inner continuous_id) continuous_const)
    exact (isCompact_sphere (0 : E) 1).of_isClosed_subset hcl fun _ hy ↦ hy.1.2
  have hS_pos : ∀ y ∈ S, 0 < ⟪n, y⟫ := by
    intro y hy
    have h0 : 0 ≤ ⟪n, y⟫ := by rw [real_inner_comm]; exact hn_dual hy.1.1
    refine lt_of_le_of_ne h0 fun heq ↦ ?_
    have hle := hbound y hy.1 heq.symm
    have hy2 : ⟪b₀, y⟫ ≤ δ / 2 := hy.2
    linarith
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨1, zero_lt_one, fun C hC y hy ↦ ?_⟩
    have hy_not : y ∉ S := by rw [hS_empty]; exact Set.notMem_empty y
    have hgt : δ / 2 < ⟪b₀, y⟫ := by by_contra hle; exact hy_not ⟨hy, not_lt.mp hle⟩
    have hny : 0 ≤ ⟪n, y⟫ := by rw [real_inner_comm]; exact hn_dual hy.1
    have hC_nonneg : 0 ≤ C := zero_le_one.trans hC
    rw [inner_add_left, real_inner_smul_left]
    linarith [mul_nonneg hC_nonneg hny]
  · have hcont : Continuous fun z : E ↦ ⟪n, z⟫ := continuous_const.inner continuous_id
    obtain ⟨y_min, hy_min_mem, hy_min⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
    let m₀ : ℝ := ⟪n, y_min⟫
    have hm₀_pos : 0 < m₀ := hS_pos y_min hy_min_mem
    have hC₀_pos : 0 < (‖b₀‖ + δ / 2) / m₀ + 1 := by positivity
    refine ⟨(‖b₀‖ + δ / 2) / m₀ + 1, hC₀_pos, fun C hC y hy ↦ ?_⟩
    have hC_nonneg : 0 ≤ C := (hC₀_pos.trans_le hC).le
    by_cases hyS : y ∈ S
    · have hy_n : m₀ ≤ ⟪n, y⟫ := hy_min hyS
      have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy.2
      have hb₀_low : -‖b₀‖ ≤ ⟪b₀, y⟫ := by
        have := (abs_le.mp (abs_real_inner_le_norm b₀ y)).1
        rwa [hy_norm, mul_one] at this
      have hCm : ‖b₀‖ + δ / 2 ≤ C * m₀ := (div_le_iff₀ hm₀_pos).mp (by linarith)
      have hCn : C * m₀ ≤ C * ⟪n, y⟫ := mul_le_mul_of_nonneg_left hy_n hC_nonneg
      rw [inner_add_left, real_inner_smul_left]
      linarith
    · have hgt : δ / 2 < ⟪b₀, y⟫ := by by_contra hle; exact hyS ⟨hy, not_lt.mp hle⟩
      have hny : 0 ≤ ⟪n, y⟫ := by rw [real_inner_comm]; exact hn_dual hy.1
      rw [inner_add_left, real_inner_smul_left]
      linarith [mul_nonneg hC_nonneg hny]

/-- Determinant of the rank-one perturbation `y ↦ y - ⟪b', y⟫ • O` on a finite-dimensional real
inner product space equals `1 - ⟪b', O⟫`. -/
lemma det_sub_inner_smul [FiniteDimensional ℝ E] (b' O : E) :
    LinearMap.det
      ({ toFun := fun y : E ↦ y - ⟪b', y⟫ • O
         map_add' := fun y₁ y₂ ↦ by rw [inner_add_right, add_smul]; abel
         map_smul' := fun r y ↦ by
           rw [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul] } : E →ₗ[ℝ] E) =
      1 - ⟪b', O⟫ := by
  let L : E →ₗ[ℝ] E :=
    { toFun := fun y : E ↦ y - ⟪b', y⟫ • O
      map_add' := fun y₁ y₂ ↦ by rw [inner_add_right, add_smul]; abel
      map_smul' := fun r y ↦ by
        rw [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul] }
  let d : ℕ := Module.finrank ℝ E
  let e : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let u : Fin d → ℝ := fun i ↦ ⟪e i, O⟫
  let v : Fin d → ℝ := fun i ↦ ⟪e i, b'⟫
  have hmat : LinearMap.toMatrix e.toBasis e.toBasis L = 1 - Matrix.vecMulVec u v := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, real_inner_smul_right,
      Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, u, v, real_inner_comm b' (e j)]
    rw [e.inner_eq_ite i j]
    ring
  rw [← LinearMap.det_toMatrix e.toBasis L, hmat, TauCeti.det_one_sub_vecMulVec]
  congr 1
  have hsum : (∑ i : Fin d, v i * u i) = ∑ i : Fin d, ⟪b', e i⟫ * ⟪e i, O⟫ :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp [u, v]; rw [real_inner_comm (e i) b']
  change (∑ i : Fin d, v i * u i) = ⟪b', O⟫
  rw [hsum, e.sum_inner_mul_inner b' O]

/-- Existence of a supporting unit inward normal `n_T` for a hyperplane `T` containing a boundary
point `A ∈ frontier (K : Set E)` in the relative interior of `boundarySectionCone K T`. -/
lemma exists_unit_inwardNormal_eq_orthogonal [FiniteDimensional ℝ E]
    {K : ProperCone ℝ E} (hint : (interior (K : Set E)).Nonempty) {A : E}
    (hA_fr : A ∈ frontier (K : Set E)) {T : Submodule ℝ E}
    (hT_dim : Module.finrank ℝ T = Module.finrank ℝ E - 1) (hAT : A ∈ T)
    (hA_int : (⟨A, hAT⟩ : T) ∈ interior (boundarySectionCone K T : Set T)) :
    ∃ n_T : E, ‖n_T‖ = 1 ∧ n_T ∈ ProperCone.innerDual (K : Set E) ∧
      (∀ x ∈ interior (K : Set E), 0 < ⟪n_T, x⟫) ∧ T = (ℝ ∙ n_T)ᗮ := by
  have hsub := subset_frontier_of_mem_frontier_of_mem_interior_boundarySectionCone hA_fr hAT hA_int
  have hdisj : Disjoint (interior (K : Set E)) (T : Set E) := by
    rw [Set.disjoint_left]
    intro x hx_int hxT
    have hfr := hsub ⟨interior_subset hx_int, hxT⟩
    rw [frontier, K.isClosed.closure_eq] at hfr
    exact hfr.2 hx_int
  obtain ⟨f, u, hfK, hfT⟩ :=
    geometric_hahn_banach_open K.convex.interior isOpen_interior T.convex hdisj
  have hfT0 : ∀ b ∈ T, f b = 0 := by
    intro b hb
    by_contra hne
    let t : ℝ := (u - 1) / f b
    have hle : u ≤ f (t • b) := hfT (t • b) (T.smul_mem t hb)
    rw [map_smul, smul_eq_mul, show t * f b = u - 1 by dsimp [t]; field_simp [hne]] at hle
    linarith
  have hu_nonpos : u ≤ 0 := by
    have h0 := hfT 0 T.zero_mem
    rw [map_zero] at h0
    exact h0
  let w : E := (InnerProductSpace.toDual ℝ E).symm (-f)
  have hw_int : ∀ x ∈ interior (K : Set E), 0 < ⟪w, x⟫ := by
    intro x hx
    have hlt := hfK x hx
    rw [InnerProductSpace.toDual_symm_apply]
    change 0 < (-f) x
    rw [FunLike.coe_neg, Pi.neg_apply]
    linarith
  have hw_ne : w ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hint
    have hpos := hw_int x₀ hx₀
    intro h0; simp [h0] at hpos
  have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let n_T : E := ‖w‖⁻¹ • w
  have hnT_norm : ‖n_T‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw_pos.le), inv_mul_cancel₀ hnw_pos.ne']
  have hnT_int : ∀ x ∈ interior (K : Set E), 0 < ⟪n_T, x⟫ := fun x hx ↦ by
    rw [real_inner_smul_left]
    exact mul_pos (inv_pos.mpr hnw_pos) (hw_int x hx)
  have hnT_dual : n_T ∈ ProperCone.innerDual (K : Set E) := by
    rw [ProperCone.mem_innerDual]
    intro x hx
    have hcl : closure (interior (K : Set E)) = (K : Set E) := by
      rw [K.convex.closure_interior_eq_closure_of_nonempty_interior hint, K.isClosed.closure_eq]
    have hsub_cl : closure (interior (K : Set E)) ⊆ {y : E | 0 ≤ ⟪y, n_T⟫} := by
      refine closure_minimal (fun y hy ↦ ?_) (isClosed_le continuous_const
        (continuous_id.inner continuous_const))
      change 0 ≤ ⟪y, n_T⟫
      rw [real_inner_comm]
      exact (hnT_int y hy).le
    exact hsub_cl (hcl.symm ▸ hx)
  have hT_le : T ≤ (ℝ ∙ n_T)ᗮ := by
    intro b hb
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_smul_left]
    have hwb : ⟪w, b⟫ = 0 := by
      rw [InnerProductSpace.toDual_symm_apply]
      change (-f) b = 0
      rw [FunLike.coe_neg, Pi.neg_apply, hfT0 b hb, neg_zero]
    rw [hwb, mul_zero]
  have hT_eq : T = (ℝ ∙ n_T)ᗮ := by
    have hnT_ne : n_T ≠ 0 := norm_ne_zero_iff.mp (hnT_norm ▸ one_ne_zero)
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n_T)
    rw [finrank_span_singleton hnT_ne] at hadd
    have hdim_eq : Module.finrank ℝ T = Module.finrank ℝ (ℝ ∙ n_T)ᗮ := by
      rw [hT_dim, ← hadd, Nat.add_sub_cancel_left]
    exact Submodule.eq_of_le_of_finrank_eq hT_le hdim_eq
  exact ⟨n_T, hnT_norm, hnT_dual, hnT_int, hT_eq⟩

end Helpers

/-! ### Proposition 5(i): vanishing infimum when no boundary hyperplane contains `A` in its
relative interior -/

section BoundaryInfimumZero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- When `2 ≤ Module.finrank ℝ E`, `K` is salient and solid, and `A ∈ frontier (K : Set E) \ {0}`
lies in no hyperplane `T` with `⟨A, hAT⟩ ∈ interior (T.subtype ⁻¹' frontier (K : Set E))`, the
infimal cross-section volume vanishes: `infSectionVolume K A = 0`. -/
theorem infSectionVolume_eq_zero_of_not_exists_boundaryHyperplane {K : ProperCone ℝ E}
    (hn : 2 ≤ Module.finrank ℝ E) (hsal : (K : ConvexCone ℝ E).Salient)
    (hint : (interior (K : Set E)).Nonempty) {A : E}
    (hA_fr : A ∈ frontier (K : Set E)) (hA0 : A ≠ 0)
    (hno : ¬ ∃ T : Submodule ℝ E, Module.finrank ℝ T = Module.finrank ℝ E - 1 ∧
      ∃ hAT : A ∈ T, (⟨A, hAT⟩ : T) ∈ interior ((T.subtype ⁻¹' frontier (K : Set E)) : Set T)) :
    infSectionVolume K A = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hA_K : A ∈ K := by
    have hfr : frontier (K : Set E) = (K : Set E) \ interior (K : Set E) := by
      rw [frontier, K.isClosed.closure_eq]
    exact (hfr ▸ hA_fr).1
  have hA_notInt : A ∉ interior (K : Set E) := by
    have hfr : frontier (K : Set E) = (K : Set E) \ interior (K : Set E) := by
      rw [frontier, K.isClosed.closure_eq]
    exact (hfr ▸ hA_fr).2
  have hu₁_ex : ∃ u₁ : E, ‖u₁‖ = 1 ∧ u₁ ∈ ProperCone.innerDual (K : Set E) ∧ ⟪u₁, A⟫ = 0 := by
    rw [ProperCone.mem_interior_iff_forall_innerDual_pos] at hA_notInt
    push Not at hA_notInt
    obtain ⟨w₀, hw₀_dual, hw₀_ne, hw₀_le⟩ := hA_notInt
    have hw₀_eq : ⟪A, w₀⟫ = 0 := le_antisymm hw₀_le (hw₀_dual hA_K)
    have hnw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
    refine ⟨‖w₀‖⁻¹ • w₀, ?_, (ProperCone.innerDual (K : Set E)).smul_mem hw₀_dual
      (inv_nonneg.mpr hnw₀_pos.le), ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw₀_pos.le), inv_mul_cancel₀ hnw₀_pos.ne']
    · rw [real_inner_smul_left, real_inner_comm, hw₀_eq, mul_zero]
  obtain ⟨u₁, hu₁_norm, hu₁_dual, hu₁_A⟩ := hu₁_ex
  have hu₁_ne : u₁ ≠ 0 := norm_ne_zero_iff.mp (hu₁_norm ▸ one_ne_zero)
  let T₁ : Submodule ℝ E := (ℝ ∙ u₁)ᗮ
  have hT₁_dim : Module.finrank ℝ T₁ = Module.finrank ℝ E - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u₁)
    rw [finrank_span_singleton hu₁_ne] at hadd
    rw [← hadd, Nat.add_sub_cancel_left]
  have hAT₁ : A ∈ T₁ := by
    rwa [Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hA_notIntT₁ : (⟨A, hAT₁⟩ : T₁) ∉ interior (boundarySectionCone K T₁ : Set T₁) := by
    intro hmem
    rw [mem_interior_boundarySectionCone_iff_mem_interior_preimage_frontier hA_fr hAT₁] at hmem
    exact hno ⟨T₁, hT₁_dim, hAT₁, hmem⟩
  have hu₂_ex : ∃ u₂ : T₁, ‖u₂‖ = 1 ∧ ⟪u₂, (⟨A, hAT₁⟩ : T₁)⟫ = 0 ∧
      ∀ y ∈ boundarySectionCone K T₁, 0 ≤ ⟪u₂, y⟫ := by
    rw [ProperCone.mem_interior_iff_forall_innerDual_pos] at hA_notIntT₁
    push Not at hA_notIntT₁
    obtain ⟨w₀, hw₀_dual, hw₀_ne, hw₀_le⟩ := hA_notIntT₁
    have hA_T₁_mem : (⟨A, hAT₁⟩ : T₁) ∈ boundarySectionCone K T₁ := hA_K
    have hw₀_eq : ⟪(⟨A, hAT₁⟩ : T₁), w₀⟫ = 0 := le_antisymm hw₀_le (hw₀_dual hA_T₁_mem)
    have hnw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
    refine ⟨‖w₀‖⁻¹ • w₀, ?_, ?_, fun y hy ↦ ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw₀_pos.le), inv_mul_cancel₀ hnw₀_pos.ne']
    · rw [real_inner_smul_left, real_inner_comm, hw₀_eq, mul_zero]
    · rw [real_inner_smul_left, real_inner_comm]
      exact mul_nonneg (inv_nonneg.mpr hnw₀_pos.le) (hw₀_dual hy)
  obtain ⟨u₂', hu₂'_norm, hu₂'_A, hu₂'_nonneg⟩ := hu₂_ex
  let u₂ : E := (u₂' : E)
  have hu₂_norm : ‖u₂‖ = 1 := hu₂'_norm
  have hu₁₂ : ⟪u₁, u₂⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp u₂'.2
  have hu₂_A : ⟪u₂, A⟫ = 0 := hu₂'_A
  have hA_notNegK : A ∉ -(K : Set E) := fun hneg ↦
    hsal A hA_K hA0 (Set.mem_neg.mp hneg)
  obtain ⟨b₀, hb₀⟩ := nonempty_admissibleVectors_of_notMem_neg hsal hA_notNegK
  obtain ⟨δ₀, hδ₀_pos, hδ₀_bound⟩ := K.exists_pos_mul_norm_le_inner_of_mem_strictDualCone hb₀.1
  let R₀ : ℝ := δ₀⁻¹
  have hR₀_pos : 0 < R₀ := inv_pos.mpr hδ₀_pos
  let W_ball : ℝ :=
    (volume : Measure (ℝ ∙ u₂')ᗮ).real (Metric.closedBall (0 : (ℝ ∙ u₂')ᗮ) (2 * R₀))
  refine le_antisymm ?_ (infSectionVolume_nonneg K A)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let M : ℝ := max 1 ((2 ^ (Module.finrank ℝ E - 1) * (W_ball + 1) * 3) / ε)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨C₁, hC₁_pos, hC₁_bound⟩ := exists_shift_lowerBound_on_sphere hδ₀_pos hu₁_dual
    (b₀ := b₀ + M • u₂) fun y hy hy_orth ↦ by
      have hyT₁ : y ∈ T₁ := (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr hy_orth
      have hy_u₂ : 0 ≤ ⟪u₂, y⟫ := hu₂'_nonneg ⟨y, hyT₁⟩ hy.1
      have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy.2
      have hb₀y : δ₀ ≤ ⟪b₀, y⟫ := by simpa [hy_norm] using hδ₀_bound y hy.1
      rw [inner_add_left, real_inner_smul_left]
      nlinarith [mul_nonneg hM_pos.le hy_u₂]
  let S₂ : Set E :=
    (K : Set E) ∩ Metric.closedBall (0 : E) (2 * R₀) ∩ {x : E | ⟪u₂, x⟫ ≤ -(2 * M)⁻¹}
  have hS₂_comp : IsCompact S₂ := by
    have hcl : IsClosed S₂ :=
      (K.isClosed.inter isClosed_closedBall).inter
        (isClosed_le (continuous_const.inner continuous_id) continuous_const)
    exact (isCompact_closedBall (0 : E) (2 * R₀)).of_isClosed_subset hcl fun _ hx ↦ hx.1.2
  have hS₂_pos : ∀ x ∈ S₂, 0 < ⟪u₁, x⟫ := by
    intro x hx
    have h0 : 0 ≤ ⟪u₁, x⟫ := by rw [real_inner_comm]; exact hu₁_dual hx.1.1
    refine lt_of_le_of_ne h0 fun heq ↦ ?_
    have hxT₁ : x ∈ T₁ := (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr heq.symm
    have hx_u₂ : 0 ≤ ⟪u₂, x⟫ := hu₂'_nonneg ⟨x, hxT₁⟩ hx.1.1
    have hneg : -(2 * M)⁻¹ < 0 := neg_lt_zero.mpr (by positivity)
    have hx2 : ⟪u₂, x⟫ ≤ -(2 * M)⁻¹ := hx.2
    linarith
  obtain ⟨C₂, hC₂_pos, hC₂_bound⟩ :
      ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ C : ℝ, C₂ ≤ C →
        ∀ x ∈ (K : Set E) ∩ Metric.closedBall (0 : E) (2 * R₀),
          ⟪b₀ + M • u₂ + C • u₁, x⟫ = 1 → -(2 * M)⁻¹ ≤ ⟪u₂, x⟫ := by
    rcases S₂.eq_empty_or_nonempty with hS₂_empty | hS₂_ne
    · refine ⟨1, zero_lt_one, fun C _ x hx _ ↦ ?_⟩
      by_contra! hlt
      have hx_mem : x ∈ S₂ := ⟨hx, hlt.le⟩
      rw [hS₂_empty] at hx_mem
      exact Set.notMem_empty x hx_mem
    · have hcont : Continuous fun z : E ↦ ⟪u₁, z⟫ := continuous_const.inner continuous_id
      obtain ⟨x_min, hx_min_mem, hx_min⟩ := hS₂_comp.exists_isMinOn hS₂_ne hcont.continuousOn
      let m₂ : ℝ := ⟪u₁, x_min⟫
      have hm₂_pos : 0 < m₂ := hS₂_pos x_min hx_min_mem
      have hC₂_val_pos : 0 < (2 * M * (2 * R₀) + 2) / m₂ + 1 := by positivity
      refine ⟨(2 * M * (2 * R₀) + 2) / m₂ + 1, hC₂_val_pos, fun C hC x hx hbx ↦ ?_⟩
      have hC_nonneg : 0 ≤ C := (hC₂_val_pos.trans_le hC).le
      by_contra! hlt
      have hx_u₁ : m₂ ≤ ⟪u₁, x⟫ := hx_min ⟨hx, hlt.le⟩
      have hx_norm : ‖x‖ ≤ 2 * R₀ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
      have hb₀_nonneg : 0 ≤ ⟪b₀, x⟫ := K.inner_nonneg_of_mem_strictDualCone hb₀.1 hx.1
      have hu₂_low : -(2 * R₀) ≤ ⟪u₂, x⟫ := by
        have := (abs_le.mp (abs_real_inner_le_norm u₂ x)).1
        rw [hu₂_norm, one_mul] at this
        linarith
      have hCm : 2 * M * (2 * R₀) + 2 ≤ C * m₂ := (div_le_iff₀ hm₂_pos).mp (by linarith)
      have hCu : C * m₂ ≤ C * ⟪u₁, x⟫ := mul_le_mul_of_nonneg_left hx_u₁ hC_nonneg
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hbx
      nlinarith
  let C : ℝ := max (max C₁ C₂) (2 * ‖b₀‖ + M + 1)
  have hC_ge₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC_ge₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos hC_ge₁
  let b : E := b₀ + M • u₂ + C • u₁
  have hb_coercive : ∀ x ∈ K, (δ₀ / 2) * ‖x‖ ≤ ⟪b, x⟫ :=
    coercive_of_sphere_lowerBound (hC₁_bound C hC_ge₁)
  have hb_adm : b ∈ admissibleVectors K A := by
    refine ⟨?_, ?_⟩
    · rw [ProperCone.mem_strictDualCone_iff_forall_pos]
      intro x hx hx0
      exact lt_of_lt_of_le (mul_pos (half_pos hδ₀_pos) (norm_pos_iff.mpr hx0)) (hb_coercive x hx)
    · rw [Convex.mem_coneHyperplane, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, Convex.mem_coneHyperplane.mp hb₀.2, hu₂_A, hu₁_A]
      ring
  let Box : Set T₁ :=
    {z : T₁ | ‖z‖ ≤ 2 * R₀ ∧ ⟪u₂', z⟫ ∈ Set.Icc (-(2 * M)⁻¹) M⁻¹}
  let π₁ : E →L[ℝ] T₁ := T₁.orthogonalProjectionOnto
  have hbox_img : π₁ '' Convex.properConeSection K b ⊆ Box := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ ≤ 2 * R₀ := by
      have hle := hb_coercive x hx.1
      rw [Convex.mem_coneHyperplane.mp hx.2] at hle
      have h1 : ‖x‖ ≤ 1 / (δ₀ / 2) := (le_div_iff₀ (half_pos hδ₀_pos)).mpr (by linarith)
      dsimp [R₀]
      linarith [show 1 / (δ₀ / 2) = 2 * δ₀⁻¹ by ring]
    have hx_low : -(2 * M)⁻¹ ≤ ⟪u₂, x⟫ :=
      hC₂_bound C hC_ge₂ x ⟨hx.1, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using
        hx_norm)⟩ hx.2
    have hx_up : ⟪u₂, x⟫ ≤ M⁻¹ := by
      have hbx : ⟪b, x⟫ = 1 := hx.2
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hbx
      have hb₀x : 0 ≤ ⟪b₀, x⟫ := K.inner_nonneg_of_mem_strictDualCone hb₀.1 hx.1
      have hu₁x : 0 ≤ ⟪u₁, x⟫ := by rw [real_inner_comm]; exact hu₁_dual hx.1
      have hMu₂ : M * ⟪u₂, x⟫ ≤ 1 := by nlinarith [mul_nonneg hC_pos.le hu₁x]
      have h1 : ⟪u₂, x⟫ ≤ 1 / M := (le_div_iff₀ hM_pos).mpr (by linarith)
      simpa [one_div] using h1
    have hinner_proj : ⟪u₂', π₁ x⟫ = ⟪u₂, x⟫ := by
      change ⟪u₂, T₁.starProjection x⟫ = ⟪u₂, x⟫
      have hzero : ⟪x - T₁.starProjection x, u₂⟫ = 0 :=
        Submodule.starProjection_inner_eq_zero x u₂ u₂'.2
      rw [inner_sub_left] at hzero
      have h1 : ⟪T₁.starProjection x, u₂⟫ = ⟪x, u₂⟫ := (sub_eq_zero.mp hzero).symm
      rw [real_inner_comm, h1, real_inner_comm]
    refine ⟨(T₁.norm_orthogonalProjectionOnto_apply_le x).trans hx_norm, ?_⟩
    rw [hinner_proj]
    exact ⟨hx_low, hx_up⟩
  have hbu₁_ge : ‖b₀‖ + M + 1 ≤ ⟪b, u₁⟫ := by
    have hu₂₁ : ⟪u₂, u₁⟫ = 0 := by rw [real_inner_comm]; exact hu₁₂
    have h1 : ⟪b, u₁⟫ = ⟪b₀, u₁⟫ + C := by
      dsimp [b]
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hu₂₁, mul_zero, add_zero, real_inner_self_eq_norm_sq, hu₁_norm, one_pow, mul_one]
    have h0 : -‖b₀‖ ≤ ⟪b₀, u₁⟫ := by
      have := (abs_le.mp (abs_real_inner_le_norm b₀ u₁)).1
      rwa [hu₁_norm, mul_one] at this
    have hC_big : 2 * ‖b₀‖ + M + 1 ≤ C := le_max_right _ _
    linarith
  have hbu₁_pos : 0 < ⟪b, u₁⟫ := by linarith [norm_nonneg b₀]
  let ψ : T₁ → E := fun z ↦ (z : E) + ((1 - ⟪b, (z : E)⟫) / ⟪b, u₁⟫) • u₁
  have hsec_sub : Convex.properConeSection K b ⊆ ψ '' Box := by
    intro x hx
    refine ⟨π₁ x, hbox_img ⟨x, hx, rfl⟩, ?_⟩
    have hx_diff : x - T₁.starProjection x ∈ (ℝ ∙ u₁)ᗮᗮ :=
      Submodule.sub_starProjection_mem_orthogonal x
    rw [Submodule.orthogonal_orthogonal] at hx_diff
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hx_diff
    have hx_eq : x = ((π₁ x : T₁) : E) + s • u₁ := by
      change x = T₁.starProjection x + s • u₁
      rw [hs]; abel
    have hs_val : s = (1 - ⟪b, ((π₁ x : T₁) : E)⟫) / ⟪b, u₁⟫ := by
      have h1 : ⟪b, x⟫ = 1 := hx.2
      conv_lhs at h1 => rw [hx_eq, inner_add_right, real_inner_smul_right]
      exact eq_div_of_mul_eq hbu₁_pos.ne' (by linarith)
    dsimp [ψ]
    rw [← hs_val, ← hx_eq]
  have hψ_lip : LipschitzWith 2 ψ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
    let w : T₁ := z₁ - z₂
    have hw_diff : ψ z₁ - ψ z₂ = (w : E) - (⟪b, (w : E)⟫ / ⟪b, u₁⟫) • u₁ := by
      dsimp [ψ]
      rw [show (w : E) = (z₁ : E) - (z₂ : E) from rfl, inner_sub_right]
      module
    have hw_u₁ : ⟪u₁, (w : E)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
    have hbw_eq : ⟪b, (w : E)⟫ = ⟪b₀ + M • u₂, (w : E)⟫ := by
      dsimp [b]
      rw [inner_add_left, real_inner_smul_left, hw_u₁, mul_zero, add_zero]
    have hbw_le : |⟪b, (w : E)⟫| ≤ (‖b₀‖ + M) * ‖w‖ := by
      rw [hbw_eq]
      calc |⟪b₀ + M • u₂, (w : E)⟫| ≤ ‖b₀ + M • u₂‖ * ‖(w : E)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (‖b₀‖ + ‖M • u₂‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
        _ = (‖b₀‖ + M) * ‖w‖ := by
            rw [norm_smul, Real.norm_of_nonneg hM_pos.le, hu₂_norm, mul_one]
    have hcoef_le : |⟪b, (w : E)⟫ / ⟪b, u₁⟫| ≤ ‖w‖ := by
      rw [abs_div, abs_of_pos hbu₁_pos, div_le_iff₀ hbu₁_pos]
      calc |⟪b, (w : E)⟫| ≤ (‖b₀‖ + M) * ‖w‖ := hbw_le
        _ ≤ ⟪b, u₁⟫ * ‖w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ = ‖w‖ * ⟪b, u₁⟫ := mul_comm _ _
    calc ‖ψ z₁ - ψ z₂‖
        = ‖(w : E) - (⟪b, (w : E)⟫ / ⟪b, u₁⟫) • u₁‖ := by rw [hw_diff]
      _ ≤ ‖(w : E)‖ + ‖(⟪b, (w : E)⟫ / ⟪b, u₁⟫) • u₁‖ := norm_sub_le _ _
      _ = ‖w‖ + |⟪b, (w : E)⟫ / ⟪b, u₁⟫| * ‖u₁‖ := by
          rw [norm_smul, Real.norm_eq_abs]; rfl
      _ = ‖w‖ + |⟪b, (w : E)⟫ / ⟪b, u₁⟫| := by rw [hu₁_norm, mul_one]
      _ ≤ ‖w‖ + ‖w‖ := by gcongr
      _ = 2 * ‖z₁ - z₂‖ := by ring
  have hvol_le : Convex.coneSectionVolume K b ≤
      2 ^ (Module.finrank ℝ E - 1) * volume.real Box := by
    have h_haus : μHE[Module.finrank ℝ E - 1] (Convex.properConeSection K b) ≤
        ((2 : ℝ≥0) : ℝ≥0∞) ^ (Module.finrank ℝ E - 1) *
          μHE[Module.finrank ℝ E - 1] Box := by
      refine (measure_mono hsec_sub).trans ?_
      exact (hψ_lip.lipschitzOnWith (s := Box)).euclideanHausdorffMeasure_image_le
        (Module.finrank ℝ E - 1)
    have hfin : Module.finrank ℝ E - 1 = Module.finrank ℝ T₁ := hT₁_dim.symm
    rw [hfin, InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := T₁)] at h_haus
    have hbox_lt : volume Box ≠ ⊤ := by
      have hsub_ball : Box ⊆ Metric.closedBall (0 : T₁) (2 * R₀) := fun z hz ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
      exact ((measure_mono hsub_ball).trans_lt isBounded_closedBall.measure_lt_top).ne
    have hsec_lt : μHE[Module.finrank ℝ T₁] (Convex.properConeSection K b) ≠ ⊤ := by
      rw [← hfin]
      exact (Convex.measure_coneSection_lt_top hint hb_adm.1).ne
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hbox_lt) h_haus
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ← hfin] at hreal
    simpa [Convex.coneSectionVolume_def, Measure.real] using hreal
  have hbox_vol : volume.real Box ≤ W_ball * (3 / (2 * M)) := by
    let Φ₂ := TauCeti.orthogonalLineEquiv u₂' hu₂'_norm
    have hΦ₂ := TauCeti.measurePreserving_orthogonalLineEquiv u₂' hu₂'_norm
    let S_rect : Set ((ℝ ∙ u₂')ᗮ × ℝ) :=
      Metric.closedBall (0 : (ℝ ∙ u₂')ᗮ) (2 * R₀) ×ˢ Set.Icc (-(2 * M)⁻¹) M⁻¹
    have hpre_sub : Φ₂ ⁻¹' Box ⊆ S_rect := by
      rintro ⟨w, t⟩ hw
      have hw_box : ‖(w : T₁) + t • u₂'‖ ≤ 2 * R₀ ∧
          ⟪u₂', (w : T₁) + t • u₂'⟫ ∈ Set.Icc (-(2 * M)⁻¹) M⁻¹ := by
        simpa [Box, Φ₂, TauCeti.orthogonalLineEquiv_apply] using hw
      have hnorm_sq := TauCeti.norm_add_smul_sq u₂' hu₂'_norm w t
      have hw_norm : ‖w‖ ≤ 2 * R₀ := by
        have h1 : ‖w‖ ^ 2 ≤ (2 * R₀) ^ 2 := by
          nlinarith [sq_nonneg t, sq_le_sq' (by linarith [norm_nonneg ((w : T₁) + t • u₂')])
            hw_box.1]
        exact le_of_sq_le_sq h1 (by positivity)
      have ht_val : ⟪u₂', (w : T₁) + t • u₂'⟫ = t := TauCeti.inner_add_smul u₂' hu₂'_norm w t
      rw [ht_val] at hw_box
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hw_norm, hw_box.2⟩
    have hbox_meas : MeasurableSet Box := by
      have h1 : IsClosed {z : T₁ | ‖z‖ ≤ 2 * R₀} := isClosed_le continuous_norm continuous_const
      have h2 : IsClosed {z : T₁ | ⟪u₂', z⟫ ∈ Set.Icc (-(2 * M)⁻¹) M⁻¹} :=
        isClosed_Icc.preimage (continuous_const.inner continuous_id)
      exact (h1.inter h2).measurableSet
    have hle_prod : volume Box ≤ volume S_rect := by
      rw [← hΦ₂.measure_preimage hbox_meas.nullMeasurableSet]
      exact measure_mono hpre_sub
    have hS_prod : volume S_rect =
        volume (Metric.closedBall (0 : (ℝ ∙ u₂')ᗮ) (2 * R₀)) *
          ENNReal.ofReal (3 / (2 * M)) := by
      dsimp [S_rect]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      congr 2
      field_simp [hM_pos.ne']
      ring
    have hS_lt : volume S_rect ≠ ⊤ := by
      rw [hS_prod]
      exact ENNReal.mul_ne_top isBounded_closedBall.measure_lt_top.ne ENNReal.ofReal_ne_top
    have hreal := ENNReal.toReal_mono hS_lt hle_prod
    rw [hS_prod, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
    exact hreal
  have hcalc_eps : 2 ^ (Module.finrank ℝ E - 1) * (W_ball * (3 / (2 * M))) < ε := by
    have hM_ge : (2 ^ (Module.finrank ℝ E - 1) * (W_ball + 1) * 3) / ε ≤ M := le_max_right _ _
    have hW_nonneg : 0 ≤ W_ball := MeasureTheory.measureReal_nonneg
    have hbound_inv : (2 ^ (Module.finrank ℝ E - 1) * (W_ball + 1) * 3) / M ≤ ε := by
      rw [div_le_iff₀ hM_pos]
      have := (div_le_iff₀ hε).mp hM_ge
      linarith
    have h2_pos : (0 : ℝ) < 2 ^ (Module.finrank ℝ E - 1) := by positivity
    have hlt_num : 2 ^ (Module.finrank ℝ E - 1) * W_ball * 3 <
        2 ^ (Module.finrank ℝ E - 1) * (W_ball + 1) * 3 := by nlinarith
    calc 2 ^ (Module.finrank ℝ E - 1) * (W_ball * (3 / (2 * M)))
        = 2 ^ (Module.finrank ℝ E - 1) * W_ball * 3 / (2 * M) := by ring
      _ ≤ 2 ^ (Module.finrank ℝ E - 1) * W_ball * 3 / M := by gcongr; linarith
      _ < 2 ^ (Module.finrank ℝ E - 1) * (W_ball + 1) * 3 / M :=
          div_lt_div_of_pos_right hlt_num hM_pos
      _ ≤ ε := hbound_inv
  exact (infSectionVolume_le_of_mem hb_adm).trans hvol_le |>.trans
    (mul_le_mul_of_nonneg_left hbox_vol (by positivity)) |>.trans hcalc_eps.le

/-- When `2 ≤ Module.finrank ℝ E`, `K` is salient and solid, and `A ∈ frontier (K : Set E) \ {0}`
lies in no hyperplane `T` with `⟨A, hAT⟩ ∈ interior (T.subtype ⁻¹' frontier (K : Set E))`, no
minimizer exists for `Convex.coneSectionVolume K` on `admissibleVectors K A`. -/
theorem not_exists_isMinOn_of_not_exists_boundaryHyperplane {K : ProperCone ℝ E}
    (hn : 2 ≤ Module.finrank ℝ E) (hsal : (K : ConvexCone ℝ E).Salient)
    (hint : (interior (K : Set E)).Nonempty) {A : E}
    (hA_fr : A ∈ frontier (K : Set E)) (hA0 : A ≠ 0)
    (hno : ¬ ∃ T : Submodule ℝ E, Module.finrank ℝ T = Module.finrank ℝ E - 1 ∧
      ∃ hAT : A ∈ T, (⟨A, hAT⟩ : T) ∈ interior ((T.subtype ⁻¹' frontier (K : Set E)) : Set T)) :
    ¬ ∃ b₀ ∈ admissibleVectors K A,
      IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b₀ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  rintro ⟨b₀, hb₀, hmin⟩
  have hle_inf : Convex.coneSectionVolume K b₀ ≤ infSectionVolume K A :=
    le_infSectionVolume_of_forall ⟨b₀, hb₀⟩ fun _ hb ↦ hmin hb
  rw [infSectionVolume_eq_zero_of_not_exists_boundaryHyperplane hn hsal hint hA_fr hA0 hno]
    at hle_inf
  have hpos : 0 < Convex.coneSectionVolume K b₀ := Convex.coneSectionVolume_pos hint hb₀.1
  linarith

end BoundaryInfimumZero

end Papers.arxiv_2502_19381
