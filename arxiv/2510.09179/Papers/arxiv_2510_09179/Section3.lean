module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Ngoc Kien, Nguyen Van Tuyen, Tran Van
   Nghi, "Directional Subdifferentials at Infinity and Its Applications", arXiv:2510.09179,
   https://arxiv.org/abs/2510.09179. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.AsymptoticCone
public import Papers.arxiv_2510_09179.Section2

/-!
# Section 3.1: Directional Normal Cone at Infinity

Formalization of Section 3.1 (Directional Normal Cone at Infinity, lines 305–454) of
*Directional Subdifferentials at Infinity and Its Applications* on `EuclideanSpace ℝ (Fin n)` over
canonical `VariationalAnalysis` carriers, verified under standard Lean axioms:

1. **Definition and empty direction property**: `innerDirInfNormalCone Ω u` and
   `innerDirInfNormalCone_eq_empty_of_notMem_asymptoticCone_eucl` when `u ∉ asymptoticCone ℝ Ω`.
2. **Example 3.1**: planar wedge `Ω = {x ∈ ℝ² | x₁/2 ≤ x₂ ≤ 2x₁, x₁ ≥ 0}`, unit asymptotic
   directions `u = (2/√5, 1/√5)` and `v = (1/√5, 2/√5)`, explicit directional normal cones at
   infinity, and comparison with `normalConeAtInfinity Ω` and coordinate-infinity normal cones.
3. **Propositions 3.1–3.3**: union decomposition `normalConeAtInfinity Ω` over
   `asymptoticCone ℝ Ω ∩ Metric.sphere 0 1`, limiting-normal outer-limit characterization, and
   nontriviality equivalence `innerDirInfNormalCone Ω u ≠ {0} ↔ u ∈ asymptoticCone ℝ (frontier Ω)`
   for closed `Ω` (see `Papers.«arxiv-2510.09179».Errata` for locally closed non-closed sets).
4. **Directional neighborhoods, Proposition 3.4, and Example 3.2**: `dirInfNhds R δ u` and its
   piecewise representation (`u = 0` vs. `u ≠ 0`), directional intersection rule at infinity for
   locally closed sets under `N_{Ω₁}(∞; u) ∩ (-N_{Ω₂}(∞; u)) = {0}`, and counterexamples
   showing neither product inclusion holds in general.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2510_09179

/-! ### Private Helpers -/

private lemma tendsto_nat_add_one : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ by linarith) tendsto_natCast_atTop_atTop

private lemma dirTendstoAtInf_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) :
    dirTendstoAtInf (fun k : ℕ ↦ ((k : ℝ) + 1) • u) u := by
  refine ⟨?_, ?_⟩
  · refine tendsto_nat_add_one.congr fun k ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [norm_smul, Real.norm_of_nonneg hpos.le, hu, mul_one, inv_smul_smul₀ hpos.ne']

private lemma ext_R2 {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i
  fin_cases i <;> assumption

private lemma frechetNormal_wedge_of_pos {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω = {x : EuclideanSpace ℝ (Fin 2) |
      0 ≤ x 0 ∧ (1 / 2 : ℝ) * x 0 ≤ x 1 ∧ x 1 ≤ 2 * x 0})
    {x v : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0)
    (hv : v ∈ innerFrechetNormalCone Ω x) :
    ((1 / 2 : ℝ) * x 0 < x 1 → 0 ≤ -v 0 ∧ v 1 = -(1 / 2 : ℝ) * v 0) ∧
      (x 1 < 2 * x 0 → 0 ≤ v 0 ∧ v 1 = -2 * v 0) := by
  subst hΩ
  rw [mem_innerFrechetNormalCone_iff_exists_pos] at hv
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  have hdir : ∀ d : EuclideanSpace ℝ (Fin 2),
      (∃ δ₀ > (0 : ℝ), ∀ t ∈ Ioo 0 δ₀,
        x + t • d ∈ {z : EuclideanSpace ℝ (Fin 2) |
          0 ≤ z 0 ∧ (1 / 2 : ℝ) * z 0 ≤ z 1 ∧ z 1 ≤ 2 * z 0}) →
      ⟪v, d⟫_ℝ ≤ 0 := by
    rintro d ⟨δ₀, hδ₀, hd⟩
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := hv.2 (ε / ‖d‖) (div_pos hε hd_pos)
      let t : ℝ := min (δ₀ / 2) (δ / (2 * ‖d‖))
      have ht : 0 < t := by positivity
      have hlt : ‖(x + t • d) - x‖ < δ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
        calc t * ‖d‖ ≤ (δ / (2 * ‖d‖)) * ‖d‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hd_pos.le
          _ = δ / 2 := by field_simp [hd_pos.ne']
          _ < δ := half_lt_self hδ
      have hineq := hball (x + t • d)
        (hd t ⟨ht, (min_le_left _ _).trans_lt (half_lt_self hδ₀)⟩) hlt
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le]
        at hineq
      have h1 : t * ⟪v, d⟫_ℝ ≤ t * ε := by
        have heq : (ε / ‖d‖) * (t * ‖d‖) = t * ε := by field_simp [hd_pos.ne']
        linarith
      linarith [(mul_le_mul_iff_right₀ ht).1 h1]
  have hle_ray1 : ⟪v, e₀ + (1 / 2 : ℝ) • e₁⟫_ℝ ≤ 0 := by
    refine hdir (e₀ + (1 / 2 : ℝ) • e₁) ⟨1, zero_lt_one, fun t ⟨ht0, _⟩ ↦ ?_⟩
    have hx_w := hv.1
    refine ⟨?_, ?_, ?_⟩ <;> simp [e₀, e₁] <;> linarith [hx_w.2.1, hx_w.2.2]
  have hle_ray2 : ⟪v, e₀ + (2 : ℝ) • e₁⟫_ℝ ≤ 0 := by
    refine hdir (e₀ + (2 : ℝ) • e₁) ⟨1, zero_lt_one, fun t ⟨ht0, _⟩ ↦ ?_⟩
    have hx_w := hv.1
    refine ⟨?_, ?_, ?_⟩ <;> simp [e₀, e₁] <;> linarith [hx_w.2.1, hx_w.2.2]
  rw [inner_add_right, real_inner_smul_right] at hle_ray1 hle_ray2
  simp only [e₀, e₁, EuclideanSpace.inner_single_right, RCLike.conj_to_real] at hle_ray1 hle_ray2
  refine ⟨fun hlow ↦ ?_, fun hhigh ↦ ?_⟩
  · have hle_neg : ⟪v, -e₀ + (-(2 : ℝ)) • e₁⟫_ℝ ≤ 0 := by
      let δ₀ : ℝ := min (min (x 0 / 2) ((2 / 3 : ℝ) * (x 1 - (1 / 2 : ℝ) * x 0))) 1
      refine hdir (-e₀ + (-(2 : ℝ)) • e₁) ⟨δ₀, by positivity, fun t ⟨ht0, ht⟩ ↦ ?_⟩
      have hx_w := hv.1
      have h1 : t ≤ x 0 / 2 := ht.le.trans ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : t ≤ (2 / 3 : ℝ) * (x 1 - (1 / 2 : ℝ) * x 0) :=
        ht.le.trans ((min_le_left _ _).trans (min_le_right _ _))
      refine ⟨?_, ?_, ?_⟩ <;> simp [e₀, e₁] <;> linarith [hx_w.2.2]
    rw [inner_add_right, inner_neg_right, real_inner_smul_right] at hle_neg
    simp only [e₀, e₁, EuclideanSpace.inner_single_right, RCLike.conj_to_real] at hle_neg
    exact ⟨by linarith, by linarith⟩
  · have hle_neg : ⟪v, -e₀ + (-(1 / 2 : ℝ)) • e₁⟫_ℝ ≤ 0 := by
      let δ₀ : ℝ := min (min (x 0 / 2) ((2 / 3 : ℝ) * (2 * x 0 - x 1))) 1
      refine hdir (-e₀ + (-(1 / 2 : ℝ)) • e₁) ⟨δ₀, by positivity, fun t ⟨ht0, ht⟩ ↦ ?_⟩
      have hx_w := hv.1
      have h1 : t ≤ x 0 / 2 := ht.le.trans ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : t ≤ (2 / 3 : ℝ) * (2 * x 0 - x 1) :=
        ht.le.trans ((min_le_left _ _).trans (min_le_right _ _))
      refine ⟨?_, ?_, ?_⟩ <;> simp [e₀, e₁] <;> linarith [hx_w.2.1]
    rw [inner_add_right, inner_neg_right, real_inner_smul_right] at hle_neg
    simp only [e₀, e₁, EuclideanSpace.inner_single_right, RCLike.conj_to_real] at hle_neg
    exact ⟨by linarith, by linarith⟩

/-! ### Directional Normal Cone at Infinity (Section 3.1) -/

section DirectionalNormalCone

variable {n : ℕ}

/-- **Definition (Section 3.1, lines 307–315)**: membership characterization of the directional
normal cone `innerDirInfNormalCone Ω u` (`N_Ω(∞; u)`) on `EuclideanSpace ℝ (Fin n)`. -/
theorem mem_innerDirInfNormalCone_iff_eucl (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u ξ : EuclideanSpace ℝ (Fin n)) :
    ξ ∈ innerDirInfNormalCone Ω u ↔
      ∃ (x d : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ k, d k ∈ innerFrechetNormalCone Ω (x k)) ∧
        dirTendstoAtInf x u ∧ Tendsto d atTop (𝓝 ξ) := Iff.rfl

/-- **Remark (line 316)**: for `u ∈ Metric.sphere 0 1`, if `u ∉ asymptoticCone ℝ Ω`, then
`innerDirInfNormalCone Ω u = ∅`. -/
theorem innerDirInfNormalCone_eq_empty_of_notMem_asymptoticCone_eucl
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hnot : u ∉ asymptoticCone ℝ Ω) :
    innerDirInfNormalCone Ω u = ∅ :=
  innerDirInfNormalCone_eq_empty_of_notMem_asymptoticCone
    (by simpa [Metric.mem_sphere, dist_zero_right] using hu) hnot

/-- **Proposition 3.1 (`\label{Proposition-3.1}`)**: the normal cone at infinity equals the union
of directional normal cones at infinity over unit asymptotic directions
`u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere 0 1`. -/
theorem normalConeAtInfinity_eq_iUnion_innerDirInfNormalCone_eucl
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    normalConeAtInfinity Ω =
      ⋃ u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        innerDirInfNormalCone Ω u :=
  normalConeAtInfinity_eq_iUnion_innerDirInfNormalCone Ω

/-- **Proposition 3.2 (`\label{pro1}`)**: `innerDirInfNormalCone Ω u` coincides with the outer
limit of limiting normal cones `innerLimitingNormalCone Ω (x k)` along sequences `x k ∈ Ω`
tending to infinity in direction `u` (when `u ∉ Ω^∞ ∩ 𝕊`, both sides are empty). -/
theorem innerDirInfNormalCone_eq_limsup_limiting_eucl
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    innerDirInfNormalCone Ω u =
      {ξ : EuclideanSpace ℝ (Fin n) |
        ∃ (x d : ℕ → EuclideanSpace ℝ (Fin n)),
          (∀ k, d k ∈ innerLimitingNormalCone Ω (x k)) ∧
          dirTendstoAtInf x u ∧ Tendsto d atTop (𝓝 ξ)} := by
  ext ξ
  exact mem_innerDirInfNormalCone_iff_exists_seq_limiting

/-- **Proposition 3.3 (`\label{pro36}`)**: for a closed set `Ω` and
`u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere 0 1`, `innerDirInfNormalCone Ω u ≠ {0}` if and only if
`u ∈ asymptoticCone ℝ (frontier Ω)`. -/
theorem innerDirInfNormalCone_ne_singleton_zero_iff_eucl
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsClosed Ω) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    innerDirInfNormalCone Ω u ≠ {0} ↔ u ∈ asymptoticCone ℝ (frontier Ω) :=
  innerDirInfNormalCone_ne_singleton_zero_iff hΩ hu.2 hu.1

/-! ### Directional Neighborhoods at Infinity and Intersection Rule -/

/-- **Definition (lines 386–391)**: membership characterization of the directional neighborhood at
infinity `dirInfNhds R δ u` (`V_{R, δ}(∞; u)`). -/
theorem mem_dirInfNhds_iff_eucl (R δ : ℝ) (u z : EuclideanSpace ℝ (Fin n)) :
    z ∈ dirInfNhds R δ u ↔ R < ‖z‖ ∧ ‖‖u‖ • z - ‖z‖ • u‖ ≤ δ * ‖z‖ * ‖u‖ := Iff.rfl

/-- **Piecewise characterization (line 397)**: for `u = 0`,
`dirInfNhds R δ 0 = (Metric.closedBall 0 R)ᶜ`. -/
theorem dirInfNhds_zero_eq_eucl (R δ : ℝ) :
    dirInfNhds R δ (0 : EuclideanSpace ℝ (Fin n)) =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ := by
  ext z
  simp [mem_dirInfNhds_iff, Metric.mem_closedBall, dist_zero_right]

/-- **Piecewise characterization (line 399)**: for `u ≠ 0` and `0 ≤ R`,
`dirInfNhds R δ u = {z ∈ (Metric.closedBall 0 R)ᶜ | ‖‖z‖⁻¹ • z - ‖u‖⁻¹ • u‖ ≤ δ}`. -/
theorem dirInfNhds_of_ne_zero_eq_eucl {R δ : ℝ} (hR : 0 ≤ R)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    dirInfNhds R δ u =
      {z ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ |
        ‖‖z‖⁻¹ • z - ‖u‖⁻¹ • u‖ ≤ δ} := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  ext z
  simp only [mem_dirInfNhds_iff, mem_ofPred_eq, mem_compl_iff, Metric.mem_closedBall,
    dist_zero_right, not_le]
  refine and_congr_right fun hz ↦ ?_
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt hR hz
  have hvec : ‖u‖ • z - ‖z‖ • u = (‖z‖ * ‖u‖) • (‖z‖⁻¹ • z - ‖u‖⁻¹ • u) := by
    rw [smul_sub, smul_smul, smul_smul]
    congr 1
    · rw [mul_comm ‖z‖ ‖u‖, mul_assoc, mul_inv_cancel₀ hz_pos.ne', mul_one]
    · rw [mul_assoc, mul_inv_cancel₀ hu_pos.ne', mul_one]
  rw [hvec, norm_smul, Real.norm_of_nonneg (mul_nonneg hz_pos.le hu_pos.le), mul_comm δ ‖z‖,
    mul_assoc ‖z‖ δ ‖u‖, mul_comm δ ‖u‖, ← mul_assoc ‖z‖ ‖u‖ δ]
  exact mul_le_mul_iff_right₀ (mul_pos hz_pos hu_pos)

/-- **Combined piecewise representation (lines 395–401)**: `dirInfNhds R δ u` in `ℝⁿ` for `0 ≤ R`
splits into `(Metric.closedBall 0 R)ᶜ` when `u = 0` and the angular cap around `‖u‖⁻¹ • u` when
`u ≠ 0`. -/
theorem dirInfNhds_piecewise_eucl {R δ : ℝ} (hR : 0 ≤ R) (u : EuclideanSpace ℝ (Fin n)) :
    dirInfNhds R δ u =
      if u = 0 then (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ
      else {z ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ |
        ‖‖z‖⁻¹ • z - ‖u‖⁻¹ • u‖ ≤ δ} := by
  split_ifs with hu
  · subst hu; exact dirInfNhds_zero_eq_eucl R δ
  · exact dirInfNhds_of_ne_zero_eq_eucl hR hu

private lemma isClosed_inter_closedBall_of_isLocallyClosed {H : Type*}
    [NormedAddCommGroup H] {Ω : Set H} (hΩ : IsLocallyClosed Ω) {x : H} (hx : x ∈ Ω) :
    ∃ r > (0 : ℝ), IsClosed (Ω ∩ Metric.closedBall x r) := by
  have hloc := hΩ.isLocallyClosedAt hx
  rw [isLocallyClosedAt_iff_exists_eq_inter_closure_of_hasBasis
    Metric.nhds_basis_closedBall] at hloc
  obtain ⟨r, hr, h_eq⟩ := hloc
  refine ⟨r, hr, ?_⟩
  rw [Set.inter_comm, h_eq]
  exact Metric.isClosed_closedBall.inter isClosed_closure

/-- **Proposition 3.4 (`\label{pro37}`)**: directional normal cone intersection rule at infinity
for locally closed sets `Ω₁` and `Ω₂` in direction `u ∈ (Ω₁ ∩ Ω₂)^∞ ∩ 𝕊` under
`innerDirInfNormalCone Ω₁ u ∩ (-innerDirInfNormalCone Ω₂ u) = {0}`. -/
theorem innerDirInfNormalCone_inter_subset_eucl
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsLocallyClosed Ω₁) (h₂ : IsLocallyClosed Ω₂)
    {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ asymptoticCone ℝ (Ω₁ ∩ Ω₂) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hqual : innerDirInfNormalCone Ω₁ u ∩ (-innerDirInfNormalCone Ω₂ u) = {0}) :
    innerDirInfNormalCone (Ω₁ ∩ Ω₂) u ⊆
      innerDirInfNormalCone Ω₁ u + innerDirInfNormalCone Ω₂ u :=
  innerDirInfNormalCone_inter_subset_of_isLocallyClosed
    (fun _ hx ↦ isClosed_inter_closedBall_of_isLocallyClosed h₁ hx.1)
    (fun _ hx ↦ isClosed_inter_closedBall_of_isLocallyClosed h₂ hx.2)
    (by simpa [Metric.mem_sphere, dist_zero_right] using hu.2) hqual.subset

end DirectionalNormalCone

/-! ### Example 3.1 and Example 3.2 -/

section Examples

/-- Planar wedge `Ω = {x ∈ ℝ² | x₁/2 ≤ x₂ ≤ 2x₁, x₁ ≥ 0}` from Example 3.1 (line 322). -/
noncomputable def example31Wedge : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ (1 / 2 : ℝ) * x 0 ≤ x 1 ∧ x 1 ≤ 2 * x 0}

/-- Lower boundary direction `u = (2/√5, 1/√5)` from Example 3.1 (line 324). -/
noncomputable def example31DirU : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) / Real.sqrt 5 else 1 / Real.sqrt 5)

/-- Upper boundary direction `v = (1/√5, 2/√5)` from Example 3.1 (line 324). -/
noncomputable def example31DirV : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) / Real.sqrt 5 else 2 / Real.sqrt 5)

private lemma norm_example31DirU : ‖example31DirU‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [example31DirU, Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg 5), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_one]
  field_simp
  linarith [hsq5]

private lemma norm_example31DirV : ‖example31DirV‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [example31DirV, Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg 5), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_one]
  field_simp
  linarith [hsq5]

private lemma ray_example31DirU_mem_wedge (k : ℕ) :
    ((k : ℝ) + 1) • example31DirU ∈ example31Wedge := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h0 : (((k : ℝ) + 1) • example31DirU) 0 = ((k : ℝ) + 1) * (2 / Real.sqrt 5) := by
    simp [example31DirU, smul_eq_mul]
  have h1 : (((k : ℝ) + 1) • example31DirU) 1 = ((k : ℝ) + 1) * (1 / Real.sqrt 5) := by
    simp [example31DirU, smul_eq_mul]
  have hnn : 0 ≤ ((k : ℝ) + 1) * (1 / Real.sqrt 5) := by positivity
  have hmul : 2 * (((k : ℝ) + 1) * (2 / Real.sqrt 5)) =
      4 * (((k : ℝ) + 1) * (1 / Real.sqrt 5)) := by ring
  refine ⟨?_, ?_, ?_⟩ <;> simp only [h0, h1]
  · positivity
  · exact le_of_eq (by ring)
  · linarith

private lemma ray_example31DirV_mem_wedge (k : ℕ) :
    ((k : ℝ) + 1) • example31DirV ∈ example31Wedge := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h0 : (((k : ℝ) + 1) • example31DirV) 0 = ((k : ℝ) + 1) * (1 / Real.sqrt 5) := by
    simp [example31DirV, smul_eq_mul]
  have h1 : (((k : ℝ) + 1) • example31DirV) 1 = ((k : ℝ) + 1) * (2 / Real.sqrt 5) := by
    simp [example31DirV, smul_eq_mul]
  have hnn : 0 ≤ ((k : ℝ) + 1) * (1 / Real.sqrt 5) := by positivity
  have hmul : 2 * (((k : ℝ) + 1) * (2 / Real.sqrt 5)) =
      4 * (((k : ℝ) + 1) * (1 / Real.sqrt 5)) := by ring
  refine ⟨?_, ?_, ?_⟩ <;> simp only [h0, h1]
  · positivity
  · linarith
  · exact le_of_eq (by ring)

/-- **Example 3.1 (asymptotic membership)**: `u, v ∈ Ω^∞ ∩ 𝕊`. -/
theorem example31_dirs_mem_asymptoticCone_inter_sphere :
    example31DirU ∈ asymptoticCone ℝ example31Wedge ∩
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      example31DirV ∈ asymptoticCone ℝ example31Wedge ∩
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  refine ⟨⟨(mem_asymptoticCone_iff_exists_seq_of_norm_eq_one norm_example31DirU).2
      ⟨fun k ↦ ((k : ℝ) + 1) • example31DirU, ray_example31DirU_mem_wedge,
        (dirTendstoAtInf_ray norm_example31DirU).1, (dirTendstoAtInf_ray norm_example31DirU).2⟩,
      by simp [norm_example31DirU]⟩,
    ⟨(mem_asymptoticCone_iff_exists_seq_of_norm_eq_one norm_example31DirV).2
      ⟨fun k ↦ ((k : ℝ) + 1) • example31DirV, ray_example31DirV_mem_wedge,
        (dirTendstoAtInf_ray norm_example31DirV).1, (dirTendstoAtInf_ray norm_example31DirV).2⟩,
      by simp [norm_example31DirV]⟩⟩

/-- **Example 3.1 (normal cone in direction `u`)**:
`N_Ω(∞; u) = {(x₁, x₂) | x₂ = -2x₁, x₁ ≥ 0}`. -/
theorem innerDirInfNormalCone_example31Wedge_dirU :
    innerDirInfNormalCone example31Wedge example31DirU =
      {ξ : EuclideanSpace ℝ (Fin 2) | 0 ≤ ξ 0 ∧ ξ 1 = -2 * ξ 0} := by
  ext ξ
  constructor
  · rintro ⟨x, d, hd, hdir, hd_lim⟩
    have hx_dir0 : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k 0) atTop (𝓝 (2 / Real.sqrt 5)) :=
      ((PiLp.continuous_apply 2 _ 0).continuousAt.tendsto.comp hdir.2).congr fun k ↦ by
        simp [smul_eq_mul]
    have hx_dir1 : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k 1) atTop (𝓝 (1 / Real.sqrt 5)) :=
      ((PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp hdir.2).congr fun k ↦ by
        simp [smul_eq_mul]
    have hev0 : ∀ᶠ k in atTop, 0 < x k 0 := by
      filter_upwards [hx_dir0.eventually
          (Ioi_mem_nhds (show (1 : ℝ) / Real.sqrt 5 < 2 / Real.sqrt 5 by gcongr; norm_num)),
        hdir.1.eventually (eventually_gt_atTop (0 : ℝ))] with k hk1 hk_norm
      exact (mul_pos_iff_of_pos_left (inv_pos.2 hk_norm)).1 (lt_trans (by positivity) hk1)
    have hev_high : ∀ᶠ k in atTop, x k 1 < 2 * x k 0 := by
      have hgap : Tendsto (fun k ↦ ‖x k‖⁻¹ * (2 * x k 0 - x k 1)) atTop
          (𝓝 (3 / Real.sqrt 5)) := by
        have h := (hx_dir0.const_mul 2).sub hx_dir1
        rw [show 2 * (2 / Real.sqrt 5) - 1 / Real.sqrt 5 = 3 / Real.sqrt 5 by ring] at h
        exact h.congr fun k ↦ by ring
      filter_upwards [hgap.eventually
          (Ioi_mem_nhds (show (1 : ℝ) / Real.sqrt 5 < 3 / Real.sqrt 5 by gcongr; norm_num)),
        hdir.1.eventually (eventually_gt_atTop (0 : ℝ))] with k hk1 hk_norm
      linarith [(mul_pos_iff_of_pos_left (inv_pos.2 hk_norm)).1 (lt_trans (by positivity) hk1)]
    have hlin : ∀ᶠ k in atTop, 0 ≤ d k 0 ∧ d k 1 = -2 * d k 0 := by
      filter_upwards [hev0, hev_high] with k hk0 hkhigh
      exact (frechetNormal_wedge_of_pos rfl hk0 (hd k)).2 hkhigh
    have hd0_lim : Tendsto (fun k ↦ d k 0) atTop (𝓝 (ξ 0)) :=
      (PiLp.continuous_apply 2 _ 0).continuousAt.tendsto.comp hd_lim
    have hd1_lim : Tendsto (fun k ↦ d k 1) atTop (𝓝 (ξ 1)) :=
      (PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp hd_lim
    refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hd0_lim (hlin.mono fun _ hk ↦ hk.1), ?_⟩
    have hzero : Tendsto (fun k ↦ d k 1 + 2 * d k 0) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hlin.mono fun _ hk ↦ by linarith [hk.2])
    linarith [tendsto_nhds_unique (hd1_lim.add (hd0_lim.const_mul 2)) hzero]
  · rintro ⟨hξ0, hξ1⟩
    refine ⟨fun k ↦ ((k : ℝ) + 1) • example31DirU, fun _ ↦ ξ, fun k ↦ ?_,
      dirTendstoAtInf_ray norm_example31DirU, tendsto_const_nhds⟩
    rw [mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨ray_example31DirU_mem_wedge k, fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩⟩
    have hy_low : (1 / 2 : ℝ) * y 0 ≤ y 1 := hy.2.1
    have hinner : ⟪ξ, y - ((k : ℝ) + 1) • example31DirU⟫_ℝ ≤ 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, example31DirU, Fin.isValue,
        ↓reduceIte, one_ne_zero, RCLike.inner_apply, conj_trivial]
      have hsub : y 0 - ((k : ℝ) + 1) * (2 / Real.sqrt 5) -
          2 * (y 1 - ((k : ℝ) + 1) * (1 / Real.sqrt 5)) = y 0 - 2 * y 1 := by ring
      calc (y 0 - ((k : ℝ) + 1) * (2 / Real.sqrt 5)) * ξ 0 +
            (y 1 - ((k : ℝ) + 1) * (1 / Real.sqrt 5)) * ξ 1
          = ξ 0 * (y 0 - ((k : ℝ) + 1) * (2 / Real.sqrt 5) -
              2 * (y 1 - ((k : ℝ) + 1) * (1 / Real.sqrt 5))) := by rw [hξ1]; ring
        _ = ξ 0 * (y 0 - 2 * y 1) := by rw [hsub]
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hξ0 (by linarith)
    exact hinner.trans (mul_nonneg hε.le (norm_nonneg _))

/-- **Example 3.1 (normal cone in direction `v`)**:
`N_Ω(∞; v) = {(x₁, x₂) | x₂ = -(1/2)x₁, x₁ ≤ 0}`. -/
theorem innerDirInfNormalCone_example31Wedge_dirV :
    innerDirInfNormalCone example31Wedge example31DirV =
      {ξ : EuclideanSpace ℝ (Fin 2) | ξ 0 ≤ 0 ∧ ξ 1 = -(1 / 2 : ℝ) * ξ 0} := by
  ext ξ
  constructor
  · rintro ⟨x, d, hd, hdir, hd_lim⟩
    have hx_dir0 : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k 0) atTop (𝓝 (1 / Real.sqrt 5)) :=
      ((PiLp.continuous_apply 2 _ 0).continuousAt.tendsto.comp hdir.2).congr fun k ↦ by
        simp [smul_eq_mul]
    have hx_dir1 : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k 1) atTop (𝓝 (2 / Real.sqrt 5)) :=
      ((PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp hdir.2).congr fun k ↦ by
        simp [smul_eq_mul]
    have hev0 : ∀ᶠ k in atTop, 0 < x k 0 := by
      filter_upwards [hx_dir0.eventually (Ioi_mem_nhds (by positivity : (0 : ℝ) < 1 / Real.sqrt 5)),
        hdir.1.eventually (eventually_gt_atTop (0 : ℝ))] with k hk1 hk_norm
      exact (mul_pos_iff_of_pos_left (inv_pos.2 hk_norm)).1 hk1
    have hev_low : ∀ᶠ k in atTop, (1 / 2 : ℝ) * x k 0 < x k 1 := by
      have hgap : Tendsto (fun k ↦ ‖x k‖⁻¹ * (x k 1 - (1 / 2 : ℝ) * x k 0)) atTop
          (𝓝 (3 / (2 * Real.sqrt 5))) := by
        have h := hx_dir1.sub (hx_dir0.const_mul (1 / 2 : ℝ))
        rw [show 2 / Real.sqrt 5 - (1 / 2 : ℝ) * (1 / Real.sqrt 5) =
          3 / (2 * Real.sqrt 5) by ring] at h
        exact h.congr fun k ↦ by ring
      filter_upwards [hgap.eventually
          (Ioi_mem_nhds (by positivity : (0 : ℝ) < 3 / (2 * Real.sqrt 5))),
        hdir.1.eventually (eventually_gt_atTop (0 : ℝ))] with k hk1 hk_norm
      linarith [(mul_pos_iff_of_pos_left (inv_pos.2 hk_norm)).1 hk1]
    have hlin : ∀ᶠ k in atTop, d k 0 ≤ 0 ∧ d k 1 = -(1 / 2 : ℝ) * d k 0 := by
      filter_upwards [hev0, hev_low] with k hk0 hklow
      have h := (frechetNormal_wedge_of_pos rfl hk0 (hd k)).1 hklow
      exact ⟨by linarith [h.1], h.2⟩
    have hd0_lim : Tendsto (fun k ↦ d k 0) atTop (𝓝 (ξ 0)) :=
      (PiLp.continuous_apply 2 _ 0).continuousAt.tendsto.comp hd_lim
    have hd1_lim : Tendsto (fun k ↦ d k 1) atTop (𝓝 (ξ 1)) :=
      (PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp hd_lim
    refine ⟨le_of_tendsto_of_tendsto hd0_lim tendsto_const_nhds (hlin.mono fun _ hk ↦ hk.1), ?_⟩
    have hzero : Tendsto (fun k ↦ d k 1 + (1 / 2 : ℝ) * d k 0) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hlin.mono fun _ hk ↦ by linarith [hk.2])
    linarith [tendsto_nhds_unique (hd1_lim.add (hd0_lim.const_mul (1 / 2 : ℝ))) hzero]
  · rintro ⟨hξ0, hξ1⟩
    refine ⟨fun k ↦ ((k : ℝ) + 1) • example31DirV, fun _ ↦ ξ, fun k ↦ ?_,
      dirTendstoAtInf_ray norm_example31DirV, tendsto_const_nhds⟩
    rw [mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨ray_example31DirV_mem_wedge k, fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩⟩
    have hy_high : y 1 ≤ 2 * y 0 := hy.2.2
    have hinner : ⟪ξ, y - ((k : ℝ) + 1) • example31DirV⟫_ℝ ≤ 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, example31DirV, Fin.isValue,
        ↓reduceIte, one_ne_zero, RCLike.inner_apply, conj_trivial]
      have hsub : y 0 - ((k : ℝ) + 1) * (1 / Real.sqrt 5) -
          (1 / 2 : ℝ) * (y 1 - ((k : ℝ) + 1) * (2 / Real.sqrt 5)) =
          y 0 - (1 / 2 : ℝ) * y 1 := by ring
      calc (y 0 - ((k : ℝ) + 1) * (1 / Real.sqrt 5)) * ξ 0 +
            (y 1 - ((k : ℝ) + 1) * (2 / Real.sqrt 5)) * ξ 1
          = ξ 0 * (y 0 - ((k : ℝ) + 1) * (1 / Real.sqrt 5) -
              (1 / 2 : ℝ) * (y 1 - ((k : ℝ) + 1) * (2 / Real.sqrt 5))) := by rw [hξ1]; ring
        _ = ξ 0 * (y 0 - (1 / 2 : ℝ) * y 1) := by rw [hsub]
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hξ0 (by linarith)
    exact hinner.trans (mul_nonneg hε.le (norm_nonneg _))

/-- **Example 3.1 (comparison with `N_Ω(∞)` and `N_Ω(∞_{i})`, line 332)**:
`N_Ω(∞) = N_Ω(∞_{1}) = N_Ω(∞_{2}) = N_Ω(∞; u) ∪ N_Ω(∞; v)`. -/
theorem normalConeAtInfinity_example31Wedge :
    normalConeAtInfinity example31Wedge =
        innerDirInfNormalCone example31Wedge example31DirU ∪
          innerDirInfNormalCone example31Wedge example31DirV ∧
      coordInfNormalCone example31Wedge 0 =
        innerDirInfNormalCone example31Wedge example31DirU ∪
          innerDirInfNormalCone example31Wedge example31DirV ∧
      coordInfNormalCone example31Wedge 1 =
        innerDirInfNormalCone example31Wedge example31DirU ∪
          innerDirInfNormalCone example31Wedge example31DirV := by
  let unionSet : Set (EuclideanSpace ℝ (Fin 2)) :=
    {ξ : EuclideanSpace ℝ (Fin 2) |
      (0 ≤ ξ 0 ∧ ξ 1 = -2 * ξ 0) ∨ (ξ 0 ≤ 0 ∧ ξ 1 = -(1 / 2 : ℝ) * ξ 0)}
  have hunion_eq : innerDirInfNormalCone example31Wedge example31DirU ∪
      innerDirInfNormalCone example31Wedge example31DirV = unionSet := by
    rw [innerDirInfNormalCone_example31Wedge_dirU, innerDirInfNormalCone_example31Wedge_dirV]
    rfl
  have hmem_of_pos : ∀ {x d : EuclideanSpace ℝ (Fin 2)},
      0 < x 0 → d ∈ innerFrechetNormalCone example31Wedge x → d ∈ unionSet := by
    intro x d hx0 hd
    rcases lt_or_eq_of_le (hd.1.2.1) with hlow | heq_low
    · have h := (frechetNormal_wedge_of_pos rfl hx0 hd).1 hlow
      exact Or.inr ⟨by linarith [h.1], h.2⟩
    · have hhigh : x 1 < 2 * x 0 := by linarith
      exact Or.inl ((frechetNormal_wedge_of_pos rfl hx0 hd).2 hhigh)
  have hunion_closed : IsClosed unionSet :=
    ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_eq (PiLp.continuous_apply 2 _ 1)
        (continuous_const.mul (PiLp.continuous_apply 2 _ 0)))).union
      ((isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const).inter
        (isClosed_eq (PiLp.continuous_apply 2 _ 1)
          (continuous_const.mul (PiLp.continuous_apply 2 _ 0))))
  have hcoord_to_norm : ∀ (i : Fin 2) (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      Tendsto (fun k ↦ |x k i|) atTop atTop → Tendsto (fun k ↦ ‖x k‖) atTop atTop := fun i x hi ↦
    tendsto_atTop_mono (fun k ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x k) i) hi
  have hx0_pos_of_norm : ∀ {x : EuclideanSpace ℝ (Fin 2)},
      x ∈ example31Wedge → 0 < ‖x‖ → 0 < x 0 := by
    intro x hx hnorm
    refine lt_of_le_of_ne hx.1 fun h0 ↦ ?_
    have h1 : x 1 = 0 := by linarith [hx.2.1, hx.2.2]
    have hx0 : x = 0 := ext_R2 h0.symm h1
    rw [hx0, norm_zero] at hnorm
    exact lt_irrefl 0 hnorm
  have h_sub_union : ∀ (x d : ℕ → EuclideanSpace ℝ (Fin 2)) (ξ : EuclideanSpace ℝ (Fin 2)),
      (∀ k, d k ∈ innerFrechetNormalCone example31Wedge (x k)) →
      Tendsto (fun k ↦ ‖x k‖) atTop atTop → Tendsto d atTop (𝓝 ξ) → ξ ∈ unionSet :=
    fun x d ξ hd hx_inf hd_lim ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_inf.eventually (eventually_gt_atTop (0 : ℝ)))
      refine hunion_closed.mem_of_tendsto hd_lim (eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩)
      exact hmem_of_pos (hx0_pos_of_norm (hd k).1 (hN k hk)) (hd k)
  have h_union_sub_coord : ∀ i : Fin 2, unionSet ⊆ coordInfNormalCone example31Wedge i := by
    intro i ξ hξ
    rw [mem_coordInfNormalCone_iff]
    rcases hξ with hξu | hξv
    · have hmem : ξ ∈ innerDirInfNormalCone example31Wedge example31DirU := by
        rw [innerDirInfNormalCone_example31Wedge_dirU]; exact hξu
      obtain ⟨x, d, hd, hdir, hd_lim⟩ := hmem
      refine ⟨x, d, hd, ?_, hd_lim⟩
      have hui : 0 < example31DirU i := by
        fin_cases i <;> simp [example31DirU, Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)]
      have hcoord_lim : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k i) atTop (𝓝 (example31DirU i)) :=
        ((PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp hdir.2).congr fun k ↦ by
          simp [smul_eq_mul]
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hcoord_lim.eventually (Ioi_mem_nhds (half_lt_self hui)))
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hdir.1.eventually (eventually_gt_atTop (0 : ℝ)))
      have hlow : ∀ᶠ k in atTop, (example31DirU i / 2) * ‖x k‖ ≤ |x k i| := by
        filter_upwards [eventually_ge_atTop (max N M)] with k hk
        have hpos : 0 < ‖x k‖ := hM k (le_of_max_le_right hk)
        have h1 : example31DirU i / 2 < ‖x k‖⁻¹ * x k i := hN k (le_of_max_le_left hk)
        have h2 : (example31DirU i / 2) * ‖x k‖ < x k i := by
          have := (mul_lt_mul_iff_right₀ hpos).2 h1
          have hcancel : ‖x k‖ * (‖x k‖⁻¹ * x k i) = x k i := by field_simp [hpos.ne']
          linarith
        exact h2.le.trans (le_abs_self _)
      exact tendsto_atTop_mono' atTop hlow (hdir.1.const_mul_atTop (half_pos hui))
    · have hmem : ξ ∈ innerDirInfNormalCone example31Wedge example31DirV := by
        rw [innerDirInfNormalCone_example31Wedge_dirV]; exact hξv
      obtain ⟨x, d, hd, hdir, hd_lim⟩ := hmem
      refine ⟨x, d, hd, ?_, hd_lim⟩
      have hvi : 0 < example31DirV i := by
        fin_cases i <;> simp [example31DirV, Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)]
      have hcoord_lim : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k i) atTop (𝓝 (example31DirV i)) :=
        ((PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp hdir.2).congr fun k ↦ by
          simp [smul_eq_mul]
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hcoord_lim.eventually (Ioi_mem_nhds (half_lt_self hvi)))
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hdir.1.eventually (eventually_gt_atTop (0 : ℝ)))
      have hlow : ∀ᶠ k in atTop, (example31DirV i / 2) * ‖x k‖ ≤ |x k i| := by
        filter_upwards [eventually_ge_atTop (max N M)] with k hk
        have hpos : 0 < ‖x k‖ := hM k (le_of_max_le_right hk)
        have h1 : example31DirV i / 2 < ‖x k‖⁻¹ * x k i := hN k (le_of_max_le_left hk)
        have h2 : (example31DirV i / 2) * ‖x k‖ < x k i := by
          have := (mul_lt_mul_iff_right₀ hpos).2 h1
          have hcancel : ‖x k‖ * (‖x k‖⁻¹ * x k i) = x k i := by field_simp [hpos.ne']
          linarith
        exact h2.le.trans (le_abs_self _)
      exact tendsto_atTop_mono' atTop hlow (hdir.1.const_mul_atTop (half_pos hvi))
  rw [hunion_eq]
  refine ⟨Subset.antisymm (fun ξ ⟨x, d, _, hx_inf, hd, hd_lim⟩ ↦
        h_sub_union x d ξ hd hx_inf hd_lim)
      (fun ξ hξ ↦ ?_),
    Subset.antisymm (fun ξ hξ ↦
      let ⟨x, d, hd, hi, hd_lim⟩ := mem_coordInfNormalCone_iff.1 hξ
      h_sub_union x d ξ hd (hcoord_to_norm 0 x hi) hd_lim) (h_union_sub_coord 0),
    Subset.antisymm (fun ξ hξ ↦
      let ⟨x, d, hd, hi, hd_lim⟩ := mem_coordInfNormalCone_iff.1 hξ
      h_sub_union x d ξ hd (hcoord_to_norm 1 x hi) hd_lim) (h_union_sub_coord 1)⟩
  rw [← hunion_eq] at hξ
  rcases hξ with hu | hv
  · exact innerDirInfNormalCone_subset_normalConeAtInfinity example31Wedge example31DirU hu
  · exact innerDirInfNormalCone_subset_normalConeAtInfinity example31Wedge example31DirV hv

/-- **Example 3.2(a) (lines 441–445)**: for `Ω₁ = Ω₂ = ℝ_+`, `N_{Ω₁}(∞; 1) = {0}`,
`N_{Ω₂}(∞; 0) = ∅`, and `N_{Ω₁ × Ω₂}(∞; (1, 0)) = {0} × ℝ_-`, so
`N_{Ω₁ × Ω₂}(∞; (1, 0)) ⊈ N_{Ω₁}(∞; 1) × N_{Ω₂}(∞; 0)`. -/
theorem example32a_noninclusion :
    let Ω₁ : Set ℝ := Set.Ici 0
    let Ω₂ : Set ℝ := Set.Ici 0
    let P : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Ω₁ ∧ x 1 ∈ Ω₂}
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    innerDirInfNormalCone Ω₁ (1 : ℝ) = {0} ∧
      innerDirInfNormalCone Ω₂ (0 : ℝ) = ∅ ∧
      innerDirInfNormalCone P e₁ = {ξ : EuclideanSpace ℝ (Fin 2) | ξ 0 = 0 ∧ ξ 1 ≤ 0} ∧
      ¬ (innerDirInfNormalCone P e₁ ⊆
        {ξ : EuclideanSpace ℝ (Fin 2) |
          ξ 0 ∈ innerDirInfNormalCone Ω₁ (1 : ℝ) ∧ ξ 1 ∈ innerDirInfNormalCone Ω₂ (0 : ℝ)}) := by
  intro Ω₁ Ω₂ P e₁
  have hdir1 : dirTendstoAtInf (fun k : ℕ ↦ (k : ℝ) + 1) (1 : ℝ) := by
    refine ⟨?_, ?_⟩
    · refine tendsto_nat_add_one.congr fun k ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [Real.norm_of_nonneg hpos.le, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
  have h1 : innerDirInfNormalCone Ω₁ (1 : ℝ) = {0} := by
    rw [eq_singleton_iff_unique_mem]
    refine ⟨zero_mem_innerDirInfNormalCone_of_mem_asymptoticCone (by norm_num)
        ((mem_asymptoticCone_iff_exists_seq_of_norm_eq_one (by norm_num)).2
          ⟨fun k : ℕ ↦ (k : ℝ) + 1, fun _ ↦ by change (0 : ℝ) ≤ _; positivity,
            hdir1.1, hdir1.2⟩),
      fun ξ ⟨x, d, hd, hdir, hd_lim⟩ ↦ ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hdir.2.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hdir.1.eventually (eventually_gt_atTop (0 : ℝ)))
    have hd0 : ∀ᶠ k in atTop, d k = 0 := by
      filter_upwards [eventually_ge_atTop (max N M)] with k hk
      have hpos : 0 < x k := (mul_pos_iff_of_pos_left
        (inv_pos.2 (hM k (le_of_max_le_right hk)))).1 (hN k (le_of_max_le_left hk))
      have hdk := hd k
      rw [mem_innerFrechetNormalCone_iff_exists_pos] at hdk
      by_contra hne
      obtain ⟨δ, hδ, hball⟩ := hdk.2 (|d k| / 2) (half_pos (abs_pos.2 hne))
      have habs : 0 < |d k| := abs_pos.2 hne
      let s : ℝ := min (x k / 2) (δ / (2 * |d k| + 1))
      have hs : 0 < s := by dsimp [s]; positivity
      let y : ℝ := x k + s * (if 0 < d k then 1 else -1)
      have hs_le1 : s ≤ x k / 2 := min_le_left _ _
      have hs_le2 : s ≤ δ / (2 * |d k| + 1) := min_le_right _ _
      have hy_mem : y ∈ Ω₁ := by
        change (0 : ℝ) ≤ x k + s * (if 0 < d k then 1 else -1)
        split_ifs <;> linarith
      have hy_lt : ‖y - x k‖ < δ := by
        rw [Real.norm_eq_abs, show y - x k = s * (if 0 < d k then 1 else -1) by dsimp [y]; ring,
          abs_mul]
        have h1' : |if 0 < d k then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
        rw [h1', mul_one, abs_of_pos hs]
        have h3 : δ / (2 * |d k| + 1) < δ := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
        linarith
      have hineq := hball y hy_mem hy_lt
      rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
        show y - x k = s * (if 0 < d k then 1 else -1) by dsimp [y]; ring, abs_mul] at hineq
      have h1' : |if 0 < d k then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      rw [h1', mul_one, abs_of_pos hs] at hineq
      by_cases hpos_d : 0 < d k
      · simp only [hpos_d, ↓reduceIte, mul_one, abs_of_pos hpos_d] at hineq
        have : s * d k ≤ s * (d k / 2) := by linarith
        have := (mul_le_mul_iff_right₀ hs).1 this
        linarith
      · have hneg_d : d k < 0 := lt_of_le_of_ne (not_lt.1 hpos_d) hne
        simp only [hpos_d, ↓reduceIte, mul_neg, mul_one, abs_of_neg hneg_d] at hineq
        have : s * (-d k) ≤ s * (-d k / 2) := by linarith
        have := (mul_le_mul_iff_right₀ hs).1 this
        linarith
    exact tendsto_nhds_unique hd_lim (tendsto_const_nhds.congr' (hd0.mono fun _ h ↦ h.symm))
  have h2 : innerDirInfNormalCone Ω₂ (0 : ℝ) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro ξ ⟨x, _, _, hdir, _⟩
    have hnorm1 : ∀ᶠ k in atTop, ‖‖x k‖⁻¹ • x k‖ = (1 : ℝ) := by
      filter_upwards [hdir.1.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk.le), inv_mul_cancel₀ hk.ne']
    have hlim1 : Tendsto (fun k ↦ ‖‖x k‖⁻¹ • x k‖) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (hnorm1.mono fun _ h ↦ h.symm)
    have hlim0 : Tendsto (fun k ↦ ‖‖x k‖⁻¹ • x k‖) atTop (𝓝 (0 : ℝ)) := by
      have hc := (continuous_norm.tendsto (0 : ℝ)).comp hdir.2
      rw [norm_zero] at hc
      exact hc
    linarith [tendsto_nhds_unique hlim1 hlim0]
  have hP : innerDirInfNormalCone P e₁ = {ξ : EuclideanSpace ℝ (Fin 2) | ξ 0 = 0 ∧ ξ 1 ≤ 0} := by
    ext ξ
    constructor
    · rintro ⟨x, d, hd, hdir, hd_lim⟩
      have hx0_lim : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k 0) atTop (𝓝 1) :=
        ((PiLp.continuous_apply 2 _ 0).continuousAt.tendsto.comp hdir.2).congr fun k ↦ by
          simp [smul_eq_mul]
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hx0_lim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)))
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hdir.1.eventually (eventually_gt_atTop (0 : ℝ)))
      have hd_spec : ∀ᶠ k in atTop, d k 0 = 0 ∧ d k 1 ≤ 0 := by
        filter_upwards [eventually_ge_atTop (max N M)] with k hk
        have hx0_pos : 0 < x k 0 := (mul_pos_iff_of_pos_left
          (inv_pos.2 (hM k (le_of_max_le_right hk)))).1 (hN k (le_of_max_le_left hk))
        have hdk := hd k
        have hx1_nonneg : 0 ≤ x k 1 := hdk.1.2
        rw [mem_innerFrechetNormalCone_iff_exists_pos] at hdk
        have hdir_le : ∀ (v : EuclideanSpace ℝ (Fin 2)),
            (∃ δ₀ > (0 : ℝ), ∀ t ∈ Ioo 0 δ₀, x k + t • v ∈ P) → ⟪d k, v⟫_ℝ ≤ 0 := by
          rintro v ⟨δ₀, hδ₀, hv⟩
          by_cases hv0 : v = 0
          · simp [hv0]
          · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
            refine le_of_forall_pos_le_add fun ε hε ↦ ?_
            obtain ⟨δ, hδ, hball⟩ := hdk.2 (ε / ‖v‖) (div_pos hε hv_pos)
            let t : ℝ := min (δ₀ / 2) (δ / (2 * ‖v‖))
            have ht : 0 < t := by positivity
            have hlt : ‖(x k + t • v) - x k‖ < δ := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
              calc t * ‖v‖ ≤ (δ / (2 * ‖v‖)) * ‖v‖ :=
                    mul_le_mul_of_nonneg_right (min_le_right _ _) hv_pos.le
                _ = δ / 2 := by field_simp [hv_pos.ne']
                _ < δ := half_lt_self hδ
            have hineq := hball (x k + t • v)
              (hv t ⟨ht, (min_le_left _ _).trans_lt (half_lt_self hδ₀)⟩) hlt
            rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le]
              at hineq
            have h1' : t * ⟪d k, v⟫_ℝ ≤ t * ε := by
              have heq : (ε / ‖v‖) * (t * ‖v‖) = t * ε := by field_simp [hv_pos.ne']
              linarith
            linarith [(mul_le_mul_iff_right₀ ht).1 h1']
        have he₁_0 : e₁ 0 = 1 := by simp [e₁]
        have he₁_1 : e₁ 1 = 0 := by simp [e₁]
        have hpos0 := hdir_le e₁ ⟨1, zero_lt_one, fun t ⟨ht0, _⟩ ↦
          ⟨by simp [Ω₁, e₁]; linarith,
           by change (0 : ℝ) ≤ (x k).ofLp 1 + t * e₁.ofLp 1; rw [he₁_1]; linarith⟩⟩
        have hneg0 := hdir_le (-e₁) ⟨x k 0 / 2, half_pos hx0_pos, fun t ⟨_, ht⟩ ↦
          ⟨by simp [Ω₁, e₁]; linarith,
           by change (0 : ℝ) ≤ (x k).ofLp 1 + t * (-e₁.ofLp 1); rw [he₁_1]; linarith⟩⟩
        have hpos1 := hdir_le (EuclideanSpace.single 1 (1 : ℝ)) ⟨1, zero_lt_one, fun t ⟨ht0, _⟩ ↦
          ⟨by
             simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, ne_eq, zero_ne_one,
               not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, add_zero]
             exact hx0_pos.le,
           by simp [Ω₂]; linarith⟩⟩
        simp only [e₁, EuclideanSpace.inner_single_right, RCLike.conj_to_real, inner_neg_right]
          at hpos0 hneg0 hpos1
        exact ⟨by linarith, by linarith⟩
      have hd0_lim : Tendsto (fun k ↦ d k 0) atTop (𝓝 (ξ 0)) :=
        (PiLp.continuous_apply 2 _ 0).continuousAt.tendsto.comp hd_lim
      have hd1_lim : Tendsto (fun k ↦ d k 1) atTop (𝓝 (ξ 1)) :=
        (PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp hd_lim
      refine ⟨tendsto_nhds_unique hd0_lim
          (tendsto_const_nhds.congr' (hd_spec.mono fun _ hk ↦ hk.1.symm)),
        le_of_tendsto_of_tendsto hd1_lim tendsto_const_nhds (hd_spec.mono fun _ hk ↦ hk.2)⟩
    · rintro ⟨hξ0, hξ1⟩
      have he₁_0 : e₁ 0 = 1 := by simp [e₁]
      refine ⟨fun k ↦ ((k : ℝ) + 1) • e₁, fun _ ↦ ξ, fun k ↦ ?_,
        dirTendstoAtInf_ray (by simp [e₁]), tendsto_const_nhds⟩
      rw [mem_innerFrechetNormalCone_iff_exists_pos]
      refine ⟨⟨by change (0 : ℝ) ≤ ((k : ℝ) + 1) * e₁.ofLp 0; rw [he₁_0]; positivity,
               by simp [Ω₂, e₁]⟩,
        fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩⟩
      have hinner : ⟪ξ, y - ((k : ℝ) + 1) • e₁⟫_ℝ ≤ 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e₁, Fin.isValue,
          RCLike.inner_apply, conj_trivial, hξ0]
        have hy1 : 0 ≤ y 1 := hy.2
        have hsub : (y 0 - ((k : ℝ) + 1) * (EuclideanSpace.single 0 (1 : ℝ)) 0) * 0 +
            (y 1 - ((k : ℝ) + 1) * (EuclideanSpace.single 0 (1 : ℝ)) 1) * ξ 1 = y 1 * ξ 1 := by
          simp
        exact hsub ▸ mul_nonpos_of_nonneg_of_nonpos hy1 hξ1
      exact hinner.trans (mul_nonneg hε.le (norm_nonneg _))
  refine ⟨h1, h2, hP, fun hsub ↦ ?_⟩
  have hmem : (-EuclideanSpace.single 1 (1 : ℝ)) ∈ innerDirInfNormalCone P e₁ := by
    rw [hP]
    simp
  have hbad := hsub hmem
  rw [h2] at hbad
  exact hbad.2

/-- **Example 3.2(b) (lines 447–453)**: for `Ω₁ = {2^k | k ∈ ℕ}` and `Ω₂ = {3 * 2^k | k ∈ ℕ}`,
`(1, 1) ∉ (Ω₁ × Ω₂)^∞`, `N_{Ω₁ × Ω₂}(∞; (1, 1)) = ∅` (and likewise in the normalized direction
`(1/√2, 1/√2)`), whereas `N_{Ω₁}(∞; 1) = ℝ` and `N_{Ω₂}(∞; 1) = ℝ`, so
`N_{Ω₁}(∞; 1) × N_{Ω₂}(∞; 1) ⊈ N_{Ω₁ × Ω₂}(∞; (1, 1))`. -/
theorem example32b_noninclusion :
    let Ω₁ : Set ℝ := Set.range (fun k : ℕ ↦ (2 : ℝ) ^ k)
    let Ω₂ : Set ℝ := Set.range (fun k : ℕ ↦ 3 * (2 : ℝ) ^ k)
    let P : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Ω₁ ∧ x 1 ∈ Ω₂}
    let u₁₁ : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
    u₁₁ ∉ asymptoticCone ℝ P ∧
      innerDirInfNormalCone P u₁₁ = ∅ ∧
      innerDirInfNormalCone P (‖u₁₁‖⁻¹ • u₁₁) = ∅ ∧
      innerDirInfNormalCone Ω₁ (1 : ℝ) = Set.univ ∧
      innerDirInfNormalCone Ω₂ (1 : ℝ) = Set.univ ∧
      ¬ ({ξ : EuclideanSpace ℝ (Fin 2) |
          ξ 0 ∈ innerDirInfNormalCone Ω₁ (1 : ℝ) ∧ ξ 1 ∈ innerDirInfNormalCone Ω₂ (1 : ℝ)} ⊆
        innerDirInfNormalCone P u₁₁) ∧
      ¬ ({ξ : EuclideanSpace ℝ (Fin 2) |
          ξ 0 ∈ innerDirInfNormalCone Ω₁ (1 : ℝ) ∧ ξ 1 ∈ innerDirInfNormalCone Ω₂ (1 : ℝ)} ⊆
        innerDirInfNormalCone P (‖u₁₁‖⁻¹ • u₁₁)) := by
  intro Ω₁ Ω₂ P u₁₁
  have h_no_seq : ∀ (t : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      0 < c → (∀ k, 0 < t k) → (∀ k, x k ∈ P) →
      Tendsto (fun k ↦ (t k)⁻¹ • x k) atTop (𝓝 (c • u₁₁)) → False := by
    intro t x c hc ht_pos hx_mem hlim
    choose n hn using fun k ↦ (hx_mem k).1
    choose m hm using fun k ↦ (hx_mem k).2
    have h0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hlim
    have h1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt.tendsto.comp hlim
    have hlim0 : Tendsto (fun k ↦ (t k)⁻¹ * x k 0) atTop (𝓝 c) := by
      have heq0 : (c • u₁₁) 0 = c := by simp [u₁₁]
      rw [heq0] at h0
      exact h0.congr fun k ↦ by simp [smul_eq_mul]
    have hlim1 : Tendsto (fun k ↦ (t k)⁻¹ * x k 1) atTop (𝓝 c) := by
      have heq1 : (c • u₁₁) 1 = c := by simp [u₁₁]
      rw [heq1] at h1
      exact h1.congr fun k ↦ by simp [smul_eq_mul]
    have hratio : Tendsto (fun k ↦ x k 1 / x k 0) atTop (𝓝 1) := by
      have hdiv := hlim1.div hlim0 hc.ne'
      rw [div_self hc.ne'] at hdiv
      refine hdiv.congr fun k ↦ ?_
      have hx0_ne : x k 0 ≠ 0 := by rw [← hn k]; positivity
      dsimp only [Pi.div_apply]
      field_simp [hx0_ne, (ht_pos k).ne']
    obtain ⟨k, hk⟩ := eventually_atTop.1
      (hratio.eventually (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)))
    specialize hk k le_rfl
    rw [Real.dist_eq, ← hm k, ← hn k] at hk
    have hgap : (1 / 4 : ℝ) ≤ |3 * (2 : ℝ) ^ m k / (2 : ℝ) ^ n k - 1| := by
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m k := by positivity
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n k := by positivity
      rcases le_or_gt (n k) (m k) with hnm | hmn
      · have hle : (2 : ℝ) ^ n k ≤ (2 : ℝ) ^ m k := by gcongr; norm_num
        have h3 : (3 : ℝ) ≤ 3 * (2 : ℝ) ^ m k / (2 : ℝ) ^ n k := by
          rw [le_div_iff₀ h2n_pos]; linarith
        linarith [le_abs_self (3 * (2 : ℝ) ^ m k / (2 : ℝ) ^ n k - 1)]
      · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hmn) with heq | hlt2
        · have hdiv : 3 * (2 : ℝ) ^ m k / (2 : ℝ) ^ n k = 3 / 2 := by
            rw [← heq, pow_succ]; field_simp [h2m_pos.ne']
          rw [hdiv]; norm_num
        · have hle_nat : m k + 2 ≤ n k := hlt2
          have hpow : (2 : ℝ) ^ (m k + 2) ≤ (2 : ℝ) ^ n k := by gcongr; norm_num
          rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num] at hpow
          have hle : 3 * (2 : ℝ) ^ m k / (2 : ℝ) ^ n k ≤ 3 / 4 := by
            rw [div_le_div_iff₀ h2n_pos (by norm_num : (0 : ℝ) < 4)]; linarith
          have hneg : 1 / 4 ≤ -(3 * (2 : ℝ) ^ m k / (2 : ℝ) ^ n k - 1) := by linarith
          exact hneg.trans (neg_le_abs _)
    exact absurd hk (not_lt.2 hgap)
  have hu₁₁_not : u₁₁ ∉ asymptoticCone ℝ P := by
    intro hmem
    obtain ⟨t, x, _, ht_pos, hx_mem, hlim⟩ := mem_asymptoticCone_iff_exists_seq.1 hmem
    exact h_no_seq t x 1 zero_lt_one ht_pos hx_mem (by simpa [one_smul] using hlim)
  have hP_empty : innerDirInfNormalCone P u₁₁ = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro ξ ⟨x, d, hd, hdir, _⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hdir.1.eventually (eventually_gt_atTop (0 : ℝ)))
    have hdir2 : Tendsto (fun k ↦ ‖x (k + N)‖⁻¹ • x (k + N)) atTop (𝓝 ((1 : ℝ) • u₁₁)) := by
      rw [one_smul]
      exact hdir.2.comp (tendsto_add_atTop_nat N)
    exact h_no_seq (fun k ↦ ‖x (k + N)‖) (fun k ↦ x (k + N)) 1 zero_lt_one
      (fun k ↦ hN (k + N) (Nat.le_add_left N k)) (fun k ↦ (hd (k + N)).1) hdir2
  have hu₁₁_pos : 0 < ‖u₁₁‖ := norm_pos_iff.2 fun h ↦ by
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h
    simp [u₁₁] at this
  have hP_unit_empty : innerDirInfNormalCone P (‖u₁₁‖⁻¹ • u₁₁) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro ξ ⟨x, d, hd, hdir, _⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hdir.1.eventually (eventually_gt_atTop (0 : ℝ)))
    exact h_no_seq (fun k ↦ ‖x (k + N)‖) (fun k ↦ x (k + N)) ‖u₁₁‖⁻¹ (inv_pos.2 hu₁₁_pos)
      (fun k ↦ hN (k + N) (Nat.le_add_left N k)) (fun k ↦ (hd (k + N)).1)
      (hdir.2.comp (tendsto_add_atTop_nat N))
  have h_univ : ∀ (c : ℝ), 0 < c →
      innerDirInfNormalCone (Set.range (fun k : ℕ ↦ c * (2 : ℝ) ^ k)) (1 : ℝ) = Set.univ := by
    intro c hc
    rw [eq_univ_iff_forall]
    intro ξ
    let x : ℕ → ℝ := fun k ↦ c * (2 : ℝ) ^ k
    have hx_pos : ∀ k, 0 < x k := fun k ↦ by positivity
    refine ⟨x, fun _ ↦ ξ, fun k ↦ ?_, ⟨?_, ?_⟩, tendsto_const_nhds⟩
    · rw [mem_innerFrechetNormalCone_iff_exists_pos]
      refine ⟨⟨k, rfl⟩, fun ε hε ↦ ⟨c / 2, half_pos hc, fun y hy hlt ↦ ?_⟩⟩
      obtain ⟨m, rfl⟩ := hy
      have hmk : m = k := by
        by_contra hne
        have hdiff : (1 : ℝ) ≤ |(2 : ℝ) ^ m - (2 : ℝ) ^ k| := by
          rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
          · have hpow : (2 : ℕ) ^ m + 1 ≤ 2 ^ k := Nat.pow_lt_pow_right one_lt_two hlt'
            have hreal : (2 : ℝ) ^ m + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hpow
            rw [abs_of_neg (by linarith)]; linarith
          · have hpow : (2 : ℕ) ^ k + 1 ≤ 2 ^ m := Nat.pow_lt_pow_right one_lt_two hgt'
            have hreal : (2 : ℝ) ^ k + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hpow
            rw [abs_of_pos (by linarith)]; linarith
        rw [Real.norm_eq_abs, show c * (2 : ℝ) ^ m - x k = c * ((2 : ℝ) ^ m - (2 : ℝ) ^ k) by
          dsimp [x]; ring, abs_mul, abs_of_pos hc] at hlt
        have := mul_le_mul_of_nonneg_left hdiff hc.le
        linarith
      subst hmk
      simp [x]
    · refine ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hc).congr
        fun k ↦ by dsimp [x]; rw [abs_of_pos (by positivity)]
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      rw [Real.norm_of_nonneg (hx_pos k).le, smul_eq_mul, inv_mul_cancel₀ (hx_pos k).ne']
  have hΩ₁ : innerDirInfNormalCone Ω₁ (1 : ℝ) = Set.univ := by
    simpa only [Ω₁, one_mul] using h_univ 1 zero_lt_one
  have hΩ₂ : innerDirInfNormalCone Ω₂ (1 : ℝ) = Set.univ := h_univ 3 (by norm_num)
  refine ⟨hu₁₁_not, hP_empty, hP_unit_empty, hΩ₁, hΩ₂, fun hsub ↦ ?_, fun hsub ↦ ?_⟩
  · have hmem := hsub (by rw [hΩ₁, hΩ₂]; trivial : (0 : EuclideanSpace ℝ (Fin 2)) ∈ _)
    rw [hP_empty] at hmem
    exact hmem
  · have hmem := hsub (by rw [hΩ₁, hΩ₂]; trivial : (0 : EuclideanSpace ℝ (Fin 2)) ∈ _)
    rw [hP_unit_empty] at hmem
    exact hmem

end Examples

end Papers.arxiv_2510_09179
