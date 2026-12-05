module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amalia Adlerteg, Linus Carlsson, "Bounds of
   sub-triangles", arXiv:2505.03749 (v1), https://arxiv.org/abs/2505.03749. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import «Papers».arxiv_2505_03749.EquilateralOrbit

/-!
# Region `Ω₁`, Closedness (`Manuscript.tex:285`), and Sharp Angle Bounds

Defines the hyperbolic geodesic cones from the external points `S₁₀` of `Γ_eq` to the
invariant circles `C₁, C₂, C₃`, defines `Ω₁` (`Manuscript.tex:281–282`), proves that `Ω₁` is
closed (Lemma on `Manuscript.tex:285`), and proves the sharp lower/upper angle envelopes
`arctan (√3 / 11) ≤ α z` and `γ z ≤ arccos (-5 / (2√7))` on `Ω₁`.
-/

public section

open scoped UpperHalfPlane EuclideanGeometry MatrixGroups ComplexConjugate

namespace Papers.arxiv_2505_03749

/-! ### Hyperbolic geodesic cones and definition of `Ω₁` -/

/-- Hyperbolic geodesic cone from apex `p` to the closed hyperbolic disk `Metric.closedBall ω r`:
all points `z ∈ ℍ` lying on at least one hyperbolic geodesic segment `[p, q]` with
`q ∈ Metric.closedBall ω r`. -/
def geodesicCone (p ω : UpperHalfPlane) (r : ℝ) : Set UpperHalfPlane :=
  { z : UpperHalfPlane | ∃ q ∈ Metric.closedBall ω r, dist p z + dist z q = dist p q }

/-- The 14 Perdomo–Plaza active tangent-cone pairs `(p, ω_k)` from `S₁₀` to `{C₁, C₂, C₃}`
satisfying `cosh d(p, ω_k) = √(3/2)`. -/
noncomputable def activeConePairs : Set (UpperHalfPlane × UpperHalfPlane) :=
  { (mkSqrt3 (1 / 2) (1 / 2) (by norm_num), omega1),
    (mkSqrt3 (1 / 14) (3 / 14) (by norm_num), omega1),
    (mkSqrt3 (1 / 6) (1 / 6) (by norm_num), omega1),
    (mkSqrt3 (1 / 6) (1 / 6) (by norm_num), omega2),
    (mkSqrt3 (5 / 26) (3 / 26) (by norm_num), omega2),
    (mkSqrt3 (13 / 42) (1 / 14) (by norm_num), omega2),
    (mkSqrt3 (5 / 14) (1 / 14) (by norm_num), omega2),
    (mkSqrt3 (5 / 14) (1 / 14) (by norm_num), omega3),
    (mkSqrt3 (7 / 18) (1 / 18) (by norm_num), omega3),
    (mkSqrt3 (29 / 62) (3 / 62) (by norm_num), omega3),
    (mkSqrt3 (1 / 2) (1 / 18) (by norm_num), omega3),
    (mkSqrt3 (1 / 2) (1 / 6) (by norm_num), omega1),
    (mkSqrt3 (1 / 2) (1 / 6) (by norm_num), omega2),
    (mkSqrt3 (1 / 2) (1 / 6) (by norm_num), omega3) }

lemma activeConePairs_def : activeConePairs =
    { (mkSqrt3 (1 / 2) (1 / 2) (by norm_num), omega1),
      (mkSqrt3 (1 / 14) (3 / 14) (by norm_num), omega1),
      (mkSqrt3 (1 / 6) (1 / 6) (by norm_num), omega1),
      (mkSqrt3 (1 / 6) (1 / 6) (by norm_num), omega2),
      (mkSqrt3 (5 / 26) (3 / 26) (by norm_num), omega2),
      (mkSqrt3 (13 / 42) (1 / 14) (by norm_num), omega2),
      (mkSqrt3 (5 / 14) (1 / 14) (by norm_num), omega2),
      (mkSqrt3 (5 / 14) (1 / 14) (by norm_num), omega3),
      (mkSqrt3 (7 / 18) (1 / 18) (by norm_num), omega3),
      (mkSqrt3 (29 / 62) (3 / 62) (by norm_num), omega3),
      (mkSqrt3 (1 / 2) (1 / 18) (by norm_num), omega3),
      (mkSqrt3 (1 / 2) (1 / 6) (by norm_num), omega1),
      (mkSqrt3 (1 / 2) (1 / 6) (by norm_num), omega2),
      (mkSqrt3 (1 / 2) (1 / 6) (by norm_num), omega3) } := by
  rfl

lemma mem_geodesicCone_iff {p ω : UpperHalfPlane} {r : ℝ} {z : UpperHalfPlane} :
    z ∈ geodesicCone p ω r ↔ ∃ q ∈ Metric.closedBall ω r, dist p z + dist z q = dist p q := by
  rfl

/-- Region `Ω₁` (`Manuscript.tex:281–282`): the intersection with `Σ` of `C₁ ∪ C₂ ∪ C₃`
together with the 14 tangent geodesic cones from the external points `S₁₀` of `Γ_eq`
to `C₁`, `C₂`, and `C₃`. -/
noncomputable def Omega1 : Set UpperHalfPlane :=
  Sigma ∩ (CUnion ∪ ⋃ pair ∈ activeConePairs, geodesicCone pair.1 pair.2 circleRadius)

lemma mem_Omega1_iff {z : UpperHalfPlane} :
    z ∈ Omega1 ↔ z ∈ Sigma ∧ (z ∈ CUnion ∨
      ∃ p ω, (p, ω) ∈ activeConePairs ∧ z ∈ geodesicCone p ω circleRadius) := by
  simp only [Omega1, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, exists_prop, Prod.exists]

lemma geodesicCone_subset_Omega1 {p ω z : UpperHalfPlane}
    (hpair : (p, ω) ∈ activeConePairs) (hz : z ∈ Sigma)
    (hcone : z ∈ geodesicCone p ω circleRadius) : z ∈ Omega1 :=
  mem_Omega1_iff.mpr ⟨hz, Or.inr ⟨p, ω, hpair, hcone⟩⟩

lemma mem_geodesicCone_self (p ω : UpperHalfPlane) (r : ℝ) (hr : 0 ≤ r) :
    p ∈ geodesicCone p ω r := by
  refine ⟨ω, Metric.mem_closedBall_self hr, ?_⟩
  simp

lemma circleRadius_pos : 0 < circleRadius := by
  rw [circleRadius]
  apply Real.log_pos
  rw [← sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  norm_num

/-! ### Closedness of `Ω₁` (Lemma on `Manuscript.tex:285`, citing Perdomo et al. Lemma 5) -/

lemma isClosed_geodesicCone (p ω : UpperHalfPlane) (r : ℝ) :
    IsClosed (geodesicCone p ω r) := by
  refine IsSeqClosed.isClosed ?_
  intro u z hu hz
  choose q hq hd using hu
  obtain ⟨q₀, hq₀, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall ω r).tendsto_subseq hq
  refine ⟨q₀, hq₀, ?_⟩
  have hid : Continuous (fun x : UpperHalfPlane => dist p x) := continuous_const.dist continuous_id
  have h1 : Filter.Tendsto (fun n => dist p (u (φ n)) + dist (u (φ n)) (q (φ n)))
      Filter.atTop (nhds (dist p z + dist z q₀)) :=
    ((hid.tendsto z).comp (hz.comp hφ_mono.tendsto_atTop)).add
      ((hz.comp hφ_mono.tendsto_atTop).dist hφ_lim)
  have h2 : Filter.Tendsto (fun n => dist p (q (φ n))) Filter.atTop (nhds (dist p q₀)) :=
    (hid.tendsto q₀).comp hφ_lim
  have heq : (fun n => dist p (u (φ n)) + dist (u (φ n)) (q (φ n))) =
      (fun n => dist p (q (φ n))) := funext fun n => hd (φ n)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Lemma (`Manuscript.tex:285`): `Ω₁` is a closed subset of `ℍ`. -/
lemma isClosed_Omega1 : IsClosed Omega1 := by
  refine isClosed_sigma.inter (isClosed_CUnion.union ?_)
  rw [activeConePairs]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.iUnion_iUnion_eq_or_left,
    Set.iUnion_iUnion_eq_left]
  refine (isClosed_geodesicCone _ _ _).union ((isClosed_geodesicCone _ _ _).union
    ((isClosed_geodesicCone _ _ _).union ((isClosed_geodesicCone _ _ _).union
    ((isClosed_geodesicCone _ _ _).union ((isClosed_geodesicCone _ _ _).union
    ((isClosed_geodesicCone _ _ _).union ((isClosed_geodesicCone _ _ _).union
    ((isClosed_geodesicCone _ _ _).union ((isClosed_geodesicCone _ _ _).union
    ((isClosed_geodesicCone _ _ _).union ((isClosed_geodesicCone _ _ _).union
    ((isClosed_geodesicCone _ _ _).union (isClosed_geodesicCone _ _ _)))))))))))))

/-! ### Inclusion of `C₁ ∪ C₂ ∪ C₃` and `S₁₀` in `Ω₁` -/

lemma C1_subset_Sigma : C1 ⊆ Sigma := by
  intro z hz
  rw [mem_C1_iff] at hz
  refine ⟨?_, ?_⟩
  · have h1 : (z.re - 1 / 3) ^ 2 ≤ (1 / 6) ^ 2 := by nlinarith [sq_nonneg (z.im - 1 / 2)]
    nlinarith [sq_nonneg (z.re - 1 / 2)]
  · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, coe_norm_sub_one_sq]
    have hcs : (4 * (1 / 3 - z.re) + 3 * (z.im - 1 / 2)) ^ 2 ≤ (5 / 6 : ℝ) ^ 2 := by
      have : 25 * ((z.re - 1 / 3) ^ 2 + (z.im - 1 / 2) ^ 2) -
          (4 * (1 / 3 - z.re) + 3 * (z.im - 1 / 2)) ^ 2 =
          (3 * (1 / 3 - z.re) - 4 * (z.im - 1 / 2)) ^ 2 := by ring
      nlinarith [sq_nonneg (3 * (1 / 3 - z.re) - 4 * (z.im - 1 / 2))]
    have hlin_cs : 4 * (1 / 3 - z.re) + 3 * (z.im - 1 / 2) ≤ 5 / 6 := by
      nlinarith [sq_nonneg (4 * (1 / 3 - z.re) + 3 * (z.im - 1 / 2) - 5 / 6)]
    have h_alg : (z.re - 1) ^ 2 + z.im ^ 2 =
        ((z.re - 1 / 3) ^ 2 + (z.im - 1 / 2) ^ 2) +
          (4 * (1 / 3 - z.re) + 3 * (z.im - 1 / 2)) / 3 + 25 / 36 := by ring
    linarith

lemma C2_subset_Sigma : C2 ⊆ Sigma := by
  intro z hz
  rw [mem_C2_iff] at hz
  refine ⟨?_, ?_⟩
  · have h1 : (z.re - 1 / 3) ^ 2 ≤ (1 / 12) ^ 2 := by nlinarith [sq_nonneg (z.im - 1 / 4)]
    nlinarith [sq_nonneg (z.re - 1 / 2)]
  · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, coe_norm_sub_one_sq]
    have hx : 1 / 4 ≤ z.re := by nlinarith [sq_nonneg (z.re - 1 / 4), sq_nonneg (z.im - 1 / 4)]
    have hy : z.im ≤ 1 / 3 := by nlinarith [sq_nonneg (z.re - 1 / 3), sq_nonneg (z.im - 1 / 3)]
    nlinarith

lemma C3_subset_Sigma : C3 ⊆ Sigma := by
  intro z hz
  rw [mem_C3_iff] at hz
  refine ⟨?_, ?_⟩
  · have h1 : (z.re - 4 / 9) ^ 2 ≤ (1 / 18) ^ 2 := by nlinarith [sq_nonneg (z.im - 1 / 6)]
    nlinarith [sq_nonneg (z.re - 1 / 2)]
  · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, coe_norm_sub_one_sq]
    have hx : 7 / 18 ≤ z.re := by nlinarith [sq_nonneg (z.re - 7 / 18), sq_nonneg (z.im - 1 / 6)]
    have hy : z.im ≤ 2 / 9 := by nlinarith [sq_nonneg (z.re - 4 / 9), sq_nonneg (z.im - 2 / 9)]
    nlinarith

lemma CUnion_subset_Sigma : CUnion ⊆ Sigma := by
  rintro z ((h1 | h2) | h3)
  · exact C1_subset_Sigma h1
  · exact C2_subset_Sigma h2
  · exact C3_subset_Sigma h3

lemma CUnion_subset_Omega1 : CUnion ⊆ Omega1 :=
  fun _ hz => ⟨CUnion_subset_Sigma hz, Or.inl hz⟩

lemma S10True_subset_Sigma : S10True ⊆ Sigma := by
  intro z hz
  exact orbit_subset_sigma zEq_mem_sigma (S10True_subset_orbit_zEq hz)

lemma S10True_subset_Omega1 : S10True ⊆ Omega1 := by
  intro p hp
  rw [mem_Omega1_iff]
  refine ⟨S10True_subset_Sigma hp, Or.inr ?_⟩
  simp only [S10True, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨_, omega1, ?_, mem_geodesicCone_self _ _ _ circleRadius_pos.le⟩
    rw [activeConePairs]; exact Or.inl rfl
  · refine ⟨_, omega1, ?_, mem_geodesicCone_self _ _ _ circleRadius_pos.le⟩
    rw [activeConePairs]; exact Or.inr (Or.inl rfl)
  · refine ⟨_, omega1, ?_, mem_geodesicCone_self _ _ _ circleRadius_pos.le⟩
    rw [activeConePairs]; exact Or.inr (Or.inr (Or.inl rfl))
  · refine ⟨_, omega2, ?_, mem_geodesicCone_self _ _ _ circleRadius_pos.le⟩
    rw [activeConePairs]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · refine ⟨_, omega2, ?_, mem_geodesicCone_self _ _ _ circleRadius_pos.le⟩
    rw [activeConePairs]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · refine ⟨_, omega2, ?_, mem_geodesicCone_self _ _ _ circleRadius_pos.le⟩
    rw [activeConePairs]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · refine ⟨_, omega3, ?_, mem_geodesicCone_self _ _ _ circleRadius_pos.le⟩
    rw [activeConePairs]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · refine ⟨_, omega3, ?_, mem_geodesicCone_self _ _ _ circleRadius_pos.le⟩
    rw [activeConePairs]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl rfl)))))))))
  · refine ⟨_, omega3, ?_, mem_geodesicCone_self _ _ _ circleRadius_pos.le⟩
    rw [activeConePairs]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  · refine ⟨_, omega1, ?_, mem_geodesicCone_self _ _ _ circleRadius_pos.le⟩
    rw [activeConePairs]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))

lemma zEq_mem_Omega1 : zEq ∈ Omega1 := by
  apply S10True_subset_Omega1
  have : zEq = mkSqrt3 (1 / 2) (1 / 2) (by norm_num) := by
    apply UpperHalfPlane.ext; apply Complex.ext <;> simp [zEq, mkSqrt3]; ring
  rw [this]
  simp [S10True]

lemma zRight_mem_Omega1 : zRight ∈ Omega1 :=
  CUnion_subset_Omega1 (Or.inl (Or.inl zRight_mem_C1))

lemma zGammaPrime_mem_Omega1 : zGammaPrime ∈ Omega1 := by
  apply S10True_subset_Omega1
  have : zGammaPrime = mkSqrt3 (29 / 62) (3 / 62) (by norm_num) := by
    apply UpperHalfPlane.ext; apply Complex.ext <;> simp [zGammaPrime, mkSqrt3]; ring
  rw [this]
  simp [S10True]

/-! ### Concavity of angle boundary functions along hyperbolic geodesics -/

private lemma abs_eq_of_cosh_eq {a b : ℝ} (h : Real.cosh a = Real.cosh b) : |a| = |b| :=
  le_antisymm (Real.cosh_le_cosh.mp (le_of_eq h)) (Real.cosh_le_cosh.mp (le_of_eq h.symm))

private lemma dist_add_eq_im_axis {d : ℝ} (hd : 0 < d) {u : UpperHalfPlane}
    (h : dist UpperHalfPlane.I u +
      dist u (UpperHalfPlane.mk ⟨0, Real.exp d⟩ (Real.exp_pos d)) = d) :
    u.re = 0 ∧ u.im = Real.exp (dist UpperHalfPlane.I u) := by
  let q : UpperHalfPlane := UpperHalfPlane.mk ⟨0, Real.exp d⟩ (Real.exp_pos d)
  have hy : 0 < u.im := u.im_pos
  have he : 0 < Real.exp d := Real.exp_pos d
  have h1 : |Real.log u.im| ≤ dist UpperHalfPlane.I u := by
    rw [← abs_of_nonneg (dist_nonneg (x := UpperHalfPlane.I) (y := u)),
      ← Real.cosh_le_cosh, Real.cosh_log hy, UpperHalfPlane.cosh_dist']
    simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, mul_one]
    have hsq : 0 ≤ u.re ^ 2 := sq_nonneg u.re
    have hinv : u.im + u.im⁻¹ = (u.im ^ 2 + 1) / u.im := by field_simp
    rw [hinv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : |Real.log u.im - d| ≤ dist u q := by
    rw [← abs_of_nonneg (dist_nonneg (x := u) (y := q)),
      ← Real.cosh_le_cosh, Real.cosh_sub, Real.cosh_log hy, Real.sinh_log hy,
      Real.cosh_eq, Real.sinh_eq, UpperHalfPlane.cosh_dist']
    simp only [q]
    have hinv_u : u.im⁻¹ = 1 / u.im := inv_eq_one_div _
    have hinv_e : (Real.exp d)⁻¹ = 1 / Real.exp d := inv_eq_one_div _
    rw [Real.exp_neg, hinv_u, hinv_e]
    have hsq : 0 ≤ u.re ^ 2 := sq_nonneg u.re
    have hsimp : ((u.im + 1 / u.im) / 2) * ((Real.exp d + 1 / Real.exp d) / 2) -
        ((u.im - 1 / u.im) / 2) * ((Real.exp d - 1 / Real.exp d) / 2) =
        (u.im ^ 2 + (Real.exp d) ^ 2) / (2 * (u.im * Real.exp d)) := by
      field_simp; ring
    rw [hsimp, ← mul_assoc]
    change (u.im ^ 2 + (Real.exp d) ^ 2) / (2 * u.im * Real.exp d) ≤
      ((u.re - 0) ^ 2 + u.im ^ 2 + (Real.exp d) ^ 2) / (2 * u.im * Real.exp d)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hy he]
  have habs_sum : |Real.log u.im| + |Real.log u.im - d| = d := by
    have htri : d ≤ |Real.log u.im| + |Real.log u.im - d| := by
      calc d = |d| := (abs_of_pos hd).symm
        _ = |Real.log u.im + -(Real.log u.im - d)| := by ring_nf
        _ ≤ |Real.log u.im| + |-(Real.log u.im - d)| := abs_add_le _ _
        _ = |Real.log u.im| + |Real.log u.im - d| := by rw [abs_neg]
    linarith
  have heq1 : |Real.log u.im| = dist UpperHalfPlane.I u := by linarith
  have hcosh1 : Real.cosh (dist UpperHalfPlane.I u) = Real.cosh (Real.log u.im) := by
    rw [← Real.cosh_abs (Real.log u.im), heq1]
  rw [UpperHalfPlane.cosh_dist', Real.cosh_log hy] at hcosh1
  simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, mul_one] at hcosh1
  have hre0 : u.re = 0 := by
    have hinv : u.im + u.im⁻¹ = (u.im ^ 2 + 1) / u.im := by field_simp
    rw [hinv] at hcosh1
    field_simp at hcosh1
    nlinarith
  have hlog_nonneg : 0 ≤ Real.log u.im := by
    by_contra hneg
    push Not at hneg
    have hsub_neg : Real.log u.im - d < 0 := by linarith
    rw [abs_of_neg hneg, abs_of_neg hsub_neg] at habs_sum
    linarith
  rw [abs_of_nonneg hlog_nonneg] at heq1
  exact ⟨hre0, by rw [← heq1, Real.exp_log hy]⟩

lemma im_axis_dist_between {w₁ w₂ u : UpperHalfPlane}
    (hw₁ : w₁.re = 0) (hw₂ : w₂.re = 0)
    (hsum : dist w₁ u + dist u w₂ = dist w₁ w₂) :
    u.re = 0 ∧ min w₁.im w₂.im ≤ u.im ∧ u.im ≤ max w₁.im w₂.im := by
  by_cases hw_eq : w₁ = w₂
  · subst hw_eq
    have h0 : dist w₁ u = 0 := by
      have hd1 : 0 ≤ dist w₁ u := dist_nonneg
      have hd2 : dist u w₁ = dist w₁ u := dist_comm u w₁
      have hd3 : dist w₁ w₁ = 0 := dist_self w₁
      linarith
    have hu : u = w₁ := (dist_eq_zero.mp h0).symm
    subst hu
    exact ⟨hw₁, by simp, by simp⟩
  have hd_pos : 0 < dist w₁ w₂ := dist_pos.mpr hw_eq
  by_cases hle : w₁.im ≤ w₂.im
  · have hy1 : 0 < w₁.im := w₁.im_pos
    have hy1_ne : w₁.im ≠ 0 := w₁.im_ne_zero
    let g : GL (Fin 2) ℝ := mkGL2 (1 / w₁.im) 0 0 1 (by
      rw [mul_one, zero_mul, sub_zero]; exact one_div_ne_zero hy1_ne)
    have hg_det : 0 < g.det.val := by
      rw [mkGL2_det_val, mul_one, zero_mul, sub_zero]; exact one_div_pos.mpr hy1
    have hgp : g • w₁ = UpperHalfPlane.I := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_smul_of_det_pos hg_det]
      have hden : UpperHalfPlane.denom g w₁ ≠ 0 := UpperHalfPlane.denom_ne_zero g w₁
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, g, mkGL2_apply_00, mkGL2_apply_01,
        mkGL2_apply_10, mkGL2_apply_11] at hden ⊢
      rw [div_eq_iff hden]
      apply Complex.ext <;> simp [hw₁]; field_simp
    have hgw2_eq : g • w₂ = UpperHalfPlane.mk ⟨0, w₂.im / w₁.im⟩ (by positivity) := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_smul_of_det_pos hg_det]
      have hden : UpperHalfPlane.denom g w₂ ≠ 0 := UpperHalfPlane.denom_ne_zero g w₂
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, g, mkGL2_apply_00, mkGL2_apply_01,
        mkGL2_apply_10, mkGL2_apply_11] at hden ⊢
      rw [div_eq_iff hden]
      apply Complex.ext <;> simp [hw₂]; field_simp
    have hgq_im : (g • w₂).im = Real.exp (dist w₁ w₂) := by
      have him : (g • w₂).im = w₂.im / w₁.im := by rw [hgw2_eq]; rfl
      have hre : (g • w₂).re = 0 := by rw [hgw2_eq]; rfl
      have hdist_gq : dist UpperHalfPlane.I (g • w₂) = dist w₁ w₂ := by
        rw [← hgp, (isometry_gl2_smul g).dist_eq]
      have hcosh : Real.cosh (dist w₁ w₂) = Real.cosh (Real.log (g • w₂).im) := by
        rw [← hdist_gq, UpperHalfPlane.cosh_dist', Real.cosh_log (g • w₂).im_pos]
        simp [hre]; field_simp; ring
      have habs := abs_eq_of_cosh_eq hcosh
      have h1_le : 1 ≤ (g • w₂).im := by rw [him, one_le_div hy1]; exact hle
      rw [abs_of_pos hd_pos, abs_of_nonneg (Real.log_nonneg h1_le)] at habs
      rw [habs, Real.exp_log (g • w₂).im_pos]
    have hgq : g • w₂ = UpperHalfPlane.mk ⟨0, Real.exp (dist w₁ w₂)⟩ (Real.exp_pos _) := by
      have hre : (g • w₂).re = 0 := by rw [hgw2_eq]; rfl
      apply UpperHalfPlane.ext; apply Complex.ext
      · change (g • w₂).re = 0; exact hre
      · change (g • w₂).im = Real.exp (dist w₁ w₂); exact hgq_im
    have hgu_sum : dist UpperHalfPlane.I (g • u) +
        dist (g • u) (UpperHalfPlane.mk ⟨0, Real.exp (dist w₁ w₂)⟩ (Real.exp_pos _)) =
        dist w₁ w₂ := by
      rw [← hgp, ← hgq, (isometry_gl2_smul g).dist_eq, (isometry_gl2_smul g).dist_eq]
      exact hsum
    obtain ⟨hgu_re, hgu_im⟩ := dist_add_eq_im_axis hd_pos hgu_sum
    have hgu_im' : (g • u).im = Real.exp (dist w₁ u) := by
      rw [hgu_im, ← hgp, (isometry_gl2_smul g).dist_eq]
    let pt : UpperHalfPlane := UpperHalfPlane.mk ⟨0, w₁.im * Real.exp (dist w₁ u)⟩ (by positivity)
    have hgpt : g • pt = g • u := by
      apply UpperHalfPlane.ext; apply Complex.ext
      · change (g • pt).re = (g • u).re
        rw [hgu_re, ← UpperHalfPlane.coe_re, UpperHalfPlane.coe_smul_of_det_pos hg_det]
        simp [UpperHalfPlane.num, UpperHalfPlane.denom, g, pt]
      · change (g • pt).im = (g • u).im
        rw [hgu_im', ← UpperHalfPlane.coe_im, UpperHalfPlane.coe_smul_of_det_pos hg_det]
        simp [UpperHalfPlane.num, UpperHalfPlane.denom, g, pt]; field_simp
    have hu_eq : u = pt := by rw [← inv_smul_smul g u, ← hgpt, inv_smul_smul]
    have hd_le : dist w₁ u ≤ dist w₁ w₂ := by linarith [dist_nonneg (x := u) (y := w₂)]
    have hw2_eq : w₂.im = w₁.im * Real.exp (dist w₁ w₂) := by
      have him : (g • w₂).im = w₂.im / w₁.im := by rw [hgw2_eq]; rfl
      rw [hgq_im] at him
      field_simp at him; linarith
    rw [min_eq_left hle, max_eq_right hle, hu_eq]
    dsimp [pt]
    refine ⟨rfl, le_mul_of_one_le_right hy1.le (Real.one_le_exp dist_nonneg), ?_⟩
    rw [hw2_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd_le) hy1.le
  · push Not at hle
    have hy1 : 0 < w₁.im := w₁.im_pos
    have hy2 : 0 < w₂.im := w₂.im_pos
    have hy2_ne : w₂.im ≠ 0 := w₂.im_ne_zero
    let g : GL (Fin 2) ℝ := mkGL2 0 (-w₁.im) 1 0 (by linarith)
    have hg_det : 0 < g.det.val := by rw [mkGL2_det_val]; linarith
    have hgp : g • w₁ = UpperHalfPlane.I := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_smul_of_det_pos hg_det]
      have hden : UpperHalfPlane.denom g w₁ ≠ 0 := UpperHalfPlane.denom_ne_zero g w₁
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, g, mkGL2_apply_00, mkGL2_apply_01,
        mkGL2_apply_10, mkGL2_apply_11] at hden ⊢
      rw [div_eq_iff hden]
      apply Complex.ext <;> simp [hw₁]
    have hgw2_eq : g • w₂ = UpperHalfPlane.mk ⟨0, w₁.im / w₂.im⟩ (by positivity) := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_smul_of_det_pos hg_det]
      have hden : UpperHalfPlane.denom g w₂ ≠ 0 := UpperHalfPlane.denom_ne_zero g w₂
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, g, mkGL2_apply_00, mkGL2_apply_01,
        mkGL2_apply_10, mkGL2_apply_11] at hden ⊢
      rw [div_eq_iff hden]
      apply Complex.ext <;> simp [hw₂]; field_simp
    have hgq_im : (g • w₂).im = Real.exp (dist w₁ w₂) := by
      have him : (g • w₂).im = w₁.im / w₂.im := by rw [hgw2_eq]; rfl
      have hre : (g • w₂).re = 0 := by rw [hgw2_eq]; rfl
      have hdist_gq : dist UpperHalfPlane.I (g • w₂) = dist w₁ w₂ := by
        rw [← hgp, (isometry_gl2_smul g).dist_eq]
      have hcosh : Real.cosh (dist w₁ w₂) = Real.cosh (Real.log (g • w₂).im) := by
        rw [← hdist_gq, UpperHalfPlane.cosh_dist', Real.cosh_log (g • w₂).im_pos]
        simp [hre]; field_simp; ring
      have habs := abs_eq_of_cosh_eq hcosh
      have h1_le : 1 ≤ (g • w₂).im := by rw [him, one_le_div hy2]; exact hle.le
      rw [abs_of_pos hd_pos, abs_of_nonneg (Real.log_nonneg h1_le)] at habs
      rw [habs, Real.exp_log (g • w₂).im_pos]
    have hgq : g • w₂ = UpperHalfPlane.mk ⟨0, Real.exp (dist w₁ w₂)⟩ (Real.exp_pos _) := by
      have hre : (g • w₂).re = 0 := by rw [hgw2_eq]; rfl
      apply UpperHalfPlane.ext; apply Complex.ext
      · change (g • w₂).re = 0; exact hre
      · change (g • w₂).im = Real.exp (dist w₁ w₂); exact hgq_im
    have hgu_sum : dist UpperHalfPlane.I (g • u) +
        dist (g • u) (UpperHalfPlane.mk ⟨0, Real.exp (dist w₁ w₂)⟩ (Real.exp_pos _)) =
        dist w₁ w₂ := by
      rw [← hgp, ← hgq, (isometry_gl2_smul g).dist_eq, (isometry_gl2_smul g).dist_eq]
      exact hsum
    obtain ⟨hgu_re, hgu_im⟩ := dist_add_eq_im_axis hd_pos hgu_sum
    have hgu_im' : (g • u).im = Real.exp (dist w₁ u) := by
      rw [hgu_im, ← hgp, (isometry_gl2_smul g).dist_eq]
    let pt : UpperHalfPlane := UpperHalfPlane.mk ⟨0, w₁.im / Real.exp (dist w₁ u)⟩ (by positivity)
    have hgpt : g • pt = g • u := by
      apply UpperHalfPlane.ext; apply Complex.ext
      · change (g • pt).re = (g • u).re
        rw [hgu_re, ← UpperHalfPlane.coe_re, UpperHalfPlane.coe_smul_of_det_pos hg_det]
        simp only [UpperHalfPlane.num, UpperHalfPlane.denom, g, mkGL2_apply_00, mkGL2_apply_01,
          mkGL2_apply_10, mkGL2_apply_11, pt]
        rw [Complex.div_re]; simp
      · change (g • pt).im = (g • u).im
        rw [hgu_im', ← UpperHalfPlane.coe_im, UpperHalfPlane.coe_smul_of_det_pos hg_det]
        simp only [UpperHalfPlane.num, UpperHalfPlane.denom, g, mkGL2_apply_00, mkGL2_apply_01,
          mkGL2_apply_10, mkGL2_apply_11, pt]
        rw [Complex.div_im]; simp; field_simp
    have hu_eq : u = pt := by rw [← inv_smul_smul g u, ← hgpt, inv_smul_smul]
    have hd_le : dist w₁ u ≤ dist w₁ w₂ := by linarith [dist_nonneg (x := u) (y := w₂)]
    have hw2_eq : w₂.im = w₁.im / Real.exp (dist w₁ w₂) := by
      have him : (g • w₂).im = w₁.im / w₂.im := by rw [hgw2_eq]; rfl
      rw [hgq_im] at him
      have he0 : Real.exp (dist w₁ w₂) ≠ 0 := (Real.exp_pos _).ne'
      field_simp at him ⊢; linarith
    rw [min_eq_right hle.le, max_eq_left hle.le, hu_eq]
    dsimp [pt]
    refine ⟨rfl, ?_, div_le_self hy1.le (Real.one_le_exp dist_nonneg)⟩
    rw [hw2_eq]
    exact div_le_div_of_nonneg_left hy1.le (Real.exp_pos _) (Real.exp_le_exp.mpr hd_le)

lemma chord_le_geodesic_vertical {p q z : UpperHalfPlane}
    (hre : p.re = q.re) (hdist : dist p z + dist z q = dist p q) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1,
      z.re = (1 - s) * p.re + s * q.re ∧
      (1 - s) * p.im + s * q.im ≤ z.im := by
  let g : GL (Fin 2) ℝ := mkGL2 1 (-p.re) 0 1 (by norm_num)
  have hg_det : 0 < g.det.val := by rw [mkGL2_det_val]; norm_num
  have hgp_re : (g • p).re = 0 := by
    rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_smul_of_det_pos hg_det]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, g]
  have hgq_re : (g • q).re = 0 := by
    rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_smul_of_det_pos hg_det]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, g, hre]
  have hsum' : dist (g • p) (g • z) + dist (g • z) (g • q) = dist (g • p) (g • q) := by
    rw [(isometry_gl2_smul g).dist_eq, (isometry_gl2_smul g).dist_eq,
      (isometry_gl2_smul g).dist_eq]
    exact hdist
  obtain ⟨hgz_re, hmin, _⟩ := im_axis_dist_between hgp_re hgq_re hsum'
  have hgu_im : ∀ u : UpperHalfPlane, (g • u).im = u.im := fun u => by
    rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_smul_of_det_pos hg_det]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, g]
  have hz_re : z.re = p.re := by
    rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_smul_of_det_pos hg_det] at hgz_re
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, g] at hgz_re
    linarith
  rw [hgu_im p, hgu_im q, hgu_im z] at hmin
  by_cases hpq_im : p.im ≤ q.im
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · simp [hz_re]
    · simp [min_eq_left hpq_im] at hmin; simpa using hmin
  · push Not at hpq_im
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · simp [hz_re, hre]
    · simp [min_eq_right hpq_im.le] at hmin; simpa using hmin

lemma circle_to_im_axis {p q : UpperHalfPlane} (xc rSq R : ℝ)
    (hp_circ : (p.re - xc) ^ 2 + p.im ^ 2 = rSq)
    (hq_circ : (q.re - xc) ^ 2 + q.im ^ 2 = rSq)
    (hR : 0 < R) (hR2 : R ^ 2 = rSq) :
    ∃ g0 : GL (Fin 2) ℝ, 0 < g0.det.val ∧
      (g0 • p).re = 0 ∧ (g0 • q).re = 0 ∧
      ∀ (u : ℝ) (hu : 0 < u),
        (g0⁻¹ • UpperHalfPlane.mk ⟨0, u⟩ hu).re = xc + R * (1 - u ^ 2) / (1 + u ^ 2) ∧
        ((g0⁻¹ • UpperHalfPlane.mk ⟨0, u⟩ hu).re - xc) ^ 2 +
          (g0⁻¹ • UpperHalfPlane.mk ⟨0, u⟩ hu).im ^ 2 = rSq := by
  let g0 : GL (Fin 2) ℝ := mkGL2 1 (-(xc + R)) 1 (-(xc - R)) (by linarith)
  have hg0_det : 0 < g0.det.val := by rw [mkGL2_det_val]; linarith
  have hre_zero : ∀ u : UpperHalfPlane, (u.re - xc) ^ 2 + u.im ^ 2 = rSq → (g0 • u).re = 0 := by
    intro u hu
    have hcoe : ((g0 • u : UpperHalfPlane) : ℂ) =
        (((u : ℂ) - xc) - R) / (((u : ℂ) - xc) + R) := by
      rw [UpperHalfPlane.coe_smul_of_det_pos hg0_det]
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, g0, mkGL2_apply_00, mkGL2_apply_01,
        mkGL2_apply_10, mkGL2_apply_11]
      push_cast; ring
    have hden : (((u : ℂ) - xc) + R) ≠ 0 := by
      intro h0
      have him : ((((u : ℂ) - xc) + R)).im = 0 := by rw [h0]; simp
      simp at him
      linarith [u.im_pos]
    rw [← UpperHalfPlane.coe_re, hcoe, Complex.div_re]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, UpperHalfPlane.coe_re,
      Complex.sub_im, Complex.add_im, Complex.ofReal_im, UpperHalfPlane.coe_im, sub_zero,
      add_zero]
    have hnum : (u.re - xc - R) * (u.re - xc + R) + u.im * u.im = 0 := by nlinarith
    rw [← add_div, hnum, zero_div]
  refine ⟨g0, hg0_det, hre_zero p hp_circ, hre_zero q hq_circ, ?_⟩
  intro u hu
  let pt : UpperHalfPlane := UpperHalfPlane.mk ⟨xc + R * (1 - u ^ 2) / (1 + u ^ 2),
    2 * R * u / (1 + u ^ 2)⟩ (by positivity)
  have hgw : g0 • pt = UpperHalfPlane.mk ⟨0, u⟩ hu := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos hg0_det]
    have hden : UpperHalfPlane.denom g0 pt ≠ 0 := UpperHalfPlane.denom_ne_zero g0 pt
    rw [div_eq_iff hden]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, g0, mkGL2_apply_00, mkGL2_apply_01,
      mkGL2_apply_10, mkGL2_apply_11, pt]
    have hu1 : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    apply Complex.ext
    · simp; field_simp; ring
    · simp; field_simp; ring
  have heq_pt : g0⁻¹ • UpperHalfPlane.mk ⟨0, u⟩ hu = pt := by rw [← hgw, inv_smul_smul]
  rw [heq_pt]
  refine ⟨rfl, ?_⟩
  dsimp [pt]
  have hu1 : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp
  rw [← hR2]
  ring

lemma chord_le_geodesic_circle {p q z : UpperHalfPlane}
    (hre : p.re ≠ q.re) (hdist : dist p z + dist z q = dist p q) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1,
      z.re = (1 - s) * p.re + s * q.re ∧
      (1 - s) * p.im + s * q.im ≤ z.im ∧
      ∃ xc rSq : ℝ,
        (p.re - xc) ^ 2 + p.im ^ 2 = rSq ∧
        (q.re - xc) ^ 2 + q.im ^ 2 = rSq ∧
        (z.re - xc) ^ 2 + z.im ^ 2 = rSq := by
  set xc : ℝ := ((p.re ^ 2 + p.im ^ 2) - (q.re ^ 2 + q.im ^ 2)) / (2 * (p.re - q.re)) with hxc_def
  set rSq : ℝ := (p.re - xc) ^ 2 + p.im ^ 2 with hrSq_def
  set R : ℝ := Real.sqrt rSq with hR_def
  have hrSq_pos : 0 < rSq := by rw [hrSq_def]; nlinarith [sq_pos_of_pos p.im_pos]
  have hR : 0 < R := by rw [hR_def]; exact Real.sqrt_pos.mpr hrSq_pos
  have hR2 : R ^ 2 = rSq := by rw [hR_def]; exact Real.sq_sqrt hrSq_pos.le
  have hrSq1 : (p.re - xc) ^ 2 + p.im ^ 2 = rSq := hrSq_def.symm
  have hrSq2 : (q.re - xc) ^ 2 + q.im ^ 2 = rSq := by
    have hden : 2 * (p.re - q.re) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hre)
    have hxc : xc * (2 * (p.re - q.re)) =
        (p.re ^ 2 + p.im ^ 2) - (q.re ^ 2 + q.im ^ 2) := by
      rw [hxc_def]; exact div_mul_cancel₀ _ hden
    rw [hrSq_def]
    have hsq : ((q.re - xc) ^ 2 + q.im ^ 2) - ((p.re - xc) ^ 2 + p.im ^ 2) =
        xc * (2 * (p.re - q.re)) - ((p.re ^ 2 + p.im ^ 2) - (q.re ^ 2 + q.im ^ 2)) := by
      ring
    linarith
  clear_value xc rSq R
  obtain ⟨g0, _, hw₁_re, hw₂_re, hre_formula⟩ := circle_to_im_axis xc rSq R hrSq1 hrSq2 hR hR2
  let w₁ : UpperHalfPlane := g0 • p
  let w₂ : UpperHalfPlane := g0 • q
  have hw_sum : dist w₁ (g0 • z) + dist (g0 • z) w₂ = dist w₁ w₂ := by
    rw [(isometry_gl2_smul g0).dist_eq, (isometry_gl2_smul g0).dist_eq,
      (isometry_gl2_smul g0).dist_eq]
    exact hdist
  obtain ⟨hg0z_re, hu_min, hu_max⟩ := im_axis_dist_between hw₁_re hw₂_re hw_sum
  have hp_eq : p = g0⁻¹ • UpperHalfPlane.mk ⟨0, w₁.im⟩ w₁.im_pos := by
    have : w₁ = UpperHalfPlane.mk ⟨0, w₁.im⟩ w₁.im_pos := by
      apply UpperHalfPlane.ext; apply Complex.ext
      · change w₁.re = 0; exact hw₁_re
      · rfl
    rw [← this, inv_smul_smul]
  have hq_eq : q = g0⁻¹ • UpperHalfPlane.mk ⟨0, w₂.im⟩ w₂.im_pos := by
    have : w₂ = UpperHalfPlane.mk ⟨0, w₂.im⟩ w₂.im_pos := by
      apply UpperHalfPlane.ext; apply Complex.ext
      · change w₂.re = 0; exact hw₂_re
      · rfl
    rw [← this, inv_smul_smul]
  have hz_eq : z = g0⁻¹ • UpperHalfPlane.mk ⟨0, (g0 • z).im⟩ (g0 • z).im_pos := by
    have : g0 • z = UpperHalfPlane.mk ⟨0, (g0 • z).im⟩ (g0 • z).im_pos := by
      apply UpperHalfPlane.ext; apply Complex.ext
      · change (g0 • z).re = 0; exact hg0z_re
      · rfl
    rw [← this, inv_smul_smul]
  have hp_re := (hre_formula w₁.im w₁.im_pos).1
  have hq_re := (hre_formula w₂.im w₂.im_pos).1
  have hz_re_eq := (hre_formula (g0 • z).im (g0 • z).im_pos).1
  have hcircle_z := (hre_formula (g0 • z).im (g0 • z).im_pos).2
  rw [← hp_eq] at hp_re
  rw [← hq_eq] at hq_re
  rw [← hz_eq] at hz_re_eq hcircle_z
  have hmono : ∀ a b : ℝ, 0 < a → a ≤ b →
      xc + R * (1 - b ^ 2) / (1 + b ^ 2) ≤ xc + R * (1 - a ^ 2) / (1 + a ^ 2) := by
    intro a b ha hab
    have ha1 : 0 < 1 + a ^ 2 := by positivity
    have hb1 : 0 < 1 + b ^ 2 := by positivity
    have hdiff : R * (1 - a ^ 2) / (1 + a ^ 2) - R * (1 - b ^ 2) / (1 + b ^ 2) =
        2 * R * (b - a) * (b + a) / ((1 + a ^ 2) * (1 + b ^ 2)) := by field_simp; ring
    have hpos_diff : 0 ≤ 2 * R * (b - a) * (b + a) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
      have : 0 ≤ b - a := by linarith
      have : 0 ≤ b + a := by linarith
      positivity
    linarith
  have hx_between : min p.re q.re ≤ z.re ∧ z.re ≤ max p.re q.re := by
    rcases le_total w₁.im w₂.im with hle | hle
    · rw [min_eq_left hle] at hu_min; rw [max_eq_right hle] at hu_max
      exact ⟨min_le_of_right_le (by rw [hq_re, hz_re_eq]; exact hmono _ _ (g0 • z).im_pos hu_max),
        le_max_of_le_left (by rw [hz_re_eq, hp_re]; exact hmono _ _ w₁.im_pos hu_min)⟩
    · rw [min_eq_right hle] at hu_min; rw [max_eq_left hle] at hu_max
      exact ⟨min_le_of_left_le (by rw [hp_re, hz_re_eq]; exact hmono _ _ (g0 • z).im_pos hu_max),
        le_max_of_le_right (by rw [hz_re_eq, hq_re]; exact hmono _ _ w₂.im_pos hu_min)⟩
  set s : ℝ := (z.re - p.re) / (q.re - p.re) with hs_def
  have hqp_ne : q.re - p.re ≠ 0 := sub_ne_zero.mpr (Ne.symm hre)
  have hs_eq : z.re = (1 - s) * p.re + s * q.re := by
    rw [hs_def]
    have : ((z.re - p.re) / (q.re - p.re)) * (q.re - p.re) = z.re - p.re :=
      div_mul_cancel₀ _ hqp_ne
    linarith
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hs_def]
    rcases lt_or_gt_of_ne hre with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hx_between
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hx_between
      exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
        (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩
  clear_value s
  refine ⟨s, hs_mem, hs_eq, ?_, ⟨xc, rSq, hrSq1, hrSq2, hcircle_z⟩⟩
  have hchord_nn : 0 ≤ (1 - s) * p.im + s * q.im := by
    have := hs_mem.1; have := hs_mem.2; have := p.im_pos.le; have := q.im_pos.le; positivity
  rw [← sq_le_sq₀ hchord_nn z.im_pos.le]
  have hp_circ : p.im ^ 2 = rSq - (p.re - xc) ^ 2 := by linarith [hrSq1]
  have hq_circ : q.im ^ 2 = rSq - (q.re - xc) ^ 2 := by linarith [hrSq2]
  have hz_circ : z.im ^ 2 = rSq - (z.re - xc) ^ 2 := by linarith [hcircle_z]
  have hconc : ((1 - s) * p.im + s * q.im) ^ 2 ≤ (1 - s) * p.im ^ 2 + s * q.im ^ 2 := by
    have h1 : (1 - s) * p.im ^ 2 + s * q.im ^ 2 - ((1 - s) * p.im + s * q.im) ^ 2 =
        s * (1 - s) * (p.im - q.im) ^ 2 := by ring
    have h2 : 0 ≤ s * (1 - s) * (p.im - q.im) ^ 2 := by
      have := hs_mem.1; have := hs_mem.2; positivity
    linarith
  have hquad : (1 - s) * (rSq - (p.re - xc) ^ 2) + s * (rSq - (q.re - xc) ^ 2) -
      (rSq - ((1 - s) * p.re + s * q.re - xc) ^ 2) =
      -(s * (1 - s) * (p.re - q.re) ^ 2) := by ring
  have h3 : 0 ≤ s * (1 - s) * (p.re - q.re) ^ 2 := by
    have := hs_mem.1; have := hs_mem.2; positivity
  rw [hz_circ, hs_eq]
  rw [hp_circ, hq_circ] at hconc
  linarith

private lemma geodesic_concavity_bounds {p q z : UpperHalfPlane}
    (hdist : dist p z + dist z q = dist p q)
    (hp1 : Real.sqrt 3 * (1 - p.re) ≤ 11 * p.im)
    (hq1 : Real.sqrt 3 * (1 - q.re) ≤ 11 * q.im)
    (hp2 : 0 ≤ 3 * p.im ^ 2 + 5 * Real.sqrt 3 * p.im - 3 * p.re * (1 - p.re))
    (hq2 : 0 ≤ 3 * q.im ^ 2 + 5 * Real.sqrt 3 * q.im - 3 * q.re * (1 - q.re)) :
    Real.sqrt 3 * (1 - z.re) ≤ 11 * z.im ∧
    0 ≤ 3 * z.im ^ 2 + 5 * Real.sqrt 3 * z.im - 3 * z.re * (1 - z.re) := by
  by_cases hre_eq : p.re = q.re
  · obtain ⟨s, hs, hre, him⟩ := chord_le_geodesic_vertical hre_eq hdist
    have hs0 : 0 ≤ s := hs.1
    have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
    constructor
    · have hlin :
          11 * ((1 - s) * p.im + s * q.im) - Real.sqrt 3 * (1 - ((1 - s) * p.re + s * q.re)) =
          (1 - s) * (11 * p.im - Real.sqrt 3 * (1 - p.re)) +
          s * (11 * q.im - Real.sqrt 3 * (1 - q.re)) := by ring
      rw [hre]; nlinarith
    · have hz_re : z.re = p.re := by rw [hre, ← hre_eq]; ring
      have hmin_im : min p.im q.im ≤ z.im := by
        rcases le_total p.im q.im with hle | hle
        · rw [min_eq_left hle]; nlinarith
        · rw [min_eq_right hle]; nlinarith
      rcases le_total p.im q.im with hle | hle
      · rw [min_eq_left hle] at hmin_im
        rw [hz_re]; nlinarith [p.im_pos, z.im_pos, Real.sqrt_nonneg 3]
      · rw [min_eq_right hle] at hmin_im
        rw [hz_re, hre_eq]; nlinarith [q.im_pos, z.im_pos, Real.sqrt_nonneg 3]
  · obtain ⟨s, hs, hre, him, xc, rSq, hc_p, hc_q, hc_z⟩ :=
      chord_le_geodesic_circle hre_eq hdist
    have hs0 : 0 ≤ s := hs.1
    have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
    constructor
    · have hlin :
          11 * ((1 - s) * p.im + s * q.im) - Real.sqrt 3 * (1 - ((1 - s) * p.re + s * q.re)) =
          (1 - s) * (11 * p.im - Real.sqrt 3 * (1 - p.re)) +
          s * (11 * q.im - Real.sqrt 3 * (1 - q.re)) := by ring
      rw [hre]; nlinarith
    · have h_lin_expr : ∀ u : UpperHalfPlane, (u.re - xc) ^ 2 + u.im ^ 2 = rSq →
          3 * u.im ^ 2 + 5 * Real.sqrt 3 * u.im - 3 * u.re * (1 - u.re) =
          (6 * xc - 3) * u.re + 5 * Real.sqrt 3 * u.im + 3 * (rSq - xc ^ 2) := by
        intro u hcu; linarith
      rw [h_lin_expr z hc_z, hre]
      rw [h_lin_expr p hc_p] at hp2
      rw [h_lin_expr q hc_q] at hq2
      have hcomb :
          0 ≤ (1 - s) * ((6 * xc - 3) * p.re + 5 * Real.sqrt 3 * p.im + 3 * (rSq - xc ^ 2)) +
          s * ((6 * xc - 3) * q.re + 5 * Real.sqrt 3 * q.im + 3 * (rSq - xc ^ 2)) := by
        nlinarith
      have h_id : (1 - s) * ((6 * xc - 3) * p.re + 5 * Real.sqrt 3 * p.im + 3 * (rSq - xc ^ 2)) +
          s * ((6 * xc - 3) * q.re + 5 * Real.sqrt 3 * q.im + 3 * (rSq - xc ^ 2)) =
          (6 * xc - 3) * ((1 - s) * p.re + s * q.re) +
          5 * Real.sqrt 3 * ((1 - s) * p.im + s * q.im) + 3 * (rSq - xc ^ 2) := by ring
      have h_y : 5 * Real.sqrt 3 * ((1 - s) * p.im + s * q.im) ≤ 5 * Real.sqrt 3 * z.im := by
        nlinarith [Real.sqrt_nonneg 3]
      linarith

/-! ### Sharp angle bounds on `Ω₁` -/

private lemma CUnion_angle_bounds {z : UpperHalfPlane} (hz : z ∈ CUnion) :
    Real.sqrt 3 * (1 - z.re) ≤ 11 * z.im ∧
    0 ≤ 3 * z.im ^ 2 + 5 * Real.sqrt 3 * z.im - 3 * z.re * (1 - z.re) := by
  have hs3_lt : Real.sqrt 3 < 1733 / 1000 := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hs3_gt : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
    rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]; norm_num
  have hy_pos : 0 < z.im := z.im_pos
  rcases hz with (h1 | h2) | h3
  · rw [mem_C1_iff] at h1
    have hx_lo : 1 / 6 ≤ z.re := by nlinarith [sq_nonneg (z.im - 1 / 2)]
    have hy_lo : 1 / 3 ≤ z.im := by nlinarith [sq_nonneg (z.re - 1 / 3)]
    constructor
    · nlinarith
    · nlinarith [sq_nonneg (z.re - 1 / 2), sq_nonneg (z.im - 1 / 3)]
  · rw [mem_C2_iff] at h2
    have hx_lo : 1 / 4 ≤ z.re := by nlinarith [sq_nonneg (z.im - 1 / 4)]
    have hy_lo : 1 / 6 ≤ z.im := by nlinarith [sq_nonneg (z.re - 1 / 3)]
    constructor
    · nlinarith
    · nlinarith [sq_nonneg (z.re - 1 / 2), sq_nonneg (z.im - 1 / 6)]
  · rw [mem_C3_iff] at h3
    have hx_lo : 7 / 18 ≤ z.re := by nlinarith [sq_nonneg (z.im - 1 / 6)]
    have hy_lo : 1 / 9 ≤ z.im := by nlinarith [sq_nonneg (z.re - 4 / 9)]
    constructor
    · nlinarith
    · nlinarith [sq_nonneg (z.re - 1 / 2), sq_nonneg (z.im - 1 / 9)]

private lemma S10True_angle_bounds {p : UpperHalfPlane} (hp : p ∈ S10True) :
    Real.sqrt 3 * (1 - p.re) ≤ 11 * p.im ∧
    0 ≤ 3 * p.im ^ 2 + 5 * Real.sqrt 3 * p.im - 3 * p.re * (1 - p.re) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  simp only [S10True, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mkSqrt3_re, mkSqrt3_im] <;>
    constructor <;> nlinarith

lemma omega1_angle_bounds {z : UpperHalfPlane} (hz : z ∈ Omega1) :
    Real.sqrt 3 * (1 - z.re) ≤ 11 * z.im ∧
    0 ≤ 3 * z.im ^ 2 + 5 * Real.sqrt 3 * z.im - 3 * z.re * (1 - z.re) := by
  rcases hz with ⟨_, hc | hcone⟩
  · exact CUnion_angle_bounds hc
  · simp only [Set.mem_iUnion, exists_prop] at hcone
    obtain ⟨pair, hpair, hcone_z⟩ := hcone
    have hp_mem : pair.1 ∈ S10True := by
      simp only [activeConePairs, Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
      rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;>
        simp [S10True]
    have hω_mem : pair.2 = omega1 ∨ pair.2 = omega2 ∨ pair.2 = omega3 := by
      simp only [activeConePairs, Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
      rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;>
        simp
    obtain ⟨hp1, hp2⟩ := S10True_angle_bounds hp_mem
    obtain ⟨q, hq, hd⟩ := hcone_z
    have hq_cu : q ∈ CUnion := by
      rcases hω_mem with hω | hω | hω
      · rw [hω] at hq; exact Or.inl (Or.inl hq)
      · rw [hω] at hq; exact Or.inl (Or.inr hq)
      · rw [hω] at hq; exact Or.inr hq
    obtain ⟨hq1, hq2⟩ := CUnion_angle_bounds hq_cu
    exact geodesic_concavity_bounds hd hp1 hq1 hp2 hq2

lemma cot_gamma_ge_of_mem_Omega1 {z : UpperHalfPlane} (hz : z ∈ Omega1) :
    -5 * Real.sqrt 3 / 3 ≤ Real.cos (gamma z) / Real.sin (gamma z) := by
  rw [cot_gamma]
  obtain ⟨_, h2⟩ := omega1_angle_bounds hz
  have hy : 0 < z.im := z.im_pos
  rw [← mul_le_mul_iff_right₀ hy]
  have hmul : z.im * (z.im - z.re * (1 - z.re) / z.im) = z.im ^ 2 - z.re * (1 - z.re) := by
    field_simp
  rw [hmul]
  linarith

lemma gamma_le_arccos_of_mem_Omega1 {z : UpperHalfPlane} (hz : z ∈ Omega1) :
    gamma z ≤ Real.arccos (-5 / (2 * Real.sqrt 7)) := by
  rw [← gamma_zGammaPrime]
  have hcot_gp : Real.cos (gamma zGammaPrime) / Real.sin (gamma zGammaPrime) =
      -5 * Real.sqrt 3 / 3 := by
    rw [cot_gamma, zGammaPrime_re, zGammaPrime_im]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp; nlinarith
  have hcot : Real.cos (gamma zGammaPrime) / Real.sin (gamma zGammaPrime) ≤
      Real.cos (gamma z) / Real.sin (gamma z) := by
    rw [hcot_gp]; exact cot_gamma_ge_of_mem_Omega1 hz
  have hγ_pos : 0 < gamma z :=
    lt_of_lt_of_le (alpha_pos z)
      ((alpha_le_beta_of_mem_sigma hz.1).trans (beta_le_gamma_of_mem_sigma hz.1))
  have hγ_gp_pos : 0 < gamma zGammaPrime :=
    lt_of_lt_of_le (alpha_pos zGammaPrime)
      ((alpha_le_beta_of_mem_sigma zGammaPrime_mem_sigma).trans
        (beta_le_gamma_of_mem_sigma zGammaPrime_mem_sigma))
  have hsin_z : 0 < Real.sin (gamma z) := Real.sin_pos_of_pos_of_lt_pi hγ_pos (gamma_lt_pi z)
  have hsin_gp : 0 < Real.sin (gamma zGammaPrime) :=
    Real.sin_pos_of_pos_of_lt_pi hγ_gp_pos (gamma_lt_pi zGammaPrime)
  have hcross : Real.cos (gamma zGammaPrime) * Real.sin (gamma z) ≤
      Real.cos (gamma z) * Real.sin (gamma zGammaPrime) := by
    rwa [div_le_div_iff₀ hsin_gp hsin_z] at hcot
  have hsin_sub : 0 ≤ Real.sin (gamma zGammaPrime - gamma z) := by
    rw [Real.sin_sub]; linarith
  by_contra hlt
  push Not at hlt
  have hdiff_pos : 0 < gamma z - gamma zGammaPrime := by linarith
  have hdiff_lt : gamma z - gamma zGammaPrime < Real.pi := by linarith [gamma_lt_pi z]
  have hsin_pos : 0 < Real.sin (gamma z - gamma zGammaPrime) :=
    Real.sin_pos_of_pos_of_lt_pi hdiff_pos hdiff_lt
  have hsin_neg : Real.sin (gamma zGammaPrime - gamma z) < 0 := by
    rw [← neg_sub, Real.sin_neg]; linarith
  linarith

lemma alpha_ge_arctan_of_mem_Omega1 {z : UpperHalfPlane} (hz : z ∈ Omega1) :
    Real.arctan (Real.sqrt 3 / 11) ≤ alpha z := by
  have hα_pos : 0 < alpha z := alpha_pos z
  have hα_lt : alpha z < Real.pi / 2 := by
    have h1 := alpha_le_beta_of_mem_sigma hz.1
    have h2 := beta_le_gamma_of_mem_sigma hz.1
    have hsum := alpha_add_beta_add_gamma z
    linarith
  have htan_ge : Real.sqrt 3 / 11 ≤ Real.tan (alpha z) := by
    have hcos_a : Real.cos (alpha z) =
        (1 + ‖(z : ℂ) - 1‖ ^ 2 - ‖(z : ℂ)‖ ^ 2) / (2 * ‖(z : ℂ) - 1‖) := by
      rw [alpha_def]
      have hlaw :=
        EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
          (0 : ℂ) 1 (z : ℂ)
      simp only [dist_zero_left, norm_one, Complex.dist_eq] at hlaw
      have hz1 : ‖(z : ℂ) - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (coe_ne_one z))
      rw [eq_div_iff (by positivity)]
      linarith [sq ‖(z : ℂ)‖, sq ‖(z : ℂ) - 1‖]
    have hsin_a : Real.sin (alpha z) = z.im / ‖(z : ℂ) - 1‖ := by
      have hpos : 0 ≤ Real.sin (alpha z) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hα_pos.le (by linarith)
      have hz1 : 0 < ‖(z : ℂ) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (coe_ne_one z))
      rw [← sq_eq_sq₀ hpos (by positivity), Real.sin_sq, hcos_a]
      have hsq1 : ‖(z : ℂ) - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := coe_norm_sub_one_sq z
      have hsq0 : ‖(z : ℂ)‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := coe_norm_sq z
      have hden : 2 * ‖(z : ℂ) - 1‖ ≠ 0 := by positivity
      field_simp
      nlinarith
    rw [Real.tan_eq_sin_div_cos, hsin_a, hcos_a, coe_norm_sq, coe_norm_sub_one_sq]
    have hz1 : 0 < ‖(z : ℂ) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (coe_ne_one z))
    have hnum : 1 + ((z.re - 1) ^ 2 + z.im ^ 2) - (z.re ^ 2 + z.im ^ 2) =
        2 * (1 - z.re) := by ring
    rw [hnum]
    have hsimp : (z.im / ‖(z : ℂ) - 1‖) / (2 * (1 - z.re) / (2 * ‖(z : ℂ) - 1‖)) =
        z.im / (1 - z.re) := by field_simp
    rw [hsimp]
    have h1x : 0 < 1 - z.re := by linarith [hz.1.1]
    obtain ⟨h1, _⟩ := omega1_angle_bounds hz
    rw [div_le_div_iff₀ (by norm_num) h1x]
    linarith
  calc Real.arctan (Real.sqrt 3 / 11)
      ≤ Real.arctan (Real.tan (alpha z)) := Real.arctan_mono htan_ge
    _ = alpha z := Real.arctan_tan (by linarith) hα_lt

end Papers.arxiv_2505_03749
