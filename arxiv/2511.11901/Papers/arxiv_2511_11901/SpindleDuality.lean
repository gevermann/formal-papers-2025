module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Kateryna Tatarko, "A
   solution to Bezdek’s conjecture", arXiv:2511.11901v2, https://arxiv.org/abs/2511.11901v2, DOI:
   https://doi.org/10.1090/proc/17860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11901.LambdaDuality

/-!
# Lens–Spindle $\lambda$-Duality and Spindle Circumradius

Exact $\lambda$-duality between $\lambda$-convex lenses and $\lambda$-convex spindles, spindle
circumradius formula, and planar duality witnesses for K. Drach and K. Tatarko, *A solution to
Bezdek's conjecture* (`BezdekConjecture.tex`, Section 2.2 and
Section 4).

## Main declarations

- `exists_subset_closedBall_lensBody`, `exists_subset_closedBall_spindleBody`,
  `lambdaDual_lensBody`, `circumradius_spindleBody`, `isLambdaSpindle_spindleBody`.
- `isLambdaSpindle_lambdaDual_of_isLambdaLens`, `isLambdaLens_lambdaDual_of_isLambdaSpindle`,
  `isLambdaSpindle_iff_lambdaDual_isLambdaLens`, `lambdaDual_lensBody_finTwo_witness`.

## Source correspondence

Source paper: `BezdekConjecture.tex` (`\label{background}`,
`\label{ThmBProof}`).

-/
public section
noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_11901

section WithDim

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1


/-! ### Section 5: Lens–Spindle Duality and Spindle Circumradius -/

/-- Every `lensBody lam o e r` is contained in a `(1 / lam)`-ball. -/
theorem exists_subset_closedBall_lensBody {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 < r)
    (hr : r ≤ 1 / lam) (o : E) (e : S₁) :
    ∃ z : E, (lensBody lam o e r hlam hr0 hr : Set E) ⊆ Metric.closedBall z (1 / lam) :=
  ⟨o + (1 / lam - r) • e.1, fun _ hx ↦ (mem_lensBody.mp hx).1⟩
/-- Every `spindleBody lam p q` is contained in a `(1 / lam)`-ball around `(p + q) / 2`. -/
theorem exists_subset_closedBall_spindleBody {lam : ℝ} {p q : E} (hlam : 0 < lam)
    (hpq : dist p q ≤ 2 / lam) :
    ∃ z : E, (spindleBody lam p q hlam hpq : Set E) ⊆ Metric.closedBall z (1 / lam) := by
  let m : E := (1 / 2 : ℝ) • (p + q)
  have h2 : 2 / lam = 2 * (1 / lam) := by ring
  have hpm : dist p m ≤ 1 / lam := by
    rw [dist_eq_norm, show p - m = (1 / 2 : ℝ) • (p - q) by simp only [m]; module, norm_smul,
      Real.norm_of_nonneg (by positivity), ← dist_eq_norm]; linarith
  have hqm : dist q m ≤ 1 / lam := by
    rw [dist_eq_norm, show q - m = -((1 / 2 : ℝ) • (p - q)) by simp only [m]; module, norm_neg,
      norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]; linarith
  exact ⟨m, fun _ hx ↦ mem_spindleBody.mp hx m hpm hqm⟩
/-- Distance between the two centers of `lensBody lam o e r` is at most `2 / lam`. -/
theorem dist_lensBody_centers_le {lam r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / lam) (o : E) (e : S₁) :
    dist (o + (1 / lam - r) • e.1) (o - (1 / lam - r) • e.1) ≤ 2 / lam := by
  rw [dist_eq_norm, show o + (1 / lam - r) • e.1 - (o - (1 / lam - r) • e.1) =
      (2 * (1 / lam - r)) • e.1 by module, norm_smul,
    Real.norm_of_nonneg (by linarith), norm_eq_of_mem_sphere e, mul_one]
  linarith [show 2 * (1 / lam) = 2 / lam by ring]
/-- **Lens-to-spindle duality**: the $\lambda$-dual of `lensBody lam o e r` is
`spindleBody lam (o + (1 / lam - r) • e) (o - (1 / lam - r) • e)`. -/
theorem lambdaDual_lensBody {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 < r) (hr : r ≤ 1 / lam)
    (o : E) (e : S₁) :
    lambdaDual lam (lensBody lam o e r hlam hr0 hr) hlam
        (exists_subset_closedBall_lensBody hlam hr0 hr o e) =
      spindleBody lam (o + (1 / lam - r) • e.1) (o - (1 / lam - r) • e.1) hlam
        (dist_lensBody_centers_le hr0.le hr o e) := by
  apply SetLike.coe_injective; ext x
  change x ∈ lambdaDual lam (lensBody lam o e r hlam hr0 hr) hlam _ ↔
    x ∈ spindleBody lam (o + (1 / lam - r) • e.1) (o - (1 / lam - r) • e.1) hlam _
  simp only [mem_lambdaDual_iff, mem_lensBody, mem_spindleBody]
  exact ⟨fun hx z h1 h2 ↦ by rw [dist_comm]; exact hx z ⟨by rwa [dist_comm], by rwa [dist_comm]⟩,
    fun hx z ⟨h1, h2⟩ ↦ by rw [dist_comm]; exact hx z (by rwa [dist_comm]) (by rwa [dist_comm])⟩
/-- Underlying-set form of **spindle-to-lens duality**: for any `0 < lam` and `dist p q ≤ 2 / lam`,
the $\lambda$-dual of `spindleBody lam p q` equals
`Metric.closedBall p (1 / lam) ∩ Metric.closedBall q (1 / lam)`. -/
theorem coe_lambdaDual_spindleBody {lam : ℝ} {p q : E} (hlam : 0 < lam)
    (hpq : dist p q ≤ 2 / lam) :
    (lambdaDual lam (spindleBody lam p q hlam hpq) hlam
        (exists_subset_closedBall_spindleBody hlam hpq) : Set E) =
      Metric.closedBall p (1 / lam) ∩ Metric.closedBall q (1 / lam) := by
  ext z; simp only [SetLike.mem_coe, mem_lambdaDual_iff, mem_inter_iff, Metric.mem_closedBall]
  refine ⟨fun hz ↦ ⟨by rw [dist_comm]; exact hz p (mem_spindleBody.mpr fun _ h1 _ ↦ h1),
      by rw [dist_comm]; exact hz q (mem_spindleBody.mpr fun _ _ h2 ↦ h2)⟩,
    fun ⟨hpz, hqz⟩ x hx ↦ mem_spindleBody.mp hx z (by rwa [dist_comm]) (by rwa [dist_comm])⟩
/-- **Spindle-to-lens duality** in `lensBody` form (`0 < dist p q < 2 / lam`). -/
theorem lambdaDual_spindleBody {lam : ℝ} {p q : E} (hlam : 0 < lam) (hpq_pos : 0 < dist p q)
    (hpq_lt : dist p q < 2 / lam) :
    let e : S₁ := ⟨(dist p q)⁻¹ • (p - q), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpq_pos.le),
        ← dist_eq_norm, inv_mul_cancel₀ hpq_pos.ne']⟩
    let hr0 : 0 < 1 / lam - dist p q / 2 := by
      linarith [show 2 / lam = 2 * (1 / lam) by ring]
    let hr : 1 / lam - dist p q / 2 ≤ 1 / lam := by linarith
    lambdaDual lam (spindleBody lam p q hlam hpq_lt.le) hlam
        (exists_subset_closedBall_spindleBody hlam hpq_lt.le) =
      lensBody lam ((1 / 2 : ℝ) • (p + q)) e (1 / lam - dist p q / 2) hlam hr0 hr := by
  intro e hr0 hr
  apply SetLike.coe_injective
  rw [coe_lambdaDual_spindleBody hlam hpq_lt.le, coe_lensBody]
  have hshift : (1 / lam - (1 / lam - dist p q / 2)) • e.1 = (1 / 2 : ℝ) • (p - q) := by
    change (1 / lam - (1 / lam - dist p q / 2)) • ((dist p q)⁻¹ • (p - q)) = _
    rw [sub_sub_cancel, smul_smul, show dist p q / 2 * (dist p q)⁻¹ = 1 / 2 by
      field_simp [hpq_pos.ne']]
  rw [hshift, show (1 / 2 : ℝ) • (p + q) + (1 / 2 : ℝ) • (p - q) = p by module,
    show (1 / 2 : ℝ) • (p + q) - (1 / 2 : ℝ) • (p - q) = q by module]
/-- **Circumradius of a spindle**: `circumradius (spindleBody lam p q hlam hpq) = dist p q / 2`. -/
theorem circumradius_spindleBody {lam : ℝ} {p q : E} (hlam : 0 < lam) (hpq : dist p q ≤ 2 / lam) :
    circumradius (spindleBody lam p q hlam hpq) = dist p q / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have hp_eq : p = q := Subsingleton.elim p q
    subst hp_eq; rw [dist_self, zero_div, circumradius_def]
    refine le_antisymm (Metric.circumradius_le (spindleBody lam p p hlam hpq).nonempty fun x _ ↦
      by rw [Subsingleton.elim x (Metric.circumcenter (spindleBody lam p p hlam hpq).nonempty
        (spindleBody lam p p hlam hpq).isCompact.isBounded), dist_self])
      (Metric.circumradius_nonneg _ _)
  · rcases hpq.eq_or_lt with hEq | hpq_lt
    · let m : E := (1 / 2 : ℝ) • (p + q)
      have hpm : dist p m = 1 / lam := by
        rw [dist_eq_norm, show p - m = (1 / 2 : ℝ) • (p - q) by simp only [m]; module, norm_smul,
          Real.norm_of_nonneg (by positivity), ← dist_eq_norm, hEq]; ring
      have hqm : dist q m = 1 / lam := by
        rw [dist_eq_norm, show q - m = -((1 / 2 : ℝ) • (p - q)) by simp only [m]; module, norm_neg,
          norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, hEq]; ring
      have hsub : (spindleBody lam p q hlam hpq : Set E) ⊆ Metric.closedBall m (dist p q / 2) :=
        fun x hx ↦ Metric.mem_closedBall.mpr
          (by rw [hEq, show (2 / lam) / 2 = 1 / lam by ring]
              exact mem_spindleBody.mp hx m hpm.le hqm.le)
      refine le_antisymm (circumradius_le_of_subset_closedBall hsub) ?_
      have hpS : p ∈ spindleBody lam p q hlam hpq := mem_spindleBody.mpr fun _ h1 _ ↦ h1
      have hqS : q ∈ spindleBody lam p q hlam hpq := mem_spindleBody.mpr fun _ _ h2 ↦ h2
      have hpc := Metric.mem_closedBall.mp (subset_closedBall_circumcenter _ hpS)
      have hqc := Metric.mem_closedBall.mp (subset_closedBall_circumcenter _ hqS)
      have htri := dist_triangle p
        (Metric.circumcenter (spindleBody lam p q hlam hpq).nonempty
          (spindleBody lam p q hlam hpq).isCompact.isBounded) q
      rw [dist_comm (Metric.circumcenter (spindleBody lam p q hlam hpq).nonempty
        (spindleBody lam p q hlam hpq).isCompact.isBounded) q] at htri
      linarith
    · have hdual := inradius_lambdaDual_add_circumradius hn1 hlam
        (exists_subset_closedBall_spindleBody hlam hpq)
      have hinr : inradius (lambdaDual lam (spindleBody lam p q hlam hpq) hlam
          (exists_subset_closedBall_spindleBody hlam hpq)) = 1 / lam - dist p q / 2 := by
        by_cases hpq_pos : 0 < dist p q
        · have hsp := lambdaDual_spindleBody hlam hpq_pos hpq_lt
          dsimp only at hsp; rw [hsp, inradius_lensBody hn1]
        · have hp_eq : p = q := dist_le_zero.mp (not_lt.mp hpq_pos)
          let e : S₁ := ⟨EuclideanSpace.single ⟨0, hn1⟩ (1 : ℝ), by simp⟩
          have hr0 : 0 < 1 / lam := one_div_pos.mpr hlam
          have hball : lambdaDual lam (spindleBody lam p q hlam hpq) hlam
              (exists_subset_closedBall_spindleBody hlam hpq) =
              lensBody lam p e (1 / lam) hlam hr0 le_rfl := by
            apply SetLike.coe_injective
            rw [coe_lambdaDual_spindleBody hlam hpq, coe_lensBody, hp_eq, sub_self, zero_smul,
              add_zero, sub_zero, inter_self]
          rw [hball, inradius_lensBody hn1, hp_eq, dist_self, zero_div, sub_zero]
      linarith

/-- **Spindle–lens duality correspondence (I)**: for `2 ≤ n`, `0 < lam`, and any $\lambda$-convex
body `K` with `circumradius K < 1 / lam`, `K` is a $\lambda$-convex spindle if and only if
`K^\lambda` is a $\lambda$-convex lens. -/
theorem isLambdaSpindle_iff_lambdaDual_isLambdaLens (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : IsLambdaConvexBody lam K) (hcirc : circumradius K < 1 / lam) :
    IsLambdaSpindle lam K ↔
      IsLambdaLens lam (lambdaDual lam K hlam (hK.exists_subset_closedBall hn hlam)) := by
  set M := lambdaDual lam K hlam (hK.exists_subset_closedBall hn hlam)
  constructor
  · rintro ⟨_, p, q, hpq, hSeq⟩
    have hKS : K = spindleBody lam p q hlam hpq :=
      SetLike.coe_injective (by rw [hSeq, coe_spindleBody])
    refine ⟨isLambdaConvexBody_lambdaDual_of_circumradius_lt hlam _ hcirc, p, q, ?_⟩
    have hM := coe_lambdaDual_spindleBody hlam hpq
    simpa only [M, hKS] using hM
  · rintro ⟨_, z₁, z₂, hMeq⟩
    obtain ⟨w, hw⟩ := M.nonempty
    have hw' : w ∈ Metric.closedBall z₁ (1 / lam) ∩ Metric.closedBall z₂ (1 / lam) := by
      rwa [← hMeq]
    have hz₁₂ : dist z₁ z₂ ≤ 2 / lam := by
      have htri := dist_triangle z₁ w z₂
      rw [dist_comm z₁ w] at htri
      linarith [Metric.mem_closedBall.mp hw'.1, Metric.mem_closedBall.mp hw'.2,
        show 2 * (1 / lam) = 2 / lam by ring]
    refine ⟨hK, z₁, z₂, hz₁₂, ?_⟩
    conv_lhs => rw [← lambdaDual_lambdaDual hn hlam hK]
    rw [← coe_spindleBody lam z₁ z₂ hlam hz₁₂]
    ext x
    change x ∈ lambdaDual lam (lambdaDual lam K hlam (hK.exists_subset_closedBall hn hlam)) hlam
        (exists_subset_closedBall_lambdaDual hlam (hK.exists_subset_closedBall hn hlam)) ↔
      x ∈ spindleBody lam z₁ z₂ hlam hz₁₂
    rw [mem_lambdaDual_iff, mem_spindleBody]
    refine ⟨fun hx w h1 h2 ↦ ?_, fun hx w hwM ↦ ?_⟩
    · rw [dist_comm]
      exact hx w (SetLike.mem_coe.mp (hMeq.symm ▸
        ⟨Metric.mem_closedBall.mpr (by rw [dist_comm]; exact h1),
         Metric.mem_closedBall.mpr (by rw [dist_comm]; exact h2)⟩))
    · have hw' : w ∈ Metric.closedBall z₁ (1 / lam) ∩ Metric.closedBall z₂ (1 / lam) := by
        rwa [← hMeq]
      rw [dist_comm]
      exact hx w (by have h := Metric.mem_closedBall.mp hw'.1; rwa [dist_comm])
        (by have h := Metric.mem_closedBall.mp hw'.2; rwa [dist_comm])

/-- **Spindle–lens duality correspondence (II)**: for `2 ≤ n`, `0 < lam`, and any $\lambda$-convex
body `K` with `circumradius K < 1 / lam`, `K` is a $\lambda$-convex lens if and only if
`K^\lambda` is a $\lambda$-convex spindle. -/
theorem isLambdaLens_iff_lambdaDual_isLambdaSpindle (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : IsLambdaConvexBody lam K) (hcirc : circumradius K < 1 / lam) :
    IsLambdaLens lam K ↔
      IsLambdaSpindle lam (lambdaDual lam K hlam (hK.exists_subset_closedBall hn hlam)) := by
  set M := lambdaDual lam K hlam (hK.exists_subset_closedBall hn hlam)
  have hM_body : IsLambdaConvexBody lam M :=
    isLambdaConvexBody_lambdaDual_of_circumradius_lt hlam _ hcirc
  have hM_circ : circumradius M < 1 / lam := by
    have hinr := (inradius_pos_and_le_one_div hn hlam hK).1
    linarith [inradius_add_circumradius_lambdaDual hn hlam hK]
  have hequiv := isLambdaSpindle_iff_lambdaDual_isLambdaLens hn hlam hM_body hM_circ
  rwa [show lambdaDual lam M hlam (hM_body.exists_subset_closedBall hn hlam) = K from
    lambdaDual_lambdaDual hn hlam hK, iff_comm] at hequiv

end WithDim

/-! ### Section 6: Concrete Witnesses in $\mathbb{R}^2$ -/

section Witnesses

/-- Concrete $\mathbb{R}^2$ duality witness: the $1$-dual of `lensBody 1 0 e (1 / 2)` is
`spindleBody 1 ((1 / 2) • e) (-(1 / 2) • e)`, satisfying double duality, Minkowski sum,
inradius–circumradius, and $V_1$/mean-width duality identities. -/
theorem lambdaDual_lensBody_finTwo_witness :
    let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
    let L := lensBody 1 0 e (1 / 2) zero_lt_one (by norm_num) (by norm_num)
    let p : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e.1
    let hpq : dist p (-p) ≤ 2 / (1 : ℝ) := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ p, norm_smul, Real.norm_of_nonneg two_pos.le]
      simp [p, norm_smul, norm_eq_of_mem_sphere e]
    let S := spindleBody 1 p (-p) zero_lt_one hpq
    let hL_ball := exists_subset_closedBall_lensBody zero_lt_one (by norm_num) (by norm_num) 0 e
    let hS_ball := exists_subset_closedBall_spindleBody zero_lt_one hpq
    lambdaDual 1 L zero_lt_one hL_ball = S ∧
      lambdaDual 1 S zero_lt_one hS_ball = L ∧
      inradius L = 1 / 2 ∧
      circumradius S = 1 / 2 ∧
      inradius L + circumradius S = 1 ∧
      L.intrinsicVolume 1 + S.intrinsicVolume 1 = Real.pi ∧
      meanWidth L + meanWidth S = 2 ∧
      L + (-S) = ConvexBody.unitBall 2 := by
  intro e L p hpq S hL_ball hS_ball
  have hL_dual : lambdaDual 1 L zero_lt_one hL_ball = S := by
    have h := lambdaDual_lensBody zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) 0 e
    have h1 : (0 : EuclideanSpace ℝ (Fin 2)) + (1 / (1 : ℝ) - 1 / 2) • e.1 = p := by
      simp only [p, div_one, zero_add]; norm_num
    have h2 : (0 : EuclideanSpace ℝ (Fin 2)) - (1 / (1 : ℝ) - 1 / 2) • e.1 = -p := by
      simp only [p, div_one, zero_sub]; norm_num
    simpa only [h1, h2] using h
  have hL_body : IsLambdaConvexBody 1 L :=
    (isLambdaLens_lensBody zero_lt_one (by norm_num) (by norm_num) 0 e).1
  have hS_dual : lambdaDual 1 S zero_lt_one hS_ball = L := by
    apply SetLike.coe_injective
    rw [coe_lambdaDual, ← hL_dual,
      ← coe_lambdaDual 1 (lambdaDual 1 L zero_lt_one hL_ball) zero_lt_one
        (exists_subset_closedBall_lambdaDual zero_lt_one hL_ball)]
    exact congrArg SetLike.coe (lambdaDual_lambdaDual (by decide) zero_lt_one hL_body)
  have hL_inr : inradius L = 1 / 2 :=
    inradius_lensBody (by decide) zero_lt_one (by norm_num) (by norm_num) 0 e
  have hS_circ : circumradius S = 1 / 2 := by
    rw [circumradius_spindleBody zero_lt_one hpq, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ p,
      norm_smul, Real.norm_of_nonneg two_pos.le]
    simp [p, norm_smul, norm_eq_of_mem_sphere e]
  have hV1 : L.intrinsicVolume 1 + S.intrinsicVolume 1 = Real.pi := by
    have h := intrinsicVolume_one_add_lambdaDual (by decide : 2 ≤ 2) zero_lt_one hL_body
    rw [hL_dual, div_one, one_mul, ConvexBody.intrinsicVolume_one_unitBall_fin_two] at h
    exact h
  have hmw : meanWidth L + meanWidth S = 2 := by
    have h := meanWidth_add_lambdaDual (by decide : 2 ≤ 2) zero_lt_one hL_body
    rw [hL_dual] at h; norm_num at h; exact h
  have hsum : L + (-S) = ConvexBody.unitBall 2 := by
    have h := add_neg_lambdaDual_eq_smul_unitBall (by decide : 2 ≤ 2) zero_lt_one hL_body
    rwa [hL_dual, div_one, one_smul] at h
  exact ⟨hL_dual, hS_dual, hL_inr, hS_circ, by linarith, hV1, hmw, hsum⟩


end Witnesses
end Papers.arxiv_2511_11901
end
