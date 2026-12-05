module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Heinz H. Bauschke, Minh N.
   Dao, Matthew K. Tam, "Relocated Fixed-Point Iterations with Applications to Variable Stepsize
   Resolvent Splitting", arXiv:2507.07428v3, https://arxiv.org/abs/2507.07428v3. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07428.Preliminaries

/-!
# Properties of Resolvents and the Douglas--Rachford Operator

Section 1 (Douglas--Rachford operator and fixed-point set) and Sections 3.1--3.2 of Atenas,
Bauschke, Dao, and Tam (`arXiv:2507.07428v3`): the resolvent relocator (`Lemma 3.1`,
`Proposition 3.2`, and `Remark 3.3`, sharpness on `A = N_{{0}}`), continuity and compact-set
Lipschitz regularity of `extResolvent` (`Proposition 3.4`), and properties of `drOp` including
fixed-point relocation (`Theorem 3.5`) and joint continuity (`Corollary 3.6`).
-/

@[expose] public section

namespace Papers.arxiv_2507_07428

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

section ResolventRelocatorDef

variable {X : Type*} [AddCommMonoid X] [Module ℝ X]

/-- The resolvent relocator `Q_{β←α}(x) := (β / α) • x + (1 - β / α) • J_{αA}(x)`. -/
noncomputable def resolventRelocator (A : X → Set X) (β α : ℝ) (x : X) : X :=
  (β / α) • x + (1 - β / α) • resolvent A α x

/-- Definitional unfolding of `resolventRelocator`. -/
theorem resolventRelocator_def (A : X → Set X) (β α : ℝ) (x : X) :
    resolventRelocator A β α x = (β / α) • x + (1 - β / α) • resolvent A α x := rfl

/-- At equal nonzero stepsizes `α = β`, `resolventRelocator A α α` reduces to the identity. -/
@[simp] theorem resolventRelocator_self (A : X → Set X) {α : ℝ} (hα : α ≠ 0) (x : X) :
    resolventRelocator A α α x = x := by simp [resolventRelocator_def, div_self hα]

end ResolventRelocatorDef

section ResolventRelocatorProps

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Fundamental resolvent composition identity `J_{βA}(Q_{β←α}(x)) = J_{αA}(x)` for maximally
monotone `A` and `α, β > 0`. -/
theorem resolvent_resolventRelocator_eq {A : X → Set X} (hA : IsMaximalMonotone A)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : X) :
    resolvent A β (resolventRelocator A β α x) = resolvent A α x := by
  have h := resolvent_stepsize_trick hA hα (div_pos hβ hα) x
  rw [div_mul_cancel₀ β hα.ne'] at h; exact h.symm

/-- Inversion identity `Q_{α←β}(Q_{β←α}(x)) = x` for maximally monotone `A` and `α, β > 0`. -/
theorem resolventRelocator_comp_id {A : X → Set X} (hA : IsMaximalMonotone A)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : X) :
    resolventRelocator A α β (resolventRelocator A β α x) = x := by
  rw [resolventRelocator_def, resolvent_resolventRelocator_eq hA hα hβ x, resolventRelocator_def,
    smul_add, smul_smul, smul_smul, add_assoc, ← add_smul,
    show (α / β) * (β / α) = 1 by field_simp [hα.ne', hβ.ne'],
    show (α / β) * (1 - β / α) + (1 - α / β) = 0 by field_simp [hα.ne', hβ.ne']; ring,
    one_smul, zero_smul, add_zero]

/-- The resolvent relocator packaged as an equivalence `Q_{β←α} : X ≃ X` with inverse
`Q_{α←β}`. -/
noncomputable def resolventRelocatorEquiv {A : X → Set X} (hA : IsMaximalMonotone A)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : X ≃ X where
  toFun := resolventRelocator A β α; invFun := resolventRelocator A α β
  left_inv := resolventRelocator_comp_id hA hα hβ; right_inv := resolventRelocator_comp_id hA hβ hα

@[simp] theorem resolventRelocatorEquiv_apply {A : X → Set X} (hA : IsMaximalMonotone A)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : X) :
    resolventRelocatorEquiv hA hα hβ x = resolventRelocator A β α x := rfl

@[simp] theorem resolventRelocatorEquiv_symm_apply {A : X → Set X} (hA : IsMaximalMonotone A)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : X) :
    (resolventRelocatorEquiv hA hα hβ).symm x = resolventRelocator A α β x := rfl

/-- If `0 < β < α` and `A` is maximally monotone, then `Q_{β←α}` is `(1/2 - β / (2α))`-averaged.
-/
theorem isAveraged_resolventRelocator_of_lt {A : X → Set X} (hA : IsMaximalMonotone A)
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    IsAveraged (1 / 2 - β / (2 * α)) (resolventRelocator A β α) := by
  have hα : 0 < α := hβ.trans hβα
  have havg := (isAveraged_iff_relaxed (by norm_num) ⟨sub_pos.mpr ((div_lt_one hα).mpr hβα),
    (sub_lt_self 1 (div_pos hβ hα)).trans (by norm_num : (1 : ℝ) < (1 / 2 : ℝ)⁻¹)⟩
    (resolvent A α)).mp (isFirmlyNonexpansive_iff_isAveraged_one_half.mp
      (hA.isFirmlyNonexpansive_resolvent hα))
  rwa [show (1 - β / α) * (1 / 2 : ℝ) = 1 / 2 - β / (2 * α) by field_simp [hα.ne'],
    show (fun x ↦ (1 - (1 - β / α)) • x + (1 - β / α) • resolvent A α x) =
      resolventRelocator A β α from funext fun x ↦ by rw [sub_sub_cancel, resolventRelocator_def]]
    at havg

/-- If `0 < β < α` and `A` is maximally monotone, then `Q_{β←α}` is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_resolventRelocator_of_lt {A : X → Set X} (hA : IsMaximalMonotone A)
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    IsFirmlyNonexpansive (resolventRelocator A β α) :=
  isFirmlyNonexpansive_iff_isAveraged_one_half.mpr
    (IsAveraged.mono (isAveraged_resolventRelocator_of_lt hA hβ hβα)
      (by linarith [div_pos hβ (mul_pos zero_lt_two (hβ.trans hβα))]) (by norm_num))

/-- If `0 < β ≤ α` and `A` is maximally monotone, then `Q_{β←α}` is firmly nonexpansive
(reducing to `id` when `β = α`). -/
theorem isFirmlyNonexpansive_resolventRelocator_of_le {A : X → Set X} (hA : IsMaximalMonotone A)
    {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α) :
    IsFirmlyNonexpansive (resolventRelocator A β α) := by
  rcases hβα.eq_or_lt with rfl | hlt
  · rw [show resolventRelocator A β β = id from funext (resolventRelocator_self A hβ.ne'),
      isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id]
    exact LipschitzWith.of_dist_le_mul fun x y ↦ by simp [two_smul]
  · exact isFirmlyNonexpansive_resolventRelocator_of_lt hA hβ hlt

/-- If `0 < α ≤ β` and `A` is maximally monotone, then `Q_{β←α}` is monotone. -/
theorem isMonotoneOperator_resolventRelocator_of_le {A : X → Set X} (hA : IsMaximalMonotone A)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    IsMonotoneOperator (resolventRelocator A β α) := by
  simpa [show ((β / α) • (fun x ↦ x - resolvent A α x) + resolvent A α) =
      resolventRelocator A β α from funext fun x ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, resolventRelocator_def]; module] using
    ((resolvent_and_sub_properties hA hα).2.2.1.isMonotoneOperator.smul
      (div_pos (hα.trans_le hαβ) hα).le).add
      (resolvent_and_sub_properties hA hα).1.isMonotoneOperator

/-- Quadratic expansion bound for `Q_{β←α}` when `0 < α ≤ β`:
`‖Q_{β←α} z - Q_{β←α} zbar‖^2 + (β^2/α^2 - 1) ‖J_{αA} z - J_{αA} zbar‖^2 ≤ β^2/α^2 ‖z - zbar‖^2`.
-/
theorem norm_resolventRelocator_sub_sq_add_le {A : X → Set X} (hA : IsMaximalMonotone A)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (z zbar : X) :
    ‖resolventRelocator A β α z - resolventRelocator A β α zbar‖ ^ 2 +
        (β ^ 2 / α ^ 2 - 1) * ‖resolvent A α z - resolvent A α zbar‖ ^ 2 ≤
      β ^ 2 / α ^ 2 * ‖z - zbar‖ ^ 2 := by
  set q : ℝ := β / α; set dz : X := z - zbar; set dJ : X := resolvent A α z - resolvent A α zbar
  have hcoc : ‖dJ‖ ^ 2 ≤ ⟪dz, dJ⟫_ℝ := by simpa only [one_mul, real_inner_comm] using
    (isFirmlyNonexpansive_iff_isCocoercive_one.mp (hA.isFirmlyNonexpansive_resolvent hα)) z zbar
  have hdiff : resolventRelocator A β α z - resolventRelocator A β α zbar = q • dz + (1 - q) • dJ :=
    by simp only [resolventRelocator_def, q, dz, dJ]; module
  have hexp : ‖q • dz + (1 - q) • dJ‖ ^ 2 =
      q ^ 2 * ‖dz‖ ^ 2 + 2 * (q * (1 - q)) * ⟪dz, dJ⟫_ℝ + (1 - q) ^ 2 * ‖dJ‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
  rw [hdiff, hexp, ← div_pow β α 2]
  nlinarith [mul_le_mul_of_nonpos_left hcoc
    (by nlinarith [(one_le_div hα).mpr hαβ] : 2 * (q * (1 - q)) ≤ 0)]

/-- If `0 < α ≤ β` and `A` is maximally monotone, then `Q_{β←α}` is `(β / α)`-Lipschitz. -/
theorem lipschitzWith_resolventRelocator_of_le {A : X → Set X} (hA : IsMaximalMonotone A)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    LipschitzWith (Real.toNNReal (β / α)) (resolventRelocator A β α) := by
  have hq_nn : 0 ≤ β / α := (div_pos (hα.trans_le hαβ) hα).le
  refine LipschitzWith.of_dist_le_mul fun z zbar ↦ ?_
  rw [Real.coe_toNNReal _ hq_nn, dist_eq_norm, dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hq_nn (norm_nonneg _))).mp (by
    rw [mul_pow, div_pow]
    linarith [norm_resolventRelocator_sub_sq_add_le hA hα hαβ z zbar,
      mul_nonneg (sub_nonneg.mpr ((one_le_div (sq_pos_of_pos hα)).mpr
        ((sq_le_sq₀ hα.le (hα.le.trans hαβ)).mpr hαβ)))
        (sq_nonneg ‖resolvent A α z - resolvent A α zbar‖)])

/-- Global Lipschitz bound for `Q_{β←α}` for all `α, β > 0` with constant `max 1 (β / α)`. -/
theorem lipschitzWith_resolventRelocator {A : X → Set X} (hA : IsMaximalMonotone A)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    LipschitzWith (Real.toNNReal (max 1 (β / α))) (resolventRelocator A β α) := by
  rcases le_or_gt β α with hβα | hαβ
  · rw [max_eq_left ((div_le_one hα).mpr hβα), Real.toNNReal_one]
    exact (isFirmlyNonexpansive_resolventRelocator_of_le hA hβ hβα).lipschitzWith_one
  · rw [max_eq_right ((one_le_div hα).mpr hαβ.le)]
    exact lipschitzWith_resolventRelocator_of_le hA hα hαβ.le

/-- Explicit evaluation of `Q_{β←α}` on `A = N_{{0}}`: `Q_{β←α} = (β / α) • id` for `α > 0`. -/
theorem resolventRelocator_normalCone_singleton_zero {α β : ℝ} (hα : 0 < α) :
    resolventRelocator (VariationalAnalysis.convexNormalCone ({0} : Set X)) β α =
      (β / α) • (id : X → X) := by
  ext x; rw [resolventRelocator_def, resolvent_convexNormalCone_eq_nearestPointProj
      (Set.singleton_nonempty 0) isClosed_singleton (convex_singleton 0) hα x,
    Set.mem_singleton_iff.mp (Metric.nearestPointProj_mem_of_mem_unpSet (by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex (Set.singleton_nonempty 0)
        isClosed_singleton (convex_singleton 0)]; trivial)),
    smul_zero, add_zero, Pi.smul_apply, id_eq]

/-- On any nontrivial real Hilbert space `X`, the `(β / α)` Lipschitz constant for `Q_{β←α}`
attained on `A = N_{{0}}` is sharp. -/
theorem not_lipschitzWith_resolventRelocator_normalCone_singleton_zero [Nontrivial X]
    {α β : ℝ} (hα : 0 < α) {K : ℝ≥0} (hK : (K : ℝ) < β / α) :
    ¬ LipschitzWith K
      (resolventRelocator (VariationalAnalysis.convexNormalCone ({0} : Set X)) β α) := by
  intro hL; obtain ⟨v, hv⟩ := exists_ne (0 : X); have hle := hL.dist_le_mul v 0
  simp only [resolventRelocator_normalCone_singleton_zero hα, Pi.smul_apply, id_eq,
    smul_zero, dist_zero_right, norm_smul, Real.norm_eq_abs] at hle
  linarith [le_of_mul_le_mul_right
    (by have := le_abs_self (β / α); nlinarith : (β / α) * ‖v‖ ≤ (K : ℝ) * ‖v‖)
    (norm_pos_iff.mpr hv)]

end ResolventRelocatorProps

section ExtResolvent

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Extended resolvent `S_A : X × ℝ → X`, equal to `J_{γA}(x)` for `γ > 0` and
`P_{\overline{\mathrm{dom}(A)}}(x)` for `γ ≤ 0`. -/
noncomputable def extResolvent (A : X → Set X) (p : X × ℝ) : X :=
  if 0 < p.2 then resolvent A p.2 p.1
  else Metric.nearestPointProj (closure (effectiveDomain A)) p.1

/-- Definitional unfolding of `extResolvent`. -/
theorem extResolvent_def (A : X → Set X) (p : X × ℝ) :
    extResolvent A p = if 0 < p.2 then resolvent A p.2 p.1
      else Metric.nearestPointProj (closure (effectiveDomain A)) p.1 := rfl

@[simp] theorem extResolvent_of_pos (A : X → Set X) (x : X) {γ : ℝ} (hγ : 0 < γ) :
    extResolvent A (x, γ) = resolvent A γ x := by simp only [extResolvent, hγ, ↓reduceIte]

/-- For `γ ≤ 0`, `extResolvent A (x, γ)` equals the nearest-point projection onto
`\overline{\mathrm{dom}(A)}`. -/
@[simp] theorem extResolvent_of_nonpos (A : X → Set X) (x : X) {γ : ℝ} (hγ : γ ≤ 0) :
    extResolvent A (x, γ) = Metric.nearestPointProj (closure (effectiveDomain A)) x := by
  simp only [extResolvent, not_lt.mpr hγ, ↓reduceIte]

private lemma lipschitzWith_one_nearestPointProj_closure_effectiveDomain [CompleteSpace X]
    {A : X → Set X} (hA : IsMaximalMonotone A) :
    LipschitzWith 1 (Metric.nearestPointProj (closure (effectiveDomain A))) := by
  obtain ⟨⟨z₀, v₀⟩, hz₀⟩ := hA.graph_nonempty
  have hS : (closure (effectiveDomain A)).Nonempty :=
    ⟨z₀, subset_closure (mem_effectiveDomain_iff.mpr ⟨v₀, mem_graph_iff.mp hz₀⟩)⟩
  simpa only [funext (resolvent_convexNormalCone_eq_nearestPointProj hS isClosed_closure
    hA.convex_closure_effectiveDomain zero_lt_one)] using
    ((isMaximalMonotone_convexNormalCone hS isClosed_closure
      hA.convex_closure_effectiveDomain).isFirmlyNonexpansive_resolvent
      zero_lt_one).lipschitzWith_one

private lemma norm_resolvent_sub_resolvent_pt_le [CompleteSpace X] {A : X → Set X}
    (hA : IsMaximalMonotone A) {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (x y : X) :
    ‖resolvent A γ x - resolvent A μ y‖ ≤
      (‖resolvent A γ x - x‖ / γ) * |γ - μ| + dist x y :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    (calc ‖resolvent A γ x - resolvent A μ x‖
        ≤ |γ - μ| / γ * ‖x - resolvent A γ x‖ := hA.norm_resolvent_sub_resolvent_le hγ hμ x
      _ = (‖resolvent A γ x - x‖ / γ) * |γ - μ| := by rw [norm_sub_rev]; ring)
    (by simpa [dist_eq_norm] using (hA.lipschitzWith_one_resolvent hμ).dist_le_mul x y))

/-- For maximally monotone `A`, `extResolvent A` is jointly continuous on `X × [0, ∞)`. -/
theorem continuousOn_extResolvent [CompleteSpace X] {A : X → Set X} (hA : IsMaximalMonotone A) :
    ContinuousOn (extResolvent A) {p : X × ℝ | 0 ≤ p.2} := by
  rintro ⟨x₀, γ₀⟩ hγ₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  rcases (show 0 ≤ γ₀ from hγ₀).eq_or_lt with rfl | hγ₀_pos
  · obtain ⟨δ₁, hδ₁, hγ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_resolvent_nhdsGT_zero hA x₀) (ε / 2) (half_pos hε)
    refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun ⟨y, γ⟩ hγ hdist ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have hyx : dist y x₀ < ε / 2 := hdist.1.trans_le (min_le_right _ _)
    rw [extResolvent_of_nonpos A x₀ le_rfl]
    rcases (show 0 ≤ γ from hγ).eq_or_lt with rfl | hγ_pos
    · rw [extResolvent_of_nonpos A y le_rfl]
      have hP := (lipschitzWith_one_nearestPointProj_closure_effectiveDomain hA).dist_le_mul y x₀
      simp only [NNReal.coe_one, one_mul] at hP; linarith
    · rw [extResolvent_of_pos A y hγ_pos]
      have hJ : dist (resolvent A γ y) (resolvent A γ x₀) ≤ dist y x₀ := by
        simpa using (hA.lipschitzWith_one_resolvent hγ_pos).dist_le_mul y x₀
      linarith [hγ_lim hγ_pos (hdist.2.trans_le (min_le_left _ _)),
        dist_triangle (resolvent A γ y) (resolvent A γ x₀)
          (Metric.nearestPointProj (closure (effectiveDomain A)) x₀)]
  · set C : ℝ := ‖resolvent A γ₀ x₀ - x₀‖ / γ₀
    refine ⟨min (γ₀ / 2) (ε / (C + 2)), lt_min (half_pos hγ₀_pos) (by positivity),
      fun ⟨y, γ⟩ _ hdist ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have hγ_pos : 0 < γ := by
      have h := hdist.2.trans_le (min_le_left _ _); rw [Real.dist_eq, abs_lt] at h; linarith
    rw [extResolvent_of_pos A y hγ_pos, extResolvent_of_pos A x₀ hγ₀_pos, dist_comm, dist_eq_norm]
    have hdγ : |γ₀ - γ| ≤ ε / (C + 2) := by
      rw [abs_sub_comm, ← Real.dist_eq]; exact (hdist.2.trans_le (min_le_right _ _)).le
    linarith [norm_resolvent_sub_resolvent_pt_le hA hγ₀_pos hγ_pos x₀ y,
      show dist x₀ y < ε / (C + 2) from dist_comm y x₀ ▸ hdist.1.trans_le (min_le_right _ _),
      mul_le_mul_of_nonneg_left hdγ (by positivity : 0 ≤ C), show (C + 1) * (ε / (C + 2)) < ε by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < C + 2)]; nlinarith]

/-- For maximally monotone `A`, `extResolvent A` is Lipschitz continuous on every compact subset
`U ⊆ X × (0, ∞)`. -/
theorem lipschitzOnWith_extResolvent_of_isCompact [CompleteSpace X] {A : X → Set X}
    (hA : IsMaximalMonotone A) {U : Set (X × ℝ)} (hU_comp : IsCompact U)
    (hU_sub : U ⊆ {p : X × ℝ | 0 < p.2}) :
    ∃ K : ℝ≥0, LipschitzOnWith K (extResolvent A) U := by
  rcases U.eq_empty_or_nonempty with rfl | hU_ne
  · exact ⟨0, fun _ hx ↦ hx.elim⟩
  · have hS_cont : ContinuousOn (extResolvent A) U :=
      (continuousOn_extResolvent hA).mono fun p hp ↦ show 0 ≤ p.2 from (hU_sub hp).le
    obtain ⟨p₀, hp₀, hmax⟩ := hU_comp.exists_isMaxOn hU_ne
      ((hS_cont.sub continuous_fst.continuousOn).norm.div continuous_snd.continuousOn
        fun p hp ↦ (hU_sub hp).ne')
    set L : ℝ := ‖extResolvent A p₀ - p₀.1‖ / p₀.2
    have hL_nn : 0 ≤ L := div_nonneg (norm_nonneg _) (hU_sub hp₀).le
    refine ⟨Real.toNNReal (L + 1), lipschitzOnWith_iff_dist_le_mul.mpr fun p hp q hq ↦ ?_⟩
    rw [Real.coe_toNNReal _ (by linarith), extResolvent_of_pos A p.1 (hU_sub hp),
      extResolvent_of_pos A q.1 (hU_sub hq), dist_eq_norm]
    have hf_le : ‖resolvent A p.2 p.1 - p.1‖ / p.2 ≤ L := by
      rw [← extResolvent_of_pos A p.1 (hU_sub hp)]; exact hmax hp
    have h2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    linarith [norm_resolvent_sub_resolvent_pt_le hA (hU_sub hp) (hU_sub hq) p.1 q.1,
      show dist p.1 q.1 ≤ dist p q by rw [Prod.dist_eq]; exact le_max_left _ _,
      mul_le_mul hf_le h2 (abs_nonneg _) hL_nn]

end ExtResolvent

section DouglasRachfordDef

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The reflected resolvent `R_{γA}(x) := 2 J_{γA}(x) - x`. -/
noncomputable def reflectedResolvent (A : X → Set X) (γ : ℝ) (x : X) : X :=
  (2 : ℝ) • resolvent A γ x - x

/-- Definitional unfolding of `reflectedResolvent`. -/
theorem reflectedResolvent_def (A : X → Set X) (γ : ℝ) (x : X) :
    reflectedResolvent A γ x = (2 : ℝ) • resolvent A γ x - x := rfl

/-- The Douglas--Rachford operator `T_γ(x) := x - J_{γA}(x) + J_{γB}(R_{γA}(x))`. -/
noncomputable def drOp (A B : X → Set X) (γ : ℝ) (x : X) : X :=
  x - resolvent A γ x + resolvent B γ (reflectedResolvent A γ x)

/-- Definitional unfolding of `drOp`. -/
theorem drOp_def (A B : X → Set X) (γ : ℝ) (x : X) :
    drOp A B γ x = x - resolvent A γ x + resolvent B γ (reflectedResolvent A γ x) := rfl

private lemma two_smul_drOp_sub (A B : X → Set X) (γ : ℝ) (x : X) :
    (2 : ℝ) • drOp A B γ x - x = reflectedResolvent B γ (reflectedResolvent A γ x) := by
  rw [drOp_def, reflectedResolvent_def, reflectedResolvent_def]; module

end DouglasRachfordDef

section DouglasRachfordProps

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- For maximally monotone `A, B` and `γ > 0`, `drOp A B γ` is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_drOp {A B : X → Set X}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) :
    IsFirmlyNonexpansive (drOp A B γ) := by
  rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id, show (fun x ↦ (2 : ℝ) • drOp A B γ x -
    x) = reflectedResolvent B γ ∘ reflectedResolvent A γ from funext (two_smul_drOp_sub A B γ)]
  have hR (C : X → Set X) (hC : IsMaximalMonotone C) : LipschitzWith 1 (reflectedResolvent C γ) :=
    isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp (hC.isFirmlyNonexpansive_resolvent hγ)
  simpa using (hR B hB).comp (hR A hA)

/-- For maximally monotone `A, B` and `γ > 0`, `drOp A B γ` is `(1/2)`-averaged. -/
theorem isAveraged_half_drOp {A B : X → Set X}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) :
    IsAveraged (1 / 2 : ℝ) (drOp A B γ) :=
  isFirmlyNonexpansive_iff_isAveraged_one_half.mp (isFirmlyNonexpansive_drOp hA hB hγ)

/-- For maximally monotone `A, B` and `γ > 0`, `drOp A B γ` is `1`-Lipschitz. -/
theorem lipschitzWith_one_drOp {A B : X → Set X}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) :
    LipschitzWith 1 (drOp A B γ) :=
  (isFirmlyNonexpansive_drOp hA hB hγ).lipschitzWith_one

/-- Fixed-point set characterization `Fix(T_γ) = {z + γ • w | w ∈ A z, -w ∈ B z}`. -/
theorem fixedPoints_drOp_eq {A B : X → Set X}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) :
    Function.fixedPoints (drOp A B γ) =
      {x : X | ∃ z w : X, w ∈ A z ∧ -w ∈ B z ∧ z + γ • w = x} := by
  ext x; simp only [Function.mem_fixedPoints_iff, Set.mem_ofPred_eq]; constructor
  · intro hfix; set z : X := resolvent A γ x; set w : X := γ⁻¹ • (x - z)
    have hJB : resolvent B γ (reflectedResolvent A γ x) = z :=
      add_left_cancel (a := x - z) (hfix.trans (sub_add_cancel x z).symm)
    have hwB : -w ∈ B z := by
      have hmem := (hB.eq_resolvent_iff_mem hγ).mp hJB.symm
      rwa [show reflectedResolvent A γ x - z = -(x - z) by
        rw [reflectedResolvent_def]; dsimp only [z]; module, smul_neg] at hmem
    exact ⟨z, w, hA.sub_resolvent_mem hγ x, hwB,
      by dsimp only [w]; rw [smul_inv_smul₀ hγ.ne', add_sub_cancel]⟩
  · rintro ⟨z, w, hwA, hwB, rfl⟩
    have hJA : resolvent A γ (z + γ • w) = z := ((hA.eq_resolvent_iff hγ).mpr ⟨w, hwA, rfl⟩).symm
    have hJB : resolvent B γ (reflectedResolvent A γ (z + γ • w)) = z := by
      rw [show reflectedResolvent A γ (z + γ • w) = z + γ • (-w) by
        rw [reflectedResolvent_def, hJA]; module]
      exact ((hB.eq_resolvent_iff hγ).mpr ⟨-w, hwB, rfl⟩).symm
    change drOp A B γ (z + γ • w) = z + γ • w; rw [drOp_def, hJA, hJB]; abel

/-- Image of `Fix(T_γ)` under `J_{γA}` equals `zer(A + B)`. -/
theorem resolvent_image_fixedPoints_drOp {A B : X → Set X}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) :
    resolvent A γ '' Function.fixedPoints (drOp A B γ) = zeroSet (opAdd A B) := by
  ext z; simp only [Set.mem_image, fixedPoints_drOp_eq hA hB hγ, Set.mem_ofPred_eq,
    mem_zeroSet_iff, mem_opAdd_iff]; constructor
  · rintro ⟨_, ⟨z', w, hwA, hwB, rfl⟩, rfl⟩
    rw [((hA.eq_resolvent_iff hγ).mpr ⟨w, hwA, rfl⟩).symm]
    exact ⟨w, hwA, -w, hwB, add_neg_cancel w⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    exact ⟨z + γ • u, ⟨z, u, hu, neg_eq_of_add_eq_zero_right huv ▸ hv, rfl⟩,
      ((hA.eq_resolvent_iff hγ).mpr ⟨u, hu, rfl⟩).symm⟩

/-- Nonemptiness of `zer(A + B)` implies nonemptiness of `Fix(T_γ)`. -/
theorem nonempty_fixedPoints_drOp_of_nonempty_zeroSet {A B : X → Set X}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ)
    (hZ : (zeroSet (opAdd A B)).Nonempty) :
    (Function.fixedPoints (drOp A B γ)).Nonempty :=
  Set.image_nonempty.mp ((resolvent_image_fixedPoints_drOp hA hB hγ).symm ▸ hZ)

/-- The resolvent relocator `Q_{β←α}` maps `Fix(T_α)` into `Fix(T_β)`. -/
theorem mapsTo_resolventRelocator_fixedPoints_drOp {A B : X → Set X}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Set.MapsTo (resolventRelocator A β α)
      (Function.fixedPoints (drOp A B α)) (Function.fixedPoints (drOp A B β)) := by
  intro x hx; change drOp A B α x = x at hx; set z : X := resolvent A α x
  have hJB : resolvent B α ((2 : ℝ) • z - x) = z := add_left_cancel (a := x - z)
    ((by simpa only [drOp_def, reflectedResolvent_def, z] using hx :
      x - z + resolvent B α ((2 : ℝ) • z - x) = x).trans (sub_add_cancel x z).symm)
  set y : X := resolventRelocator A β α x
  have hJA_y : resolvent A β y = z := resolvent_resolventRelocator_eq hA hα hβ x
  have hJB_y : resolvent B β (reflectedResolvent A β y) = z := by
    rw [reflectedResolvent_def, hJA_y, show (2 : ℝ) • z - y = resolventRelocator B β α
        ((2 : ℝ) • z - x) by simp only [y, resolventRelocator_def, hJB]; module,
      resolvent_resolventRelocator_eq hB hα hβ, hJB]
  change drOp A B β y = y; rw [drOp_def, hJA_y, hJB_y]; abel

/-- The resolvent relocator `Q_{β←α}` is a bijection `Fix(T_α) → Fix(T_β)`. -/
theorem bijOn_resolventRelocator_fixedPoints_drOp {A B : X → Set X}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Set.BijOn (resolventRelocator A β α)
      (Function.fixedPoints (drOp A B α)) (Function.fixedPoints (drOp A B β)) :=
  Set.InvOn.bijOn ⟨fun x _ ↦ resolventRelocator_comp_id hA hα hβ x,
      fun y _ ↦ resolventRelocator_comp_id hA hβ hα y⟩
    (mapsTo_resolventRelocator_fixedPoints_drOp hA hB hα hβ)
    (mapsTo_resolventRelocator_fixedPoints_drOp hA hB hβ hα)

/-- Bundled equivalence `Fix(T_α) ≃ Fix(T_β)` via `Q_{β←α}` and `Q_{α←β}`. -/
noncomputable def drOpFixedPointsEquiv {A B : X → Set X}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Function.fixedPoints (drOp A B α) ≃ Function.fixedPoints (drOp A B β) where
  toFun x :=
    ⟨resolventRelocator A β α x.1, mapsTo_resolventRelocator_fixedPoints_drOp hA hB hα hβ x.2⟩
  invFun y :=
    ⟨resolventRelocator A α β y.1, mapsTo_resolventRelocator_fixedPoints_drOp hA hB hβ hα y.2⟩
  left_inv x := Subtype.ext (resolventRelocator_comp_id hA hα hβ x.1)
  right_inv y := Subtype.ext (resolventRelocator_comp_id hA hβ hα y.1)

@[simp] theorem drOpFixedPointsEquiv_apply {A B : X → Set X}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x : Function.fixedPoints (drOp A B α)) :
    (drOpFixedPointsEquiv hA hB hα hβ x : X) = resolventRelocator A β α x := rfl

@[simp] theorem drOpFixedPointsEquiv_symm_apply {A B : X → Set X}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (y : Function.fixedPoints (drOp A B β)) :
    ((drOpFixedPointsEquiv hA hB hα hβ).symm y : X) = resolventRelocator A α β y := rfl

end DouglasRachfordProps

section ExtDrOp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Extended Douglas--Rachford operator `(x, γ) ↦ T_γ(x)` for `γ > 0` and
`x - P_{\overline{dom A}}(x) + P_{\overline{dom B}}(2 P_{\overline{dom A}}(x) - x)` for
`γ ≤ 0`. -/
noncomputable def extDrOp (A B : X → Set X) (p : X × ℝ) : X :=
  if 0 < p.2 then drOp A B p.2 p.1
  else p.1 - Metric.nearestPointProj (closure (effectiveDomain A)) p.1 +
    Metric.nearestPointProj (closure (effectiveDomain B))
      ((2 : ℝ) • Metric.nearestPointProj (closure (effectiveDomain A)) p.1 - p.1)

/-- Definitional unfolding of `extDrOp`. -/
theorem extDrOp_def (A B : X → Set X) (p : X × ℝ) :
    extDrOp A B p = if 0 < p.2 then drOp A B p.2 p.1
      else p.1 - Metric.nearestPointProj (closure (effectiveDomain A)) p.1 +
        Metric.nearestPointProj (closure (effectiveDomain B))
          ((2 : ℝ) • Metric.nearestPointProj (closure (effectiveDomain A)) p.1 - p.1) := rfl

@[simp] theorem extDrOp_of_pos (A B : X → Set X) (x : X) {γ : ℝ} (hγ : 0 < γ) :
    extDrOp A B (x, γ) = drOp A B γ x := by simp only [extDrOp, hγ, ↓reduceIte]

/-- For `γ ≤ 0`, `extDrOp A B (x, γ)` equals the projection-reflection boundary map on
`\overline{\mathrm{dom}(A)}` and `\overline{\mathrm{dom}(B)}`. -/
@[simp] theorem extDrOp_of_nonpos (A B : X → Set X) (x : X) {γ : ℝ} (hγ : γ ≤ 0) :
    extDrOp A B (x, γ) =
      x - Metric.nearestPointProj (closure (effectiveDomain A)) x +
        Metric.nearestPointProj (closure (effectiveDomain B))
          ((2 : ℝ) • Metric.nearestPointProj (closure (effectiveDomain A)) x - x) := by
  simp only [extDrOp, not_lt.mpr hγ, ↓reduceIte]

/-- Representation of `extDrOp` in terms of `extResolvent`. -/
theorem extDrOp_eq_extResolvent (A B : X → Set X) (p : X × ℝ) :
    extDrOp A B p =
      p.1 - extResolvent A p + extResolvent B ((2 : ℝ) • extResolvent A p - p.1, p.2) := by
  by_cases hγ : 0 < p.2 <;>
    simp [extDrOp_def, extResolvent_def, drOp_def, reflectedResolvent_def, hγ]

/-- For maximally monotone `A, B`, `extDrOp A B` is jointly continuous on `X × [0, ∞)`. -/
theorem continuousOn_extDrOp [CompleteSpace X] {A B : X → Set X}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) :
    ContinuousOn (extDrOp A B) {p : X × ℝ | 0 ≤ p.2} := by
  rw [show extDrOp A B = fun p ↦ p.1 - extResolvent A p +
      extResolvent B ((2 : ℝ) • extResolvent A p - p.1, p.2)
    from funext (extDrOp_eq_extResolvent A B)]
  have hSA := continuousOn_extResolvent hA
  exact (continuous_fst.continuousOn.sub hSA).add ((continuousOn_extResolvent hB).comp
    (((continuousOn_const.smul hSA).sub continuous_fst.continuousOn).prodMk
      continuous_snd.continuousOn) fun _ hp ↦ hp)

/-- For maximally monotone `A, B`, `extDrOp A B` is Lipschitz continuous on every compact subset
`U ⊆ X × (0, ∞)`. -/
theorem lipschitzOnWith_extDrOp_of_isCompact [CompleteSpace X] {A B : X → Set X}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {U : Set (X × ℝ)}
    (hU_comp : IsCompact U) (hU_sub : U ⊆ {p : X × ℝ | 0 < p.2}) :
    ∃ K : ℝ≥0, LipschitzOnWith K (extDrOp A B) U := by
  obtain ⟨K₁, hK₁⟩ := lipschitzOnWith_extResolvent_of_isCompact hA hU_comp hU_sub
  let g : X × ℝ → X × ℝ := fun p ↦ ((2 : ℝ) • extResolvent A p - p.1, p.2)
  have hg_lip : LipschitzOnWith (2 * K₁ + 1) g U := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun p hp q hq ↦ ?_
    have hSA := hK₁.dist_le_mul p hp q hq
    have hp1 : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
    have hp2 : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
    rw [dist_eq_norm] at hSA hp1; rw [Prod.dist_eq, max_le_iff]
    refine ⟨?_, hp2.trans (le_mul_of_one_le_left dist_nonneg
      (by push_cast; linarith [K₁.coe_nonneg]))⟩
    rw [dist_eq_norm, show ((2 : ℝ) • extResolvent A p - p.1) - ((2 : ℝ) • extResolvent A q - q.1)
      = (2 : ℝ) • (extResolvent A p - extResolvent A q) - (p.1 - q.1) by rw [smul_sub]; abel]
    have htri := norm_sub_le ((2 : ℝ) • (extResolvent A p - extResolvent A q)) (p.1 - q.1)
    rw [norm_smul, Real.norm_ofNat] at htri; push_cast; linarith
  obtain ⟨K₂, hK₂⟩ := lipschitzOnWith_extResolvent_of_isCompact hB
    (hU_comp.image_of_continuousOn hg_lip.continuousOn)
    (by rintro _ ⟨p, hp, rfl⟩; exact show 0 < p.2 from hU_sub hp)
  refine ⟨1 + K₁ + K₂ * (2 * K₁ + 1), lipschitzOnWith_iff_dist_le_mul.mpr fun p hp q hq ↦ ?_⟩
  rw [extDrOp_eq_extResolvent, extDrOp_eq_extResolvent, dist_eq_norm, show
    (p.1 - extResolvent A p + extResolvent B (g p)) - (q.1 - extResolvent A q +
      extResolvent B (g q)) = (p.1 - q.1) - (extResolvent A p - extResolvent A q) +
      (extResolvent B (g p) - extResolvent B (g q)) by abel]
  have h2 := hK₁.dist_le_mul p hp q hq; rw [dist_eq_norm (extResolvent A p)] at h2
  have h3 := (hK₂.comp hg_lip (Set.mapsTo_image g U)).dist_le_mul p hp q hq
  rw [Function.comp_apply, Function.comp_apply, dist_eq_norm (extResolvent B (g p))] at h3
  push_cast at h3 ⊢
  linarith [show ‖p.1 - q.1‖ ≤ dist p q by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _,
    (norm_add_le ((p.1 - q.1) - (extResolvent A p - extResolvent A q))
      (extResolvent B (g p) - extResolvent B (g q))).trans (add_le_add (norm_sub_le _ _) le_rfl)]

end ExtDrOp

end Papers.arxiv_2507_07428
