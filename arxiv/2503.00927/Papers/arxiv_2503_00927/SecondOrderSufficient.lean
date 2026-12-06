module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, "On second-order
   Karush--Kuhn--Tucker optimality conditions for $C^{1,1}$ vector optimization problems",
   arXiv:2503.00927, https://arxiv.org/abs/2503.00927. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00927.SecondOrderNecessary

/-!
# Strong Second-Order KKT Sufficient Optimality Condition (`arXiv:2503.00927`, Section 3.2)

Formalizes Theorem 3.9 (`main.tex:559-573`) of N. V. Tuyen (*On second-order
Karush--Kuhn--Tucker optimality conditions for $C^{1,1}$ vector optimization problems*,
`arXiv:2503.00927v1`):

- **Theorem 3.9 (`main.tex:559-573`)**: `isLocalEfficient_of_strongSecondOrderKKT` — if
  `xBar ∈ feasibleSet g` admits no strict first-order descent direction (making `(ACQ)` redundant
  and omitted; see `README.md#formalization-notes`) and admits strong second-order KKT
  multipliers `(lam, μ)` for every nonzero critical direction `u ∈ 𝒞(xBar) \ {0}`, then `xBar` is
  a local efficient solution of `(VOP)`.

## Source correspondence

- Section 3.2 (`main.tex:558-659`): Theorem 3.9 (`main.tex:559-573`), Remark 3.10
  (`main.tex:653-659`).
-/

public section

open Filter Set
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2503_00927

private lemma tendsto_finset_sum_nhds {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → α → M} {g : ι → M} {l : Filter α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma mem_posTangentConeAt_iff_seq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x u : E} :
    u ∈ posTangentConeAt S x ↔
      ∃ (tSeq : ℕ → ℝ) (uSeq : ℕ → E),
        (∀ k, 0 < tSeq k) ∧ Tendsto tSeq atTop (𝓝 0) ∧ Tendsto uSeq atTop (𝓝 u) ∧
        ∀ k, x + tSeq k • uSeq k ∈ S := by
  rw [← VariationalAnalysis.secondOrderTangentSet_zero_eq_posTangentConeAt,
    VariationalAnalysis.mem_secondOrderTangentSet_iff]
  constructor
  · rintro ⟨t, uSeq, ht_pos, ht0, hu, hS⟩
    refine ⟨fun k ↦ 1 / 2 * t k ^ 2, uSeq, fun k ↦ by positivity [ht_pos k], ?_, hu, fun k ↦ ?_⟩
    · simpa only [zero_pow two_ne_zero, mul_zero] using (ht0.pow 2).const_mul (1 / 2 : ℝ)
    · simpa only [smul_zero, add_zero] using hS k
  · rintro ⟨t, uSeq, ht_pos, ht0, hu, hS⟩
    refine ⟨fun k ↦ Real.sqrt (2 * t k), uSeq, fun k ↦ Real.sqrt_pos.2 (by positivity [ht_pos k]),
      ?_, hu, fun k ↦ ?_⟩
    · simpa only [mul_zero, Real.sqrt_zero] using
        ((tendsto_const_nhds (x := (2 : ℝ))).mul ht0).sqrt
    · have hsq : 1 / 2 * Real.sqrt (2 * t k) ^ 2 = t k := by
        rw [Real.sq_sqrt (by positivity [ht_pos k])]
        ring
      simpa only [smul_zero, add_zero, hsq] using hS k

private lemma posTangentConeAt_sphere_eq_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : H} (hu : ‖u‖ = 1) :
    posTangentConeAt (Metric.sphere (0 : H) 1) u = {w : H | ⟪u, w⟫_ℝ = 0} := by
  ext w
  change w ∈ posTangentConeAt (Metric.sphere (0 : H) 1) u ↔ ⟪u, w⟫_ℝ = 0
  rw [mem_posTangentConeAt_iff_seq]
  constructor
  · rintro ⟨t, wSeq, ht_pos, ht0, hw_lim, hS⟩
    have hdot (k : ℕ) : 2 * ⟪u, wSeq k⟫_ℝ + t k * ‖wSeq k‖ ^ 2 = 0 := by
      have hmem := hS k
      rw [Metric.mem_sphere, dist_zero_right] at hmem
      have hsq : ‖u + t k • wSeq k‖ ^ 2 = 1 := by rw [hmem, one_pow]
      rw [norm_add_sq_real, hu, one_pow, norm_smul, Real.norm_of_nonneg (ht_pos k).le,
        real_inner_smul_right] at hsq
      have h1 : t k * (2 * ⟪u, wSeq k⟫_ℝ + t k * ‖wSeq k‖ ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_left (ht_pos k).ne'
    have hlim : Tendsto (fun k ↦ 2 * ⟪u, wSeq k⟫_ℝ + t k * ‖wSeq k‖ ^ 2) atTop
        (𝓝 (2 * ⟪u, w⟫_ℝ + 0 * ‖w‖ ^ 2)) :=
      ((tendsto_const_nhds (x := u)).inner hw_lim |>.const_mul 2).add
        (ht0.mul (hw_lim.norm.pow 2))
    have hlim0 : Tendsto (fun k ↦ 2 * ⟪u, wSeq k⟫_ℝ + t k * ‖wSeq k‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simp_rw [hdot]; exact tendsto_const_nhds
    have heq := tendsto_nhds_unique hlim hlim0
    linarith
  · intro hw_orth
    by_cases hw0 : w = 0
    · subst hw0
      refine ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ 0, fun k ↦ by positivity,
        tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, fun k ↦ ?_⟩
      simpa [Metric.mem_sphere, dist_zero_right] using hu
    · let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
      have ht_pos (k : ℕ) : 0 < t k := by dsimp [t]; positivity
      have ht_nn (k : ℕ) : 0 ≤ t k := (ht_pos k).le
      have ht_lim : Tendsto t atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
      let y : ℕ → H := fun k ↦ u + t k • w
      have hnorm_sq (k : ℕ) : ‖y k‖ ^ 2 = 1 + t k ^ 2 * ‖w‖ ^ 2 := by
        simp only [y, norm_add_sq_real, hu, one_pow, real_inner_smul_right, hw_orth, norm_smul,
          Real.norm_of_nonneg (ht_nn k)]
        ring
      have hy_pos (k : ℕ) : 0 < ‖y k‖ := by
        have hsq_pos : 0 < ‖y k‖ ^ 2 := by rw [hnorm_sq k]; positivity
        exact norm_pos_iff.mpr fun h0 ↦ by
          rw [h0, norm_zero, sq, mul_zero] at hsq_pos; exact lt_irrefl 0 hsq_pos
      let wSeq : ℕ → H := fun k ↦ (t k)⁻¹ • ((‖y k‖⁻¹ • y k) - u)
      refine ⟨t, wSeq, ht_pos, ht_lim, ?_, fun k ↦ ?_⟩
      · have hw_diff (k : ℕ) : wSeq k - ‖y k‖⁻¹ • w =
            (((‖y k‖⁻¹ - 1) / t k) • u) := by
          have hy_smul : (‖y k‖⁻¹ • y k) - u = (‖y k‖⁻¹ - 1) • u + (‖y k‖⁻¹ * t k) • w := by
            simp only [y, smul_add, smul_smul, sub_smul, one_smul]
            abel
          have htk : t k ≠ 0 := (ht_pos k).ne'
          rw [show wSeq k = (t k)⁻¹ • ((‖y k‖⁻¹ • y k) - u) from rfl, hy_smul, smul_add,
            smul_smul, smul_smul, show (t k)⁻¹ * (‖y k‖⁻¹ * t k) = ‖y k‖⁻¹ by field_simp,
            show (t k)⁻¹ * (‖y k‖⁻¹ - 1) = (‖y k‖⁻¹ - 1) / t k by ring, add_sub_cancel_right]
        have hy_lim : Tendsto (fun k ↦ ‖y k‖) atTop (𝓝 (1 : ℝ)) := by
          have hsq_lim : Tendsto (fun k ↦ ‖y k‖ ^ 2) atTop (𝓝 (1 : ℝ)) := by
            simp_rw [hnorm_sq]
            have htw := (ht_lim.pow 2).mul_const (‖w‖ ^ 2)
            simpa only [zero_pow two_ne_zero, zero_mul, add_zero] using
              (tendsto_const_nhds (x := (1 : ℝ))).add htw
          simpa using hsq_lim.sqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
        have hcoeff_lim : Tendsto (fun k ↦ (‖y k‖⁻¹ - 1) / t k) atTop (𝓝 (0 : ℝ)) := by
          have hrew (k : ℕ) : (‖y k‖⁻¹ - 1) / t k =
              -(t k * ‖w‖ ^ 2) / (‖y k‖ * (‖y k‖ + 1)) := by
            have hyk := (hy_pos k).ne'
            have hy1 : ‖y k‖ + 1 ≠ 0 := by linarith [hy_pos k]
            have h1 : 1 - ‖y k‖ = (1 - ‖y k‖ ^ 2) / (‖y k‖ + 1) := by
              field_simp [hy1]; ring
            have h2 : 1 - ‖y k‖ ^ 2 = -(t k ^ 2 * ‖w‖ ^ 2) := by linarith [hnorm_sq k]
            have htk : t k ≠ 0 := (ht_pos k).ne'
            calc (‖y k‖⁻¹ - 1) / t k = (1 - ‖y k‖) / (t k * ‖y k‖) := by
                  field_simp [hyk]
              _ = ((1 - ‖y k‖ ^ 2) / (‖y k‖ + 1)) / (t k * ‖y k‖) := by rw [h1]
              _ = -(t k * ‖w‖ ^ 2) / (‖y k‖ * (‖y k‖ + 1)) := by
                  rw [h2]; field_simp [htk, hyk, hy1]
          simp_rw [hrew]
          have hnum : Tendsto (fun k ↦ -(t k * ‖w‖ ^ 2)) atTop (𝓝 (0 : ℝ)) := by
            have h := (ht_lim.mul_const (‖w‖ ^ 2)).neg
            rwa [zero_mul, neg_zero] at h
          have hden : Tendsto (fun k ↦ ‖y k‖ * (‖y k‖ + 1)) atTop (𝓝 ((1 : ℝ) * (1 + 1))) :=
            hy_lim.mul (hy_lim.add tendsto_const_nhds)
          have hdiv := hnum.div hden (by norm_num)
          change Tendsto (fun k ↦ -(t k * ‖w‖ ^ 2) / (‖y k‖ * (‖y k‖ + 1))) atTop (𝓝 _) at hdiv
          rwa [zero_div] at hdiv
        have h1 : Tendsto (fun k ↦ wSeq k - ‖y k‖⁻¹ • w) atTop (𝓝 (0 : H)) := by
          simp_rw [hw_diff]
          simpa using hcoeff_lim.smul_const u
        have h2 : Tendsto (fun k ↦ ‖y k‖⁻¹ • w) atTop (𝓝 w) := by
          simpa using (hy_lim.inv₀ one_ne_zero).smul_const w
        simpa using h1.add h2
      · have htk : t k ≠ 0 := (ht_pos k).ne'
        have hpt : u + t k • wSeq k = ‖y k‖⁻¹ • y k := by
          simp only [wSeq, smul_smul, mul_inv_cancel₀ htk, one_smul]
          abel
        rw [hpt, Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (hy_pos k).le), inv_mul_cancel₀ (hy_pos k).ne']

/-- **Theorem 3.9 (`main.tex:559-573`)**: Let `xBar ∈ feasibleSet g` with `C^{1,1}` objectives
and constraints. Suppose `xBar` admits no strict first-order descent direction (equivalently,
first-order KKT multipliers exist at `xBar`; this is the condition deduced from `(ACQ)` and
Theorem 3.6 at `main.tex:586`, making `(ACQ)` redundant and omitted; see
`README.md#formalization-notes`), and for each nonzero critical direction `u ∈ 𝒞(xBar) \ {0}`
there exist strong second-order KKT multipliers `(lam, μ)` satisfying Eq. (3.17)–(3.21)
(`main.tex:561-571`). Then `xBar` is a local efficient solution of `(VOP)`. -/
theorem isLocalEfficient_of_strongSecondOrderKKT {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {g : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    (hf : ∀ l, IsC11 (fun x ↦ f x l)) (hg : ∀ i, IsC11 (fun x ↦ g x i))
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ feasibleSet g)
    (hFirstOrder : ¬ ∃ u : EuclideanSpace ℝ (Fin n),
      (∀ l, ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ < 0) ∧
      (∀ i ∈ activeIndices g xBar, ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ ≤ 0))
    (hKKT : ∀ u ∈ criticalDirections f g xBar \ {(0 : EuclideanSpace ℝ (Fin n))},
      ∃ (lam : Fin m → ℝ) (μ : Fin p → ℝ), IsStrongSecondOrderKKT f g xBar u lam μ) :
    IsLocalEfficient f g xBar := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨hxBar, univ, univ_mem, fun ⟨x, _, _, hne⟩ ↦ ?_⟩
    exact hne (funext fun l ↦ Fin.elim0 l)
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    by_contra hnot_eff
    have hseq_ex : ∀ k : ℕ, ∃ x : EuclideanSpace ℝ (Fin n),
        x ∈ Metric.ball xBar (1 / ((k : ℝ) + 1)) ∧ x ∈ feasibleSet g ∧ VecLtNe (f x) (f xBar) := by
      intro k
      by_contra hno_k
      push Not at hno_k
      refine hnot_eff ⟨hxBar, Metric.ball xBar (1 / ((k : ℝ) + 1)),
        Metric.ball_mem_nhds xBar (by positivity), fun ⟨x, ⟨hxB, hxF⟩, hlt⟩ ↦ ?_⟩
      exact hno_k x hxB hxF hlt
    choose xSeq hx_ball hx_feas hx_lt using hseq_ex
    have hx_ne : ∀ k : ℕ, xSeq k ≠ xBar := fun k heq ↦
      (hx_lt k).2 (by rw [heq])
    let tSeq : ℕ → ℝ := fun k ↦ ‖xSeq k - xBar‖
    have ht_pos : ∀ k : ℕ, 0 < tSeq k := fun k ↦ norm_pos_iff.2 (sub_ne_zero.2 (hx_ne k))
    have ht_lim : Tendsto tSeq atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hb := Metric.mem_ball.1 (hx_ball k)
      rw [dist_eq_norm] at hb
      exact hb.le
    let uSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (tSeq k)⁻¹ • (xSeq k - xBar)
    have hu_sphere : ∀ k : ℕ, uSeq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      intro k
      dsimp [uSeq]
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2
        (ht_pos k).le), inv_mul_cancel₀ (ht_pos k).ne']
    obtain ⟨u, hu_mem_sph, φ₁, hφ₁_mono, hu₁_lim⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hu_sphere
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_mem_sph
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    let t₁ : ℕ → ℝ := tSeq ∘ φ₁
    let u₁ : ℕ → EuclideanSpace ℝ (Fin n) := uSeq ∘ φ₁
    let x₁ : ℕ → EuclideanSpace ℝ (Fin n) := xSeq ∘ φ₁
    have ht₁_pos : ∀ k, 0 < t₁ k := fun k ↦ ht_pos (φ₁ k)
    have ht₁_lim : Tendsto t₁ atTop (𝓝 0) := ht_lim.comp hφ₁_mono.tendsto_atTop
    have hx₁_eq : ∀ k, x₁ k = xBar + t₁ k • u₁ k := fun k ↦ by
      dsimp [x₁, t₁, u₁, uSeq, tSeq]
      rw [smul_smul, mul_inv_cancel₀ (ht_pos (φ₁ k)).ne', one_smul, add_sub_cancel]
    have hx₁_lim : Tendsto x₁ atTop (𝓝 xBar) := by
      have h1 : Tendsto (fun k ↦ xBar + t₁ k • u₁ k) atTop (𝓝 xBar) := by
        simpa only [zero_smul, add_zero] using
          (tendsto_const_nhds (x := xBar)).add (ht₁_lim.smul hu₁_lim)
      simpa only [← hx₁_eq] using h1
    have hfu_le : ∀ l : Fin m, ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ ≤ 0 := by
      intro l
      have hex_mvt : ∀ k : ℕ, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
          f (x₁ k) l - f xBar l =
            ⟪gradient (fun x ↦ f x l) (xBar + θ • (x₁ k - xBar)), x₁ k - xBar⟫_ℝ :=
        fun k ↦ exists_mvt_gradient_open (hf l).1 xBar (x₁ k)
      choose θSeq hθ_mem hθ_eq using hex_mvt
      let ptSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ xBar + θSeq k • (x₁ k - xBar)
      have hpt_lim : Tendsto ptSeq atTop (𝓝 xBar) := by
        have hdiff : Tendsto (fun k ↦ θSeq k • (x₁ k - xBar)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
            (by simpa [sub_self] using (hx₁_lim.sub (tendsto_const_nhds (x := xBar))).norm)
          rw [norm_smul, Real.norm_of_nonneg (hθ_mem k).1.le]
          exact mul_le_of_le_one_left (norm_nonneg _) (hθ_mem k).2.le
        simpa only [ptSeq, add_zero] using (tendsto_const_nhds (x := xBar)).add hdiff
      have hinn_lim : Tendsto (fun k ↦
          ⟪gradient (fun x ↦ f x l) (ptSeq k), u₁ k⟫_ℝ) atTop
          (𝓝 ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ) :=
        (((hf l).2.continuous.continuousAt.tendsto.comp hpt_lim).inner (𝕜 := ℝ) hu₁_lim)
      refine le_of_tendsto hinn_lim (Eventually.of_forall fun k ↦ ?_)
      have hx_sub : x₁ k - xBar = t₁ k • u₁ k := by rw [hx₁_eq]; abel
      have heq := hθ_eq k
      rw [hx_sub, inner_smul_right] at heq
      have hfk_le : f (x₁ k) l - f xBar l ≤ 0 := by
        dsimp [x₁]; linarith [(hx_lt (φ₁ k)).1 l]
      exact nonpos_of_mul_nonpos_right (by dsimp [ptSeq]; rw [hx_sub]; linarith) (ht₁_pos k)
    have hgu_le : ∀ i ∈ activeIndices g xBar, ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ ≤ 0 := by
      intro i hi
      have hgi0 : g xBar i = 0 := mem_activeIndices_iff.1 hi
      have hex_mvt : ∀ k : ℕ, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
          g (x₁ k) i - g xBar i =
            ⟪gradient (fun x ↦ g x i) (xBar + θ • (x₁ k - xBar)), x₁ k - xBar⟫_ℝ :=
        fun k ↦ exists_mvt_gradient_open (hg i).1 xBar (x₁ k)
      choose θSeq hθ_mem hθ_eq using hex_mvt
      let ptSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ xBar + θSeq k • (x₁ k - xBar)
      have hpt_lim : Tendsto ptSeq atTop (𝓝 xBar) := by
        have hdiff : Tendsto (fun k ↦ θSeq k • (x₁ k - xBar)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
            (by simpa [sub_self] using (hx₁_lim.sub (tendsto_const_nhds (x := xBar))).norm)
          rw [norm_smul, Real.norm_of_nonneg (hθ_mem k).1.le]
          exact mul_le_of_le_one_left (norm_nonneg _) (hθ_mem k).2.le
        simpa only [ptSeq, add_zero] using (tendsto_const_nhds (x := xBar)).add hdiff
      have hinn_lim : Tendsto (fun k ↦
          ⟪gradient (fun x ↦ g x i) (ptSeq k), u₁ k⟫_ℝ) atTop
          (𝓝 ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ) :=
        (((hg i).2.continuous.continuousAt.tendsto.comp hpt_lim).inner (𝕜 := ℝ) hu₁_lim)
      refine le_of_tendsto hinn_lim (Eventually.of_forall fun k ↦ ?_)
      have hx_sub : x₁ k - xBar = t₁ k • u₁ k := by rw [hx₁_eq]; abel
      have heq := hθ_eq k
      rw [hx_sub, inner_smul_right] at heq
      have hgk_le : g (x₁ k) i - g xBar i ≤ 0 := by
        dsimp [x₁]; linarith [hx_feas (φ₁ k) i]
      exact nonpos_of_mul_nonpos_right (by dsimp [ptSeq]; rw [hx_sub]; linarith) (ht₁_pos k)
    have hex_f0 : ∃ l, ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ = 0 := by
      by_contra hnot
      push Not at hnot
      exact hFirstOrder ⟨u, fun l ↦ lt_of_le_of_ne (hfu_le l) (hnot l), hgu_le⟩
    have hu_crit : u ∈ criticalDirections f g xBar \ {0} := ⟨⟨hfu_le, hex_f0, hgu_le⟩, hu_ne⟩
    obtain ⟨lam, μ, hlam_pos, hμ_nn, hstat, hmin_cond, hμ_supp, hcrit_pos⟩ := hKKT u hu_crit
    have hfu_all0 : ∀ l : Fin m, ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ = 0 := by
      have h0 : ⟪∑ l, lam l • gradient (fun x ↦ f x l) xBar +
          ∑ i, μ i • gradient (fun x ↦ g x i) xBar, u⟫_ℝ = 0 := by
        rw [hstat, inner_zero_left]
      simp only [inner_add_left, sum_inner, real_inner_smul_left] at h0
      have hμ_zero : ∑ i : Fin p, μ i * ⟪gradient (fun x ↦ g x i) xBar, u⟫_ℝ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i ∈ dirActiveIndices g xBar u
        · rw [(mem_dirActiveIndices_iff.1 hi).2, mul_zero]
        · rw [hμ_supp i hi, zero_mul]
      rw [hμ_zero, add_zero] at h0
      intro l
      by_contra hne0
      have hlt : ⟪gradient (fun x ↦ f x l) xBar, u⟫_ℝ < 0 := lt_of_le_of_ne (hfu_le l) hne0
      have hsum_le : ∑ j ∈ Finset.univ.erase l,
          lam j * ⟪gradient (fun x ↦ f x j) xBar, u⟫_ℝ ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_pos j).le (hfu_le j)
      have htot_neg : ∑ j : Fin m, lam j * ⟪gradient (fun x ↦ f x j) xBar, u⟫_ℝ < 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
        exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (hlam_pos l) hlt) hsum_le
      linarith
    have hf_step : ∀ (l : Fin m) (k : ℕ),
        ∃ (pt γ ξ : EuclideanSpace ℝ (Fin n)),
          γ ∈ segment ℝ xBar (xBar + t₁ k • u) ∧
          ξ ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun y ↦ (f y l : EReal)) γ
            (gradient (fun x ↦ f x l) γ) u ∧
          ‖pt - xBar‖ ≤ ‖x₁ k - xBar‖ + t₁ k * ‖u‖ ∧
          ⟪gradient (fun x ↦ f x l) pt, u₁ k - u⟫_ℝ +
            (1 / 2 : ℝ) * t₁ k * ⟪ξ, u⟫_ℝ ≤ 0 := by
      intro l k
      obtain ⟨θ, hθ_mem, hθ_eq⟩ :=
        exists_mvt_gradient_open (hf l).1 (xBar + t₁ k • u) (x₁ k)
      obtain ⟨γ, hγ_mem, ξ, hξ_mem, htay⟩ :=
        exists_secondOrderTaylor_lower_step (hf l) xBar u (ht₁_pos k)
      let pt := (xBar + t₁ k • u) + θ • (x₁ k - (xBar + t₁ k • u))
      refine ⟨pt, γ, ξ, hγ_mem, hξ_mem, ?_, ?_⟩
      · have hpt_sub : pt - xBar = (1 - θ) • (t₁ k • u) + θ • (x₁ k - xBar) := by
          dsimp [pt]
          rw [add_assoc, add_sub_cancel_left, sub_smul, one_smul, sub_add_eq_sub_sub, smul_sub]
          abel
        rw [hpt_sub]
        have htu_nn : 0 ≤ t₁ k * ‖u‖ := mul_nonneg (ht₁_pos k).le (norm_nonneg u)
        calc ‖(1 - θ) • (t₁ k • u) + θ • (x₁ k - xBar)‖
            ≤ ‖(1 - θ) • (t₁ k • u)‖ + ‖θ • (x₁ k - xBar)‖ := norm_add_le _ _
          _ = (1 - θ) * (t₁ k * ‖u‖) + θ * ‖x₁ k - xBar‖ := by
              rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hθ_mem.2]),
                Real.norm_of_nonneg hθ_mem.1.le, Real.norm_of_nonneg (ht₁_pos k).le]
          _ ≤ 1 * (t₁ k * ‖u‖) + 1 * ‖x₁ k - xBar‖ :=
              add_le_add (mul_le_mul_of_nonneg_right (by linarith [hθ_mem.1]) htu_nn)
                (mul_le_mul_of_nonneg_right hθ_mem.2.le (norm_nonneg _))
          _ = ‖x₁ k - xBar‖ + t₁ k * ‖u‖ := by ring
      · have hsub_u : x₁ k - (xBar + t₁ k • u) = t₁ k • (u₁ k - u) := by
          rw [hx₁_eq, smul_sub]; abel
        rw [hsub_u, inner_smul_right] at hθ_eq
        rw [hfu_all0 l, mul_zero, sub_zero] at htay
        have hfk_le : f (x₁ k) l - f xBar l ≤ 0 := by
          dsimp [x₁]; linarith [(hx_lt (φ₁ k)).1 l]
        have hmul_le : t₁ k * (⟪gradient (fun x ↦ f x l) pt, u₁ k - u⟫_ℝ +
            (1 / 2 : ℝ) * t₁ k * ⟪ξ, u⟫_ℝ) ≤ 0 := by
          dsimp [pt]; rw [hsub_u]; linarith
        exact nonpos_of_mul_nonpos_right hmul_le (ht₁_pos k)
    have hg_step : ∀ (i : {i : Fin p // i ∈ dirActiveIndices g xBar u}) (k : ℕ),
        ∃ (pt σ ζ : EuclideanSpace ℝ (Fin n)),
          σ ∈ segment ℝ xBar (xBar + t₁ k • u) ∧
          ζ ∈ VariationalAnalysis.innerSecondOrderSubdiff (fun y ↦ (g y i.1 : EReal)) σ
            (gradient (fun x ↦ g x i.1) σ) u ∧
          ‖pt - xBar‖ ≤ ‖x₁ k - xBar‖ + t₁ k * ‖u‖ ∧
          ⟪gradient (fun x ↦ g x i.1) pt, u₁ k - u⟫_ℝ +
            (1 / 2 : ℝ) * t₁ k * ⟪ζ, u⟫_ℝ ≤ 0 := by
      intro i k
      obtain ⟨τ, hτ_mem, hτ_eq⟩ :=
        exists_mvt_gradient_open (hg i.1).1 (xBar + t₁ k • u) (x₁ k)
      obtain ⟨σ, hσ_mem, ζ, hζ_mem, htay⟩ :=
        exists_secondOrderTaylor_lower_step (hg i.1) xBar u (ht₁_pos k)
      let pt := (xBar + t₁ k • u) + τ • (x₁ k - (xBar + t₁ k • u))
      refine ⟨pt, σ, ζ, hσ_mem, hζ_mem, ?_, ?_⟩
      · have hpt_sub : pt - xBar = (1 - τ) • (t₁ k • u) + τ • (x₁ k - xBar) := by
          dsimp [pt]
          rw [add_assoc, add_sub_cancel_left, sub_smul, one_smul, sub_add_eq_sub_sub, smul_sub]
          abel
        rw [hpt_sub]
        have htu_nn : 0 ≤ t₁ k * ‖u‖ := mul_nonneg (ht₁_pos k).le (norm_nonneg u)
        calc ‖(1 - τ) • (t₁ k • u) + τ • (x₁ k - xBar)‖
            ≤ ‖(1 - τ) • (t₁ k • u)‖ + ‖τ • (x₁ k - xBar)‖ := norm_add_le _ _
          _ = (1 - τ) * (t₁ k * ‖u‖) + τ * ‖x₁ k - xBar‖ := by
              rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hτ_mem.2]),
                Real.norm_of_nonneg hτ_mem.1.le, Real.norm_of_nonneg (ht₁_pos k).le]
          _ ≤ 1 * (t₁ k * ‖u‖) + 1 * ‖x₁ k - xBar‖ :=
              add_le_add (mul_le_mul_of_nonneg_right (by linarith [hτ_mem.1]) htu_nn)
                (mul_le_mul_of_nonneg_right hτ_mem.2.le (norm_nonneg _))
          _ = ‖x₁ k - xBar‖ + t₁ k * ‖u‖ := by ring
      · have hsub_u : x₁ k - (xBar + t₁ k • u) = t₁ k • (u₁ k - u) := by
          rw [hx₁_eq, smul_sub]; abel
        rw [hsub_u, inner_smul_right] at hτ_eq
        obtain ⟨hgi0, hgui0⟩ := mem_dirActiveIndices_iff.1 i.2
        rw [hgi0, hgui0, mul_zero, sub_zero, sub_zero] at htay
        have hgk_le : g (x₁ k) i.1 - g xBar i.1 ≤ 0 := by
          dsimp [x₁]; linarith [hx_feas (φ₁ k) i.1]
        have hmul_le : t₁ k * (⟪gradient (fun x ↦ g x i.1) pt, u₁ k - u⟫_ℝ +
            (1 / 2 : ℝ) * t₁ k * ⟪ζ, u⟫_ℝ) ≤ 0 := by
          dsimp [pt]
          rw [hsub_u]
          linarith [hgi0]
        exact nonpos_of_mul_nonpos_right hmul_le (ht₁_pos k)
    choose ptF γF ξF hγF_mem hξF_mem hptF_bd hF_ineq using hf_step
    choose ptG σG ζG hσG_mem hζG_mem hptG_bd hG_ineq using hg_step
    have hseg_lim : ∀ (seg : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ k, seg k ∈ segment ℝ xBar (xBar + t₁ k • u)) → Tendsto seg atTop (𝓝 xBar) := by
      intro seg hseg
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa [zero_mul] using ht₁_lim.mul_const ‖u‖)
      rcases hseg k with ⟨a, b, ha, hb, hab, heq⟩
      have hsub : seg k - xBar = b • (t₁ k • u) := by
        have : a • xBar + b • (xBar + t₁ k • u) = (a + b) • xBar + b • (t₁ k • u) := by
          rw [smul_add, add_smul]; abel
        rw [hab, one_smul] at this
        rw [← heq, this, add_sub_cancel_left]
      rw [hsub, norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg (ht₁_pos k).le]
      have hb1 : b ≤ 1 := by linarith
      calc b * (t₁ k * ‖u‖) ≤ 1 * (t₁ k * ‖u‖) :=
            mul_le_mul_of_nonneg_right hb1 (mul_nonneg (ht₁_pos k).le (norm_nonneg u))
        _ = t₁ k * ‖u‖ := one_mul _
    have hpt_lim : ∀ (pt : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ k, ‖pt k - xBar‖ ≤ ‖x₁ k - xBar‖ + t₁ k * ‖u‖) → Tendsto pt atTop (𝓝 xBar) := by
      intro pt hbd
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsum_lim : Tendsto (fun k ↦ ‖x₁ k - xBar‖ + t₁ k * ‖u‖) atTop (𝓝 0) := by
        have h1 := (hx₁_lim.sub (tendsto_const_nhds (x := xBar))).norm
        have h2 := ht₁_lim.mul_const ‖u‖
        simpa [sub_self] using h1.add h2
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd hsum_lim
    choose UF hUF RF hRF0 hRF_bd using fun l : Fin m ↦
      ((secondOrderSubdiff_properties (hf l) xBar).2.2 u).1
    choose UG hUG RG hRG0 hRG_bd using fun i : {i : Fin p // i ∈ dirActiveIndices g xBar u} ↦
      ((secondOrderSubdiff_properties (hg i.1) xBar).2.2 u).1
    have hevF_U : ∀ l : Fin m, ∀ᶠ k in atTop, γF l k ∈ UF l :=
      fun l ↦ (hseg_lim (γF l) (hγF_mem l)).eventually (hUF l)
    have hevG_U : ∀ i : {i : Fin p // i ∈ dirActiveIndices g xBar u},
        ∀ᶠ k in atTop, σG i k ∈ UG i :=
      fun i ↦ (hseg_lim (σG i) (hσG_mem i)).eventually (hUG i)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_all.2 hevF_U).and (eventually_all.2 hevG_U))
    let R_max : ℝ := (∑ l, RF l) + (∑ i, RG i)
    have hR_max_nn : 0 ≤ R_max :=
      add_nonneg (Finset.sum_nonneg fun l _ ↦ hRF0 l) (Finset.sum_nonneg fun i _ ↦ hRG0 i)
    let pairSeq : ℕ → (Fin m → EuclideanSpace ℝ (Fin n)) ×
        ({i : Fin p // i ∈ dirActiveIndices g xBar u} → EuclideanSpace ℝ (Fin n)) :=
      fun k ↦ (fun l ↦ ξF l (k + N), fun i ↦ ζG i (k + N))
    have hpair_bd : ∀ k, pairSeq k ∈ Metric.closedBall 0 R_max := by
      intro k
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      refine max_le ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg hR_max_nn]
        intro l
        have hle1 := hRF_bd l (γF l (k + N)) ((hN (k + N) (Nat.le_add_left N k)).1 l)
          (ξF l (k + N)) (hξF_mem l (k + N))
        have hle2 : RF l ≤ ∑ j, RF j :=
          Finset.single_le_sum (fun j _ ↦ hRF0 j) (Finset.mem_univ l)
        have hle3 : 0 ≤ ∑ i, RG i := Finset.sum_nonneg fun i _ ↦ hRG0 i
        exact hle1.trans (hle2.trans (le_add_of_nonneg_right hle3))
      · rw [pi_norm_le_iff_of_nonneg hR_max_nn]
        intro i
        have hle1 := hRG_bd i (σG i (k + N)) ((hN (k + N) (Nat.le_add_left N k)).2 i)
          (ζG i (k + N)) (hζG_mem i (k + N))
        have hle2 : RG i ≤ ∑ j, RG j :=
          Finset.single_le_sum (fun j _ ↦ hRG0 j) (Finset.mem_univ i)
        have hle3 : 0 ≤ ∑ l, RF l := Finset.sum_nonneg fun l _ ↦ hRF0 l
        exact hle1.trans (hle2.trans (le_add_of_nonneg_left hle3))
    obtain ⟨⟨ξBar, ζBar⟩, _, φ₂, hφ₂_mono, hpair_lim⟩ :=
      (isCompact_closedBall 0 R_max).tendsto_subseq hpair_bd
    let ψ : ℕ → ℕ := fun k ↦ φ₂ k + N
    have hψ_mono : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right (hφ₂_mono hab) N
    have hξ_lim : ∀ l : Fin m, Tendsto (fun k ↦ ξF l (ψ k)) atTop (𝓝 (ξBar l)) :=
      fun l ↦ (continuous_apply l).continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp hpair_lim)
    have hζ_lim : ∀ i : {i : Fin p // i ∈ dirActiveIndices g xBar u},
        Tendsto (fun k ↦ ζG i (ψ k)) atTop (𝓝 (ζBar i)) :=
      fun i ↦ (continuous_apply i).continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hpair_lim)
    have hξBar_mem : ∀ l : Fin m, ξBar l ∈ VariationalAnalysis.innerSecondOrderSubdiff
        (fun y ↦ (f y l : EReal)) xBar (gradient (fun x ↦ f x l) xBar) u :=
      fun l ↦ ((secondOrderSubdiff_properties (hf l) xBar).2.2 u).2
        (fun k ↦ γF l (ψ k)) (fun k ↦ ξF l (ψ k)) (ξBar l)
        ((hseg_lim (γF l) (hγF_mem l)).comp hψ_mono.tendsto_atTop) (hξ_lim l)
        (fun k ↦ hξF_mem l (ψ k))
    have hζBar_mem : ∀ i : {i : Fin p // i ∈ dirActiveIndices g xBar u},
        ζBar i ∈ VariationalAnalysis.innerSecondOrderSubdiff
          (fun y ↦ (g y i.1 : EReal)) xBar (gradient (fun x ↦ g x i.1) xBar) u :=
      fun i ↦ ((secondOrderSubdiff_properties (hg i.1) xBar).2.2 u).2
        (fun k ↦ σG i (ψ k)) (fun k ↦ ζG i (ψ k)) (ζBar i)
        ((hseg_lim (σG i) (hσG_mem i)).comp hψ_mono.tendsto_atTop) (hζ_lim i)
        (fun k ↦ hζG_mem i (ψ k))
    let t₂ : ℕ → ℝ := fun k ↦ t₁ (ψ k)
    let u₂ : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ u₁ (ψ k)
    have ht₂_pos : ∀ k, 0 < t₂ k := fun k ↦ ht₁_pos (ψ k)
    have ht₂_lim : Tendsto t₂ atTop (𝓝 0) := ht₁_lim.comp hψ_mono.tendsto_atTop
    have hu₂_lim : Tendsto u₂ atTop (𝓝 u) := hu₁_lim.comp hψ_mono.tendsto_atTop
    have hu₂_sph : ∀ k, u₂ k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      fun k ↦ hu_sphere (φ₁ (ψ k))
    have hmin_le_lim :
        ∑ l, lam l * minSecondOrderInner (fun x ↦ f x l) xBar u +
          ∑ i, μ i * minSecondOrderInner (fun x ↦ g x i) xBar u ≤
        ∑ l, lam l * ⟪ξBar l, u⟫_ℝ +
          ∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u}, μ i.1 * ⟪ζBar i, u⟫_ℝ := by
      have hf_le : ∑ l, lam l * minSecondOrderInner (fun x ↦ f x l) xBar u ≤
          ∑ l, lam l * ⟪ξBar l, u⟫_ℝ :=
        Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
          (minSecondOrderInner_le_of_mem (hf l) (hξBar_mem l)) (hlam_pos l).le
      have hg_eq : ∑ i : Fin p, μ i * minSecondOrderInner (fun x ↦ g x i) xBar u =
          ∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u},
            μ i.1 * minSecondOrderInner (fun x ↦ g x i.1) xBar u := by
        rw [← Finset.sum_subset (Finset.subset_univ (dirActiveIndices g xBar u))
          (fun i _ hi ↦ by rw [hμ_supp i hi, zero_mul])]
        rw [← Finset.sum_coe_sort (dirActiveIndices g xBar u)
          (fun i ↦ μ i * minSecondOrderInner (fun x ↦ g x i) xBar u)]
      rw [hg_eq]
      have hg_le : ∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u},
            μ i.1 * minSecondOrderInner (fun x ↦ g x i.1) xBar u ≤
          ∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u}, μ i.1 * ⟪ζBar i, u⟫_ℝ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (minSecondOrderInner_le_of_mem (hg i.1) (hζBar_mem i)) (hμ_nn i.1)
      linarith
    let sSeq : ℕ → ℝ := fun k ↦ ‖u₂ k - u‖
    have hs_lim : Tendsto sSeq atTop (𝓝 0) := by
      simpa [sSeq, sub_self] using (hu₂_lim.sub (tendsto_const_nhds (x := u))).norm
    by_cases hs_zero : ∃ᶠ k in atTop, sSeq k = 0
    · obtain ⟨φ₃, hφ₃_mono, hφ₃_zero⟩ := extraction_of_frequently_atTop hs_zero
      have hu₂_eq : ∀ k, u₂ (φ₃ k) = u := fun k ↦ sub_eq_zero.1 (norm_eq_zero.1 (hφ₃_zero k))
      have hcomb_lim : Tendsto (fun k ↦
          ∑ l, lam l * ⟪ξF l (ψ (φ₃ k)), u⟫_ℝ +
          ∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u},
            μ i.1 * ⟪ζG i (ψ (φ₃ k)), u⟫_ℝ) atTop
          (𝓝 (∑ l, lam l * ⟪ξBar l, u⟫_ℝ +
            ∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u}, μ i.1 * ⟪ζBar i, u⟫_ℝ)) := by
        refine (tendsto_finset_sum_nhds Finset.univ fun l _ ↦ tendsto_const_nhds.mul
          (((hξ_lim l).comp hφ₃_mono.tendsto_atTop).inner (𝕜 := ℝ)
            (tendsto_const_nhds (x := u)))).add
          (tendsto_finset_sum_nhds Finset.univ fun i _ ↦ tendsto_const_nhds.mul
            (((hζ_lim i).comp hφ₃_mono.tendsto_atTop).inner (𝕜 := ℝ)
              (tendsto_const_nhds (x := u))))
      have hcomb_le : ∑ l, lam l * ⟪ξBar l, u⟫_ℝ +
          ∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u}, μ i.1 * ⟪ζBar i, u⟫_ℝ ≤ 0 := by
        refine le_of_tendsto hcomb_lim (Eventually.of_forall fun k ↦ ?_)
        let m₀ := ψ (φ₃ k)
        have hF_k : ∀ l, (1 / 2 : ℝ) * t₁ m₀ * ⟪ξF l m₀, u⟫_ℝ ≤ 0 := by
          intro l
          have h := hF_ineq l m₀
          change ⟪gradient (fun x ↦ f x l) (ptF l m₀), u₂ (φ₃ k) - u⟫_ℝ +
            (1 / 2 : ℝ) * t₁ m₀ * ⟪ξF l m₀, u⟫_ℝ ≤ 0 at h
          rw [hu₂_eq k, sub_self, inner_zero_right, zero_add] at h
          exact h
        have hG_k : ∀ i : {i : Fin p // i ∈ dirActiveIndices g xBar u},
            (1 / 2 : ℝ) * t₁ m₀ * ⟪ζG i m₀, u⟫_ℝ ≤ 0 := by
          intro i
          have h := hG_ineq i m₀
          change ⟪gradient (fun x ↦ g x i.1) (ptG i m₀), u₂ (φ₃ k) - u⟫_ℝ +
            (1 / 2 : ℝ) * t₁ m₀ * ⟪ζG i m₀, u⟫_ℝ ≤ 0 at h
          rw [hu₂_eq k, sub_self, inner_zero_right, zero_add] at h
          exact h
        have hsum_mul : (1 / 2 : ℝ) * t₁ m₀ *
            (∑ l, lam l * ⟪ξF l m₀, u⟫_ℝ +
              ∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u}, μ i.1 * ⟪ζG i m₀, u⟫_ℝ) ≤ 0 := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          refine add_nonpos (Finset.sum_nonpos fun l _ ↦ ?_) (Finset.sum_nonpos fun i _ ↦ ?_)
          · calc (1 / 2 : ℝ) * t₁ m₀ * (lam l * ⟪ξF l m₀, u⟫_ℝ)
                = lam l * ((1 / 2 : ℝ) * t₁ m₀ * ⟪ξF l m₀, u⟫_ℝ) := by ring
              _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hlam_pos l).le (hF_k l)
          · calc (1 / 2 : ℝ) * t₁ m₀ * (μ i.1 * ⟪ζG i m₀, u⟫_ℝ)
                = μ i.1 * ((1 / 2 : ℝ) * t₁ m₀ * ⟪ζG i m₀, u⟫_ℝ) := by ring
              _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hμ_nn i.1) (hG_k i)
        exact nonpos_of_mul_nonpos_right hsum_mul (by positivity [ht₁_pos m₀])
      linarith
    · rw [Filter.not_frequently] at hs_zero
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hs_zero
      have hs_pos : ∀ k, 0 < sSeq (k + M₀) := fun k ↦
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hM₀ (k + M₀) (Nat.le_add_left M₀ k)))
      let wSeq : ℕ → EuclideanSpace ℝ (Fin n) :=
        fun k ↦ (sSeq (k + M₀))⁻¹ • (u₂ (k + M₀) - u)
      have hw_sph : ∀ k, wSeq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        intro k
        dsimp [wSeq]
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 (hs_pos k).le), inv_mul_cancel₀ (hs_pos k).ne']
      obtain ⟨w, hw_mem_sph, φ₃, hφ₃_mono, hw_lim⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hw_sph
      have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw_mem_sph
      have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
      let α : ℕ → ℕ := fun k ↦ φ₃ k + M₀
      have hα_mono : StrictMono α := fun a b hab ↦ Nat.add_lt_add_right (hφ₃_mono hab) M₀
      let rSeq : ℕ → ℝ := fun k ↦ sSeq (α k) / (sSeq (α k) + t₂ (α k))
      have hr_mem : ∀ k, rSeq k ∈ Set.Icc (0 : ℝ) 1 := by
        intro k
        have hs : 0 < sSeq (α k) := hs_pos (φ₃ k)
        have ht : 0 < t₂ (α k) := ht₂_pos (α k)
        refine ⟨by positivity, ?_⟩
        rw [div_le_one (by positivity)]; linarith
      obtain ⟨r, hr_icc, φ₄, hφ₄_mono, hr_lim⟩ :=
        isCompact_Icc.tendsto_subseq hr_mem
      let β : ℕ → ℕ := α ∘ φ₄
      have hβ_mono : StrictMono β := hα_mono.comp hφ₄_mono
      have hu_diff_eq : ∀ k, u₂ (β k) - u = sSeq (β k) • wSeq (φ₃ (φ₄ k)) := fun k ↦ by
        dsimp [wSeq, β, α]
        rw [smul_smul, mul_inv_cancel₀ (hs_pos (φ₃ (φ₄ k))).ne', one_smul]
      by_cases hr1 : r = 1
      · subst hr1
        have hts_lim : Tendsto (fun k ↦ t₂ (β k) / sSeq (β k)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k ↦ (1 - rSeq (φ₄ k)) / rSeq (φ₄ k)) atTop
              (𝓝 ((1 - 1) / 1)) :=
            ((tendsto_const_nhds (x := (1 : ℝ))).sub hr_lim).div hr_lim one_ne_zero
          rw [sub_self, zero_div] at h1
          refine h1.congr fun k ↦ ?_
          have hs : 0 < sSeq (β k) := hs_pos (φ₃ (φ₄ k))
          have ht : 0 < t₂ (β k) := ht₂_pos (β k)
          dsimp [rSeq, β]
          have hsum_ne : sSeq (α (φ₄ k)) + t₂ (α (φ₄ k)) ≠ 0 := by
            change sSeq (β k) + t₂ (β k) ≠ 0; positivity
          field_simp [hs.ne', hsum_ne]
          ring
        have hfw_le : ∀ l : Fin m, ⟪gradient (fun x ↦ f x l) xBar, w⟫_ℝ ≤ 0 := by
          intro l
          have hlim : Tendsto (fun k ↦
              ⟪gradient (fun x ↦ f x l) (ptF l (ψ (β k))), wSeq (φ₃ (φ₄ k))⟫_ℝ +
              (1 / 2 : ℝ) * (t₂ (β k) / sSeq (β k)) * ⟪ξF l (ψ (β k)), u⟫_ℝ) atTop
              (𝓝 (⟪gradient (fun x ↦ f x l) xBar, w⟫_ℝ + 0)) := by
            have h1 := (((hf l).2.continuous.continuousAt.tendsto.comp
              ((hpt_lim (ptF l) (hptF_bd l)).comp (hψ_mono.comp hβ_mono).tendsto_atTop)).inner
                (𝕜 := ℝ) (hw_lim.comp hφ₄_mono.tendsto_atTop))
            have h2 := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hts_lim).mul
              (((hξ_lim l).comp hβ_mono.tendsto_atTop).inner (𝕜 := ℝ)
                (tendsto_const_nhds (x := u)))
            simpa only [Function.comp_apply, mul_zero, zero_mul] using h1.add h2
          rw [add_zero] at hlim
          refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
          have hs : 0 < sSeq (β k) := hs_pos (φ₃ (φ₄ k))
          have h := hF_ineq l (ψ (β k))
          change ⟪gradient (fun x ↦ f x l) (ptF l (ψ (β k))), u₂ (β k) - u⟫_ℝ +
            (1 / 2 : ℝ) * t₂ (β k) * ⟪ξF l (ψ (β k)), u⟫_ℝ ≤ 0 at h
          rw [hu_diff_eq k, inner_smul_right] at h
          have hmul : sSeq (β k) *
              (⟪gradient (fun x ↦ f x l) (ptF l (ψ (β k))), wSeq (φ₃ (φ₄ k))⟫_ℝ +
              (1 / 2 : ℝ) * (t₂ (β k) / sSeq (β k)) * ⟪ξF l (ψ (β k)), u⟫_ℝ) ≤ 0 := by
            calc sSeq (β k) * (⟪gradient (fun x ↦ f x l) (ptF l (ψ (β k))),
                    wSeq (φ₃ (φ₄ k))⟫_ℝ +
                  (1 / 2 : ℝ) * (t₂ (β k) / sSeq (β k)) * ⟪ξF l (ψ (β k)), u⟫_ℝ)
                = sSeq (β k) * ⟪gradient (fun x ↦ f x l) (ptF l (ψ (β k))),
                    wSeq (φ₃ (φ₄ k))⟫_ℝ +
                  (1 / 2 : ℝ) * t₂ (β k) * ⟪ξF l (ψ (β k)), u⟫_ℝ := by
                    rw [mul_add]; congr 1
                    field_simp [hs.ne']
              _ ≤ 0 := h
          exact nonpos_of_mul_nonpos_right hmul hs
        have hgw_le : ∀ i ∈ dirActiveIndices g xBar u,
            ⟪gradient (fun x ↦ g x i) xBar, w⟫_ℝ ≤ 0 := by
          intro i hi
          let idx : {j : Fin p // j ∈ dirActiveIndices g xBar u} := ⟨i, hi⟩
          have hlim : Tendsto (fun k ↦
              ⟪gradient (fun x ↦ g x i) (ptG idx (ψ (β k))), wSeq (φ₃ (φ₄ k))⟫_ℝ +
              (1 / 2 : ℝ) * (t₂ (β k) / sSeq (β k)) * ⟪ζG idx (ψ (β k)), u⟫_ℝ) atTop
              (𝓝 (⟪gradient (fun x ↦ g x i) xBar, w⟫_ℝ + 0)) := by
            have h1 := (((hg i).2.continuous.continuousAt.tendsto.comp
              ((hpt_lim (ptG idx) (hptG_bd idx)).comp (hψ_mono.comp hβ_mono).tendsto_atTop)).inner
                (𝕜 := ℝ) (hw_lim.comp hφ₄_mono.tendsto_atTop))
            have h2 := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hts_lim).mul
              (((hζ_lim idx).comp hβ_mono.tendsto_atTop).inner (𝕜 := ℝ)
                (tendsto_const_nhds (x := u)))
            simpa only [Function.comp_apply, mul_zero, zero_mul] using h1.add h2
          rw [add_zero] at hlim
          refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
          have hs : 0 < sSeq (β k) := hs_pos (φ₃ (φ₄ k))
          have h := hG_ineq idx (ψ (β k))
          change ⟪gradient (fun x ↦ g x i) (ptG idx (ψ (β k))), u₂ (β k) - u⟫_ℝ +
            (1 / 2 : ℝ) * t₂ (β k) * ⟪ζG idx (ψ (β k)), u⟫_ℝ ≤ 0 at h
          rw [hu_diff_eq k, inner_smul_right] at h
          have hmul : sSeq (β k) *
              (⟪gradient (fun x ↦ g x i) (ptG idx (ψ (β k))), wSeq (φ₃ (φ₄ k))⟫_ℝ +
              (1 / 2 : ℝ) * (t₂ (β k) / sSeq (β k)) * ⟪ζG idx (ψ (β k)), u⟫_ℝ) ≤ 0 := by
            calc sSeq (β k) * (⟪gradient (fun x ↦ g x i) (ptG idx (ψ (β k))),
                    wSeq (φ₃ (φ₄ k))⟫_ℝ +
                  (1 / 2 : ℝ) * (t₂ (β k) / sSeq (β k)) * ⟪ζG idx (ψ (β k)), u⟫_ℝ)
                = sSeq (β k) * ⟪gradient (fun x ↦ g x i) (ptG idx (ψ (β k))),
                    wSeq (φ₃ (φ₄ k))⟫_ℝ +
                  (1 / 2 : ℝ) * t₂ (β k) * ⟪ζG idx (ψ (β k)), u⟫_ℝ := by
                    rw [mul_add]; congr 1
                    field_simp [hs.ne']
              _ ≤ 0 := h
          exact nonpos_of_mul_nonpos_right hmul hs
        have hw_orth : ⟪u, w⟫_ℝ = 0 := by
          have hw_tan :
              w ∈ posTangentConeAt (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) u := by
            rw [mem_posTangentConeAt_iff_seq]
            refine ⟨fun k ↦ sSeq (β k), fun k ↦ wSeq (φ₃ (φ₄ k)),
              fun k ↦ hs_pos (φ₃ (φ₄ k)), hs_lim.comp hβ_mono.tendsto_atTop,
              hw_lim.comp hφ₄_mono.tendsto_atTop, fun k ↦ ?_⟩
            have heq : u + sSeq (β k) • wSeq (φ₃ (φ₄ k)) = u₂ (β k) := by
              rw [← hu_diff_eq k, add_sub_cancel]
            rw [heq]
            exact hu₂_sph (β k)
          rw [posTangentConeAt_sphere_eq_orthogonal hu_norm] at hw_tan
          exact hw_tan
        have hw_pos := hcrit_pos w ⟨⟨hgw_le, hw_orth⟩, hw_ne⟩
        have hsum_nonpos : ∑ l, lam l * ⟪gradient (fun x ↦ f x l) xBar, w⟫_ℝ ≤ 0 :=
          Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_pos l).le (hfw_le l)
        linarith
      · have hr_lt1 : r < 1 := lt_of_le_of_ne hr_icc.2 hr1
        have h1r_ne : 1 - r ≠ 0 := by linarith
        let ρ : ℝ := r / (1 - r)
        have hst_lim : Tendsto (fun k ↦ sSeq (β k) / t₂ (β k)) atTop (𝓝 ρ) := by
          have h1 : Tendsto (fun k ↦ rSeq (φ₄ k) / (1 - rSeq (φ₄ k))) atTop (𝓝 (r / (1 - r))) :=
            hr_lim.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hr_lim) h1r_ne
          refine h1.congr fun k ↦ ?_
          have hs : 0 < sSeq (β k) := hs_pos (φ₃ (φ₄ k))
          have ht : 0 < t₂ (β k) := ht₂_pos (β k)
          dsimp [rSeq, β]
          have hsum_ne : sSeq (α (φ₄ k)) + t₂ (α (φ₄ k)) ≠ 0 := by
            change sSeq (β k) + t₂ (β k) ≠ 0; positivity
          field_simp [ht.ne', hsum_ne]
          ring
        have hcomb_lim : Tendsto (fun k ↦
            (∑ l, lam l * (2 * (sSeq (β k) / t₂ (β k)) *
              ⟪gradient (fun x ↦ f x l) (ptF l (ψ (β k))), wSeq (φ₃ (φ₄ k))⟫_ℝ +
              ⟪ξF l (ψ (β k)), u⟫_ℝ)) +
            (∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u},
              μ i.1 * (2 * (sSeq (β k) / t₂ (β k)) *
                ⟪gradient (fun x ↦ g x i.1) (ptG i (ψ (β k))), wSeq (φ₃ (φ₄ k))⟫_ℝ +
                ⟪ζG i (ψ (β k)), u⟫_ℝ))) atTop
            (𝓝 ((∑ l, lam l * (2 * ρ * ⟪gradient (fun x ↦ f x l) xBar, w⟫_ℝ + ⟪ξBar l, u⟫_ℝ)) +
              (∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u},
                μ i.1 * (2 * ρ * ⟪gradient (fun x ↦ g x i.1) xBar, w⟫_ℝ + ⟪ζBar i, u⟫_ℝ)))) := by
          refine (tendsto_finset_sum_nhds Finset.univ fun l _ ↦ tendsto_const_nhds.mul ?_).add
            (tendsto_finset_sum_nhds Finset.univ fun i _ ↦ tendsto_const_nhds.mul ?_)
          · exact (((tendsto_const_nhds (x := (2 : ℝ))).mul hst_lim).mul
              (((hf l).2.continuous.continuousAt.tendsto.comp
                ((hpt_lim (ptF l) (hptF_bd l)).comp (hψ_mono.comp hβ_mono).tendsto_atTop)).inner
                  (𝕜 := ℝ) (hw_lim.comp hφ₄_mono.tendsto_atTop))).add
              (((hξ_lim l).comp hβ_mono.tendsto_atTop).inner (𝕜 := ℝ)
                (tendsto_const_nhds (x := u)))
          · exact (((tendsto_const_nhds (x := (2 : ℝ))).mul hst_lim).mul
              (((hg i.1).2.continuous.continuousAt.tendsto.comp
                ((hpt_lim (ptG i) (hptG_bd i)).comp (hψ_mono.comp hβ_mono).tendsto_atTop)).inner
                  (𝕜 := ℝ) (hw_lim.comp hφ₄_mono.tendsto_atTop))).add
              (((hζ_lim i).comp hβ_mono.tendsto_atTop).inner (𝕜 := ℝ)
                (tendsto_const_nhds (x := u)))
        have hcomb_le :
            (∑ l, lam l * (2 * ρ * ⟪gradient (fun x ↦ f x l) xBar, w⟫_ℝ + ⟪ξBar l, u⟫_ℝ)) +
            (∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u},
              μ i.1 * (2 * ρ * ⟪gradient (fun x ↦ g x i.1) xBar, w⟫_ℝ + ⟪ζBar i, u⟫_ℝ)) ≤ 0 := by
          refine le_of_tendsto hcomb_lim (Eventually.of_forall fun k ↦ ?_)
          have ht : 0 < t₂ (β k) := ht₂_pos (β k)
          have hmul : (1 / 2 : ℝ) * t₂ (β k) *
              ((∑ l, lam l * (2 * (sSeq (β k) / t₂ (β k)) *
                ⟪gradient (fun x ↦ f x l) (ptF l (ψ (β k))), wSeq (φ₃ (φ₄ k))⟫_ℝ +
                ⟪ξF l (ψ (β k)), u⟫_ℝ)) +
              (∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u},
                μ i.1 * (2 * (sSeq (β k) / t₂ (β k)) *
                  ⟪gradient (fun x ↦ g x i.1) (ptG i (ψ (β k))), wSeq (φ₃ (φ₄ k))⟫_ℝ +
                  ⟪ζG i (ψ (β k)), u⟫_ℝ))) ≤ 0 := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            refine add_nonpos (Finset.sum_nonpos fun l _ ↦ ?_) (Finset.sum_nonpos fun i _ ↦ ?_)
            · have hF := hF_ineq l (ψ (β k))
              change ⟪gradient (fun x ↦ f x l) (ptF l (ψ (β k))), u₂ (β k) - u⟫_ℝ +
                (1 / 2 : ℝ) * t₂ (β k) * ⟪ξF l (ψ (β k)), u⟫_ℝ ≤ 0 at hF
              rw [hu_diff_eq k, inner_smul_right] at hF
              have hid : (1 / 2 : ℝ) * t₂ (β k) *
                  (lam l * (2 * (sSeq (β k) / t₂ (β k)) *
                    ⟪gradient (fun x ↦ f x l) (ptF l (ψ (β k))), wSeq (φ₃ (φ₄ k))⟫_ℝ +
                    ⟪ξF l (ψ (β k)), u⟫_ℝ)) =
                  lam l * (sSeq (β k) *
                    ⟪gradient (fun x ↦ f x l) (ptF l (ψ (β k))), wSeq (φ₃ (φ₄ k))⟫_ℝ +
                    (1 / 2 : ℝ) * t₂ (β k) * ⟪ξF l (ψ (β k)), u⟫_ℝ) := by
                field_simp [ht.ne']
              rw [hid]
              exact mul_nonpos_of_nonneg_of_nonpos (hlam_pos l).le hF
            · have hG := hG_ineq i (ψ (β k))
              change ⟪gradient (fun x ↦ g x i.1) (ptG i (ψ (β k))), u₂ (β k) - u⟫_ℝ +
                (1 / 2 : ℝ) * t₂ (β k) * ⟪ζG i (ψ (β k)), u⟫_ℝ ≤ 0 at hG
              rw [hu_diff_eq k, inner_smul_right] at hG
              have hid : (1 / 2 : ℝ) * t₂ (β k) *
                  (μ i.1 * (2 * (sSeq (β k) / t₂ (β k)) *
                    ⟪gradient (fun x ↦ g x i.1) (ptG i (ψ (β k))), wSeq (φ₃ (φ₄ k))⟫_ℝ +
                    ⟪ζG i (ψ (β k)), u⟫_ℝ)) =
                  μ i.1 * (sSeq (β k) *
                    ⟪gradient (fun x ↦ g x i.1) (ptG i (ψ (β k))), wSeq (φ₃ (φ₄ k))⟫_ℝ +
                    (1 / 2 : ℝ) * t₂ (β k) * ⟪ζG i (ψ (β k)), u⟫_ℝ) := by
                field_simp [ht.ne']
              rw [hid]
              exact mul_nonpos_of_nonneg_of_nonpos (hμ_nn i.1) hG
          exact nonpos_of_mul_nonpos_right hmul (by positivity)
        have hstat_w :
            (∑ l, lam l * ⟪gradient (fun x ↦ f x l) xBar, w⟫_ℝ) +
            (∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u},
              μ i.1 * ⟪gradient (fun x ↦ g x i.1) xBar, w⟫_ℝ) = 0 := by
          have h0 : ⟪∑ l, lam l • gradient (fun x ↦ f x l) xBar +
              ∑ i, μ i • gradient (fun x ↦ g x i) xBar, w⟫_ℝ = 0 := by
            rw [hstat, inner_zero_left]
          simp only [inner_add_left, sum_inner, real_inner_smul_left] at h0
          have hg_eq : ∑ i : Fin p, μ i * ⟪gradient (fun x ↦ g x i) xBar, w⟫_ℝ =
              ∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u},
                μ i.1 * ⟪gradient (fun x ↦ g x i.1) xBar, w⟫_ℝ := by
            rw [← Finset.sum_subset (Finset.subset_univ (dirActiveIndices g xBar u))
              (fun i _ hi ↦ by rw [hμ_supp i hi, zero_mul])]
            rw [← Finset.sum_coe_sort (dirActiveIndices g xBar u)
              (fun i ↦ μ i * ⟪gradient (fun x ↦ g x i) xBar, w⟫_ℝ)]
          rwa [← hg_eq]
        have hf_split :
            ∑ l, lam l * (2 * ρ * ⟪gradient (fun x ↦ f x l) xBar, w⟫_ℝ + ⟪ξBar l, u⟫_ℝ) =
            2 * ρ * (∑ l, lam l * ⟪gradient (fun x ↦ f x l) xBar, w⟫_ℝ) +
              (∑ l, lam l * ⟪ξBar l, u⟫_ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
        have hg_split :
            ∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u},
              μ i.1 * (2 * ρ * ⟪gradient (fun x ↦ g x i.1) xBar, w⟫_ℝ + ⟪ζBar i, u⟫_ℝ) =
            2 * ρ * (∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u},
              μ i.1 * ⟪gradient (fun x ↦ g x i.1) xBar, w⟫_ℝ) +
              (∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u}, μ i.1 * ⟪ζBar i, u⟫_ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
        rw [hf_split, hg_split] at hcomb_le
        have hlin_comb :
            2 * ρ * ((∑ l, lam l * ⟪gradient (fun x ↦ f x l) xBar, w⟫_ℝ) +
              (∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u},
                μ i.1 * ⟪gradient (fun x ↦ g x i.1) xBar, w⟫_ℝ)) +
            (∑ l, lam l * ⟪ξBar l, u⟫_ℝ +
              ∑ i : {i : Fin p // i ∈ dirActiveIndices g xBar u}, μ i.1 * ⟪ζBar i, u⟫_ℝ) ≤ 0 := by
          linarith
        rw [hstat_w, mul_zero, zero_add] at hlin_comb
        linarith

end Papers.arxiv_2503_00927
