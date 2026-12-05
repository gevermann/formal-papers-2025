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

public import Papers.arxiv_2511_11901.TheoremC

/-!
# Central-Symmetry Non-Vacuity Witnesses for Theorem C

Explicit non-degenerate central-symmetry witnesses in $\mathbb{R}^2$ (`HasInballSymmetries`,
`IsInballTouchCentral`, `¬ IsLambdaLens 1 K`, strict $V_1, V_2$) and $\mathbb{R}^3$
(`IsInballTouchCentral`, `¬ IsLambdaLens 1 K`, strict $V_2$) for K. Drach and K. Tatarko,
*A solution to Bezdek's conjecture* (`arXiv:2511.11901`) under standard Lean axioms.

## Main declarations

- `symmetricCross_finTwo_central_witness`
- `symmetricOctahedron_finThree_central_witness`
-/
public section
noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_11901

section Witnesses

/-- **$\mathbb{R}^2$ central-symmetry non-vacuity witness**: the $4$-ball square $1$-convex body
$K = \bigcap_{q \in \{\pm e_0, \pm e_1\}} B(-q / 2, 1)$ satisfies `IsLambdaPolytope 1 K`,
`HasInballSymmetries K`, `IsInballTouchCentral K`, `inradius K = 1 / 2`, `¬ IsLambdaLens 1 K`,
and strict Theorem C inequalities $V_1(K) < V_1(L)$ and $V_2(K) < V_2(L)$. -/
theorem symmetricCross_finTwo_central_witness :
    ∃ K L : ConvexBody (EuclideanSpace ℝ (Fin 2)),
      IsLambdaPolytope 1 K ∧ IsLambdaLens 1 L ∧ inradius K = inradius L ∧
        HasInballSymmetries K ∧ IsInballTouchCentral K ∧ ¬ IsLambdaLens 1 K ∧
        K.intrinsicVolume 1 < L.intrinsicVolume 1 ∧
        K.intrinsicVolume 2 < L.intrinsicVolume 2 := by
  classical
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  let T : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := {e₀, -e₀, e₁, -e₁}
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := ⋂ q ∈ T, Metric.closedBall (-(1 / 2 : ℝ) • q.1) 1
      convex' := convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_closedBall _ _
      isCompact' := (isCompact_closedBall _ 1).of_isClosed_subset
        (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ Metric.isClosed_closedBall)
        (Set.iInter₂_subset e₀ (by simp [T]))
      nonempty' := ⟨0, by
        simp only [Set.mem_iInter, Metric.mem_closedBall, dist_zero_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        intro q _; rw [norm_eq_of_mem_sphere q, mul_one]; norm_num⟩ }
  have hballK : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆ (K : Set _) := by
    intro x hx; simp only [K, ConvexBody.coe_mk, Set.mem_iInter, Metric.mem_closedBall,
      dist_eq_norm, neg_smul, sub_neg_eq_add]; intro q _
    have hx' : ‖x‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hq' : ‖(1 / 2 : ℝ) • q.1‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_eq_of_mem_sphere q, mul_one]
    exact (norm_add_le x _).trans (by linarith)
  have hK_int : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := ⟨0, interior_mono
    hballK (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 (by norm_num)))⟩
  have hK_body : IsLambdaConvexBody 1 K := isLambdaConvexBody_of_eq_sInter_closedBalls zero_lt_one
    hK_int (ℱ := (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      Metric.closedBall (-(1 / 2 : ℝ) • q.1) (1 / 1)) '' (T : Set _))
    (fun _ ⟨q, _, hB⟩ ↦ ⟨-(1 / 2 : ℝ) • q.1, hB.symm⟩) (by ext x; simp [K])
  have hK_poly : IsLambdaPolytope 1 K :=
    ⟨hK_body, T.image (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      -(1 / 2 : ℝ) • q.1), ⟨_, Finset.mem_image_of_mem _ (Finset.mem_insert_self e₀ _)⟩,
      by ext x; simp [K]⟩
  have hinrK : inradius K = 1 / 2 := by
    rw [inradius_def]
    refine le_antisymm ?_ (SpaceForm.le_inradius_of_closedBall_subset (by norm_num) hballK
      (SpaceForm.bddAbove_inradius_set_of_ne_univ K.isCompact.isBounded
        (z₀ := (2 : ℝ) • e₀.1) fun hmem ↦ by
          have h0 := (Set.mem_iInter₂.mp hmem) e₀ (by simp [T])
          rw [Metric.mem_closedBall, dist_eq_norm, neg_smul, sub_neg_eq_add, ← add_smul, norm_smul,
            norm_eq_of_mem_sphere e₀, mul_one, Real.norm_of_nonneg (by norm_num)] at h0
          norm_num at h0))
    rw [SpaceForm.inradius_def]
    refine csSup_le ⟨0, le_rfl, 0, fun x hx ↦ hballK
      (Metric.closedBall_subset_closedBall (by norm_num) hx)⟩ fun r ⟨hr0, x, hxs⟩ ↦ ?_
    have hdot (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hq : q ∈ T) :
        ⟪x, q.1⟫ + r ≤ 1 / 2 := by
      have hm := (Set.mem_iInter₂.mp (hxs (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr0, norm_eq_of_mem_sphere q, mul_one] :
        x + r • q.1 ∈ Metric.closedBall x r))) q hq
      rw [Metric.mem_closedBall, dist_eq_norm, neg_smul, sub_neg_eq_add,
        show x + r • q.1 + (1 / 2 : ℝ) • q.1 = x + (r + 1 / 2) • q.1 by module] at hm
      have hcs := real_inner_le_norm (x + (r + 1 / 2) • q.1) q.1
      rw [norm_eq_of_mem_sphere q, mul_one, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q, one_pow, mul_one] at hcs; linarith
    have h1 := hdot e₀ (by simp [T])
    have h2 := hdot (-e₀) (by simp [T])
    rw [coe_neg_sphere, inner_neg_right] at h2; linarith
  have hcent : inballCenter K = 0 :=
    (inballCenter_eq_iff (by decide) zero_lt_one hK_body).mpr (hinrK.symm ▸ hballK)
  have hK_eq_T : (K : Set _) = ⋂ q ∈ T, Metric.closedBall (-(1 - (1 / 2 : ℝ)) • q.1) 1 := by
    ext x; simp [K]; norm_num
  have htouch :=
    (inballTouchSet_iInter_tangentBalls (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      hcent hinrK hK_eq_T).1
  let rot90 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ({ toFun := fun x ↦ WithLp.toLp 2 ![-(x 1), x 0]
       map_add' := fun x y ↦ by
         apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [add_comm]
       map_smul' := fun c x ↦ by
         apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
       invFun := fun y ↦ WithLp.toLp 2 ![y 1, -(y 0)]
       left_inv := fun x ↦ by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
       right_inv := fun y ↦ by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp } :
       EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).isometryOfInner fun x y ↦ by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp; ring
  have hdet : LinearMap.det rot90.toLinearIsometry.toLinearMap = 1 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have hM (i j : Fin 2) :
        LinearMap.toMatrix b b rot90.toLinearIsometry.toLinearMap i j =
          (rot90 (EuclideanSpace.single j 1)) i := by
      simp [b, LinearMap.toMatrix_apply]
    rw [hM 0 0, hM 1 1, hM 0 1, hM 1 0]; simp [rot90, EuclideanSpace.single]
  have hrot_e0 : rot90 e₀.1 = e₁.1 := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [rot90, e₀, e₁]
  have hrot_e1 : rot90 e₁.1 = (-e₀ : Metric.sphere _ 1).1 := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [rot90, e₀, e₁]
  have hrot_T (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hq : q ∈ T) :
      ∃ q' ∈ T, rot90 q.1 = q'.1 := by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨e₁, by simp [T], hrot_e0⟩
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨-e₁, by simp [T], by rw [coe_neg_sphere, map_neg, hrot_e0]; rfl⟩
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · exact ⟨-e₀, by simp [T], hrot_e1⟩
        · rw [Finset.mem_singleton.mp hq]
          exact ⟨e₀, by simp [T], by rw [coe_neg_sphere, map_neg, hrot_e1, coe_neg_sphere, neg_neg]⟩
  have hrot_mem : rot90 ∈ inballRotationSubgroup K := by
    rw [mem_inballRotationSubgroup, hcent, htouch]; refine ⟨hdet, ?_⟩
    ext x; simp only [sub_zero, zero_add, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨q', hq', hqq'⟩ := hrot_T q hq
      exact ⟨q', hq', by rw [map_smul, hqq']⟩
    · rintro ⟨q', hq', rfl⟩
      have hev : ∃ q ∈ T, rot90 q.1 = q'.1 := by
        rcases Finset.mem_insert.mp hq' with h0 | hq'
        · exact ⟨-e₁, by simp [T], by rw [h0, coe_neg_sphere, map_neg, hrot_e1, coe_neg_sphere,
            neg_neg]⟩
        · rcases Finset.mem_insert.mp hq' with h1 | hq'
          · exact ⟨e₁, by simp [T], by rw [h1, hrot_e1]⟩
          · rcases Finset.mem_insert.mp hq' with h2 | hq'
            · exact ⟨e₀, by simp [T], by rw [h2, hrot_e0]⟩
            · exact ⟨-e₀, by simp [T], by
                rw [Finset.mem_singleton.mp hq', coe_neg_sphere, map_neg, hrot_e0]; rfl⟩
      obtain ⟨q, hq, hqq'⟩ := hev
      exact ⟨(1 / 2 : ℝ) • q.1, ⟨q, hq, rfl⟩, by rw [map_smul, hqq']⟩
  have hrot_ne : rot90 ≠ 1 := fun h1 ↦ by
    have h01 : e₀.1 = e₁.1 := by
      have h := hrot_e0; rwa [h1, LinearIsometryEquiv.coe_one, id_eq] at h
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h01
    simp [e₀, e₁] at hc
  have hhas : HasInballSymmetries K := by
    rw [hasInballSymmetries_iff, hcent, htouch]
    refine ⟨fun hbot ↦ hrot_ne (Subgroup.mem_bot.mp (hbot ▸ hrot_mem)), ?_⟩
    rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
    let step : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℕ := fun q ↦
      if q = e₀ then 0 else if q = e₁ then 1 else if q = -e₀ then 2 else 3
    have hstep_pow (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hq : q ∈ T) :
        (rot90 ^ step q) e₀.1 = q.1 := by
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simp [step]
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · have hne0 : (-e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ e₀ := fun h ↦ by
            have h0 := congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ v.1 0) h
            simp [e₀] at h0; norm_num at h0
          have hne1 : (-e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ e₁ := fun h ↦ by
            have h0 := congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ v.1 0) h
            simp [e₀, e₁] at h0
          simp [step, hne0, hne1, pow_succ, hrot_e0, hrot_e1]
        · rcases Finset.mem_insert.mp hq with rfl | hq
          · have hne0 : e₁ ≠ e₀ := fun h ↦ by
              have h0 := congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ v.1 0) h
              simp [e₀, e₁] at h0
            simp [step, hne0, hrot_e0]
          · rw [Finset.mem_singleton.mp hq]
            have hne0 : (-e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ e₀ := fun h ↦ by
              have h0 := congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ v.1 0) h
              simp [e₀, e₁] at h0
            have hne1 : (-e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ e₁ := fun h ↦ by
              have h1 := congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ v.1 1) h
              simp [e₁] at h1; norm_num at h1
            have hne2 : (-e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ -e₀ := fun h ↦ by
              have h0 := congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ v.1 0) h
              simp [e₀, e₁] at h0
            simp only [step, ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
            rw [pow_succ', pow_succ', pow_succ', pow_zero, LinearIsometryEquiv.coe_mul,
              LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul,
              LinearIsometryEquiv.coe_one]
            simp [hrot_e0, hrot_e1, coe_neg_sphere]
    let m : ℕ := (step q₂ + 4 - step q₁) % 4
    have hpow4 : (rot90 ^ 4) e₀.1 = e₀.1 := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ', LinearIsometryEquiv.coe_mul,
        Function.comp_apply]
      have h3 := hstep_pow (-e₁) (by simp [T])
      have hs3 : step (-e₁) = 3 := by
        have hne0 : (-e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ e₀ := fun h ↦ by
          have h0 := congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ v.1 0) h
          simp [e₀, e₁] at h0
        have hne1 : (-e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ e₁ := fun h ↦ by
          have h1 := congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ v.1 1) h
          simp [e₁] at h1; norm_num at h1
        have hne2 : (-e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ -e₀ := fun h ↦ by
          have h0 := congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ v.1 0) h
          simp [e₀, e₁] at h0
        simp [step, hne0, hne1, hne2]
      rw [← hs3, h3, coe_neg_sphere, map_neg, hrot_e1, coe_neg_sphere, neg_neg]
    have hrot_pow4 : rot90 ^ 4 = 1 := by
      apply LinearIsometryEquiv.ext; intro x
      have h4_e0 : (rot90 ^ 4) e₀.1 = e₀.1 := hpow4
      have h4_e1 : (rot90 ^ 4) e₁.1 = e₁.1 := by
        rw [← hrot_e0, show rot90 e₀.1 = (rot90 ^ 1) e₀.1 by simp,
          ← Function.comp_apply (f := ⇑(rot90 ^ 4)) (g := ⇑(rot90 ^ 1)),
          ← LinearIsometryEquiv.coe_mul, ← pow_add, show 4 + 1 = 1 + 4 by ring,
          pow_add, LinearIsometryEquiv.coe_mul, Function.comp_apply, h4_e0, pow_one, hrot_e0]
      have hx_dec : x = x 0 • e₀.1 + x 1 • e₁.1 := by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [e₀, e₁]
      rw [hx_dec, map_add, map_smul, map_smul, h4_e0, h4_e1]; simp [LinearIsometryEquiv.coe_one]
    refine ⟨rot90 ^ m, (inballRotationSubgroup K).pow_mem hrot_mem m, ?_⟩
    rw [sub_zero, zero_add, map_smul]
    congr 1
    rw [← hstep_pow q₁ hq₁, ← hstep_pow q₂ hq₂,
      ← Function.comp_apply (f := ⇑(rot90 ^ m)) (g := ⇑(rot90 ^ step q₁)),
      ← LinearIsometryEquiv.coe_mul, ← pow_add]
    have hk_mod : m + step q₁ = 4 * ((m + step q₁) / 4) + step q₂ := by
      have hlt : step q₁ < 4 := by
        dsimp only [step]; split_ifs <;> decide
      have heq_mod : (m + step q₁) % 4 = step q₂ % 4 := by
        dsimp only [m]; rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right]
      have hlt2 : step q₂ < 4 := by
        dsimp only [step]; split_ifs <;> decide
      rw [Nat.mod_eq_of_lt hlt2] at heq_mod
      have hd := Nat.div_add_mod (m + step q₁) 4
      linarith
    rw [hk_mod, pow_add, pow_mul, hrot_pow4, one_pow, one_mul]
  have hc : IsInballTouchCentral K := by
    rw [isInballTouchCentral_iff, hcent, htouch]
    rintro _ ⟨q, hq, rfl⟩
    have hneg_mem : -q ∈ T := by
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simp [T]
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · simp [T]
        · rcases Finset.mem_insert.mp hq with rfl | hq
          · simp [T]
          · rw [Finset.mem_singleton.mp hq]; simp [T]
    refine ⟨-q, hneg_mem, ?_⟩
    dsimp only
    rw [two_smul, zero_add, zero_sub, coe_neg_sphere, smul_neg]
  have hnot_lens : ¬ IsLambdaLens 1 K := fun hlens ↦ by
    obtain ⟨hrK0, hrK1, o, e, hK_lens⟩ :=
      exists_lensBody_of_isLambdaLens (by decide) zero_lt_one hlens
    have ho : o = 0 := by
      obtain ⟨_, _, huniq⟩ := existsUnique_inscribed_ball_of_isLambdaConvexBody (by decide)
        zero_lt_one hK_body
      have hsub_o : Metric.closedBall o (inradius K) ⊆ (K : Set _) :=
        (closedBall_subset_lensBody zero_lt_one hrK0 hrK1 o e).trans
          (SetLike.coe_subset_coe.mpr hK_lens.symm.le)
      exact (huniq o hsub_o).trans (huniq 0 (hinrK ▸ hballK)).symm
    have hK_eq0 : K = lensBody 1 0 e (1 / 2) zero_lt_one (by norm_num) (by norm_num) := by
      rw [hK_lens]; apply SetLike.coe_injective; simp [coe_lensBody, ho, hinrK]
    have htouch_L := inballTouchSet_lensBody_of_lt (by decide) zero_lt_one (by norm_num)
      (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1 / 1) 0 e
    rw [← hK_eq0, htouch] at htouch_L
    have he₁_mem : (1 / 2 : ℝ) • e₁.1 ∈ ({0 + (1 / 2 : ℝ) • e.1, 0 - (1 / 2 : ℝ) • e.1} : Set _) :=
      htouch_L ▸ ⟨e₁, by simp [T], rfl⟩
    have he₀_mem : (1 / 2 : ℝ) • e₀.1 ∈ ({0 + (1 / 2 : ℝ) • e.1, 0 - (1 / 2 : ℝ) • e.1} : Set _) :=
      htouch_L ▸ ⟨e₀, by simp [T], rfl⟩
    simp only [zero_add, zero_sub, Set.mem_insert_iff, Set.mem_singleton_iff] at he₁_mem he₀_mem
    have hhalf_ne : (1 / 2 : ℝ) ≠ 0 := by norm_num
    have he1_eq : e₁.1 = e.1 ∨ e₁.1 = -e.1 := he₁_mem.elim
      (fun h ↦ Or.inl (smul_right_injective (EuclideanSpace ℝ (Fin 2)) hhalf_ne h))
      (fun h ↦ Or.inr (smul_right_injective (EuclideanSpace ℝ (Fin 2)) hhalf_ne
        (h.trans (smul_neg (1 / 2 : ℝ) e.1).symm)))
    have he0_eq : e₀.1 = e.1 ∨ e₀.1 = -e.1 := he₀_mem.elim
      (fun h ↦ Or.inl (smul_right_injective (EuclideanSpace ℝ (Fin 2)) hhalf_ne h))
      (fun h ↦ Or.inr (smul_right_injective (EuclideanSpace ℝ (Fin 2)) hhalf_ne
        (h.trans (smul_neg (1 / 2 : ℝ) e.1).symm)))
    rcases he0_eq with h0 | h0 <;> rcases he1_eq with h1 | h1
    · have h01 : e₀.1 0 = e₁.1 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (h0.trans h1.symm)
      simp [e₀, e₁] at h01
    · have h01 : e₀.1 0 = (-e₁.1) 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
        (by rw [h0, h1, neg_neg])
      simp [e₀, e₁] at h01
    · have h01 : (-e₀.1) 0 = e₁.1 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
        (by rw [h0, h1, neg_neg])
      simp [e₀, e₁] at h01
    · have h01 : e₀.1 0 = e₁.1 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (h0.trans h1.symm)
      simp [e₀, e₁] at h01
  let L := lensBody 1 0 e₀ (1 / 2) zero_lt_one (by norm_num) (by norm_num)
  have hL_lens : IsLambdaLens 1 L :=
    isLambdaLens_lensBody zero_lt_one (by norm_num) (by norm_num) 0 e₀
  have hinrL : inradius L = 1 / 2 :=
    inradius_lensBody (by decide) zero_lt_one (by norm_num) (by norm_num) 0 e₀
  obtain ⟨h1_le, h1_iff⟩ := reverse_inradius_intrinsicVolume_sym (by decide) (j := 1) le_rfl
    (by decide) zero_lt_one hK_body hL_lens (hinrK.trans hinrL.symm) hc
  obtain ⟨h2_le, h2_iff⟩ := reverse_inradius_intrinsicVolume_sym (by decide) (j := 2) (by decide)
    le_rfl zero_lt_one hK_body hL_lens (hinrK.trans hinrL.symm) hc
  exact ⟨K, L, hK_poly, hL_lens, hinrK.trans hinrL.symm, hhas, hc, hnot_lens,
    lt_of_le_of_ne h1_le fun h ↦ hnot_lens (h1_iff.mp h),
    lt_of_le_of_ne h2_le fun h ↦ hnot_lens (h2_iff.mp h)⟩

/-- **$\mathbb{R}^3$ central-symmetry non-vacuity witness** (`j = 2`, distinct from $V_1, V_3$):
the $6$-ball octahedral $1$-convex body $K = \bigcap_{i=0}^2 \bigcap_{\pm} B(\mp e_i / 2, 1)$
satisfies `IsLambdaPolytope 1 K`, `IsInballTouchCentral K`, `inradius K = 1 / 2`,
`¬ IsLambdaLens 1 K`, and strict inequality $V_2(K) < V_2(L)$. -/
theorem symmetricOctahedron_finThree_central_witness :
    ∃ K L : ConvexBody (EuclideanSpace ℝ (Fin 3)),
      IsLambdaPolytope 1 K ∧ IsLambdaLens 1 L ∧ inradius K = inradius L ∧
        IsInballTouchCentral K ∧ ¬ IsLambdaLens 1 K ∧
        K.intrinsicVolume 2 < L.intrinsicVolume 2 := by
  classical
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  let e₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 2 1, by simp⟩
  let T : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    {e₀, -e₀, e₁, -e₁, e₂, -e₂}
  let K : ConvexBody (EuclideanSpace ℝ (Fin 3)) :=
    { carrier := ⋂ q ∈ T, Metric.closedBall (-(1 / 2 : ℝ) • q.1) 1
      convex' := convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_closedBall _ _
      isCompact' := (isCompact_closedBall _ 1).of_isClosed_subset
        (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ Metric.isClosed_closedBall)
        (Set.iInter₂_subset e₀ (by simp [T]))
      nonempty' := ⟨0, by
        simp only [Set.mem_iInter, Metric.mem_closedBall, dist_zero_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        intro q _; rw [norm_eq_of_mem_sphere q, mul_one]; norm_num⟩ }
  have hballK : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) ⊆ (K : Set _) := by
    intro x hx; simp only [K, ConvexBody.coe_mk, Set.mem_iInter, Metric.mem_closedBall,
      dist_eq_norm, neg_smul, sub_neg_eq_add]; intro q _
    have hx' : ‖x‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hq' : ‖(1 / 2 : ℝ) • q.1‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_eq_of_mem_sphere q, mul_one]
    exact (norm_add_le x _).trans (by linarith)
  have hK_int : (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty := ⟨0, interior_mono
    hballK (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 (by norm_num)))⟩
  have hK_body : IsLambdaConvexBody 1 K := isLambdaConvexBody_of_eq_sInter_closedBalls zero_lt_one
    hK_int (ℱ := (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      Metric.closedBall (-(1 / 2 : ℝ) • q.1) (1 / 1)) '' (T : Set _))
    (fun _ ⟨q, _, hB⟩ ↦ ⟨-(1 / 2 : ℝ) • q.1, hB.symm⟩) (by ext x; simp [K])
  have hK_poly : IsLambdaPolytope 1 K :=
    ⟨hK_body, T.image (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      -(1 / 2 : ℝ) • q.1), ⟨_, Finset.mem_image_of_mem _ (Finset.mem_insert_self e₀ _)⟩,
      by ext x; simp [K]⟩
  have hinrK : inradius K = 1 / 2 := by
    rw [inradius_def]
    refine le_antisymm ?_ (SpaceForm.le_inradius_of_closedBall_subset (by norm_num) hballK
      (SpaceForm.bddAbove_inradius_set_of_ne_univ K.isCompact.isBounded
        (z₀ := (2 : ℝ) • e₀.1) fun hmem ↦ by
          have h0 := (Set.mem_iInter₂.mp hmem) e₀ (by simp [T])
          rw [Metric.mem_closedBall, dist_eq_norm, neg_smul, sub_neg_eq_add, ← add_smul, norm_smul,
            norm_eq_of_mem_sphere e₀, mul_one, Real.norm_of_nonneg (by norm_num)] at h0
          norm_num at h0))
    rw [SpaceForm.inradius_def]
    refine csSup_le ⟨0, le_rfl, 0, fun x hx ↦ hballK
      (Metric.closedBall_subset_closedBall (by norm_num) hx)⟩ fun r ⟨hr0, x, hxs⟩ ↦ ?_
    have hdot (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hq : q ∈ T) :
        ⟪x, q.1⟫ + r ≤ 1 / 2 := by
      have hm := (Set.mem_iInter₂.mp (hxs (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr0, norm_eq_of_mem_sphere q, mul_one] :
        x + r • q.1 ∈ Metric.closedBall x r))) q hq
      rw [Metric.mem_closedBall, dist_eq_norm, neg_smul, sub_neg_eq_add,
        show x + r • q.1 + (1 / 2 : ℝ) • q.1 = x + (r + 1 / 2) • q.1 by module] at hm
      have hcs := real_inner_le_norm (x + (r + 1 / 2) • q.1) q.1
      rw [norm_eq_of_mem_sphere q, mul_one, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q, one_pow, mul_one] at hcs; linarith
    have h1 := hdot e₀ (by simp [T])
    have h2 := hdot (-e₀) (by simp [T])
    rw [coe_neg_sphere, inner_neg_right] at h2; linarith
  have hcent : inballCenter K = 0 :=
    (inballCenter_eq_iff (by decide) zero_lt_one hK_body).mpr (hinrK.symm ▸ hballK)
  have hK_eq_T : (K : Set _) = ⋂ q ∈ T, Metric.closedBall (-(1 - (1 / 2 : ℝ)) • q.1) 1 := by
    ext x; simp [K]; norm_num
  have htouch :=
    (inballTouchSet_iInter_tangentBalls (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      hcent hinrK hK_eq_T).1
  have hc : IsInballTouchCentral K := by
    rw [isInballTouchCentral_iff, hcent, htouch]
    rintro _ ⟨q, hq, rfl⟩
    have hneg_mem : -q ∈ T := by
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simp [T]
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · simp [T]
        · rcases Finset.mem_insert.mp hq with rfl | hq
          · simp [T]
          · rcases Finset.mem_insert.mp hq with rfl | hq
            · simp [T]
            · rcases Finset.mem_insert.mp hq with rfl | hq
              · simp [T]
              · rw [Finset.mem_singleton.mp hq]; simp [T]
    refine ⟨-q, hneg_mem, ?_⟩
    dsimp only
    rw [two_smul, zero_add, zero_sub, coe_neg_sphere, smul_neg]
  have hnot_lens : ¬ IsLambdaLens 1 K := fun hlens ↦ by
    obtain ⟨hrK0, hrK1, o, e, hK_lens⟩ :=
      exists_lensBody_of_isLambdaLens (by decide) zero_lt_one hlens
    have ho : o = 0 := by
      obtain ⟨_, _, huniq⟩ := existsUnique_inscribed_ball_of_isLambdaConvexBody (by decide)
        zero_lt_one hK_body
      have hsub_o : Metric.closedBall o (inradius K) ⊆ (K : Set _) :=
        (closedBall_subset_lensBody zero_lt_one hrK0 hrK1 o e).trans
          (SetLike.coe_subset_coe.mpr hK_lens.symm.le)
      exact (huniq o hsub_o).trans (huniq 0 (hinrK ▸ hballK)).symm
    have hK_eq0 : K = lensBody 1 0 e (1 / 2) zero_lt_one (by norm_num) (by norm_num) := by
      rw [hK_lens]; apply SetLike.coe_injective; simp [coe_lensBody, ho, hinrK]
    have htouch_L := inballTouchSet_lensBody_of_lt (by decide) zero_lt_one (by norm_num)
      (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1 / 1) 0 e
    rw [← hK_eq0, htouch] at htouch_L
    have he₁_mem : (1 / 2 : ℝ) • e₁.1 ∈ ({0 + (1 / 2 : ℝ) • e.1, 0 - (1 / 2 : ℝ) • e.1} : Set _) :=
      htouch_L ▸ ⟨e₁, by simp [T], rfl⟩
    have he₀_mem : (1 / 2 : ℝ) • e₀.1 ∈ ({0 + (1 / 2 : ℝ) • e.1, 0 - (1 / 2 : ℝ) • e.1} : Set _) :=
      htouch_L ▸ ⟨e₀, by simp [T], rfl⟩
    simp only [zero_add, zero_sub, Set.mem_insert_iff, Set.mem_singleton_iff] at he₁_mem he₀_mem
    have hhalf_ne : (1 / 2 : ℝ) ≠ 0 := by norm_num
    have he1_eq : e₁.1 = e.1 ∨ e₁.1 = -e.1 := he₁_mem.elim
      (fun h ↦ Or.inl (smul_right_injective (EuclideanSpace ℝ (Fin 3)) hhalf_ne h))
      (fun h ↦ Or.inr (smul_right_injective (EuclideanSpace ℝ (Fin 3)) hhalf_ne
        (h.trans (smul_neg (1 / 2 : ℝ) e.1).symm)))
    have he0_eq : e₀.1 = e.1 ∨ e₀.1 = -e.1 := he₀_mem.elim
      (fun h ↦ Or.inl (smul_right_injective (EuclideanSpace ℝ (Fin 3)) hhalf_ne h))
      (fun h ↦ Or.inr (smul_right_injective (EuclideanSpace ℝ (Fin 3)) hhalf_ne
        (h.trans (smul_neg (1 / 2 : ℝ) e.1).symm)))
    rcases he0_eq with h0 | h0 <;> rcases he1_eq with h1 | h1
    · have h01 : e₀.1 0 = e₁.1 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
        (h0.trans h1.symm)
      simp [e₀, e₁] at h01
    · have h01 : e₀.1 0 = (-e₁.1) 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
        (by rw [h0, h1, neg_neg])
      simp [e₀, e₁] at h01
    · have h01 : (-e₀.1) 0 = e₁.1 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
        (by rw [h0, h1, neg_neg])
      simp [e₀, e₁] at h01
    · have h01 : e₀.1 0 = e₁.1 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (h0.trans h1.symm)
      simp [e₀, e₁] at h01
  let L := lensBody 1 0 e₀ (1 / 2) zero_lt_one (by norm_num) (by norm_num)
  have hL_lens : IsLambdaLens 1 L :=
    isLambdaLens_lensBody zero_lt_one (by norm_num) (by norm_num) 0 e₀
  have hinrL : inradius L = 1 / 2 :=
    inradius_lensBody (by decide) zero_lt_one (by norm_num) (by norm_num) 0 e₀
  obtain ⟨h2_le, h2_iff⟩ := reverse_inradius_intrinsicVolume_sym (by decide) (j := 2) (by decide)
    (by decide) zero_lt_one hK_body hL_lens (hinrK.trans hinrL.symm) hc
  exact ⟨K, L, hK_poly, hL_lens, hinrK.trans hinrL.symm, hc, hnot_lens,
    lt_of_le_of_ne h2_le fun h ↦ hnot_lens (h2_iff.mp h)⟩

end Witnesses

end Papers.arxiv_2511_11901
end
