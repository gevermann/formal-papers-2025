module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Nang Thieu and
   Nguyen Dong Yen, "The Hartman-Stampacchia Theorem and the Maximum
   Displacements of Nonvanishing Continuous Vector-Valued Functions",
   arXiv:2502.00746, https://arxiv.org/abs/2502.00746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2502_00746.Defs

import Papers.arxiv_2502_00746.UnitBall

/-!
# Sharp Lower Estimates for Maximum Displacements on Compact Convex Sets and Norm Changes

This module formalizes lower bounds and sharpness characterizations for the maximum displacements of
nonvanishing continuous vector-valued functions on compact convex subsets `K ⊆ ℝⁿ` containing the
origin in their interior, analyzes how these estimates transform under arbitrary norms on `ℝⁿ` and
linear isomorphisms with `n`-dimensional normed spaces, and constructs a concrete non-radial planar
benchmark (`[-1, 1] × [-2, 2]` with the `ℓ¹` norm) witnessing all hypotheses jointly.

## Main declarations

* `EuclideanSpace.innerBallRadius_add_sInf_le_sSup_sub`: for any compact `K ⊆ ℝⁿ` with
  `0 ∈ interior K` and any nonvanishing continuous `f : K → ℝⁿ`,
  `innerBallRadius K + inf ‖f x‖ ≤ sup ‖f x - x‖`.
* `EuclideanSpace.le_outerNormRadius_of_forall_nonvanishing`,
  `EuclideanSpace.eq_innerBallRadius_of_mem_Icc_of_forall_nonvanishing`, and
  `EuclideanSpace.forall_nonvanishing_add_sInf_le_sSup_iff_le_innerBallRadius`: sharpness of the
  additive constant `α`, showing that `α + inf ‖f x‖ ≤ sup ‖f x - x‖` holds for all nonvanishing
  continuous `f : K → ℝⁿ` on a compact convex set `K` (`0 ∈ interior K`) if and only if
  `α ≤ innerBallRadius K`.
* `EuclideanSpace.div_normEquivUpper_add_le_sSup_seminorm` and
  `EuclideanSpace.exists_pos_mul_innerBallRadius_add_le_sSup_seminorm`: lower bounds for maximum
  displacements measured in an arbitrary definite seminorm `p` on `ℝⁿ` (`n ≥ 1`) in terms of
  `normEquivLower p` and `normEquivUpper p`.
* `EuclideanSpace.outerNormRadius_closedBall` and `EuclideanSpace.innerBallRadius_closedBall`:
  exact evaluation of `outerNormRadius` and `innerBallRadius` on centered Euclidean closed balls.
* `NormedSpace.exists_pos_forall_pos_exists_compact_convex_le_sSup_sub` and
  `NormedSpace.exists_pos_forall_pos_exists_compact_convex_of_finiteDimensional`: uniform constant
  `ν > 0` and scaled compact convex neighborhoods `K_r` around `0` in any normed space `X` linearly
  bijective to `ℝⁿ` (or any finite-dimensional real normed space `X`).
* `EuclideanSpace.planarBox12`, `EuclideanSpace.planarBox12_def`,
  `EuclideanSpace.mem_planarBox12_iff`, `EuclideanSpace.isCompact_planarBox12`,
  `EuclideanSpace.convex_planarBox12`, `EuclideanSpace.zero_mem_interior_planarBox12`,
  `EuclideanSpace.innerBallRadius_planarBox12`, `EuclideanSpace.outerNormRadius_planarBox12`,
  `EuclideanSpace.innerBallRadius_lt_outerNormRadius_planarBox12`,
  `EuclideanSpace.planarL1Seminorm`, `EuclideanSpace.planarL1Seminorm_def`,
  `EuclideanSpace.planarL1Seminorm_apply`, `EuclideanSpace.eq_zero_of_planarL1Seminorm_eq_zero`,
  and `EuclideanSpace.planarBox12_l1_displacement_witness`: concrete non-radial 2D rectangle
  `[-1, 1] × [-2, 2]` (`innerBallRadius = 1 < √5 = outerNormRadius`) and `ℓ¹` norm witness.

## Source correspondence

* `main.tex` (`arXiv:2502.00746`):
  * Section 3.1: `\label{thm_3.1}` and `\eqref{inq5}`
    (`EuclideanSpace.innerBallRadius_add_sInf_le_sSup_sub`).
  * Section 3.2: `\label{prop_4}` (`EuclideanSpace.le_outerNormRadius_of_forall_nonvanishing`),
    `\label{prop_5}` (`EuclideanSpace.eq_innerBallRadius_of_mem_Icc_of_forall_nonvanishing`), and
    `\label{thm_1}` (`EuclideanSpace.forall_nonvanishing_add_sInf_le_sSup_iff_le_innerBallRadius`).
  * Section 3.3: `\label{thm_6}` and `\eqref{inq7}`
    (`EuclideanSpace.div_normEquivUpper_add_le_sSup_seminorm`), `\label{col_1}` and
    `\eqref{inq7-nu}` (`EuclideanSpace.exists_pos_mul_innerBallRadius_add_le_sSup_seminorm`), and
    `\label{col_2}` and `\eqref{eqn_col2}`
    (`NormedSpace.exists_pos_forall_pos_exists_compact_convex_le_sSup_sub`,
    `NormedSpace.exists_pos_forall_pos_exists_compact_convex_of_finiteDimensional`).
-/

@[expose] public section

namespace Papers.arxiv_2502_00746

namespace EuclideanSpace

section CompactSubsetEstimate

/-- If `K ⊆ ℝⁿ` is compact with `0 ∈ interior K`, then for every nonvanishing continuous map
`f : K → ℝⁿ`, `innerBallRadius K + inf ‖f x‖ ≤ sup ‖f x - x‖`. -/
theorem innerBallRadius_add_sInf_le_sSup_sub {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (h0 : 0 ∈ interior K)
    (f : K → EuclideanSpace ℝ (Fin n)) (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0) :
    innerBallRadius K + sInf (Set.range fun x : K ↦ ‖f x‖) ≤
      sSup (Set.range fun x : K ↦ ‖f x - (x : EuclideanSpace ℝ (Fin n))‖) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact False.elim (hf0 ⟨0, interior_subset h0⟩ (Subsingleton.elim _ _))
  have : NeZero n := ⟨hn_pos.ne'⟩
  set r : ℝ := innerBallRadius K
  have hr_pos : 0 < r := innerBallRadius_pos hK h0
  have hr_sub : Metric.closedBall 0 r ⊆ K := closedBall_innerBallRadius_subset hK h0
  let emb : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → K := fun u ↦
    ⟨r • (u : EuclideanSpace ℝ (Fin n)), hr_sub <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le]
      exact mul_le_of_le_one_right hr_pos.le (mem_closedBall_zero_iff.mp u.2)⟩
  have hemb_cont : Continuous emb :=
    ((continuous_const_smul r).comp continuous_subtype_val).subtype_mk _
  let g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ r⁻¹ • f (emb u)
  have hg_cont : Continuous g := (continuous_const_smul r⁻¹).comp (hf.comp hemb_cont)
  have hg_ne : ∀ u, g u ≠ 0 := fun u ↦ smul_ne_zero (inv_ne_zero hr_pos.ne') (hf0 (emb u))
  have hunit := unitBallLowerEstimate_le_unitBallMaxDisplacement g hg_cont hg_ne
  obtain ⟨uₘ, huₘ⟩ := exists_eq_unitBallMaxDisplacement_of_continuous hg_cont
  have hK_univ : IsCompact (Set.univ : Set K) := isCompact_iff_isCompact_univ.mp hK
  have hcont_sub : Continuous (fun x : K ↦ ‖f x - (x : EuclideanSpace ℝ (Fin n))‖) :=
    continuous_norm.comp (continuous_sub.comp (hf.prodMk continuous_subtype_val))
  have hbdd_sup : BddAbove (Set.range fun x : K ↦ ‖f x - (x : EuclideanSpace ℝ (Fin n))‖) := by
    simpa [Set.image_univ] using (hK_univ.image hcont_sub).bddAbove
  have hsup_ge : ‖f (emb uₘ) - (emb uₘ : EuclideanSpace ℝ (Fin n))‖ ≤
      sSup (Set.range fun x : K ↦ ‖f x - (x : EuclideanSpace ℝ (Fin n))‖) :=
    le_csSup hbdd_sup ⟨emb uₘ, rfl⟩
  have hg_sub : ‖g uₘ - (uₘ : EuclideanSpace ℝ (Fin n))‖ =
      r⁻¹ * ‖f (emb uₘ) - (emb uₘ : EuclideanSpace ℝ (Fin n))‖ := by
    have hfactor : g uₘ - (uₘ : EuclideanSpace ℝ (Fin n)) =
        r⁻¹ • (f (emb uₘ) - (emb uₘ : EuclideanSpace ℝ (Fin n))) := by
      simp [g, emb, smul_sub, inv_smul_smul₀ hr_pos.ne']
    rw [hfactor, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
  have hinf_le : r⁻¹ * sInf (Set.range fun x : K ↦ ‖f x‖) ≤
      sInf (Set.range fun u ↦ ‖g u‖) := by
    have hne_g : (Set.range fun u ↦ ‖g u‖).Nonempty :=
      ⟨‖g ⟨0, Metric.mem_closedBall_self zero_le_one⟩‖,
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩, rfl⟩
    refine le_csInf hne_g ?_
    rintro _ ⟨u, rfl⟩
    dsimp only
    have hgu : ‖g u‖ = r⁻¹ * ‖f (emb u)‖ := by
      simp [g, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    rw [hgu]
    gcongr
    exact csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ ⟨emb u, rfl⟩
  rw [unitBallLowerEstimate_def, ← huₘ, hg_sub] at hunit
  have hcomb : 1 + r⁻¹ * sInf (Set.range fun x : K ↦ ‖f x‖) ≤
      r⁻¹ * sSup (Set.range fun x : K ↦ ‖f x - (x : EuclideanSpace ℝ (Fin n))‖) :=
    calc
      1 + r⁻¹ * sInf (Set.range fun x : K ↦ ‖f x‖)
        ≤ 1 + sInf (Set.range fun u ↦ ‖g u‖) := add_le_add_right hinf_le 1
      _ ≤ r⁻¹ * ‖f (emb uₘ) - (emb uₘ : EuclideanSpace ℝ (Fin n))‖ := hunit
      _ ≤ r⁻¹ * sSup (Set.range fun x : K ↦ ‖f x - (x : EuclideanSpace ℝ (Fin n))‖) :=
        mul_le_mul_of_nonneg_left hsup_ge (inv_nonneg.mpr hr_pos.le)
  have hmul := mul_le_mul_of_nonneg_left hcomb hr_pos.le
  rwa [mul_add, mul_one, mul_inv_cancel_left₀ hr_pos.ne',
    mul_inv_cancel_left₀ hr_pos.ne'] at hmul

end CompactSubsetEstimate

section Sharpness

variable {n : ℕ} [NeZero n]

/-- If `K ⊆ ℝⁿ` (`n ≥ 1`) is nonempty and compact, and `α + inf ‖f x‖ ≤ sup ‖f x - x‖` holds for
every nonvanishing continuous `f : K → ℝⁿ`, then `α ≤ outerNormRadius K`. -/
theorem le_outerNormRadius_of_forall_nonvanishing {K : Set (EuclideanSpace ℝ (Fin n))}
    (hne : K.Nonempty) (hK : IsCompact K) {α : ℝ}
    (h : ∀ (f : K → EuclideanSpace ℝ (Fin n)), Continuous f → (∀ x, f x ≠ 0) →
      α + sInf (Set.range fun x ↦ ‖f x‖) ≤
        sSup (Set.range fun x ↦ ‖f x - (x : EuclideanSpace ℝ (Fin n))‖)) :
    α ≤ outerNormRadius K := by
  by_contra hlt
  push Not at hlt
  have hα_pos : 0 < α := (outerNormRadius_nonneg K).trans_lt hlt
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let x' : EuclideanSpace ℝ (Fin n) := α • e₀
  have hx'_norm : ‖x'‖ = α := by
    rw [norm_smul, Real.norm_of_nonneg hα_pos.le, he₀, mul_one]
  have hx'_notMem : x' ∉ K := fun hx'K ↦
    hlt.not_ge (hx'_norm ▸ le_outerNormRadius_of_mem hK hx'K)
  let f : K → EuclideanSpace ℝ (Fin n) := fun x ↦ (x : EuclideanSpace ℝ (Fin n)) - x'
  have hf_cont : Continuous f :=
    continuous_sub.comp (continuous_subtype_val.prodMk continuous_const)
  have hf_ne : ∀ x : K, f x ≠ 0 := by
    intro x h0
    have hxeq : (x : EuclideanSpace ℝ (Fin n)) = x' := sub_eq_zero.mp h0
    exact hx'_notMem (hxeq ▸ x.2)
  have hK_univ : IsCompact (Set.univ : Set K) := isCompact_iff_isCompact_univ.mp hK
  obtain ⟨z₀, hz₀⟩ := hne
  have huniv_ne : (Set.univ : Set K).Nonempty := ⟨⟨z₀, hz₀⟩, Set.mem_univ _⟩
  obtain ⟨xₘ, _, hxₘ⟩ :=
    hK_univ.exists_isMinOn huniv_ne (continuous_norm.comp hf_cont).continuousOn
  have hinf_pos : 0 < sInf (Set.range fun x : K ↦ ‖f x‖) := by
    have hpos : 0 < ‖f xₘ‖ := norm_pos_iff.mpr (hf_ne xₘ)
    have hrange_ne : (Set.range fun x : K ↦ ‖f x‖).Nonempty := ⟨‖f xₘ‖, xₘ, rfl⟩
    refine hpos.trans_le (le_csInf hrange_ne ?_)
    rintro _ ⟨x, rfl⟩
    exact hxₘ (Set.mem_univ x)
  have hsup_le : sSup (Set.range fun x : K ↦ ‖f x - (x : EuclideanSpace ℝ (Fin n))‖) ≤ α := by
    refine csSup_le ⟨‖f ⟨z₀, hz₀⟩ - z₀‖, ⟨z₀, hz₀⟩, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    dsimp only [f]
    rw [sub_sub_cancel_left, norm_neg, hx'_norm]
  have hbound := (h f hf_cont hf_ne).trans hsup_le
  linarith

/-- If `K ⊆ ℝⁿ` (`n ≥ 1`) is compact and convex with `0 ∈ interior K`, and
`α ∈ [innerBallRadius K, outerNormRadius K]` satisfies `α + inf ‖f x‖ ≤ sup ‖f x - x‖` for every
nonvanishing continuous `f : K → ℝⁿ`, then `α = innerBallRadius K`. -/
theorem eq_innerBallRadius_of_mem_Icc_of_forall_nonvanishing
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : 0 ∈ interior K) {α : ℝ} (hα : α ∈ Set.Icc (innerBallRadius K) (outerNormRadius K))
    (h : ∀ (f : K → EuclideanSpace ℝ (Fin n)), Continuous f → (∀ x, f x ≠ 0) →
      α + sInf (Set.range fun x ↦ ‖f x‖) ≤
        sSup (Set.range fun x ↦ ‖f x - (x : EuclideanSpace ℝ (Fin n))‖)) :
    α = innerBallRadius K := by
  refine le_antisymm ?_ hα.1
  by_contra hgt
  push Not at hgt
  set r : ℝ := innerBallRadius K
  have hr_pos : 0 < r := innerBallRadius_pos hK h0
  obtain ⟨x', hx'_fr, hx'_norm, -⟩ := exists_mem_frontier_norm_eq_innerBallRadius hK h0
  set ε : ℝ := (α - r) / (2 * r)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hgt) (by positivity)
  have h1ε_gt : 1 < 1 + ε := lt_add_of_pos_right 1 hε_pos
  have hnotMem : (1 + ε) • x' ∉ K := smul_notMem_of_mem_frontier hconv h0 hx'_fr h1ε_gt
  let f : K → EuclideanSpace ℝ (Fin n) := fun x ↦ (x : EuclideanSpace ℝ (Fin n)) - (1 + ε) • x'
  have hf_cont : Continuous f :=
    continuous_sub.comp (continuous_subtype_val.prodMk continuous_const)
  have hf_ne : ∀ x : K, f x ≠ 0 := by
    intro x hfx0
    have hxeq : (x : EuclideanSpace ℝ (Fin n)) = (1 + ε) • x' := sub_eq_zero.mp hfx0
    exact hnotMem (hxeq ▸ x.2)
  have hinf_nonneg : 0 ≤ sInf (Set.range fun x : K ↦ ‖f x‖) :=
    Real.sInf_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg _)
  have hsup_le :
      sSup (Set.range fun x : K ↦ ‖f x - (x : EuclideanSpace ℝ (Fin n))‖) ≤ (1 + ε) * r := by
    refine csSup_le ⟨‖f ⟨0, interior_subset h0⟩ - 0‖, ⟨0, interior_subset h0⟩, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    dsimp only [f]
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hx'_norm]
  have hcalc : (1 + ε) * r = (α + r) / 2 := by
    dsimp only [ε]
    field_simp [hr_pos.ne']
    ring
  have hbound := (h f hf_cont hf_ne).trans (hsup_le.trans_eq hcalc)
  linarith

/-- For any compact convex set `K ⊆ ℝⁿ` (`n ≥ 1`) with `0 ∈ interior K` and any `α : ℝ`, the lower
bound `α + inf ‖f x‖ ≤ sup ‖f x - x‖` holds for all nonvanishing continuous `f : K → ℝⁿ` if and
only if `α ≤ innerBallRadius K`. -/
theorem forall_nonvanishing_add_sInf_le_sSup_iff_le_innerBallRadius
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : 0 ∈ interior K) {α : ℝ} :
    (∀ (f : K → EuclideanSpace ℝ (Fin n)), Continuous f → (∀ x, f x ≠ 0) →
      α + sInf (Set.range fun x ↦ ‖f x‖) ≤
        sSup (Set.range fun x ↦ ‖f x - (x : EuclideanSpace ℝ (Fin n))‖)) ↔
      α ≤ innerBallRadius K := by
  constructor
  · intro h
    by_cases hle : α ≤ innerBallRadius K
    · exact hle
    · push Not at hle
      have houter : α ≤ outerNormRadius K :=
        le_outerNormRadius_of_forall_nonvanishing ⟨0, interior_subset h0⟩ hK h
      have heq := eq_innerBallRadius_of_mem_Icc_of_forall_nonvanishing hK hconv h0
        ⟨hle.le, houter⟩ h
      exact heq.le
  · intro hα f hf hf0
    exact (add_le_add_left hα _).trans (innerBallRadius_add_sInf_le_sSup_sub hK h0 f hf hf0)

end Sharpness

section NormChange

variable {n : ℕ} [NeZero n]

/-- Lower estimate for the maximum displacement in an arbitrary definite seminorm `p` on `ℝⁿ`
(`n ≥ 1`): for any compact `K ⊆ ℝⁿ` with `0 ∈ interior K` and any nonvanishing continuous
`f : K → ℝⁿ`,
`innerBallRadius K / normEquivUpper p + (normEquivLower p / normEquivUpper p) * inf p(f x) ≤
sup p(f x - x)`. -/
theorem div_normEquivUpper_add_le_sSup_seminorm
    {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} (hp : ∀ x, p x = 0 → x = 0)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (h0 : 0 ∈ interior K)
    (f : K → EuclideanSpace ℝ (Fin n)) (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0) :
    innerBallRadius K / normEquivUpper p +
        (normEquivLower p / normEquivUpper p) * sInf (Set.range fun x : K ↦ p (f x)) ≤
      sSup (Set.range fun x : K ↦ p (f x - (x : EuclideanSpace ℝ (Fin n)))) := by
  set θ₁ : ℝ := normEquivLower p
  set θ₂ : ℝ := normEquivUpper p
  have hθ₁_pos : 0 < θ₁ := normEquivLower_pos hp
  have hθ₂_pos : 0 < θ₂ := normEquivUpper_pos hp
  let x₀ : K := ⟨0, interior_subset h0⟩
  have hK_univ : IsCompact (Set.univ : Set K) := isCompact_iff_isCompact_univ.mp hK
  have hp_sub_cont : Continuous (fun x : K ↦ p (f x - (x : EuclideanSpace ℝ (Fin n)))) :=
    (continuous_seminorm p).comp (continuous_sub.comp (hf.prodMk continuous_subtype_val))
  have hbdd_sup :
      BddAbove (Set.range fun x : K ↦ p (f x - (x : EuclideanSpace ℝ (Fin n)))) := by
    simpa [Set.image_univ] using (hK_univ.image hp_sub_cont).bddAbove
  have hsup_le : sSup (Set.range fun x : K ↦ ‖f x - (x : EuclideanSpace ℝ (Fin n))‖) ≤
      θ₂ * sSup (Set.range fun x : K ↦ p (f x - (x : EuclideanSpace ℝ (Fin n)))) := by
    refine csSup_le ⟨‖f x₀ - (x₀ : EuclideanSpace ℝ (Fin n))‖, x₀, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    dsimp only
    exact (norm_le_normEquivUpper_mul hp _).trans
      (mul_le_mul_of_nonneg_left (le_csSup hbdd_sup ⟨x, rfl⟩) hθ₂_pos.le)
  have hinf_le : θ₁ * sInf (Set.range fun x : K ↦ p (f x)) ≤
      sInf (Set.range fun x : K ↦ ‖f x‖) := by
    refine le_csInf ⟨‖f x₀‖, x₀, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    dsimp only
    have hp_ge : sInf (Set.range fun y : K ↦ p (f y)) ≤ p (f x) :=
      csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact apply_nonneg p _⟩ ⟨x, rfl⟩
    exact (mul_le_mul_of_nonneg_left hp_ge hθ₁_pos.le).trans (normEquivLower_mul_le_norm hp (f x))
  have heucl := innerBallRadius_add_sInf_le_sSup_sub hK h0 f hf hf0
  have hcomb : innerBallRadius K + θ₁ * sInf (Set.range fun x : K ↦ p (f x)) ≤
      θ₂ * sSup (Set.range fun x : K ↦ p (f x - (x : EuclideanSpace ℝ (Fin n)))) :=
    (add_le_add_right hinf_le (innerBallRadius K)).trans (heucl.trans hsup_le)
  have hdiv : (innerBallRadius K + θ₁ * sInf (Set.range fun x : K ↦ p (f x))) / θ₂ ≤
      sSup (Set.range fun x : K ↦ p (f x - (x : EuclideanSpace ℝ (Fin n)))) :=
    (div_le_iff₀' hθ₂_pos).mpr hcomb
  rwa [add_div, mul_div_right_comm] at hdiv

/-- For every definite seminorm `p` on `ℝⁿ` (`n ≥ 1`), there exists `ν > 0` depending only on `p`
such that `ν * (innerBallRadius K + inf p(f x)) ≤ sup p(f x - x)` for every compact `K ⊆ ℝⁿ` with
`0 ∈ interior K` and every nonvanishing continuous `f : K → ℝⁿ`. -/
theorem exists_pos_mul_innerBallRadius_add_le_sSup_seminorm
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (hp : ∀ x, p x = 0 → x = 0) :
    ∃ ν > 0, ∀ {K : Set (EuclideanSpace ℝ (Fin n))}, IsCompact K → 0 ∈ interior K →
      ∀ (f : K → EuclideanSpace ℝ (Fin n)), Continuous f → (∀ x, f x ≠ 0) →
        ν * (innerBallRadius K + sInf (Set.range fun x : K ↦ p (f x))) ≤
          sSup (Set.range fun x : K ↦ p (f x - (x : EuclideanSpace ℝ (Fin n)))) := by
  have hθ₁ : 0 < normEquivLower p := normEquivLower_pos hp
  have hθ₂ : 0 < normEquivUpper p := normEquivUpper_pos hp
  let ν : ℝ := min (1 / normEquivUpper p) (normEquivLower p / normEquivUpper p)
  have hν_pos : 0 < ν := lt_min (one_div_pos.mpr hθ₂) (div_pos hθ₁ hθ₂)
  refine ⟨ν, hν_pos, fun {K} hK h0 f hf hf0 ↦ ?_⟩
  have hr_nonneg : 0 ≤ innerBallRadius K := innerBallRadius_nonneg K
  have hinf_nonneg : 0 ≤ sInf (Set.range fun x : K ↦ p (f x)) :=
    Real.sInf_nonneg (by rintro _ ⟨x, rfl⟩; exact apply_nonneg p _)
  have hmin₁ : ν ≤ 1 / normEquivUpper p := min_le_left _ _
  have hmin₂ : ν ≤ normEquivLower p / normEquivUpper p := min_le_right _ _
  calc
    ν * (innerBallRadius K + sInf (Set.range fun x : K ↦ p (f x)))
      = ν * innerBallRadius K + ν * sInf (Set.range fun x : K ↦ p (f x)) := mul_add _ _ _
    _ ≤ (1 / normEquivUpper p) * innerBallRadius K +
          (normEquivLower p / normEquivUpper p) * sInf (Set.range fun x : K ↦ p (f x)) :=
      add_le_add (mul_le_mul_of_nonneg_right hmin₁ hr_nonneg)
        (mul_le_mul_of_nonneg_right hmin₂ hinf_nonneg)
    _ = innerBallRadius K / normEquivUpper p +
          (normEquivLower p / normEquivUpper p) * sInf (Set.range fun x : K ↦ p (f x)) := by
      rw [one_div_mul_eq_div]
    _ ≤ sSup (Set.range fun x : K ↦ p (f x - (x : EuclideanSpace ℝ (Fin n)))) :=
      div_normEquivUpper_add_le_sSup_seminorm hp hK h0 f hf hf0

/-- The outer norm radius of `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r` (`n ≥ 1`,
`0 ≤ r`) equals `r`. -/
theorem outerNormRadius_closedBall {r : ℝ} (hr : 0 ≤ r) :
    outerNormRadius (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) = r := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hmem : r • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr, he₀, mul_one]
  refine le_antisymm ?_ ?_
  · rw [outerNormRadius_def]
    refine csSup_le ⟨‖r • e₀‖, r • e₀, hmem, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mem_closedBall_zero_iff.mp hx
  · have hle := le_outerNormRadius_of_mem (isCompact_closedBall 0 r) hmem
    rwa [norm_smul, Real.norm_of_nonneg hr, he₀, mul_one] at hle

/-- The inner-ball radius of `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r` (`n ≥ 1`,
`0 < r`) equals `r`. -/
theorem innerBallRadius_closedBall {r : ℝ} (hr : 0 < r) :
    innerBallRadius (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) = r := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self hr)
  refine le_antisymm ?_
    (le_innerBallRadius_of_closedBall_subset (isCompact_closedBall 0 r) hr Set.Subset.rfl)
  exact (innerBallRadius_le_outerNormRadius (isCompact_closedBall 0 r) h0).trans_eq
    (outerNormRadius_closedBall hr.le)

end NormChange

end EuclideanSpace

namespace NormedSpace

section FiniteDimensionalNormedSpace

/-- If `X` is a real normed space and `g : X →ₗ[ℝ] EuclideanSpace ℝ (Fin n)` is a linear bijection,
there exists `ν > 0` such that for every `r > 0` there is a nonempty compact convex subset
`K ⊆ X` with `0 ∈ interior K` and `∀ x ∈ K, ‖x‖ ≤ r` satisfying
`ν * (r + inf ‖f x‖) ≤ sup ‖f x - x‖` for every nonvanishing continuous `f : K → X`. -/
theorem exists_pos_forall_pos_exists_compact_convex_le_sSup_sub
    {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : X →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (hg : Function.Bijective g) :
    ∃ ν > 0, ∀ {r : ℝ}, 0 < r →
      ∃ K : Set X, K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ 0 ∈ interior K ∧
        (∀ x ∈ K, ‖x‖ ≤ r) ∧
        ∀ (f : K → X), Continuous f → (∀ x, f x ≠ 0) →
          ν * (r + sInf (Set.range fun x : K ↦ ‖f x‖)) ≤
            sSup (Set.range fun x : K ↦ ‖f x - (x : X)‖) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hx0 : ∀ x : X, x = 0 := fun x ↦
      hg.1 (by rw [map_zero]; exact Subsingleton.elim _ _)
    have huniv : ({0} : Set X) = Set.univ := Set.eq_univ_of_forall hx0
    refine ⟨1, one_pos, fun {r} hr ↦ ⟨{0}, Set.singleton_nonempty 0, isCompact_singleton,
      convex_singleton 0, ?_, ?_, ?_⟩⟩
    · rw [huniv, interior_univ]
      exact Set.mem_univ 0
    · rintro x rfl
      rw [norm_zero]
      exact hr.le
    · intro f _ hf0
      exact False.elim (hf0 ⟨0, rfl⟩ (hx0 _))
  · have hne_zero : NeZero n := ⟨hn_pos.ne'⟩
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X :=
      (LinearEquiv.ofBijective g hg).symm.toContinuousLinearEquiv
    let p : Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
      Seminorm.of (fun u ↦ ‖e u‖)
        (fun u v ↦ by rw [map_add]; exact norm_add_le (e u) (e v))
        (fun a u ↦ by rw [map_smul, norm_smul])
    have hp_apply : ∀ u : EuclideanSpace ℝ (Fin n), p u = ‖e u‖ := fun _ ↦ rfl
    have hp : ∀ u, p u = 0 → u = 0 := fun u hu ↦
      e.injective (by rw [map_zero]; exact norm_eq_zero.mp hu)
    have hθ₁_pos : 0 < EuclideanSpace.normEquivLower p := EuclideanSpace.normEquivLower_pos hp
    obtain ⟨ν₀, hν₀_pos, hν₀⟩ :=
      EuclideanSpace.exists_pos_mul_innerBallRadius_add_le_sSup_seminorm p hp
    let c : ℝ := min (EuclideanSpace.normEquivLower p) 1
    have hc_pos : 0 < c := lt_min hθ₁_pos one_pos
    refine ⟨ν₀ * c, mul_pos hν₀_pos hc_pos, fun {r} hr ↦ ?_⟩
    set r₂ : ℝ := EuclideanSpace.normEquivLower p * r
    have hr₂_pos : 0 < r₂ := mul_pos hθ₁_pos hr
    let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 r₂
    let K : Set X := e '' B
    have hK_ne : K.Nonempty := ⟨0, 0, Metric.mem_closedBall_self hr₂_pos.le, map_zero e⟩
    have hK_comp : IsCompact K := (isCompact_closedBall 0 r₂).image e.continuous
    have hK_conv : Convex ℝ K := (convex_closedBall 0 r₂).linear_image e.toLinearMap
    have h0_int_B : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior B :=
      interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
        (Metric.mem_ball_self hr₂_pos)
    have h0_int_K : (0 : X) ∈ interior K := by
      have himg : e.toHomeomorph '' interior B = interior K := e.toHomeomorph.image_interior B
      rw [← himg]
      exact ⟨0, h0_int_B, map_zero e⟩
    have hK_norm : ∀ x ∈ K, ‖x‖ ≤ r := by
      rintro _ ⟨u, hu, rfl⟩
      have hpu : EuclideanSpace.normEquivLower p * ‖e u‖ ≤ ‖u‖ :=
        EuclideanSpace.normEquivLower_mul_le_norm hp u
      have hu_le : ‖u‖ ≤ EuclideanSpace.normEquivLower p * r := mem_closedBall_zero_iff.mp hu
      exact le_of_mul_le_mul_left (hpu.trans hu_le) hθ₁_pos
    refine ⟨K, hK_ne, hK_comp, hK_conv, h0_int_K, hK_norm, fun f hf hf0 ↦ ?_⟩
    let toK : B → K := fun u ↦ ⟨e u.1, u.1, u.2, rfl⟩
    have htoK_cont : Continuous toK := (e.continuous.comp continuous_subtype_val).subtype_mk _
    let F : B → EuclideanSpace ℝ (Fin n) := fun u ↦ e.symm (f (toK u))
    have hF_cont : Continuous F := e.symm.continuous.comp (hf.comp htoK_cont)
    have hF_ne : ∀ u : B, F u ≠ 0 := fun u hFu ↦
      hf0 (toK u) (by simpa [F] using congrArg e hFu)
    have hB_comp : IsCompact B := isCompact_closedBall 0 r₂
    have hest := hν₀ hB_comp h0_int_B F hF_cont hF_ne
    rw [EuclideanSpace.innerBallRadius_closedBall hr₂_pos] at hest
    have hrange_inf :
        (Set.range fun u : B ↦ p (F u)) = (Set.range fun x : K ↦ ‖f x‖) := by
      ext val
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨toK u, by simp [hp_apply, F]⟩
      · rintro ⟨⟨x, u, hu, rfl⟩, rfl⟩
        exact ⟨⟨u, hu⟩, by simp [hp_apply, F, toK]⟩
    have hrange_sup :
        (Set.range fun u : B ↦ p (F u - (u : EuclideanSpace ℝ (Fin n)))) =
          (Set.range fun x : K ↦ ‖f x - (x : X)‖) := by
      ext val
      constructor
      · rintro ⟨u, rfl⟩
        refine ⟨toK u, ?_⟩
        simp [hp_apply, F, toK, map_sub]
      · rintro ⟨⟨x, u, hu, rfl⟩, rfl⟩
        refine ⟨⟨u, hu⟩, ?_⟩
        simp [hp_apply, F, toK, map_sub]
    rw [hrange_inf, hrange_sup] at hest
    have hinf_nonneg : 0 ≤ sInf (Set.range fun x : K ↦ ‖f x‖) :=
      Real.sInf_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg _)
    have hc_le₁ : c ≤ EuclideanSpace.normEquivLower p := min_le_left _ _
    have hc_le₂ : c ≤ 1 := min_le_right _ _
    have hlin : c * (r + sInf (Set.range fun x : K ↦ ‖f x‖)) ≤
        r₂ + sInf (Set.range fun x : K ↦ ‖f x‖) := by
      calc
        c * (r + sInf (Set.range fun x : K ↦ ‖f x‖))
          = c * r + c * sInf (Set.range fun x : K ↦ ‖f x‖) := mul_add _ _ _
        _ ≤ EuclideanSpace.normEquivLower p * r + 1 * sInf (Set.range fun x : K ↦ ‖f x‖) :=
          add_le_add (mul_le_mul_of_nonneg_right hc_le₁ hr.le)
            (mul_le_mul_of_nonneg_right hc_le₂ hinf_nonneg)
        _ = r₂ + sInf (Set.range fun x : K ↦ ‖f x‖) := by rw [one_mul]
    calc
      (ν₀ * c) * (r + sInf (Set.range fun x : K ↦ ‖f x‖))
        = ν₀ * (c * (r + sInf (Set.range fun x : K ↦ ‖f x‖))) := mul_assoc _ _ _
      _ ≤ ν₀ * (r₂ + sInf (Set.range fun x : K ↦ ‖f x‖)) :=
        mul_le_mul_of_nonneg_left hlin hν₀_pos.le
      _ ≤ sSup (Set.range fun x : K ↦ ‖f x - (x : X)‖) := hest

/-- Specialization of `NormedSpace.exists_pos_forall_pos_exists_compact_convex_le_sSup_sub` to any
finite-dimensional real normed space `X`. -/
theorem exists_pos_forall_pos_exists_compact_convex_of_finiteDimensional
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    ∃ ν > 0, ∀ {r : ℝ}, 0 < r →
      ∃ K : Set X, K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ 0 ∈ interior K ∧
        (∀ x ∈ K, ‖x‖ ≤ r) ∧
        ∀ (f : K → X), Continuous f → (∀ x, f x ≠ 0) →
          ν * (r + sInf (Set.range fun x : K ↦ ‖f x‖)) ≤
            sSup (Set.range fun x : K ↦ ‖f x - (x : X)‖) := by
  let n : ℕ := Module.finrank ℝ X
  have hfin : Module.finrank ℝ X = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
  let e : X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofFinrankEq X (EuclideanSpace ℝ (Fin n)) hfin
  exact exists_pos_forall_pos_exists_compact_convex_le_sSup_sub e.toLinearMap e.bijective

end FiniteDimensionalNormedSpace

end NormedSpace

namespace EuclideanSpace

section PlanarBoxWitness

/-- The non-radial axis-aligned rectangle `[-1, 1] × [-2, 2]` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarBox12 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| ≤ 1 ∧ |x 1| ≤ 2}

/-- Explicit set-builder formula for `EuclideanSpace.planarBox12`. -/
theorem planarBox12_def :
    planarBox12 = {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 2} :=
  rfl

/-- Membership characterization for `EuclideanSpace.planarBox12`. -/
@[simp, grind =]
theorem mem_planarBox12_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarBox12 ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 2 :=
  Iff.rfl

/-- `EuclideanSpace.planarBox12` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_planarBox12 : IsCompact planarBox12 := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) :=
    continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1|) :=
    continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hclosed : IsClosed planarBox12 :=
    (isClosed_le hc0 continuous_const).inter (isClosed_le hc1 continuous_const)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3).of_isClosed_subset hclosed ?_
  intro x hx
  rw [mem_planarBox12_iff] at hx
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0_sq : ‖x 0‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x 0), hx.1]
  have h1_sq : ‖x 1‖ ^ 2 ≤ 4 := by
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x 1), hx.2]
  calc
    Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ≤ Real.sqrt (3 ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    _ = 3 := Real.sqrt_sq (by norm_num)

/-- `EuclideanSpace.planarBox12` is convex over `ℝ`. -/
theorem convex_planarBox12 : Convex ℝ planarBox12 := by
  intro x hx y hy a b ha hb hab
  rw [mem_planarBox12_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · calc
      |(a • x + b • y) 0| = |a * x 0 + b * y 0| := rfl
      _ ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
          (mul_le_mul_of_nonneg_left hy.1 hb)
      _ = 1 := by linear_combination hab
  · calc
      |(a • x + b • y) 1| = |a * x 1 + b * y 1| := rfl
      _ ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
      _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 2 + b * 2 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
          (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 2 := by linear_combination 2 * hab

private lemma closedBall_one_subset_planarBox12 :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ planarBox12 := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  rw [mem_planarBox12_iff]
  have h0 : |x 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x (0 : Fin 2)).trans hx
  have h1 : |x 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x (1 : Fin 2)).trans hx
  exact ⟨h0, by linarith⟩

/-- The origin belongs to the interior of `EuclideanSpace.planarBox12`. -/
theorem zero_mem_interior_planarBox12 :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior planarBox12 :=
  interior_maximal (Metric.ball_subset_closedBall.trans closedBall_one_subset_planarBox12)
    Metric.isOpen_ball (Metric.mem_ball_self one_pos)

/-- The inner-ball radius of `EuclideanSpace.planarBox12` is `1`. -/
@[simp]
theorem innerBallRadius_planarBox12 : innerBallRadius planarBox12 = 1 := by
  refine le_antisymm ?_
    (le_innerBallRadius_of_closedBall_subset isCompact_planarBox12 one_pos
      closedBall_one_subset_planarBox12)
  set r : ℝ := innerBallRadius planarBox12
  have hr_nonneg : 0 ≤ r := innerBallRadius_nonneg planarBox12
  have hmem : r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ planarBox12 := by
    apply closedBall_innerBallRadius_subset isCompact_planarBox12 zero_mem_interior_planarBox12
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_nonneg]
    simp [r]
  rw [mem_planarBox12_iff] at hmem
  have hcoord : |(r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0| = r := by
    simp [abs_of_nonneg hr_nonneg]
  rw [hcoord] at hmem
  exact hmem.1

/-- The outer norm radius of `EuclideanSpace.planarBox12` is `√5`. -/
@[simp]
theorem outerNormRadius_planarBox12 : outerNormRadius planarBox12 = Real.sqrt 5 := by
  let corner : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hcorner_mem : corner ∈ planarBox12 := by
    rw [mem_planarBox12_iff]
    norm_num [corner]
  have hcorner_norm : ‖corner‖ = Real.sqrt 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [corner]
  refine le_antisymm ?_ ?_
  · rw [outerNormRadius_def]
    refine csSup_le ⟨‖corner‖, corner, hcorner_mem, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [mem_planarBox12_iff] at hx
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0_sq : ‖x 0‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (x 0), hx.1]
    have h1_sq : ‖x 1‖ ^ 2 ≤ 4 := by
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (x 1), hx.2]
    exact Real.sqrt_le_sqrt (by linarith)
  · exact hcorner_norm ▸ le_outerNormRadius_of_mem isCompact_planarBox12 hcorner_mem

/-- `EuclideanSpace.planarBox12` is strictly non-radial:
`innerBallRadius planarBox12 < outerNormRadius planarBox12` (`1 < √5`). -/
theorem innerBallRadius_lt_outerNormRadius_planarBox12 :
    innerBallRadius planarBox12 < outerNormRadius planarBox12 := by
  rw [innerBallRadius_planarBox12, outerNormRadius_planarBox12]
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The `ℓ¹` norm `(x₀, x₁) ↦ |x₀| + |x₁|` on `EuclideanSpace ℝ (Fin 2)` bundled as a `Seminorm`.
-/
noncomputable def planarL1Seminorm : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Seminorm.of (fun x ↦ |x 0| + |x 1|)
    (fun x y ↦ by
      calc
        |(x + y) 0| + |(x + y) 1| = |x 0 + y 0| + |x 1 + y 1| := rfl
        _ ≤ (|x 0| + |y 0|) + (|x 1| + |y 1|) := add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ = (|x 0| + |x 1|) + (|y 0| + |y 1|) := by ring)
    (fun a x ↦ by
      change |a * x 0| + |a * x 1| = ‖a‖ * (|x 0| + |x 1|)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_add])

/-- Explicit constructor formula for `EuclideanSpace.planarL1Seminorm`. -/
theorem planarL1Seminorm_def :
    (planarL1Seminorm : EuclideanSpace ℝ (Fin 2) → ℝ) = fun x ↦ |x 0| + |x 1| :=
  rfl

/-- Evaluation of `EuclideanSpace.planarL1Seminorm` at `x : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem planarL1Seminorm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarL1Seminorm x = |x 0| + |x 1| :=
  rfl

/-- Definiteness of `EuclideanSpace.planarL1Seminorm`: `planarL1Seminorm x = 0 → x = 0`. -/
theorem eq_zero_of_planarL1Seminorm_eq_zero (x : EuclideanSpace ℝ (Fin 2))
    (hx : planarL1Seminorm x = 0) : x = 0 := by
  rw [planarL1Seminorm_apply] at hx
  have hx0 : |x 0| = 0 := by linarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  have hx1 : |x 1| = 0 := by linarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  ext i
  fin_cases i
  · exact abs_eq_zero.mp hx0
  · exact abs_eq_zero.mp hx1

/-- Joint concrete benchmark witness instantiating both the sharp Euclidean lower bound and the
`ℓ¹`-seminorm lower bound on the non-radial compact convex rectangle `planarBox12` for the
nonvanishing continuous shift `x ↦ x - (2, 0)`. -/
theorem planarBox12_l1_displacement_witness :
    let shift : planarBox12 → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (x : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![2, 0]
    Continuous shift ∧ (∀ x, shift x ≠ 0) ∧
      1 + sInf (Set.range fun x ↦ ‖shift x‖) ≤
        sSup (Set.range fun x ↦ ‖shift x - (x : EuclideanSpace ℝ (Fin 2))‖) ∧
      1 / normEquivUpper planarL1Seminorm +
          (normEquivLower planarL1Seminorm / normEquivUpper planarL1Seminorm) *
            sInf (Set.range fun x ↦ planarL1Seminorm (shift x)) ≤
        sSup (Set.range fun x ↦ planarL1Seminorm (shift x - (x : EuclideanSpace ℝ (Fin 2)))) := by
  intro shift
  have hcont : Continuous shift :=
    continuous_sub.comp (continuous_subtype_val.prodMk continuous_const)
  have hne : ∀ x : planarBox12, shift x ≠ 0 := by
    intro x h0
    have hcoord : (shift x) 0 = 0 := by rw [h0]; simp
    have hx_mem : |(x : EuclideanSpace ℝ (Fin 2)) 0| ≤ 1 := (mem_planarBox12_iff.mp x.2).1
    have h1 := (abs_le.mp hx_mem).2
    change (x : EuclideanSpace ℝ (Fin 2)) 0 - 2 = 0 at hcoord
    linarith
  have heucl := innerBallRadius_add_sInf_le_sSup_sub isCompact_planarBox12
    zero_mem_interior_planarBox12 shift hcont hne
  rw [innerBallRadius_planarBox12] at heucl
  have hl1 := div_normEquivUpper_add_le_sSup_seminorm eq_zero_of_planarL1Seminorm_eq_zero
    isCompact_planarBox12 zero_mem_interior_planarBox12 shift hcont hne
  rw [innerBallRadius_planarBox12] at hl1
  exact ⟨hcont, hne, heucl, hl1⟩

end PlanarBoxWitness

end EuclideanSpace

end Papers.arxiv_2502_00746
