module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, Ryszard Szwarc,
   "Indeterminate Jacobi operators II", arXiv:2510.04690, https://arxiv.org/abs/2510.04690v2, DOI:
   https://doi.org/10.1007/s43036-026-00537-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04690.Operators
public import Mathlib.Analysis.Complex.CauchyIntegral

import TauCeti.Analysis.Complex.UniformLimit

/-!
# Deficiency Indices $(1, 1)$ and Entire $\ell^2$-Eigensolutions $\mathfrak{p}_z, \mathfrak{q}_z$

This module develops the $\ell^2$-solution theory of the indeterminate Jacobi operator
$T = \overline{(J, \mathcal{F})}$ from Section 1 of `arXiv:2510.04690`
(`besz10.tex:99-123, 160-164`):

1. Rank-1 bound on the deficiency subspaces $K_z(T) = \ker(T^* - z I)$, conjugation symmetry
   between $K_+(T)$ and $K_-(T)$, and exact deficiency indices $(1, 1)$ under indeterminacy.
2. Membership $\mathfrak{p}_i, \mathfrak{q}_i \in \ell^2$ derived from indeterminacy via Bessel's
   inequality applied to `secondKindPoly_aeval_eq_integral_div`.
3. Discrete Grönwall uniform-on-compacts domination of $|p_n(z)|^2$ and $|q_n(z)|^2$, proving
   $\mathfrak{p}_z, \mathfrak{q}_z \in \ell^2$ for all $z \in \mathbb{C}$, locally uniform series
   convergence, holomorphicity (`AnalyticOnNhd`), continuity of norms, and the maximal-operator
   eigenequations $T^* \mathfrak{p}_z = z \mathfrak{p}_z$ and
   $T^* \mathfrak{q}_z = e_0 + z \mathfrak{q}_z$.

## Main declarations

* `Papers.arxiv_2510_04690.deficiencyIndexPlus_eq_one_of_isIndeterminate`,
  `Papers.arxiv_2510_04690.deficiencyIndexMinus_eq_one_of_isIndeterminate`: deficiency indices
  $(1, 1)$ in the indeterminate case.
* `Papers.arxiv_2510_04690.memℓp_orthoPoly_of_isIndeterminate`,
  `Papers.arxiv_2510_04690.memℓp_secondKindPoly_of_isIndeterminate`.
* `Papers.arxiv_2510_04690.vecP`, `Papers.arxiv_2510_04690.vecQ`: $\mathfrak{p}_z,
  \mathfrak{q}_z \in \ell^2$ (`besz10.tex:119`).
* `Papers.arxiv_2510_04690.differentiable_vecP`, `Papers.arxiv_2510_04690.differentiable_vecQ`,
  `Papers.arxiv_2510_04690.continuous_norm_vecP`,
  `Papers.arxiv_2510_04690.continuous_norm_vecQ`.
* `Papers.arxiv_2510_04690.vecP_mem_adjoint_domain`,
  `Papers.arxiv_2510_04690.adjoint_jacobiClosure_vecP`,
  `Papers.arxiv_2510_04690.vecQ_mem_adjoint_domain`,
  `Papers.arxiv_2510_04690.adjoint_jacobiClosure_vecQ` (`eq:p,q`).

## Source correspondence

Corresponds to `besz10.tex` (`arXiv:2510.04690`):
* Section 1 (`besz10.tex:99-100, 118-123, 160-164`): deficiency indices $(1, 1)$, `vecP`, `vecQ`,
  continuity/positivity of norms, and `eq:p,q`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04690

open MeasureTheory Polynomial JacobiOperator Filter Metric
open scoped ENNReal InnerProductSpace LinearPMap Topology

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

/-! ### Deficiency Subspaces and Indices $(1, 1)$ -/

/-- Any formal eigensolution of $\tau_{a,b}^+ u = z u$ is uniquely determined by $u_0$ as
$u_n = u_0 p_n(z)$. -/
theorem eq_smul_orthoPoly_of_halfLineFormalDiff_eq_smul {a b : ℕ → ℝ} (ha : ∀ n, a n ≠ 0)
    {u : ℕ → ℂ} {z : ℂ} (hu : ∀ n, halfLineFormalDiff a b u n = z * u n) (n : ℕ) :
    u n = u 0 * aeval z (orthoPoly a b n) := by
  let v : ℕ → ℂ := fun k ↦ u k - u 0 * aeval z (orthoPoly a b k)
  have hv0 : v 0 = 0 := by simp [v, orthoPoly_zero]
  have hv : ∀ k, halfLineFormalDiff a b v k = z * v k := fun k ↦ by
    have hv_eq : v = u + (-u 0) • (fun j ↦ aeval z (orthoPoly a b j)) := by
      ext j; simp [v, sub_eq_add_neg]
    rw [hv_eq, halfLineFormalDiff_add, halfLineFormalDiff_smul, hu k,
      halfLineFormalDiff_orthoPoly b ha z k]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact sub_eq_zero.mp (eq_zero_of_halfLineFormalDiff_eq_smul_of_zero ha hv hv0 n)

private lemma adjoint_jacobiClosure_apply (a b : ℕ → ℝ) {u : ℓ²}
    (hu : u ∈ (jacobiClosure a b)†.domain) (hu' : u ∈ (maximalHalfLineJacobi a b).domain) :
    (jacobiClosure a b)† ⟨u, hu⟩ = maximalHalfLineJacobi a b ⟨u, hu'⟩ :=
  (show ∀ (S : ℓ² →ₗ.[ℂ] ℓ²) (hS : S = maximalHalfLineJacobi a b) (h₁ : u ∈ S.domain),
      S ⟨u, h₁⟩ = maximalHalfLineJacobi a b ⟨u, hS ▸ h₁⟩ by
    rintro _ rfl _; rfl)
    _ (adjoint_jacobiClosure_eq_maximal a b) hu

/-- Characterization of the deficiency subspace $K_z(T) = \ker(T^* - z I)$. -/
theorem mem_deficiencySubspace_jacobiClosure_iff (a b : ℕ → ℝ) (z : ℂ) (u : ℓ²) :
    u ∈ (jacobiClosure a b).deficiencySubspace z ↔
      ∀ n, halfLineFormalDiff a b (u : ℕ → ℂ) n = z * u n := by
  rw [LinearPMap.mem_deficiencySubspace_iff]
  constructor
  · rintro ⟨hu, hTu⟩ n
    have hu' : u ∈ (maximalHalfLineJacobi a b).domain := by
      rwa [← adjoint_jacobiClosure_eq_maximal]
    have hmax : maximalHalfLineJacobi a b ⟨u, hu'⟩ = z • u := by
      rw [← adjoint_jacobiClosure_apply a b hu hu', hTu]
    have hcoord := congrArg (fun x : ℓ² ↦ x n) hmax
    simpa [maximalHalfLineJacobi_apply] using hcoord
  · intro hu
    have hfun : halfLineFormalDiff a b (u : ℕ → ℂ) = (z • u : ℕ → ℂ) := by
      ext n; exact hu n
    have hmem_max : u ∈ (maximalHalfLineJacobi a b).domain := by
      rw [mem_maximalHalfLineJacobi_domain_iff, hfun]
      exact (z • u).2
    have hmem : u ∈ (jacobiClosure a b)†.domain := by
      rwa [adjoint_jacobiClosure_eq_maximal]
    refine ⟨hmem, ?_⟩
    rw [adjoint_jacobiClosure_apply a b hmem hmem_max]
    ext n
    simpa [maximalHalfLineJacobi_apply] using hu n

private lemma rank_submodule_eq_one_of_nonzero {S : Submodule ℂ ℓ²} {v : ℓ²}
    (hvS : v ∈ S) (hv0 : v ≠ 0) (hspan : ∀ u ∈ S, ∃ c : ℂ, u = c • v) :
    Module.rank ℂ S = 1 := by
  let e : ℂ ≃ₗ[ℂ] S :=
    LinearEquiv.ofBijective
      { toFun := fun c ↦ c • ⟨v, hvS⟩
        map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ _
        map_smul' := fun r c ↦ by simp [smul_smul] }
      ⟨fun c₁ c₂ h ↦ by
          have h0 : ((c₁ - c₂) • v : ℓ²) = 0 := by
            have h' := congrArg Subtype.val h
            change c₁ • v = c₂ • v at h'
            rw [sub_smul, h', sub_self]
          rcases smul_eq_zero.mp h0 with hc | hv0'
          · exact sub_eq_zero.mp hc
          · exact absurd hv0' hv0,
        fun u ↦ by
          obtain ⟨c, hc⟩ := hspan (u : ℓ²) u.2
          exact ⟨c, Subtype.ext hc.symm⟩⟩
  rw [← e.rank_eq, CommSemiring.rank_self]

private lemma rank_deficiencySubspace_eq_one_of_ne_bot {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0)
    (z : ℂ) (hne : (jacobiClosure a b).deficiencySubspace z ≠ ⊥) :
    Module.rank ℂ ((jacobiClosure a b).deficiencySubspace z) = 1 := by
  obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hv0_coord : v 0 ≠ 0 := by
    intro h0
    apply hv0
    ext n
    have hform := (mem_deficiencySubspace_jacobiClosure_iff a b z v).mp hvS
    rw [eq_smul_orthoPoly_of_halfLineFormalDiff_eq_smul ha hform n, h0, zero_mul]
    rfl
  exact rank_submodule_eq_one_of_nonzero hvS hv0 fun u huS ↦ by
    refine ⟨u 0 / v 0, ?_⟩
    ext n
    have hu_form := (mem_deficiencySubspace_jacobiClosure_iff a b z u).mp huS
    have hv_form := (mem_deficiencySubspace_jacobiClosure_iff a b z v).mp hvS
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      eq_smul_orthoPoly_of_halfLineFormalDiff_eq_smul ha hu_form n,
      eq_smul_orthoPoly_of_halfLineFormalDiff_eq_smul ha hv_form n]
    field_simp [hv0_coord]

theorem rank_deficiencySubspace_le_one {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (z : ℂ) :
    Module.rank ℂ ((jacobiClosure a b).deficiencySubspace z) ≤ 1 := by
  by_cases hbot : (jacobiClosure a b).deficiencySubspace z = ⊥
  · rw [hbot, rank_bot]; exact zero_le_one
  · exact (rank_deficiencySubspace_eq_one_of_ne_bot b ha z hbot).le

theorem deficiencyIndexPlus_le_one {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) :
    (jacobiClosure a b).deficiencyIndexPlus ≤ 1 := by
  rw [LinearPMap.deficiencyIndexPlus_def, LinearPMap.deficiencyPlus_def]
  exact rank_deficiencySubspace_le_one b ha Complex.I

theorem deficiencyIndexMinus_le_one {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) :
    (jacobiClosure a b).deficiencyIndexMinus ≤ 1 := by
  rw [LinearPMap.deficiencyIndexMinus_def, LinearPMap.deficiencyMinus_def]
  exact rank_deficiencySubspace_le_one b ha (-Complex.I)

theorem conjVec_mem_deficiencyMinus_iff (a b : ℕ → ℝ) (u : ℓ²) :
    u ∈ (jacobiClosure a b).deficiencyPlus ↔
      conjVec u ∈ (jacobiClosure a b).deficiencyMinus := by
  rw [LinearPMap.deficiencyPlus_def, LinearPMap.deficiencyMinus_def,
    mem_deficiencySubspace_jacobiClosure_iff, mem_deficiencySubspace_jacobiClosure_iff]
  constructor
  · intro hu n
    have hconj := halfLineFormalDiff_conj a b (u : ℕ → ℂ) n
    have hc_eq : (fun k ↦ (starRingEnd ℂ) (u k)) = (conjVec u : ℕ → ℂ) := by
      ext k; simp [RCLike.star_def]
    rw [hc_eq] at hconj
    rw [hconj, hu n, map_mul, Complex.conj_I, conjVec_apply, RCLike.star_def]
  · intro hu n
    have hconj := halfLineFormalDiff_conj a b (conjVec u : ℕ → ℂ) n
    have hc_eq : (fun k ↦ (starRingEnd ℂ) (conjVec u k)) = (u : ℕ → ℂ) := by
      ext k; simp [RCLike.star_def]
    rw [hc_eq] at hconj
    rw [hconj, hu n, map_mul, map_neg, Complex.conj_I, neg_neg, conjVec_apply,
      RCLike.star_def, starRingEnd_self_apply]

theorem deficiencyPlus_eq_bot_iff_deficiencyMinus_eq_bot (a b : ℕ → ℝ) :
    (jacobiClosure a b).deficiencyPlus = ⊥ ↔ (jacobiClosure a b).deficiencyMinus = ⊥ := by
  have h0 : conjVec (0 : ℓ²) = 0 := by ext n; simp
  constructor
  · intro hbot
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hcu : conjVec u ∈ (jacobiClosure a b).deficiencyPlus := by
      rw [conjVec_mem_deficiencyMinus_iff, conjVec_conjVec]
      exact hu
    rw [hbot, Submodule.mem_bot] at hcu
    simpa [h0] using congrArg conjVec hcu
  · intro hbot
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hcu : conjVec u ∈ (jacobiClosure a b).deficiencyMinus :=
      (conjVec_mem_deficiencyMinus_iff a b u).mp hu
    rw [hbot, Submodule.mem_bot] at hcu
    simpa [h0] using congrArg conjVec hcu

private lemma not_isSelfAdjoint_jacobiClosure_of_isIndeterminate {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    ¬ IsSelfAdjoint (jacobiClosure a b) := by
  intro hsa
  rw [jacobiClosure_def] at hsa
  rw [isIndeterminate_def, ← isDeterminate_def] at hind
  exact hind (isDeterminate_of_isEssentiallySelfAdjoint ha
    ⟨dense_minimalHalfLineJacobi_domain a b, isClosable_minimalHalfLineJacobi a b, hsa⟩)

theorem deficiencyPlus_ne_bot_of_isIndeterminate {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) :
    (jacobiClosure a b).deficiencyPlus ≠ ⊥ := by
  intro hbot
  have hbot' : (jacobiClosure a b).deficiencyMinus = ⊥ :=
    (deficiencyPlus_eq_bot_iff_deficiencyMinus_eq_bot a b).mp hbot
  have hsa : IsSelfAdjoint (jacobiClosure a b) :=
    (LinearPMap.isSelfAdjoint_iff_deficiency_eq_bot (dense_jacobiClosure_domain a b)
      (jacobiClosure_isFormalAdjoint a b) (jacobiClosure_isClosed a b)).mpr ⟨hbot, hbot'⟩
  exact not_isSelfAdjoint_jacobiClosure_of_isIndeterminate ha hind hsa

theorem deficiencyIndexPlus_eq_one_of_isIndeterminate {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) :
    (jacobiClosure a b).deficiencyIndexPlus = 1 := by
  rw [LinearPMap.deficiencyIndexPlus_def, LinearPMap.deficiencyPlus_def]
  refine rank_deficiencySubspace_eq_one_of_ne_bot b (fun k ↦ (ha k).ne') Complex.I ?_
  rw [← LinearPMap.deficiencyPlus_def]
  exact deficiencyPlus_ne_bot_of_isIndeterminate ha hind

theorem deficiencyIndexMinus_eq_one_of_isIndeterminate {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) :
    (jacobiClosure a b).deficiencyIndexMinus = 1 := by
  rw [LinearPMap.deficiencyIndexMinus_def, LinearPMap.deficiencyMinus_def]
  refine rank_deficiencySubspace_eq_one_of_ne_bot b (fun k ↦ (ha k).ne') (-Complex.I) ?_
  rw [← LinearPMap.deficiencyMinus_def]
  intro hbot
  exact deficiencyPlus_ne_bot_of_isIndeterminate ha hind
    ((deficiencyPlus_eq_bot_iff_deficiencyMinus_eq_bot a b).mpr hbot)

/-! ### Square-Summability at $z = i$ from Indeterminacy -/

private lemma memℓp_orthoPoly_I_of_isIndeterminate {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) :
    Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2 := by
  have hne := deficiencyPlus_ne_bot_of_isIndeterminate ha hind
  obtain ⟨u, huS, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦ (ha k).ne'
  have hu_form := (mem_deficiencySubspace_jacobiClosure_iff a b Complex.I u).mp huS
  have hu0_coord : u 0 ≠ 0 := by
    intro h0
    apply hu0
    ext n
    rw [eq_smul_orthoPoly_of_halfLineFormalDiff_eq_smul ha0 hu_form n, h0, zero_mul]
    rfl
  have heq : (fun n ↦ aeval Complex.I (orthoPoly a b n)) =
      ((u 0)⁻¹ • u : ℕ → ℂ) := by
    ext n
    rw [Pi.smul_apply, smul_eq_mul, eq_smul_orthoPoly_of_halfLineFormalDiff_eq_smul ha0 hu_form n]
    field_simp [hu0_coord]
  rw [heq]
  exact ((u 0)⁻¹ • u).2

private lemma memℓp_secondKindPoly_of_memℓp_orthoPoly {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {z : ℂ} (hz : z.im ≠ 0) (hp : Memℓp (fun n ↦ aeval z (orthoPoly a b n)) 2) :
    Memℓp (fun n ↦ aeval z (secondKindPoly a b n)) 2 := by
  obtain ⟨μ, hμ⟩ := momentSet_nonempty b ha
  have _ : IsFiniteMeasure μ := (mem_momentSet_iff.mp hμ).isFiniteMeasure
  let f : ℝ → ℂ := fun x ↦ (z - (x : ℂ))⁻¹
  have hf_cont : Continuous f :=
    (continuous_const.sub Complex.continuous_ofReal).inv₀ fun x h ↦
      hz (by simpa using congrArg Complex.im h)
  have hf_bound : ∀ x : ℝ, ‖f x‖ ≤ |z.im|⁻¹ := fun x ↦ by
    rw [norm_inv]
    exact inv_anti₀ (abs_pos.mpr hz) (by simpa using Complex.abs_im_le_norm (z - (x : ℂ)))
  have hf_mem : MemLp f 2 μ :=
    MemLp.of_bound hf_cont.measurable.aestronglyMeasurable |z.im|⁻¹ (Eventually.of_forall hf_bound)
  let fLp : Lp ℂ 2 μ := hf_mem.toLp f
  let c₀ : ℂ := ∫ x : ℝ, f x ∂μ
  let g : ℕ → ℂ := fun n ↦ ⟪polyIsometry ha hμ (lp.single 2 n (1 : ℂ)), fLp⟫_ℂ
  have horth : Orthonormal ℂ (fun n : ℕ ↦ polyIsometry ha hμ (lp.single 2 n (1 : ℂ))) := by
    rw [orthonormal_iff_ite]
    intro m n
    rw [(polyIsometry ha hμ).inner_map_map, lp.inner_single_left]
    split_ifs with hmn
    · subst hmn; simp
    · simp [Ne.symm hmn]
  have hg_sum : Summable (fun n ↦ ‖g n‖ ^ 2) := by
    refine summable_of_sum_range_le (c := ‖fLp‖ ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
    exact horth.sum_inner_products_le fLp
  have hg_mem : Memℓp g 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa using hg_sum
  have hsub : (fun n ↦ aeval z (secondKindPoly a b n)) =
      fun n ↦ c₀ * aeval z (orthoPoly a b n) - g n := by
    ext n
    have hq := secondKindPoly_aeval_eq_integral_div ha hμ n hz
    have hsplit : (fun x : ℝ ↦ (aeval z (orthoPoly a b n) -
        (((orthoPoly a b n).eval x : ℝ) : ℂ)) / (z - (x : ℂ))) =
        fun x : ℝ ↦ aeval z (orthoPoly a b n) * f x -
          (((orthoPoly a b n).eval x : ℝ) : ℂ) * f x := by
      ext x; simp only [f, div_eq_mul_inv, sub_mul]
    have hInt1 : Integrable (fun x : ℝ ↦ aeval z (orthoPoly a b n) * f x) μ :=
      (hf_mem.integrable one_le_two).const_mul _
    have hInt2 : Integrable (fun x : ℝ ↦ (((orthoPoly a b n).eval x : ℝ) : ℂ) * f x) μ := by
      have hp_int := (integral_eval_eq_favardFunctional_of_mem_momentSet hμ
        (orthoPoly a b n * orthoPoly a b n)).1
      have hp_mem : MemLp (fun x : ℝ ↦ (((orthoPoly a b n).eval x : ℝ) : ℂ)) 2 μ := by
        refine (memLp_two_iff_integrable_sq_norm
          ((Complex.continuous_ofReal.comp
            (orthoPoly a b n).continuous).measurable).aestronglyMeasurable).mpr ?_
        refine hp_int.congr (Eventually.of_forall fun x ↦ ?_)
        change (orthoPoly a b n * orthoPoly a b n).eval x =
          ‖(((orthoPoly a b n).eval x : ℝ) : ℂ)‖ ^ 2
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, eval_mul, sq]
      exact (hp_mem.integrable_mul hf_mem).congr (Eventually.of_forall fun x ↦ by
        simp only [Pi.mul_apply])
    have hg_eq : g n = ∫ x : ℝ, (((orthoPoly a b n).eval x : ℝ) : ℂ) * f x ∂μ := by
      dsimp only [g]
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [polyIsometry_single_ae ha hμ n, hf_mem.coeFn_toLp] with x hpx hfx
      rw [hpx, hfx, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    rw [hq, hsplit, integral_sub hInt1 hInt2, integral_const_mul, mul_comm (aeval z _), hg_eq]
  rw [hsub]
  have hp_smul : Memℓp (c₀ • fun n ↦ aeval z (orthoPoly a b n)) 2 := hp.const_smul c₀
  exact hp_smul.sub hg_mem

private lemma memℓp_secondKindPoly_I_of_isIndeterminate {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) :
    Memℓp (fun n ↦ aeval Complex.I (secondKindPoly a b n)) 2 :=
  memℓp_secondKindPoly_of_memℓp_orthoPoly ha (by simp)
    (memℓp_orthoPoly_I_of_isIndeterminate ha hind)

/-! ### Discrete Grönwall Uniform-on-Compacts Propagation -/

private lemma norm_add_sq_le_two_mul {x y : ℂ} :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have h2 : (‖x‖ + ‖y‖) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

private lemma norm_sub_sq_le_two_mul {x y : ℂ} :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  rw [sub_eq_add_neg]
  simpa only [norm_neg] using norm_add_sq_le_two_mul (x := x) (y := -y)

private lemma uniform_dom_closedBall {a : ℕ → ℝ} (b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (w : ℂ)
    (hpw : Memℓp (fun n ↦ aeval w (orthoPoly a b n)) 2)
    (hqw : Memℓp (fun n ↦ aeval w (secondKindPoly a b n)) 2) (R : ℝ) :
    let u : ℕ → ℝ := fun n ↦ ‖aeval w (orthoPoly a b n)‖ ^ 2 + ‖aeval w (secondKindPoly a b n)‖ ^ 2
    Summable u ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, ‖z - w‖ ≤ R → ∀ n : ℕ,
      ‖aeval z (orthoPoly a b n)‖ ^ 2 ≤ K * u n ∧
      ‖aeval z (secondKindPoly a b n)‖ ^ 2 ≤ K * u n := by
  intro u
  have hpu : Summable (fun n ↦ ‖aeval w (orthoPoly a b n)‖ ^ 2) := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hpw
  have hqu : Summable (fun n ↦ ‖aeval w (secondKindPoly a b n)‖ ^ 2) := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hqw
  have hu_sum : Summable u := hpu.add hqu
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  let U : ℝ := ∑' n, u n
  have hU_nonneg : 0 ≤ U := tsum_nonneg hu_nonneg
  let C : ℝ := max (4 * R ^ 2 * U) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC_ge : 4 * R ^ 2 * U ≤ C := le_max_left _ _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  let M : ℝ := 2 * Real.exp (C * U)
  have hM_nonneg : 0 ≤ M := by positivity
  let K : ℝ := 2 + C * M
  have hK_nonneg : 0 ≤ K := by positivity
  refine ⟨hu_sum, K, hK_nonneg, fun z hz n ↦ ?_⟩
  have hkernel : ∀ m : ℕ, ∑ k ∈ Finset.range m,
      ‖aeval w (secondKindPoly a b m) * aeval w (orthoPoly a b k) -
        aeval w (orthoPoly a b m) * aeval w (secondKindPoly a b k)‖ ^ 2 ≤ 2 * U * u m := by
    intro m
    calc ∑ k ∈ Finset.range m,
          ‖aeval w (secondKindPoly a b m) * aeval w (orthoPoly a b k) -
            aeval w (orthoPoly a b m) * aeval w (secondKindPoly a b k)‖ ^ 2
        ≤ ∑ k ∈ Finset.range m,
            (2 * (‖aeval w (secondKindPoly a b m)‖ ^ 2 * ‖aeval w (orthoPoly a b k)‖ ^ 2) +
              2 * (‖aeval w (orthoPoly a b m)‖ ^ 2 *
                ‖aeval w (secondKindPoly a b k)‖ ^ 2)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          simpa only [norm_mul, mul_pow] using norm_sub_sq_le_two_mul
            (x := aeval w (secondKindPoly a b m) * aeval w (orthoPoly a b k))
            (y := aeval w (orthoPoly a b m) * aeval w (secondKindPoly a b k))
      _ = 2 * ‖aeval w (secondKindPoly a b m)‖ ^ 2 *
              ∑ k ∈ Finset.range m, ‖aeval w (orthoPoly a b k)‖ ^ 2 +
            2 * ‖aeval w (orthoPoly a b m)‖ ^ 2 *
              ∑ k ∈ Finset.range m, ‖aeval w (secondKindPoly a b k)‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          simp only [← Finset.mul_sum, mul_assoc]
      _ ≤ 2 * ‖aeval w (secondKindPoly a b m)‖ ^ 2 * U +
            2 * ‖aeval w (orthoPoly a b m)‖ ^ 2 * U := by
          have hp_le : ∑ k ∈ Finset.range m, ‖aeval w (orthoPoly a b k)‖ ^ 2 ≤ U :=
            (Finset.sum_le_sum fun k _ ↦ le_add_of_nonneg_right (sq_nonneg _)).trans
              (hu_sum.sum_le_tsum _ fun _ _ ↦ hu_nonneg _)
          have hq_le : ∑ k ∈ Finset.range m, ‖aeval w (secondKindPoly a b k)‖ ^ 2 ≤ U :=
            (Finset.sum_le_sum fun k _ ↦ le_add_of_nonneg_left (sq_nonneg _)).trans
              (hu_sum.sum_le_tsum _ fun _ _ ↦ hu_nonneg _)
          exact add_le_add
            (mul_le_mul_of_nonneg_left hp_le (by positivity))
            (mul_le_mul_of_nonneg_left hq_le (by positivity))
      _ = 2 * U * u m := by dsimp only [u]; ring
  have hbound_of : ∀ (P : ℕ → ℝ[X])
      (hPw : ∀ m, ‖aeval w (P m)‖ ^ 2 ≤ u m)
      (hvar : ∀ m z, aeval z (P m) = aeval w (P m) + (z - w) * ∑ k ∈ Finset.range m,
        (aeval w (secondKindPoly a b m) * aeval w (orthoPoly a b k) -
          aeval w (orthoPoly a b m) * aeval w (secondKindPoly a b k)) * aeval z (P k)),
      ∀ z : ℂ, ‖z - w‖ ≤ R → ∀ n : ℕ, ‖aeval z (P n)‖ ^ 2 ≤ K * u n := by
    intro P hPw hvar z hz n
    have hstep : ∀ m, ‖aeval z (P m)‖ ^ 2 ≤ 2 * u m +
        4 * R ^ 2 * U * u m * ∑ k ∈ Finset.range m, ‖aeval z (P k)‖ ^ 2 := fun m ↦ by
      let Ssum : ℂ := ∑ k ∈ Finset.range m,
        (aeval w (secondKindPoly a b m) * aeval w (orthoPoly a b k) -
          aeval w (orthoPoly a b m) * aeval w (secondKindPoly a b k)) * aeval z (P k)
      have h1 : ‖Ssum‖ ≤ ∑ k ∈ Finset.range m,
          ‖aeval w (secondKindPoly a b m) * aeval w (orthoPoly a b k) -
            aeval w (orthoPoly a b m) * aeval w (secondKindPoly a b k)‖ *
            ‖aeval z (P k)‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ norm_mul _ _)
      have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m)
          (fun k ↦ ‖aeval w (secondKindPoly a b m) * aeval w (orthoPoly a b k) -
            aeval w (orthoPoly a b m) * aeval w (secondKindPoly a b k)‖)
          (fun k ↦ ‖aeval z (P k)‖))
      have hcs : ‖Ssum‖ ^ 2 ≤
          (2 * U * u m) * ∑ k ∈ Finset.range m, ‖aeval z (P k)‖ ^ 2 :=
        h2.trans (mul_le_mul_of_nonneg_right (hkernel m) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hzw_sq : ‖z - w‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      rw [hvar m z]
      calc ‖aeval w (P m) + (z - w) * Ssum‖ ^ 2
          ≤ 2 * ‖aeval w (P m)‖ ^ 2 + 2 * (‖z - w‖ ^ 2 * ‖Ssum‖ ^ 2) := by
            simpa only [norm_mul, mul_pow] using norm_add_sq_le_two_mul
              (x := aeval w (P m)) (y := (z - w) * Ssum)
        _ ≤ 2 * u m + 2 * (R ^ 2 *
              ((2 * U * u m) * ∑ k ∈ Finset.range m, ‖aeval z (P k)‖ ^ 2)) := by
            refine add_le_add (mul_le_mul_of_nonneg_left (hPw m) (by norm_num)) ?_
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hzw_sq hcs (sq_nonneg _) (sq_nonneg R)) (by norm_num)
        _ = 2 * u m +
              4 * R ^ 2 * U * u m * ∑ k ∈ Finset.range m, ‖aeval z (P k)‖ ^ 2 := by
            ring
    have hind : ∀ k, ∑ j ∈ Finset.range k, ‖aeval z (P j)‖ ^ 2 + 2 ≤
        2 * Real.exp (C * ∑ j ∈ Finset.range k, u j) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hSk_nonneg : 0 ≤ ∑ j ∈ Finset.range k, ‖aeval z (P j)‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hfk := hstep k
        have hfk' : ‖aeval z (P k)‖ ^ 2 ≤
            2 * (C * u k) + C * u k * ∑ j ∈ Finset.range k, ‖aeval z (P j)‖ ^ 2 := by
          have h1 : 2 * u k ≤ 2 * (C * u k) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hu_nonneg k) hC1) (by norm_num)
          have h2 : 4 * R ^ 2 * U * u k * ∑ j ∈ Finset.range k, ‖aeval z (P j)‖ ^ 2 ≤
              C * u k * ∑ j ∈ Finset.range k, ‖aeval z (P j)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_ge (hu_nonneg k)) hSk_nonneg
          linarith
        have hexp : 1 + C * u k ≤ Real.exp (C * u k) := by
          linarith [Real.add_one_le_exp (C * u k)]
        calc ∑ j ∈ Finset.range (k + 1), ‖aeval z (P j)‖ ^ 2 + 2
            = (∑ j ∈ Finset.range k, ‖aeval z (P j)‖ ^ 2 + 2) + ‖aeval z (P k)‖ ^ 2 := by
                rw [Finset.sum_range_succ]; ring
          _ ≤ (1 + C * u k) * (∑ j ∈ Finset.range k, ‖aeval z (P j)‖ ^ 2 + 2) := by linarith
          _ ≤ Real.exp (C * u k) * (∑ j ∈ Finset.range k, ‖aeval z (P j)‖ ^ 2 + 2) :=
              mul_le_mul_of_nonneg_right hexp (by linarith)
          _ ≤ Real.exp (C * u k) * (2 * Real.exp (C * ∑ j ∈ Finset.range k, u j)) :=
              mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
          _ = 2 * Real.exp (C * ∑ j ∈ Finset.range (k + 1), u j) := by
              rw [Finset.sum_range_succ, mul_comm (Real.exp (C * u k)), mul_assoc,
                ← Real.exp_add, mul_add]
              congr 2
              dsimp only [u]
              ring
    have hsum_U : ∑ j ∈ Finset.range n, u j ≤ U :=
      hu_sum.sum_le_tsum (Finset.range n) fun _ _ ↦ hu_nonneg _
    have hexp_le : 2 * Real.exp (C * ∑ j ∈ Finset.range n, u j) ≤ M :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_U hC_pos.le))
        (by norm_num)
    have hM : ∑ j ∈ Finset.range n, ‖aeval z (P j)‖ ^ 2 ≤ M := by linarith [hind n]
    calc ‖aeval z (P n)‖ ^ 2
        ≤ 2 * u n + 4 * R ^ 2 * U * u n * ∑ k ∈ Finset.range n, ‖aeval z (P k)‖ ^ 2 := hstep n
      _ ≤ 2 * u n + C * u n * M :=
          add_le_add le_rfl (mul_le_mul
            (mul_le_mul_of_nonneg_right hC_ge (hu_nonneg n)) hM
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hC_pos.le (hu_nonneg n)))
      _ = K * u n := by dsimp only [K]; ring
  exact ⟨hbound_of (orthoPoly a b) (fun m ↦ le_add_of_nonneg_right (sq_nonneg _))
      (fun m z ↦ orthoPoly_aeval_eq_sum b ha m z w) z hz n,
    hbound_of (secondKindPoly a b) (fun m ↦ le_add_of_nonneg_left (sq_nonneg _))
      (fun m z ↦ secondKindPoly_aeval_eq_sum b ha m z w) z hz n⟩

/-! ### Canonical $\ell^2$-Solutions $\mathfrak{p}_z, \mathfrak{q}_z$ and Holomorphicity -/

/-- Propagation of $\ell^2$-summability of $(p_n(z))_{n \ge 0}$ from any point $w \in \mathbb{C}$
where both $(p_n(w))$ and $(q_n(w))$ lie in $\ell^2$ to all $z \in \mathbb{C}$. -/
theorem memℓp_orthoPoly_of_memℓp_at {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) {w : ℂ}
    (hpw : Memℓp (fun n ↦ aeval w (orthoPoly a b n)) 2)
    (hqw : Memℓp (fun n ↦ aeval w (secondKindPoly a b n)) 2) (z : ℂ) :
    Memℓp (fun n ↦ aeval z (orthoPoly a b n)) 2 := by
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦ (ha k).ne'
  obtain ⟨hu, K, _, hbound⟩ := uniform_dom_closedBall b ha0 w hpw hqw ‖z - w‖
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun n ↦ (hbound z le_rfl n).1) (hu.mul_left K)

/-- Under indeterminacy, $(p_n(z))_{n \ge 0} \in \ell^2(\mathbb{N}; \mathbb{C})$ for every
$z \in \mathbb{C}$. -/
theorem memℓp_orthoPoly_of_isIndeterminate {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (z : ℂ) :
    Memℓp (fun n ↦ aeval z (orthoPoly a b n)) 2 := by
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦ (ha k).ne'
  obtain ⟨hu, K, _, hbound⟩ := uniform_dom_closedBall b ha0 Complex.I
    (memℓp_orthoPoly_I_of_isIndeterminate ha hind)
    (memℓp_secondKindPoly_I_of_isIndeterminate ha hind) ‖z - Complex.I‖
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun n ↦ (hbound z le_rfl n).1) (hu.mul_left K)

/-- Under indeterminacy, $(q_n(z))_{n \ge 0} \in \ell^2(\mathbb{N}; \mathbb{C})$ for every
$z \in \mathbb{C}$. -/
theorem memℓp_secondKindPoly_of_isIndeterminate {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (z : ℂ) :
    Memℓp (fun n ↦ aeval z (secondKindPoly a b n)) 2 := by
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦ (ha k).ne'
  obtain ⟨hu, K, _, hbound⟩ := uniform_dom_closedBall b ha0 Complex.I
    (memℓp_orthoPoly_I_of_isIndeterminate ha hind)
    (memℓp_secondKindPoly_I_of_isIndeterminate ha hind) ‖z - Complex.I‖
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun n ↦ (hbound z le_rfl n).2) (hu.mul_left K)

/-- The canonical $\ell^2$-solution vector $\mathfrak{p}_z = (p_n(z))_{n \ge 0}$ (`besz10.tex:119`).
-/
def vecP (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (z : ℂ) : ℓ² :=
  ⟨fun n ↦ aeval z (orthoPoly a b n), memℓp_orthoPoly_of_isIndeterminate ha hind z⟩

/-- The canonical $\ell^2$-solution vector $\mathfrak{q}_z = (q_n(z))_{n \ge 0}$ (`besz10.tex:119`).
-/
def vecQ (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (z : ℂ) : ℓ² :=
  ⟨fun n ↦ aeval z (secondKindPoly a b n), memℓp_secondKindPoly_of_isIndeterminate ha hind z⟩

@[simp]
lemma vecP_apply (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (z : ℂ) (n : ℕ) :
    vecP a b ha hind z n = aeval z (orthoPoly a b n) := by rfl

@[simp]
lemma vecQ_apply (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (z : ℂ) (n : ℕ) :
    vecQ a b ha hind z n = aeval z (secondKindPoly a b n) := by rfl

@[simp]
lemma conjVec_vecP (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (z : ℂ) :
    conjVec (vecP a b ha hind z) = vecP a b ha hind (star z) := by
  ext n
  simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]

@[simp]
lemma conjVec_vecQ (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (z : ℂ) :
    conjVec (vecQ a b ha hind z) = vecQ a b ha hind (star z) := by
  ext n
  simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]

lemma one_le_norm_vecP (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (z : ℂ) :
    1 ≤ ‖vecP a b ha hind z‖ := by
  have h0 : ‖vecP a b ha hind z 0‖ ≤ ‖vecP a b ha hind z‖ :=
    lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (vecP a b ha hind z) 0
  simpa [orthoPoly_zero] using h0

lemma vecP_ne_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (z : ℂ) :
    vecP a b ha hind z ≠ 0 := by
  intro h0
  have h1 := one_le_norm_vecP a b ha hind z
  rw [h0, norm_zero] at h1
  linarith

lemma inv_a0_le_norm_vecQ (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (z : ℂ) : (a 0)⁻¹ ≤ ‖vecQ a b ha hind z‖ := by
  have h1 : ‖vecQ a b ha hind z 1‖ ≤ ‖vecQ a b ha hind z‖ :=
    lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (vecQ a b ha hind z) 1
  simpa [secondKindPoly_one, aeval_C, abs_of_pos (ha 0)] using h1

lemma norm_vecQ_pos (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (z : ℂ) :
    0 < ‖vecQ a b ha hind z‖ :=
  (inv_pos.mpr (ha 0)).trans_le (inv_a0_le_norm_vecQ a b ha hind z)

lemma vecQ_ne_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (z : ℂ) :
    vecQ a b ha hind z ≠ 0 :=
  norm_pos_iff.mp (norm_vecQ_pos a b ha hind z)

private def polyPartial (P : ℕ → ℝ[X]) (N : ℕ) (z : ℂ) : ℓ² :=
  ∑ k ∈ Finset.range N, aeval z (P k) • lp.single 2 k (1 : ℂ)

private lemma polyPartial_apply (P : ℕ → ℝ[X]) (N : ℕ) (z : ℂ) (n : ℕ) :
    polyPartial P N z n = if n < N then aeval z (P n) else 0 := by
  classical
  simp only [polyPartial, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases hn : n < N
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn
      rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 k 1 (Ne.symm hkn), mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr hn) hmem
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : n ≠ k := by rw [Finset.mem_range] at hk; omega
    rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 k 1 hkn, mul_zero]

/-- Finite truncation of $\mathfrak{p}_z$ of length $N$. -/
def vecP_partial (a b : ℕ → ℝ) (N : ℕ) (z : ℂ) : ℓ² :=
  polyPartial (orthoPoly a b) N z

lemma vecP_partial_def (a b : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    vecP_partial a b N z =
      ∑ k ∈ Finset.range N, aeval z (orthoPoly a b k) • lp.single 2 k (1 : ℂ) := by rfl

@[simp]
lemma vecP_partial_apply (a b : ℕ → ℝ) (N : ℕ) (z : ℂ) (n : ℕ) :
    vecP_partial a b N z n = if n < N then aeval z (orthoPoly a b n) else 0 :=
  polyPartial_apply _ N z n

/-- Finite truncation of $\mathfrak{q}_z$ of length $N$. -/
def vecQ_partial (a b : ℕ → ℝ) (N : ℕ) (z : ℂ) : ℓ² :=
  polyPartial (secondKindPoly a b) N z

lemma vecQ_partial_def (a b : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    vecQ_partial a b N z =
      ∑ k ∈ Finset.range N, aeval z (secondKindPoly a b k) • lp.single 2 k (1 : ℂ) := by rfl

@[simp]
lemma vecQ_partial_apply (a b : ℕ → ℝ) (N : ℕ) (z : ℂ) (n : ℕ) :
    vecQ_partial a b N z n = if n < N then aeval z (secondKindPoly a b n) else 0 :=
  polyPartial_apply _ N z n

private lemma differentiable_aeval_poly (P : ℝ[X]) :
    Differentiable ℂ (fun z : ℂ ↦ aeval z P) := by
  have heq : (fun z : ℂ ↦ aeval z P) = fun z : ℂ ↦ (P.map (algebraMap ℝ ℂ)).eval z := by
    ext z; rw [aeval_def, eval_map]
  rw [heq]
  exact (P.map (algebraMap ℝ ℂ)).differentiable

private lemma tendsto_tail_tsum_nonneg {u : ℕ → ℝ} (hu_nonneg : ∀ n, 0 ≤ u n) (hu : Summable u) :
    Tendsto (fun N : ℕ ↦ ∑' n : ℕ, if N ≤ n then u n else 0) atTop (𝓝 0) := by
  have hsum_split : ∀ N : ℕ, ∑' n : ℕ, (if N ≤ n then u n else 0) =
      (∑' n : ℕ, u n) - ∑ k ∈ Finset.range N, u k := fun N ↦ by
    have h1 : Summable (fun n : ℕ ↦ if n < N then u n else 0) :=
      summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ by
        rw [Finset.mem_range] at hn
        simp only [hn, ↓reduceIte]
    have h2 : Summable (fun n : ℕ ↦ if N ≤ n then u n else 0) :=
      Summable.of_nonneg_of_le (fun n ↦ by by_cases hn : N ≤ n <;> simp [hn, hu_nonneg n])
        (fun n ↦ by by_cases hn : N ≤ n <;> simp [hn, hu_nonneg n]) hu
    have hadd : (fun n : ℕ ↦ (if n < N then u n else 0) + (if N ≤ n then u n else 0)) = u := by
      ext n
      by_cases hn : n < N
      · simp [hn, not_le.mpr hn]
      · simp [hn, not_lt.mp hn]
    have hts := h1.tsum_add h2
    rw [hadd] at hts
    have hfin : ∑' n : ℕ, (if n < N then u n else 0) = ∑ k ∈ Finset.range N, u k := by
      rw [tsum_eq_sum (s := Finset.range N)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [Finset.mem_range.mp hk, ↓reduceIte]
      · intro k hk
        rw [Finset.mem_range] at hk
        simp only [hk, ↓reduceIte]
    linarith
  simp_rw [hsum_split]
  have hlim := hu.hasSum.tendsto_sum_nat
  simpa only [sub_self] using (tendsto_const_nhds (x := ∑' n : ℕ, u n)).sub hlim

private lemma tendstoUniformlyOn_polyPartial {P : ℕ → ℝ[X]} {u : ℕ → ℝ} (hu : Summable u)
    (hu_nonneg : ∀ n, 0 ≤ u n) (K : ℝ) (vec : ℂ → ℓ²)
    (hvec : ∀ z n, vec z n = aeval z (P n)) (R : ℝ)
    (hbound : ∀ z : ℂ, z ∈ ball (0 : ℂ) R → ∀ n : ℕ, ‖aeval z (P n)‖ ^ 2 ≤ K * u n) :
    TendstoUniformlyOn (polyPartial P) vec atTop (ball (0 : ℂ) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htail : Tendsto (fun N : ℕ ↦ K * ∑' n : ℕ, if N ≤ n then u n else 0) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_tail_tsum_nonneg hu_nonneg hu)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp htail).2 (ε ^ 2) (sq_pos_of_pos hε))
  refine eventually_atTop.mpr ⟨N₀, fun N hN z hz ↦ ?_⟩
  rw [dist_eq_norm]
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
  have hnorm_sq : ‖vec z - polyPartial P N z‖ ^ 2 =
      ∑' n : ℕ, if N ≤ n then ‖aeval z (P n)‖ ^ 2 else 0 := by
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (vec z - polyPartial P N z)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
    rw [h2]
    refine tsum_congr fun n ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, hvec z n, polyPartial_apply]
    by_cases hn : N ≤ n
    · simp only [not_lt.mpr hn, hn, ↓reduceIte, sub_zero]
    · simp only [not_le.mp hn, hn, ↓reduceIte, sub_self, norm_zero, zero_pow two_ne_zero]
  have hsum_z : Summable (fun n : ℕ ↦ ‖aeval z (P n)‖ ^ 2) := by
    have hm : Memℓp (vec z : ℕ → ℂ) 2 := (vec z).2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hm
    simpa [hvec z] using hm
  have htail_z : Summable (fun n : ℕ ↦ if N ≤ n then ‖aeval z (P n)‖ ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun n ↦ by by_cases hn : N ≤ n <;> simp [hn])
      (fun n ↦ by by_cases hn : N ≤ n <;> simp [hn]) hsum_z
  have htail_u : Summable (fun n : ℕ ↦ K * if N ≤ n then u n else 0) :=
    (Summable.of_nonneg_of_le (fun n ↦ by by_cases hn : N ≤ n <;> simp [hn, hu_nonneg n])
      (fun n ↦ by by_cases hn : N ≤ n <;> simp [hn, hu_nonneg n]) hu).mul_left K
  rw [hnorm_sq]
  calc ∑' n : ℕ, (if N ≤ n then ‖aeval z (P n)‖ ^ 2 else 0)
      ≤ ∑' n : ℕ, (K * if N ≤ n then u n else 0) :=
        htail_z.tsum_le_tsum (fun n ↦ by
          by_cases hn : N ≤ n
          · simp only [hn, ↓reduceIte]; exact hbound z hz n
          · simp [hn]) htail_u
    _ = K * ∑' n : ℕ, (if N ≤ n then u n else 0) := tsum_mul_left
    _ < ε ^ 2 := hN₀ N hN

theorem tendstoUniformlyOn_vecP_partial {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (R : ℝ) :
    TendstoUniformlyOn (vecP_partial a b) (vecP a b ha hind) atTop (ball (0 : ℂ) R) := by
  let R' : ℝ := max R 0 + ‖Complex.I‖
  obtain ⟨hu, K, _, hbound⟩ := uniform_dom_closedBall b (fun k ↦ (ha k).ne') Complex.I
    (memℓp_orthoPoly_I_of_isIndeterminate ha hind)
    (memℓp_secondKindPoly_I_of_isIndeterminate ha hind) R'
  refine tendstoUniformlyOn_polyPartial hu (fun _ ↦ by positivity) K (vecP a b ha hind)
    (vecP_apply a b ha hind) R fun z hz n ↦ (hbound z ?_ n).1
  have hzR : ‖z‖ < R := by simpa [mem_ball_zero_iff] using hz
  calc ‖z - Complex.I‖ ≤ ‖z‖ + ‖Complex.I‖ := norm_sub_le z Complex.I
    _ ≤ max R 0 + ‖Complex.I‖ := add_le_add (hzR.le.trans (le_max_left R 0)) le_rfl

theorem tendstoUniformlyOn_vecQ_partial {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (R : ℝ) :
    TendstoUniformlyOn (vecQ_partial a b) (vecQ a b ha hind) atTop (ball (0 : ℂ) R) := by
  let R' : ℝ := max R 0 + ‖Complex.I‖
  obtain ⟨hu, K, _, hbound⟩ := uniform_dom_closedBall b (fun k ↦ (ha k).ne') Complex.I
    (memℓp_orthoPoly_I_of_isIndeterminate ha hind)
    (memℓp_secondKindPoly_I_of_isIndeterminate ha hind) R'
  refine tendstoUniformlyOn_polyPartial hu (fun _ ↦ by positivity) K (vecQ a b ha hind)
    (vecQ_apply a b ha hind) R fun z hz n ↦ (hbound z ?_ n).2
  have hzR : ‖z‖ < R := by simpa [mem_ball_zero_iff] using hz
  calc ‖z - Complex.I‖ ≤ ‖z‖ + ‖Complex.I‖ := norm_sub_le z Complex.I
    _ ≤ max R 0 + ‖Complex.I‖ := add_le_add (hzR.le.trans (le_max_left R 0)) le_rfl

theorem differentiable_vecP {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Differentiable ℂ (vecP a b ha hind) := by
  intro z
  have hdiff : DifferentiableOn ℂ (vecP a b ha hind) (ball (0 : ℂ) (‖z‖ + 1)) := by
    refine (tendstoUniformlyOn_vecP_partial ha hind (‖z‖ + 1)).differentiableOn
      (Eventually.of_forall fun N ↦ ?_) isOpen_ball
    refine Differentiable.differentiableOn ?_
    change Differentiable ℂ (fun y : ℂ ↦ ∑ k ∈ Finset.range N,
      aeval y (orthoPoly a b k) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ))
    exact Differentiable.fun_sum fun k _ ↦
      (differentiable_aeval_poly (orthoPoly a b k)).smul_const
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ))
  exact hdiff.differentiableAt (isOpen_ball.mem_nhds (by simp))

theorem differentiable_vecQ {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Differentiable ℂ (vecQ a b ha hind) := by
  intro z
  have hdiff : DifferentiableOn ℂ (vecQ a b ha hind) (ball (0 : ℂ) (‖z‖ + 1)) := by
    refine (tendstoUniformlyOn_vecQ_partial ha hind (‖z‖ + 1)).differentiableOn
      (Eventually.of_forall fun N ↦ ?_) isOpen_ball
    refine Differentiable.differentiableOn ?_
    change Differentiable ℂ (fun y : ℂ ↦ ∑ k ∈ Finset.range N,
      aeval y (secondKindPoly a b k) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ))
    exact Differentiable.fun_sum fun k _ ↦
      (differentiable_aeval_poly (secondKindPoly a b k)).smul_const
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ))
  exact hdiff.differentiableAt (isOpen_ball.mem_nhds (by simp))

theorem analyticOnNhd_vecP {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    AnalyticOnNhd ℂ (vecP a b ha hind) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_vecP ha hind)

theorem analyticOnNhd_vecQ {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    AnalyticOnNhd ℂ (vecQ a b ha hind) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_vecQ ha hind)

theorem continuous_vecP {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Continuous (vecP a b ha hind) :=
  (differentiable_vecP ha hind).continuous

theorem continuous_vecQ {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Continuous (vecQ a b ha hind) :=
  (differentiable_vecQ ha hind).continuous

theorem continuous_norm_vecP {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Continuous (fun z : ℂ ↦ ‖vecP a b ha hind z‖) :=
  (continuous_vecP ha hind).norm

theorem continuous_norm_vecQ {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Continuous (fun z : ℂ ↦ ‖vecQ a b ha hind z‖) :=
  (continuous_vecQ ha hind).norm

/-! ### Maximal Operator Action `eq:p,q` (`besz10.tex:161-164`) -/

/-- $\mathfrak{p}_z \in D(T^*)$ (`besz10.tex:162`). -/
theorem vecP_mem_adjoint_domain {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (z : ℂ) : vecP a b ha hind z ∈ (jacobiClosure a b)†.domain := by
  rw [adjoint_jacobiClosure_eq_maximal, mem_maximalHalfLineJacobi_domain_iff]
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦ (ha k).ne'
  have hp_fun : (vecP a b ha hind z : ℕ → ℂ) = fun k ↦ aeval z (orthoPoly a b k) :=
    funext (vecP_apply a b ha hind z)
  have heq : halfLineFormalDiff a b (vecP a b ha hind z : ℕ → ℂ) =
      (z • vecP a b ha hind z : ℕ → ℂ) := by
    ext n
    rw [hp_fun]
    simpa [vecP_apply] using halfLineFormalDiff_orthoPoly b ha0 z n
  rw [heq]
  exact (z • vecP a b ha hind z).2

/-- $T^* \mathfrak{p}_z = z \mathfrak{p}_z$ (`besz10.tex:162`). -/
theorem adjoint_jacobiClosure_vecP {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (z : ℂ) :
    (jacobiClosure a b)† ⟨vecP a b ha hind z, vecP_mem_adjoint_domain ha hind z⟩ =
      z • vecP a b ha hind z := by
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦ (ha k).ne'
  have hmem_max : vecP a b ha hind z ∈ (maximalHalfLineJacobi a b).domain :=
    adjoint_jacobiClosure_eq_maximal a b ▸ vecP_mem_adjoint_domain ha hind z
  rw [adjoint_jacobiClosure_apply a b (vecP_mem_adjoint_domain ha hind z) hmem_max]
  ext n
  rw [maximalHalfLineJacobi_apply]
  have hp_fun : (vecP a b ha hind z : ℕ → ℂ) = fun k ↦ aeval z (orthoPoly a b k) :=
    funext (vecP_apply a b ha hind z)
  rw [hp_fun]
  simpa [vecP_apply] using halfLineFormalDiff_orthoPoly b ha0 z n

/-- $\mathfrak{q}_z \in D(T^*)$ (`besz10.tex:162`). -/
theorem vecQ_mem_adjoint_domain {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (z : ℂ) : vecQ a b ha hind z ∈ (jacobiClosure a b)†.domain := by
  rw [adjoint_jacobiClosure_eq_maximal, mem_maximalHalfLineJacobi_domain_iff]
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦ (ha k).ne'
  have hq_fun : (vecQ a b ha hind z : ℕ → ℂ) = fun k ↦ aeval z (secondKindPoly a b k) :=
    funext (vecQ_apply a b ha hind z)
  have heq : halfLineFormalDiff a b (vecQ a b ha hind z : ℕ → ℂ) =
      ((lp.single 2 0 (1 : ℂ) + z • vecQ a b ha hind z : ℓ²) : ℕ → ℂ) := by
    ext n
    rw [hq_fun, halfLineFormalDiff_secondKindPoly b ha0 z n]
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      lp.single_apply, Pi.single_apply, vecQ_apply]
  rw [heq]
  exact (lp.single 2 0 (1 : ℂ) + z • vecQ a b ha hind z).2

/-- $T^* \mathfrak{q}_z = e_0 + z \mathfrak{q}_z$ (`besz10.tex:163`). -/
theorem adjoint_jacobiClosure_vecQ {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (z : ℂ) :
    (jacobiClosure a b)† ⟨vecQ a b ha hind z, vecQ_mem_adjoint_domain ha hind z⟩ =
      lp.single 2 0 (1 : ℂ) + z • vecQ a b ha hind z := by
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦ (ha k).ne'
  have hmem_max : vecQ a b ha hind z ∈ (maximalHalfLineJacobi a b).domain :=
    adjoint_jacobiClosure_eq_maximal a b ▸ vecQ_mem_adjoint_domain ha hind z
  rw [adjoint_jacobiClosure_apply a b (vecQ_mem_adjoint_domain ha hind z) hmem_max]
  ext n
  have hq_fun : (vecQ a b ha hind z : ℕ → ℂ) = fun k ↦ aeval z (secondKindPoly a b k) :=
    funext (vecQ_apply a b ha hind z)
  rw [maximalHalfLineJacobi_apply, hq_fun, halfLineFormalDiff_secondKindPoly b ha0 z n]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    lp.single_apply, Pi.single_apply, vecQ_apply]

end Papers.arxiv_2510_04690

end
