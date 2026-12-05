module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikil Foss, Andrew Lamperski, "A Neural
   Network Algorithm for KL Divergence Estimation with Quantitative Error Bounds",
   arXiv:2510.05386 (v1), https://arxiv.org/abs/2510.05386. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05386.SphericalCoords
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.AreaFormula.Basic
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Spherical Coordinate Integration and Rotational Invariance

This module formalizes change-of-variables for integrals over $\mathbb{S}^{n-1}$ with respect
to $(n-1)$-dimensional Hausdorff measure $\mu_{n-1}$ (`\label{lem:coordinateIntegral}`),
orthogonal and antipodal invariance (`\label{lem:rotationalInvariance}`), the one-dimensional
inner-product projection identity (`\label{eq:1dIntegral}`), and the sphere moment identities
`\eqref{eq:coordinateIntegral}` and `\eqref{eq:signOrthogonal}` used in the optimal
$L^\infty(\mathbb{S}^{n-1})$ linear feature representation.

## Main declarations

- `surjOn_sphericalCoord_box`: surjectivity of $h : \Phi \to \mathbb{S}^{n-1}$.
- `volume_withDensity_map_sphericalCoord`, `integrableOn_sphere_iff_sphericalCoord`,
  `integral_sphere_eq_integral_sphericalCoord`: change-of-variables formula on $\mathbb{S}^{n-1}$.
- `integral_sphere_comp_orthogonal`, `integral_sphere_neg`: orthogonal and antipodal invariance
  of integrals on $\mathbb{S}^{n-1}$.
- `integral_sphere_inner`: one-dimensional inner-product projection formula on $\mathbb{S}^{n-1}$.
- `integral_sphere_abs_coord_zero`, `integral_sphere_coord_mul_signReal_zero`: coordinate moment
  identities $\int_{\mathbb{S}^{n-1}} |z_1|\,d\mu_{n-1} = H_{n-1}$ and
  $\int_{\mathbb{S}^{n-1}} z_i \mathrm{sign}(z_1)\,d\mu_{n-1} = 0$ ($i \ge 2$).

## Source correspondence

- `elementary.tex` (`\label{lem:coordinateIntegral}`, `\label{lem:rotationalInvariance}`,
  `\label{eq:1dIntegral}`).
- `approximation.tex` (`\eqref{eq:coordinateIntegral}`, `\eqref{eq:signOrthogonal}`).
-/

namespace Papers.arxiv_2510_05386

open MeasureTheory Set Filter Module
open scoped ENNReal Topology

public section

/-! ### Spherical Coordinate Change-of-Variables (`\label{lem:coordinateIntegral}`) -/

private lemma mem_sphericalOpenBox_succ_iff {m : ℕ} (φ : Fin (m + 2) → ℝ) :
    φ ∈ sphericalOpenBox (m + 3) ↔
      φ 0 ∈ Ioo 0 Real.pi ∧ Fin.tail φ ∈ sphericalOpenBox (m + 2) := by
  rw [mem_sphericalOpenBox_iff, mem_sphericalOpenBox_iff]
  let z0 : Fin (m + 2) := 0
  constructor
  · intro h
    refine ⟨?_, fun j ↦ ?_⟩
    · have h0 := h z0
      have hlt : z0.1 + 1 < m + 3 - 1 := by simp [z0]
      simp only [hlt, ↓reduceIte] at h0
      exact h0
    · have hj := h (j.succ : Fin (m + 2))
      have hiff : j.1 + 1 < m + 2 - 1 ↔
          (j.succ : Fin (m + 2)).1 + 1 < m + 3 - 1 := by simp
      split_ifs at hj ⊢ with h1 h2 h2
      · exact hj
      · exfalso; exact h2 (hiff.mp h1)
      · exfalso; exact h1 (hiff.mpr h2)
      · exact hj
  · rintro ⟨h0, htail⟩ i
    have hi_cases : i = z0 ∨ ∃ j : Fin (m + 1), i = j.succ := by
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j, rfl⟩
    rcases hi_cases with rfl | ⟨j, rfl⟩
    · have hlt : z0.1 + 1 < m + 3 - 1 := by simp [z0]
      simp only [hlt, ↓reduceIte]
      exact h0
    · have hj := htail j
      have hiff : j.1 + 1 < m + 2 - 1 ↔
          (j.succ : Fin (m + 2)).1 + 1 < m + 3 - 1 := by simp
      split_ifs at hj ⊢ with h1 h2 h2
      · exact hj
      · exfalso; exact h2 (hiff.mpr h1)
      · exfalso; exact h1 (hiff.mp h2)
      · exact hj

private lemma injOn_sphericalCoord_openBox {n : ℕ} (hn : 2 ≤ n) :
    InjOn sphericalCoord (sphericalOpenBox n) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        intro (φ : Fin 1 → ℝ) hφ (ψ : Fin 1 → ℝ) hψ heq
        rw [mem_sphericalOpenBox_iff] at hφ hψ
        have hφ0 : φ 0 ∈ Ioo 0 (2 * Real.pi) := by simpa using hφ 0
        have hψ0 : ψ 0 ∈ Ioo 0 (2 * Real.pi) := by simpa using hψ 0
        have hsin : Real.sin (φ 0) = Real.sin (ψ 0) := by
          simpa [sphericalCoord_two_zero] using congrArg (fun v ↦ v.ofLp 0) heq
        have hcos : Real.cos (φ 0) = Real.cos (ψ 0) := by
          simpa [sphericalCoord_two_one] using congrArg (fun v ↦ v.ofLp 1) heq
        have hsin_diff : Real.sin (φ 0 - ψ 0) = 0 := by
          rw [Real.sin_sub, hsin, hcos]; ring
        have hcos_diff : Real.cos (φ 0 - ψ 0) = 1 := by
          rw [Real.cos_sub, hcos, hsin]
          nlinarith [Real.cos_sq_add_sin_sq (ψ 0)]
        rcases Real.sin_eq_zero_iff.mp hsin_diff with ⟨k, hk⟩
        have hpi : 0 < Real.pi := Real.pi_pos
        have hk_lt : (k : ℝ) < 2 := by nlinarith [hφ0.2, hψ0.1]
        have hk_gt : -(2 : ℝ) < (k : ℝ) := by nlinarith [hφ0.1, hψ0.2]
        have hk_int : -2 < k ∧ k < 2 :=
          ⟨Int.cast_lt.mp (by exact_mod_cast hk_gt), Int.cast_lt.mp (by exact_mod_cast hk_lt)⟩
        have hk0 : k = 0 := by
          have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
          rcases hcases with rfl | rfl | rfl
          · rw [← hk] at hcos_diff; simp at hcos_diff; linarith
          · rfl
          · rw [← hk] at hcos_diff; simp at hcos_diff; linarith
        subst hk0
        simp only [Int.cast_zero, zero_mul] at hk
        ext i
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        linarith
      | succ m'' =>
        intro (φ : Fin (m'' + 2) → ℝ) hφ (ψ : Fin (m'' + 2) → ℝ) hψ heq
        rw [mem_sphericalOpenBox_succ_iff] at hφ hψ
        have hcos : Real.cos (φ 0) = Real.cos (ψ 0) := by
          simpa [sphericalCoord_succ_zero] using congrArg (fun v ↦ v.ofLp 0) heq
        have h0 : φ 0 = ψ 0 :=
          Real.injOn_cos (Ioo_subset_Icc_self hφ.1) (Ioo_subset_Icc_self hψ.1) hcos
        have hsin_pos : 0 < Real.sin (φ 0) := Real.sin_pos_of_mem_Ioo hφ.1
        have htail_eq : sphericalCoord (n := m'' + 2) (Fin.tail φ) =
            sphericalCoord (n := m'' + 2) (Fin.tail ψ) := by
          ext j
          have hj := congrArg (fun v ↦ v.ofLp j.succ) heq
          simp only [sphericalCoord_succ_succ, h0] at hj
          exact mul_left_cancel₀ (ne_of_gt (h0 ▸ hsin_pos)) hj
        have htail := ih (by omega) hφ.2 hψ.2 htail_eq
        ext i
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact congrFun htail j

private lemma injective_fderiv_sphericalCoordLp {n : ℕ} (hn : 2 ≤ n)
    {φ : Fin (n - 1) → ℝ} (hφ : φ ∈ sphericalOpenBox n) :
    Function.Injective (fderiv ℝ (sphericalCoordLp n) (WithLp.toLp 2 φ)) := by
  have hpos : 0 < (fderiv ℝ (sphericalCoordLp n) (WithLp.toLp 2 φ)).normDet := by
    rw [normDet_fderiv_sphericalCoord hn (sphericalOpenBox_subset_sphericalBox n hφ)]
    exact sphericalJacobianFactor_pos hφ
  have hne : (fderiv ℝ (sphericalCoordLp n) (WithLp.toLp 2 φ)).toLinearMap.normDet ≠ 0 := by
    simpa using ne_of_gt hpos
  rw [ne_eq, LinearMap.normDet_eq_zero_iff_ker_ne_bot, Classical.not_not] at hne
  exact LinearMap.ker_eq_bot.mp hne

/-- Spherical coordinates map $\Phi = [0, \pi]^{n-2} \times [0, 2\pi)$ surjectively onto the
unit sphere $\mathbb{S}^{n-1}$ for all $n \ge 2$. -/
theorem surjOn_sphericalCoord_box {n : ℕ} (hn : 2 ≤ n) :
    SurjOn sphericalCoord (sphericalBox n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        intro w hw
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hw
        simp only [Real.norm_eq_abs, sq_abs, one_pow] at hw
        set x := w.ofLp 0
        set y := w.ofLp 1
        have hy_mem : y ∈ Icc (-1 : ℝ) 1 := by
          constructor <;> nlinarith [sq_nonneg x]
        by_cases hx : 0 ≤ x
        · refine ⟨fun _ ↦ Real.arccos y, ?_, ?_⟩
          · rw [mem_sphericalBox_iff]
            intro i; fin_cases i
            have h1 := Real.arccos_nonneg y
            have h2 := Real.arccos_le_pi y
            simp only [lt_self_iff_false, ↓reduceIte, mem_Ico]
            exact ⟨h1, by linarith [Real.pi_pos]⟩
          · ext i
            cases i using Fin.cases with
            | zero =>
              simp only [sphericalCoord_two_zero, Real.sin_arccos]
              have h1 : 1 - y ^ 2 = x ^ 2 := by linarith
              rw [h1, Real.sqrt_sq hx]
            | succ j =>
              have hj0 : j = 0 := Subsingleton.elim j 0
              subst hj0
              simp only [Fin.succ_zero_eq_one, sphericalCoord_two_one,
                Real.cos_arccos hy_mem.1 hy_mem.2]
              rfl
        · push Not at hx
          refine ⟨fun _ ↦ 2 * Real.pi - Real.arccos y, ?_, ?_⟩
          · rw [mem_sphericalBox_iff]
            intro i; fin_cases i
            have h1 := Real.arccos_nonneg y
            have h2 := Real.arccos_le_pi y
            have harc_pos : 0 < Real.arccos y := by
              by_contra hle
              have heq0 : Real.arccos y = 0 := le_antisymm (not_lt.mp hle) h1
              have hy1 : y = 1 := by
                have := congrArg Real.cos heq0
                rwa [Real.cos_arccos hy_mem.1 hy_mem.2, Real.cos_zero] at this
              nlinarith
            simp only [lt_self_iff_false, ↓reduceIte, mem_Ico]
            exact ⟨by linarith, by linarith⟩
          · ext i
            cases i using Fin.cases with
            | zero =>
              simp only [sphericalCoord_two_zero, Real.sin_two_pi_sub, Real.sin_arccos]
              have h1 : 1 - y ^ 2 = (-x) ^ 2 := by linarith
              rw [h1, Real.sqrt_sq (by linarith)]
              ring
            | succ j =>
              have hj0 : j = 0 := Subsingleton.elim j 0
              subst hj0
              simp only [Fin.succ_zero_eq_one, sphericalCoord_two_one, Real.cos_two_pi_sub,
                Real.cos_arccos hy_mem.1 hy_mem.2]
              rfl
      | succ m'' =>
        intro w hw
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at hw
        simp only [Real.norm_eq_abs, sq_abs, one_pow] at hw
        set c₀ := w.ofLp 0
        let u : EuclideanSpace ℝ (Fin (m'' + 2)) := WithLp.toLp 2 (Fin.tail w.ofLp)
        have hu_sq : c₀ ^ 2 + ‖u‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simpa [u, Fin.tail, Real.norm_eq_abs, sq_abs] using hw
        have hc₀_mem : c₀ ∈ Icc (-1 : ℝ) 1 := by
          constructor <;> nlinarith [sq_nonneg ‖u‖]
        set φ₀ := Real.arccos c₀
        have hsin_eq : Real.sin φ₀ = ‖u‖ := by
          rw [Real.sin_arccos]
          have h1 : 1 - c₀ ^ 2 = ‖u‖ ^ 2 := by linarith
          rw [h1, Real.sqrt_sq (norm_nonneg u)]
        let z0 : Fin (m'' + 2) := 0
        have hbox_cons : ∀ {ψ : Fin (m'' + 1) → ℝ}, ψ ∈ sphericalBox (m'' + 2) →
            (Fin.cons (α := fun _ : Fin (m'' + 2) ↦ ℝ) φ₀ ψ) ∈ sphericalBox (m'' + 3) := by
          intro ψ hψ
          rw [mem_sphericalBox_iff] at hψ ⊢
          intro i
          have hi_cases : i = z0 ∨ ∃ j : Fin (m'' + 1), i = j.succ := by
            cases i using Fin.cases with
            | zero => exact Or.inl rfl
            | succ j => exact Or.inr ⟨j, rfl⟩
          rcases hi_cases with rfl | ⟨j, rfl⟩
          · have hlt : z0.1 + 1 < m'' + 3 - 1 := by simp [z0]
            simp only [z0, Fin.cons_zero, hlt, ↓reduceIte, mem_Icc]
            exact ⟨Real.arccos_nonneg c₀, Real.arccos_le_pi c₀⟩
          · have hj := hψ j
            have hiff : j.1 + 1 < m'' + 2 - 1 ↔
                (j.succ : Fin (m'' + 2)).1 + 1 < m'' + 3 - 1 := by simp
            simp only [Fin.cons_succ]
            split_ifs at hj ⊢ with h1 h2 h2
            · exact hj
            · exfalso; exact h2 (hiff.mpr h1)
            · exfalso; exact h1 (hiff.mp h2)
            · exact hj
        by_cases hu0 : ‖u‖ = 0
        · have hu_vec : u = 0 := norm_eq_zero.mp hu0
          let ψ₀ : Fin (m'' + 1) → ℝ := fun _ ↦ 0
          have hψ₀ : ψ₀ ∈ sphericalBox (m'' + 2) := by
            rw [mem_sphericalBox_iff]
            intro j
            split_ifs
            · simp [ψ₀, le_of_lt Real.pi_pos]
            · simp [ψ₀, Real.pi_pos]
          refine ⟨Fin.cons φ₀ ψ₀, hbox_cons hψ₀, ?_⟩
          ext i
          cases i using Fin.cases with
          | zero =>
            simp only [sphericalCoord_succ_zero, Fin.cons_zero]
            exact Real.cos_arccos hc₀_mem.1 hc₀_mem.2
          | succ k =>
            have hwk : w.ofLp k.succ = 0 := by
              have := congrArg (fun v : EuclideanSpace ℝ (Fin (m'' + 2)) ↦ v.ofLp k) hu_vec
              simpa [u, Fin.tail] using this
            simp only [sphericalCoord_succ_succ, Fin.cons_zero, hsin_eq, hu0, zero_mul, hwk]
        · have hu_unit : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m'' + 2))) 1 := by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_nonneg (norm_nonneg u), inv_mul_cancel₀ hu0]
          rcases ih (by omega) hu_unit with ⟨ψ, hψ_box, hψ_eq⟩
          refine ⟨Fin.cons (α := fun _ : Fin (m'' + 2) ↦ ℝ) φ₀ ψ, hbox_cons hψ_box, ?_⟩
          ext i
          cases i using Fin.cases with
          | zero =>
            simp only [sphericalCoord_succ_zero, Fin.cons_zero]
            exact Real.cos_arccos hc₀_mem.1 hc₀_mem.2
          | succ k =>
            simp only [sphericalCoord_succ_succ, Fin.cons_zero, Fin.tail_cons, hψ_eq, hsin_eq,
              PiLp.smul_apply, smul_eq_mul]
            rw [mul_inv_cancel_left₀ hu0]
            rfl

private lemma euclideanHausdorffMeasure_sphericalCoord_last_zero_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    μHE[n - 1] (sphericalCoord ''
      {φ ∈ sphericalBox n | φ ⟨n - 2, by omega⟩ = 0}) = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        have hsub : sphericalCoord ''
            {φ ∈ sphericalBox 2 | φ ⟨0, by omega⟩ = 0} ⊆
            {sphericalCoord (n := 2) (fun _ ↦ 0)} := by
          rintro _ ⟨φ, ⟨_, hφ0⟩, rfl⟩
          simp only [mem_singleton_iff]
          congr 1; ext i; fin_cases i; exact hφ0
        refine measure_mono_null hsub ?_
        have h0 : μHE[0] ({sphericalCoord (n := 2) (fun _ ↦ 0)} :
            Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := by
          rw [Measure.euclideanHausdorffMeasure_zero, TauCeti.hausdorffMeasure_zero_eq_count]
          simp
        exact (Measure.euclideanHausdorffMeasure_zero_or_top (by omega : 0 < 1)
          ({sphericalCoord (n := 2) (fun _ ↦ 0)} :
            Set (EuclideanSpace ℝ (Fin 2)))).resolve_right h0
      | succ m'' =>
        let toLpCLM : (Fin (m'' + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (m'' + 1)) :=
          (WithLp.linearEquiv 2 ℝ (Fin (m'' + 1) → ℝ)).symm.toContinuousLinearMap
        let Q₀ : Set (Fin (m'' + 1) → ℝ) := Icc 0 (fun _ ↦ 2 * Real.pi)
        let Q : Set (EuclideanSpace ℝ (Fin (m'' + 1))) := toLpCLM '' Q₀
        let g : EuclideanSpace ℝ (Fin (m'' + 1)) → EuclideanSpace ℝ (Fin (m'' + 3)) :=
          fun y ↦ sphericalCoordLp (m'' + 3) (WithLp.toLp 2 (Fin.snoc y.ofLp 0))
        have hg_contDiff : ContDiff ℝ 1 g := by
          have hlin : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin (m'' + 1)) ↦
              (WithLp.toLp 2 (Fin.snoc y.ofLp 0) : EuclideanSpace ℝ (Fin (m'' + 2)))) := by
            have h1 : ContDiff ℝ 1
                (WithLp.linearEquiv 2 ℝ (Fin (m'' + 2) → ℝ)).symm.toContinuousLinearMap :=
              ContinuousLinearMap.contDiff _
            refine h1.comp (contDiff_pi.mpr fun i ↦ ?_)
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp only [Fin.snoc_last]; exact contDiff_const
            · simp only [Fin.snoc_castSucc]
              exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m'' + 1) ↦ ℝ) j).comp
                (WithLp.linearEquiv 2 ℝ (Fin (m'' + 1) → ℝ)).toContinuousLinearMap).contDiff
          exact (contDiff_sphericalCoordLp (m'' + 3)).comp hlin
        have hQ_comp : IsCompact Q := isCompact_Icc.image toLpCLM.continuous
        have hQ_conv : Convex ℝ Q := (convex_Icc _ _).linear_image toLpCLM.toLinearMap
        have hg₀_contDiff : ContDiff ℝ 1 (g ∘ toLpCLM) :=
          hg_contDiff.comp toLpCLM.contDiff
        have hQ₀_comp : IsCompact Q₀ := isCompact_Icc
        rcases IsCompact.exists_bound_of_continuousOn hQ₀_comp
          ((hg₀_contDiff.continuous_fderiv one_ne_zero).continuousOn) with ⟨C₀, hC₀⟩
        let ofLpCLM : EuclideanSpace ℝ (Fin (m'' + 1)) →L[ℝ] (Fin (m'' + 1) → ℝ) :=
          (WithLp.linearEquiv 2 ℝ (Fin (m'' + 1) → ℝ)).toContinuousLinearMap
        let C := C₀ * ‖ofLpCLM‖
        let K : NNReal := Real.toNNReal (max C 0)
        have hLip : LipschitzOnWith K g Q := by
          refine hQ_conv.lipschitzOnWith_of_nnNorm_fderiv_le
            (fun x _ ↦ hg_contDiff.differentiable one_ne_zero x) ?_
          rintro _ ⟨y, hy, rfl⟩
          rw [← NNReal.coe_le_coe, coe_nnNorm]
          have hcomp_id : g = (g ∘ toLpCLM) ∘ ofLpCLM := by
            ext x; rfl
          have hfderiv : fderiv ℝ g (toLpCLM y) =
              (fderiv ℝ (g ∘ toLpCLM) (ofLpCLM (toLpCLM y))).comp ofLpCLM := by
            conv_lhs => rw [hcomp_id]
            rw [fderiv_comp (toLpCLM y)
              (hg₀_contDiff.differentiable one_ne_zero _)
              ofLpCLM.differentiableAt, ofLpCLM.fderiv]
          have hy_eq : ofLpCLM (toLpCLM y) = y := rfl
          rw [hfderiv, hy_eq]
          refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
          refine le_trans (mul_le_mul_of_nonneg_right (hC₀ y hy) (norm_nonneg _)) ?_
          exact le_trans (le_max_left C 0) (Real.le_coe_toNNReal _)
        have hQ_zero : μHE[m'' + 3 - 1] Q = 0 := by
          have hfin : μHE[m'' + 1] Q ≠ ⊤ := by
            conv_lhs => arg 1; arg 1; rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m'' + 1)]
            rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
            exact ne_of_lt hQ_comp.measure_lt_top
          exact (Measure.euclideanHausdorffMeasure_zero_or_top
            (by omega : m'' + 1 < m'' + 3 - 1) Q).resolve_right hfin
        have hgQ_zero : μHE[m'' + 3 - 1] (g '' Q) = 0 := by
          have hle := hLip.euclideanHausdorffMeasure_image_le (m'' + 3 - 1)
          rw [hQ_zero, mul_zero] at hle
          exact le_antisymm hle zero_le
        have hsub : sphericalCoord ''
            {φ ∈ sphericalBox (m'' + 3) | φ ⟨m'' + 3 - 2, by omega⟩ = 0} ⊆ g '' Q := by
          rintro _ ⟨φ, ⟨hφ_box, hφ_last⟩, rfl⟩
          refine ⟨toLpCLM (Fin.init φ), ⟨Fin.init φ, ?_, rfl⟩, ?_⟩
          · rw [mem_Icc]
            rw [mem_sphericalBox_iff] at hφ_box
            refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
            · have hj := hφ_box j.castSucc
              split_ifs at hj <;> exact hj.1
            · have hj := hφ_box j.castSucc
              split_ifs at hj
              · exact le_trans hj.2 (by linarith [Real.pi_pos])
              · exact le_of_lt hj.2
          · simp only [g, sphericalCoordLp_def]
            congr 1
            ext i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp only [Fin.snoc_last]; exact hφ_last.symm
            · simp only [Fin.snoc_castSucc]; rfl
        exact measure_mono_null hsub hgQ_zero

private lemma euclideanHausdorffMeasure_sphericalCoord_boundary_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    μHE[n - 1] (sphericalCoord '' (sphericalBox n \ sphericalOpenBox n)) = 0 := by
  let B₁ : Set (Fin (n - 1) → ℝ) :=
    {φ ∈ sphericalBox n | ∃ i : Fin (n - 2), φ ⟨i.1, by omega⟩ = 0 ∨ φ ⟨i.1, by omega⟩ = Real.pi}
  let B₀ : Set (Fin (n - 1) → ℝ) :=
    {φ ∈ sphericalBox n | φ ⟨n - 2, by omega⟩ = 0}
  have hB₁_zero : μHE[n - 1] (sphericalCoord '' B₁) = 0 := by
    have himg : sphericalCoord '' B₁ =
        sphericalCoordLp n '' ((WithLp.toLp 2 : (Fin (n - 1) → ℝ) →
          EuclideanSpace ℝ (Fin (n - 1))) '' B₁) := by
      ext w; simp [sphericalCoordLp_def]
    rw [himg]
    have hdim : n - 1 = finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) :=
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n - 1)).symm
    conv_lhs => arg 1; arg 1; rw [hdim]
    refine TauCeti.euclideanHausdorffMeasure_image_eq_zero_of_normDet_fderiv_eq_zero
      (fun y _ ↦ differentiable_sphericalCoordLp n y) ?_
    rintro _ ⟨φ, ⟨hφ_box, ⟨i, hi⟩⟩, rfl⟩
    rw [normDet_fderiv_sphericalCoord hn hφ_box, sphericalJacobianFactor_def]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hsin0 : Real.sin (φ ⟨i.1, by omega⟩) = 0 := by
      rcases hi with h0 | hpi
      · simp [h0]
      · simp [hpi]
    rw [hsin0, zero_pow (by omega)]
  have hB₀_zero : μHE[n - 1] (sphericalCoord '' B₀) = 0 :=
    euclideanHausdorffMeasure_sphericalCoord_last_zero_eq_zero hn
  have hcover : sphericalCoord '' (sphericalBox n \ sphericalOpenBox n) ⊆
      sphericalCoord '' B₁ ∪ sphericalCoord '' B₀ := by
    rintro _ ⟨φ, ⟨hφ_box, hφ_nopen⟩, rfl⟩
    by_cases h1 : ∃ i : Fin (n - 2), φ ⟨i.1, by omega⟩ = 0 ∨ φ ⟨i.1, by omega⟩ = Real.pi
    · exact Or.inl ⟨φ, ⟨hφ_box, h1⟩, rfl⟩
    · push Not at h1
      have hφ_box' := (mem_sphericalBox_iff).mp hφ_box
      rw [mem_sphericalOpenBox_iff] at hφ_nopen
      push Not at hφ_nopen
      rcases hφ_nopen with ⟨j, hj_nopen⟩
      by_cases hj_lt : j.1 + 1 < n - 1
      · exfalso
        have hj_cc := hφ_box' j
        simp only [hj_lt, ↓reduceIte, mem_Icc, mem_Ioo] at hj_cc hj_nopen
        have h1j := h1 ⟨j.1, by omega⟩
        exact hj_nopen ⟨lt_of_le_of_ne hj_cc.1 (Ne.symm h1j.1),
          lt_of_le_of_ne hj_cc.2 h1j.2⟩
      · have hj_eq : j = ⟨n - 2, by omega⟩ := by
          ext; have h1 := j.isLt; simp only [not_lt] at hj_lt; simp only; omega
        have hlast_co := hφ_box' j
        simp only [hj_lt, ↓reduceIte, mem_Ico, mem_Ioo] at hlast_co hj_nopen
        have h0 : φ j = 0 := by
          by_contra hne
          exact hj_nopen ⟨lt_of_le_of_ne hlast_co.1 (Ne.symm hne), hlast_co.2⟩
        rw [hj_eq] at h0
        exact Or.inr ⟨φ, ⟨hφ_box, h0⟩, rfl⟩
  exact measure_mono_null hcover (measure_union_null hB₁_zero hB₀_zero)

private lemma volume_sphericalBox_diff_openBox (n : ℕ) :
    volume (sphericalBox n \ sphericalOpenBox n) = 0 := by
  have hbox_eq : sphericalBox n = Set.pi Set.univ fun i : Fin (n - 1) ↦
      if i.1 + 1 < n - 1 then Icc 0 Real.pi else Ico 0 (2 * Real.pi) := by
    ext φ
    simp only [mem_sphericalBox_iff, mem_univ_pi]
    refine forall_congr' fun i ↦ ?_
    split_ifs <;> rfl
  have hopen_eq : sphericalOpenBox n = Set.pi Set.univ fun i : Fin (n - 1) ↦
      if i.1 + 1 < n - 1 then Ioo 0 Real.pi else Ioo 0 (2 * Real.pi) := by
    ext φ
    simp only [mem_sphericalOpenBox_iff, mem_univ_pi]
    refine forall_congr' fun i ↦ ?_
    split_ifs <;> rfl
  have hvol_eq : volume (sphericalOpenBox n) = volume (sphericalBox n) := by
    rw [hbox_eq, hopen_eq, MeasureTheory.volume_pi_pi, MeasureTheory.volume_pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [Real.volume_Ioo, Real.volume_Icc, Real.volume_Ico]
  have hfin : volume (sphericalOpenBox n) ≠ ⊤ := by
    rw [hopen_eq, MeasureTheory.volume_pi_pi]
    refine (ENNReal.prod_lt_top fun i _ ↦ ?_).ne
    split_ifs
    · simp [Real.volume_Ioo]
    · simp only [Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  rw [MeasureTheory.measure_sdiff (sphericalOpenBox_subset_sphericalBox n)
    (measurableSet_sphericalOpenBox n).nullMeasurableSet hfin, hvol_eq, tsub_self]

private lemma continuous_sphericalCoord (n : ℕ) :
    Continuous (sphericalCoord (n := n)) := by
  have hcomp : sphericalCoord (n := n) =
      sphericalCoordLp n ∘
        (WithLp.toLp 2 : (Fin (n - 1) → ℝ) → EuclideanSpace ℝ (Fin (n - 1))) := by
    ext φ; simp [sphericalCoordLp_def]
  rw [hcomp]
  exact (differentiable_sphericalCoordLp n).continuous.comp
    (WithLp.linearEquiv 2 ℝ (Fin (n - 1) → ℝ)).symm.toContinuousLinearMap.continuous

/-- Pushforward of the Jacobian-weighted Lebesgue measure on $\Phi$ under `sphericalCoord` equals
$(n-1)$-dimensional Euclidean Hausdorff measure $\mu_{n-1}$ restricted to $\mathbb{S}^{n-1}$. -/
theorem volume_withDensity_map_sphericalCoord {n : ℕ} (hn : 2 ≤ n) :
    μHE[n - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =
      Measure.map sphericalCoord
        ((volume.restrict (sphericalBox n)).withDensity
          fun φ ↦ ENNReal.ofReal (sphericalJacobianFactor φ)) := by
  have hrest_eq : volume.restrict (sphericalOpenBox n) = volume.restrict (sphericalBox n) := by
    refine Measure.restrict_congr_set ?_
    rw [ae_eq_set]
    exact ⟨Set.sdiff_eq_empty.mpr (sphericalOpenBox_subset_sphericalBox n) ▸ measure_empty,
      volume_sphericalBox_diff_openBox n⟩
  rw [← hrest_eq]
  have hsc_cont := continuous_sphericalCoord n
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply hsc_cont.measurable hE,
    withDensity_apply _ (hsc_cont.measurable hE),
    Measure.restrict_apply hE]
  let A := sphericalOpenBox n ∩ sphericalCoord ⁻¹' E
  have hA_meas : MeasurableSet A :=
    (measurableSet_sphericalOpenBox n).inter (hsc_cont.measurable hE)
  have hA_sub : A ⊆ sphericalOpenBox n := inter_subset_left
  let eLp : (Fin (n - 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n - 1)) :=
    MeasurableEquiv.toLp 2 (Fin (n - 1) → ℝ)
  have hvp : MeasurePreserving eLp volume volume :=
    PiLp.volume_preserving_toLp (ι := Fin (n - 1))
  have hmap_rest : Measure.map eLp (volume.restrict A) = volume.restrict (eLp '' A) := by
    have h1 := hvp.restrict_preimage_emb eLp.measurableEmbedding (eLp '' A)
    rw [eLp.measurableEmbedding.injective.preimage_image A] at h1
    exact h1.map_eq
  have hlint : ∫⁻ φ in A, ENNReal.ofReal (sphericalJacobianFactor φ) =
      ∫⁻ y in eLp '' A,
        ENNReal.ofReal (fderiv ℝ (sphericalCoordLp n) y).normDet := by
    rw [← hmap_rest, MeasureTheory.lintegral_map_equiv]
    refine setLIntegral_congr_fun hA_meas fun φ hφ ↦ ?_
    simp only [eLp, MeasurableEquiv.toLp_apply]
    rw [normDet_fderiv_sphericalCoord hn (sphericalOpenBox_subset_sphericalBox n (hA_sub hφ))]
  have harea : ∫⁻ y in eLp '' A,
        ENNReal.ofReal (fderiv ℝ (sphericalCoordLp n) y).normDet =
      μHE[n - 1] (sphericalCoord '' A) := by
    have h := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
      (f := sphericalCoordLp n)
      (s := eLp '' A)
      (eLp.measurableEmbedding.measurableSet_image.mpr hA_meas)
      (fun y _ ↦ differentiable_sphericalCoordLp n y)
      (by rintro _ ⟨φ, hφ, rfl⟩; exact injective_fderiv_sphericalCoordLp hn (hA_sub hφ))
      (by
        rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ heq
        simp only [eLp, MeasurableEquiv.toLp_apply, sphericalCoordLp_def] at heq
        congr 1
        exact injOn_sphericalCoord_openBox hn (hA_sub hφ) (hA_sub hψ) heq)
    have himg_eq : sphericalCoordLp n '' (eLp '' A) = sphericalCoord '' A := by
      ext w; simp [eLp, sphericalCoordLp_def]
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) = n - 1 :=
      finrank_euclideanSpace_fin
    rw [himg_eq, hdim] at h
    exact h
  rw [Measure.restrict_restrict (hsc_cont.measurable hE)]
  have hcomm : sphericalCoord ⁻¹' E ∩ sphericalOpenBox n = A := inter_comm _ _
  rw [hcomm, hlint, harea]
  have himg_eq : sphericalCoord '' A = E ∩ (sphericalCoord '' sphericalOpenBox n) := by
    ext w
    simp only [A, mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨φ, ⟨hφ1, hφ2⟩, rfl⟩; exact ⟨hφ2, φ, hφ1, rfl⟩
    · rintro ⟨hwE, φ, hφ1, rfl⟩; exact ⟨φ, ⟨hφ1, hwE⟩, rfl⟩
  rw [himg_eq]
  have hsub_sph : sphericalCoord '' sphericalOpenBox n ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rintro _ ⟨φ, _, rfl⟩; exact sphericalCoord_mem_sphere (by omega : 1 ≤ n) φ
  have hdiff_null : μHE[n - 1]
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 \
        sphericalCoord '' sphericalOpenBox n) = 0 := by
    have hsub : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 \
        sphericalCoord '' sphericalOpenBox n ⊆
        sphericalCoord '' (sphericalBox n \ sphericalOpenBox n) := by
      rintro w ⟨hw_sph, hw_nopen⟩
      rcases surjOn_sphericalCoord_box hn hw_sph with ⟨φ, hφ_box, rfl⟩
      exact ⟨φ, ⟨hφ_box, fun hφ_open ↦ hw_nopen ⟨φ, hφ_open, rfl⟩⟩, rfl⟩
    exact measure_mono_null hsub (euclideanHausdorffMeasure_sphericalCoord_boundary_eq_zero hn)
  have hae : (sphericalCoord '' sphericalOpenBox n : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[μHE[n - 1]]
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [ae_eq_set]
    exact ⟨Set.sdiff_eq_empty.mpr hsub_sph ▸ measure_empty, hdiff_null⟩
  have hae_inter :
      (E ∩ sphericalCoord '' sphericalOpenBox n : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[μHE[n - 1]]
        E ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    filter_upwards [hae] with x hx
    exact and_congr_right fun _ ↦ hx
  exact (measure_congr hae_inter).symm

private lemma measurable_sphericalJacobianFactor_toNNReal (n : ℕ) :
    Measurable (fun φ : Fin (n - 1) → ℝ ↦ Real.toNNReal (sphericalJacobianFactor φ)) := by
  refine Measurable.real_toNNReal ?_
  rw [show sphericalJacobianFactor =
    fun φ : Fin (n - 1) → ℝ ↦ ∏ i : Fin (n - 2), Real.sin (φ ⟨i.1, by omega⟩) ^ (n - 1 - (i.1 + 1))
    from funext sphericalJacobianFactor_def]
  fun_prop

/-- Integrability criterion on $\mathbb{S}^{n-1}$ in spherical coordinates
(`\label{lem:coordinateIntegral}`). -/
theorem integrableOn_sphere_iff_sphericalCoord {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f
      (μHE[n - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    IntegrableOn f (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) μHE[n - 1] ↔
      IntegrableOn (fun φ ↦ f (sphericalCoord φ) * sphericalJacobianFactor φ)
        (sphericalBox n) volume := by
  have hdens_eq : (fun φ : Fin (n - 1) → ℝ ↦ ENNReal.ofReal (sphericalJacobianFactor φ)) =
      fun φ ↦ (Real.toNNReal (sphericalJacobianFactor φ) : ℝ≥0∞) := by
    ext φ; simp [ENNReal.ofReal]
  rw [IntegrableOn, volume_withDensity_map_sphericalCoord hn, hdens_eq,
    MeasureTheory.integrable_map_measure ?_ (continuous_sphericalCoord n).aemeasurable,
    MeasureTheory.integrable_withDensity_iff_integrable_smul
      (measurable_sphericalJacobianFactor_toNNReal n)]
  · refine integrableOn_congr_fun (fun φ hφ ↦ ?_) (measurableSet_sphericalBox n)
    simp [Function.comp_apply, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (sphericalJacobianFactor_nonneg hφ), mul_comm]
  · rwa [← hdens_eq, ← volume_withDensity_map_sphericalCoord hn]

/-- Spherical coordinate change-of-variables formula on $\mathbb{S}^{n-1}$
(`\label{lem:coordinateIntegral}`). -/
theorem integral_sphere_eq_integral_sphericalCoord {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f
      (μHE[n - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f w ∂μHE[n - 1] =
      ∫ φ in sphericalBox n, f (sphericalCoord φ) * sphericalJacobianFactor φ := by
  have hdens_eq : (fun φ : Fin (n - 1) → ℝ ↦ ENNReal.ofReal (sphericalJacobianFactor φ)) =
      fun φ ↦ (Real.toNNReal (sphericalJacobianFactor φ) : ℝ≥0∞) := by
    ext φ; simp [ENNReal.ofReal]
  rw [volume_withDensity_map_sphericalCoord hn, hdens_eq,
    MeasureTheory.integral_map (continuous_sphericalCoord n).aemeasurable ?_,
    integral_withDensity_eq_integral_smul (measurable_sphericalJacobianFactor_toNNReal n)]
  · refine setIntegral_congr_fun (measurableSet_sphericalBox n) fun φ hφ ↦ ?_
    simp [NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (sphericalJacobianFactor_nonneg hφ), mul_comm]
  · rwa [← hdens_eq, ← volume_withDensity_map_sphericalCoord hn]

/-! ### Rotational Invariance (`\label{lem:rotationalInvariance}`) -/

/-- Orthogonal invariance of integrals on $\mathbb{S}^{n-1}$
(`\label{lem:rotationalInvariance}`). -/
theorem integral_sphere_comp_orthogonal {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → E) :
    ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f w ∂μHE[n - 1] =
      ∫ z in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (U z) ∂μHE[n - 1] := by
  have hmap : Measure.map U μHE[n - 1] = μHE[n - 1] := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply U.continuous.measurable hs]
    have himg : U '' (U ⁻¹' s) = s := U.surjective.image_preimage s
    have hisom : μHE[n - 1] (U '' (U ⁻¹' s)) = μHE[n - 1] (U ⁻¹' s) :=
      U.isometry.euclideanHausdorffMeasure_image (U ⁻¹' s)
    rw [← hisom, himg]
  have hpre : U ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext z
    simp only [mem_preimage, mem_sphere_zero_iff_norm, U.norm_map]
  have hemb : MeasurableEmbedding U := U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  conv_lhs => rw [← hmap]
  rw [hemb.setIntegral_map, hpre]

/-- Antipodal invariance of integrals on $\mathbb{S}^{n-1}$. -/
theorem integral_sphere_neg {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin n) → E) :
    ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f w ∂μHE[n - 1] =
      ∫ z in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (-z) ∂μHE[n - 1] :=
  integral_sphere_comp_orthogonal (LinearIsometryEquiv.neg ℝ) f

/-! ### One-Dimensional Inner-Product Projection (`\label{eq:1dIntegral}`) -/

private lemma integral_sphericalJacobianFactor_eq_sphereArea {n : ℕ} (hn : 2 ≤ n) :
    ∫ ψ in sphericalBox n, sphericalJacobianFactor ψ = sphereArea n := by
  have hmeas : AEStronglyMeasurable (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
      (μHE[n - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    aestronglyMeasurable_const
  have h := integral_sphere_eq_integral_sphericalCoord hn hmeas
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at h
  rw [← h, Measure.real]
  have hdim : n = finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
  conv_lhs => arg 1; arg 1; arg 1; rw [hdim]
  rw [TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal,
    ENNReal.toReal_ofReal (by positivity), ← hdim, sphereArea_eq (by omega : 1 ≤ n)]

private lemma integral_sphere_coord_zero {n : ℕ} (hn : 3 ≤ n) (h : ℝ → ℝ)
    (hh : IntegrableOn (fun t ↦ h (Real.cos t) * Real.sin t ^ (n - 2))
      (Ioo 0 Real.pi) volume) :
    ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      h (w.ofLp ⟨0, by omega⟩) ∂μHE[n - 1] =
      sphereArea (n - 1) *
        ∫ t in Ioo 0 Real.pi, h (Real.cos t) * Real.sin t ^ (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h0_eq : (⟨0, by omega⟩ : Fin (m + 3)) = 0 := rfl
  simp only [h0_eq]
  have hsin_ne : ∀ t ∈ Ioo 0 Real.pi, Real.sin t ^ (m + 1) ≠ 0 :=
    fun t ht ↦ pow_ne_zero _ (ne_of_gt (Real.sin_pos_of_mem_Ioo ht))
  have hh_cos_aem : AEStronglyMeasurable (fun t ↦ h (Real.cos t))
      (volume.restrict (Ioo 0 Real.pi)) := by
    have hdiv : AEStronglyMeasurable
        (fun t ↦ (h (Real.cos t) * Real.sin t ^ (m + 1)) * (Real.sin t ^ (m + 1))⁻¹)
        (volume.restrict (Ioo 0 Real.pi)) :=
      hh.aestronglyMeasurable.mul
        ((Real.continuous_sin.pow (m + 1)).measurable.inv.aestronglyMeasurable)
    refine hdiv.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_inv_cancel_right₀ (hsin_ne t ht) _
  let h' : ℝ → ℝ := hh_cos_aem.mk (fun t ↦ h (Real.cos t))
  have hh'_meas : Measurable h' := hh_cos_aem.stronglyMeasurable_mk.measurable
  have hh'_ae : (fun t ↦ h (Real.cos t)) =ᵐ[volume.restrict (Ioo 0 Real.pi)] h' :=
    hh_cos_aem.ae_eq_mk
  let htilde : ℝ → ℝ := fun x ↦ h' (Real.arccos x)
  have htilde_meas : Measurable htilde := hh'_meas.comp Real.measurable_arccos
  have hf_tilde_meas : AEStronglyMeasurable
      (fun w : EuclideanSpace ℝ (Fin (m + 3)) ↦ htilde (w.ofLp 0))
      (μHE[m + 3 - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1)) :=
    (htilde_meas.comp
      ((MeasurableEquiv.toLp 2 (Fin (m + 3) → ℝ)).symm.measurable.eval)).aestronglyMeasurable
  let eHead : (Fin (m + 2) → ℝ) ≃ᵐ ℝ × (Fin (m + 1) → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) 0
  have heHead_mp : MeasurePreserving eHead volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) 0
  have hopen_pre : eHead ⁻¹' (Ioo 0 Real.pi ×ˢ sphericalOpenBox (m + 2)) =
      sphericalOpenBox (m + 3) := by
    ext (φ : Fin (m + 2) → ℝ)
    simp only [mem_preimage, mem_prod, eHead, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_zero]
    exact (mem_sphericalOpenBox_succ_iff φ).symm
  have hmem_t : ∀ᵐ t ∂volume.restrict (Ioo 0 Real.pi), t ∈ Ioo 0 Real.pi :=
    ae_restrict_mem measurableSet_Ioo
  have htilde_t : ∀ᵐ t ∂volume.restrict (Ioo 0 Real.pi),
      htilde (Real.cos t) = h (Real.cos t) := by
    refine (hh'_ae.and hmem_t).mono fun t ⟨h1, h2⟩ ↦ ?_
    simp only [htilde, Real.arccos_cos (le_of_lt h2.1) (le_of_lt h2.2), h1]
  have hnull_t : volume {t ∈ Ioo 0 Real.pi | htilde (Real.cos t) ≠ h (Real.cos t)} = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo] at htilde_t
    rw [ae_iff] at htilde_t
    convert htilde_t using 2
    ext t; simp [and_assoc]
  rcases exists_measurable_superset_of_null hnull_t with ⟨E₀, hE₀_sub, hE₀_meas, hE₀_null⟩
  let E₁ : Set ℝ := E₀ ∪ {0, Real.pi}
  have hE₁_meas : MeasurableSet E₁ :=
    hE₀_meas.union ((measurableSet_singleton 0).union (measurableSet_singleton Real.pi))
  have hE₁_null : volume E₁ = 0 :=
    measure_union_null hE₀_null
      (measure_union_null (measure_singleton 0) (measure_singleton Real.pi))
  let N_sph : Set (EuclideanSpace ℝ (Fin (m + 3))) :=
    {w | Real.arccos (w.ofLp 0) ∈ E₁}
  have hNsph_meas : MeasurableSet N_sph :=
    (Real.measurable_arccos.comp
      ((MeasurableEquiv.toLp 2 (Fin (m + 3) → ℝ)).symm.measurable.eval)) hE₁_meas
  have hrest_eq : volume.restrict (sphericalBox (m + 3)) =
      volume.restrict (sphericalOpenBox (m + 3)) := by
    refine Measure.restrict_congr_set ?_
    rw [ae_eq_set]
    exact ⟨volume_sphericalBox_diff_openBox (m + 3),
      Set.sdiff_eq_empty.mpr (sphericalOpenBox_subset_sphericalBox (m + 3)) ▸ measure_empty⟩
  have hNsph_null :
      (μHE[m + 3 - 1].restrict
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1)) N_sph = 0 := by
    rw [volume_withDensity_map_sphericalCoord (by omega : 2 ≤ m + 3),
      Measure.map_apply (continuous_sphericalCoord (m + 3)).measurable hNsph_meas,
      withDensity_apply _ ((continuous_sphericalCoord (m + 3)).measurable hNsph_meas)]
    refine setLIntegral_measure_zero _ _ ?_
    rw [hrest_eq,
      Measure.restrict_apply ((continuous_sphericalCoord (m + 3)).measurable hNsph_meas)]
    have hpre_sub : sphericalCoord ⁻¹' N_sph ∩ sphericalOpenBox (m + 3) ⊆
        eHead ⁻¹' (E₁ ×ˢ univ) := by
      rintro (φ : Fin (m + 2) → ℝ) ⟨hφN, hφ_open⟩
      have hφ0 : φ 0 ∈ Ioo 0 Real.pi := (mem_sphericalOpenBox_succ_iff φ).mp hφ_open |>.1
      have harc : Real.arccos ((sphericalCoord (n := m + 3) φ).ofLp 0) = φ 0 := by
        simp [sphericalCoord_succ_zero, Real.arccos_cos (le_of_lt hφ0.1) (le_of_lt hφ0.2)]
      simp only [N_sph, mem_preimage, mem_ofPred_eq, harc] at hφN
      simp [eHead, MeasurableEquiv.piFinSuccAbove_apply, hφN]
    refine measure_mono_null hpre_sub ?_
    rw [heHead_mp.measure_preimage (hE₁_meas.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, hE₁_null, zero_mul]
  have hae_sph :
      ∀ᵐ w ∂μHE[m + 3 - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1),
        htilde (w.ofLp 0) = h (w.ofLp 0) := by
    rw [ae_iff]
    have hsub : {w : EuclideanSpace ℝ (Fin (m + 3)) | ¬ htilde (w.ofLp 0) = h (w.ofLp 0)} ⊆
        N_sph ∪ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1)ᶜ := by
      intro w hw
      by_cases hw1 : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1
      · apply Or.inl
        by_contra hnotN
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at hw1
        simp only [Real.norm_eq_abs, sq_abs, one_pow] at hw1
        have hw0_mem : w.ofLp 0 ∈ Icc (-1 : ℝ) 1 := by
          constructor <;> nlinarith [Finset.sum_nonneg (s := Finset.univ)
            fun (j : Fin (m + 2)) _ ↦ sq_nonneg (w.ofLp j.succ)]
        have ht_cc : Real.arccos (w.ofLp 0) ∈ Icc 0 Real.pi :=
          ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        simp only [N_sph, E₁, mem_ofPred_eq, mem_union, mem_insert_iff, mem_singleton_iff,
          not_or] at hnotN
        have ht_oo : Real.arccos (w.ofLp 0) ∈ Ioo 0 Real.pi :=
          ⟨lt_of_le_of_ne ht_cc.1 (Ne.symm hnotN.2.1), lt_of_le_of_ne ht_cc.2 hnotN.2.2⟩
        have hcos : Real.cos (Real.arccos (w.ofLp 0)) = w.ofLp 0 :=
          Real.cos_arccos hw0_mem.1 hw0_mem.2
        apply hw
        by_contra hne
        exact hnotN.1 (hE₀_sub ⟨ht_oo, by rwa [hcos]⟩)
      · exact Or.inr hw1
    refine measure_mono_null hsub (measure_union_null hNsph_null ?_)
    rw [Measure.restrict_apply Metric.isClosed_sphere.measurableSet.compl,
      compl_inter_self, measure_empty]
  have heHead_rest : MeasurePreserving eHead
      (volume.restrict (sphericalOpenBox (m + 3)))
      ((volume.prod volume).restrict (Ioo 0 Real.pi ×ˢ sphericalOpenBox (m + 2))) := by
    rw [← hopen_pre]
    exact heHead_mp.restrict_preimage_emb eHead.measurableEmbedding _
  have hae_box : ∀ᵐ φ ∂volume.restrict (sphericalBox (m + 3)),
      htilde ((sphericalCoord (n := m + 3) φ).ofLp 0) * sphericalJacobianFactor φ =
        h ((sphericalCoord (n := m + 3) φ).ofLp 0) * sphericalJacobianFactor φ := by
    rw [hrest_eq]
    change ∀ᵐ φ : Fin (m + 2) → ℝ ∂volume.restrict (sphericalOpenBox (m + 3)), _
    rw [← heHead_rest.symm.map_eq, eHead.symm.measurableEmbedding.ae_map_iff,
      ← Measure.prod_restrict (s := Ioo 0 Real.pi) (t := sphericalOpenBox (m + 2))]
    refine (Measure.quasiMeasurePreserving_fst.ae htilde_t).mono fun ⟨t, ψ⟩ ht ↦ ?_
    have he0 : (eHead.symm (t, ψ)) 0 = t := by
      simp [eHead, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp [sphericalCoord_succ_zero, he0, ht]
  rw [← integral_congr_ae hae_sph,
    integral_sphere_eq_integral_sphericalCoord (by omega : 2 ≤ m + 3) hf_tilde_meas,
    integral_congr_ae hae_box, hrest_eq]
  change ∫ φ : Fin (m + 2) → ℝ in sphericalOpenBox (m + 3), _ = _
  rw [← heHead_rest.symm.map_eq, eHead.symm.measurableEmbedding.integral_map]
  have hprod_fn : (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
      h ((sphericalCoord (n := m + 3) (eHead.symm p)).ofLp 0) *
        sphericalJacobianFactor (n := m + 3) (eHead.symm p)) =
      fun p ↦ (h (Real.cos p.1) * Real.sin p.1 ^ (m + 1)) *
        sphericalJacobianFactor (n := m + 2) p.2 := by
    ext ⟨t, ψ⟩
    have hcons : eHead.symm (t, ψ) = Fin.cons t ψ := by
      ext i
      cases i using Fin.cases with
      | zero => simp [eHead, MeasurableEquiv.piFinSuccAbove_symm_apply]
      | succ j => simp [eHead, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp only [hcons, sphericalCoord_succ_zero, Fin.cons_zero, sphericalJacobianFactor_succ,
      Fin.tail_cons, mul_assoc]
  rw [hprod_fn]
  change ∫ p : ℝ × (Fin (m + 2 - 1) → ℝ) in Ioo 0 Real.pi ×ˢ sphericalOpenBox (m + 2), _ = _
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul
    (f := fun t ↦ h (Real.cos t) * Real.sin t ^ (m + 1))
    (g := sphericalJacobianFactor (n := m + 2))]
  have hrest_tail : volume.restrict (sphericalOpenBox (m + 2)) =
      volume.restrict (sphericalBox (m + 2)) := by
    refine Measure.restrict_congr_set ?_
    rw [ae_eq_set]
    exact ⟨Set.sdiff_eq_empty.mpr (sphericalOpenBox_subset_sphericalBox (m + 2)) ▸ measure_empty,
      volume_sphericalBox_diff_openBox (m + 2)⟩
  rw [hrest_tail, integral_sphericalJacobianFactor_eq_sphereArea (by omega : 2 ≤ m + 2),
    mul_comm]
  rfl

/-- One-dimensional inner-product projection formula on $\mathbb{S}^{n-1}$
(`\label{eq:1dIntegral}`). -/
theorem integral_sphere_inner {n : ℕ} (hn : 3 ≤ n)
    (v : EuclideanSpace ℝ (Fin n)) (g : ℝ → ℝ)
    (hg : IntegrableOn (fun t ↦ g (‖v‖ * Real.cos t) * Real.sin t ^ (n - 2))
      (Ioo 0 Real.pi) volume) :
    ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g (inner ℝ v w) ∂μHE[n - 1] =
      sphereArea (n - 1) *
        ∫ t in Ioo 0 Real.pi, g (‖v‖ * Real.cos t) * Real.sin t ^ (n - 2) := by
  by_cases hv : v = 0
  · subst hv
    simp only [norm_zero, zero_mul, inner_zero_left]
    have h1_int : IntegrableOn (fun t ↦ (1 : ℝ) * Real.sin t ^ (n - 2))
        (Ioo 0 Real.pi) volume := by
      simp only [one_mul]
      exact ((Real.continuous_sin.pow (n - 2)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have h1 := integral_sphere_coord_zero hn (fun _ ↦ (1 : ℝ)) h1_int
    simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at h1
    simp only [setIntegral_const, smul_eq_mul, integral_const_mul, ← mul_assoc,
      mul_comm (sphereArea (n - 1)) (g 0)]
    rw [mul_assoc, ← h1, mul_comm (g 0)]
  · have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let u₀ : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v),
        inv_mul_cancel₀ hv_norm]
    let z0 : Fin n := ⟨0, by omega⟩
    have horth_s : Orthonormal ℝ (({z0} : Set (Fin n)).domRestrict (fun _ ↦ u₀)) := by
      rw [orthonormal_iff_ite]
      intro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [mem_singleton_iff] at hi hj
      subst hi hj
      simp [Set.domRestrict, inner_self_eq_norm_sq_to_K, hu₀_norm]
    have hcard : finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
      simp
    rcases horth_s.exists_orthonormalBasis_extension_of_card_eq hcard with ⟨b, hb⟩
    have hb0 : b z0 = u₀ := hb z0 (mem_singleton z0)
    let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := b.repr.symm
    have hv_eq : v = ‖v‖ • u₀ := by
      simp only [u₀, smul_smul, mul_inv_cancel₀ hv_norm, one_smul]
    rw [integral_sphere_comp_orthogonal U (fun w ↦ g (inner ℝ v w))]
    have hinner : ∀ z : EuclideanSpace ℝ (Fin n),
        inner ℝ v (U z) = ‖v‖ * z.ofLp z0 := by
      intro z
      conv_lhs => rw [hv_eq, ← hb0, inner_smul_left, conj_trivial]
      congr 1
      have hrepr : b.repr (U z) = z := b.repr.apply_symm_apply z
      have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp z0) hrepr
      rw [b.repr_apply_apply] at h0
      exact h0
    simp_rw [hinner]
    exact integral_sphere_coord_zero hn (fun s ↦ g (‖v‖ * s))
      (by simpa [mul_assoc] using hg)

/-! ### Sphere Moment Identities (`\eqref{eq:coordinateIntegral}` & `\eqref{eq:signOrthogonal}`) -/

private lemma integral_cos_mul_sin_pow_half_pi (m : ℕ) :
    ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t * Real.sin t ^ (m + 1) =
      1 / ((m : ℝ) + 2) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x ↦ Real.sin x ^ (m + 2) / ((m : ℝ) + 2))
        (Real.cos t * Real.sin t ^ (m + 1)) t := by
    intro t _
    have h1 := (Real.hasDerivAt_sin t).pow (m + 2)
    have h2 := h1.div_const ((m : ℝ) + 2)
    convert h2 using 1
    have hne : (m : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.mul (Real.continuous_sin.pow (m + 1))).intervalIntegrable _ _)]
  simp only [Real.sin_pi_div_two, one_pow, Real.sin_zero, zero_pow (by omega : m + 2 ≠ 0),
    zero_div, sub_zero]

private lemma integral_cos_mul_sin_pow_pi (m : ℕ) :
    ∫ t in (Real.pi / 2)..Real.pi, Real.cos t * Real.sin t ^ (m + 1) =
      -(1 / ((m : ℝ) + 2)) := by
  have hderiv : ∀ t ∈ uIcc (Real.pi / 2) Real.pi,
      HasDerivAt (fun x ↦ Real.sin x ^ (m + 2) / ((m : ℝ) + 2))
        (Real.cos t * Real.sin t ^ (m + 1)) t := by
    intro t _
    have h1 := (Real.hasDerivAt_sin t).pow (m + 2)
    have h2 := h1.div_const ((m : ℝ) + 2)
    convert h2 using 1
    have hne : (m : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.mul (Real.continuous_sin.pow (m + 1))).intervalIntegrable _ _)]
  simp only [Real.sin_pi, zero_pow (by omega : m + 2 ≠ 0), zero_div,
    Real.sin_pi_div_two, one_pow, zero_sub]

/-- First-coordinate absolute moment on $\mathbb{S}^{n-1}$ (`\eqref{eq:coordinateIntegral}`):
$\int_{\mathbb{S}^{n-1}} |z_1|\,d\mu_{n-1} = H_{n-1}$ for all $n \ge 1$. -/
theorem integral_sphere_abs_coord_zero {n : ℕ} (hn : 1 ≤ n) :
    ∫ z in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |z.ofLp ⟨0, by omega⟩| ∂μHE[n - 1] = sphereHalfArea n := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      let p₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
      let p₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -1)
      have hp_ne : p₁ ≠ p₂ := by
        intro h
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
        simp [p₁, p₂] at h0
        norm_num at h0
      have hs_eq : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 = {p₁} ∪ {p₂} := by
        rw [singleton_union]
        ext z
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp only [Real.norm_eq_abs, sq_abs, one_pow, sq_eq_one_iff, mem_insert_iff,
          mem_singleton_iff]
        constructor
        · rintro (h1 | hm1)
          · apply Or.inl; ext i; fin_cases i; exact h1
          · apply Or.inr; ext i; fin_cases i; exact hm1
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr rfl
      rw [Nat.succ_sub_one, Measure.euclideanHausdorffMeasure_zero,
        TauCeti.hausdorffMeasure_zero_eq_count, hs_eq,
        setIntegral_union (disjoint_singleton.mpr hp_ne) (measurableSet_singleton p₂)
          (MeasureTheory.integrableOn_singleton eNorm_ne_top
            (by rw [Measure.count_singleton]; exact ENNReal.one_lt_top))
          (MeasureTheory.integrableOn_singleton eNorm_ne_top
            (by rw [Measure.count_singleton]; exact ENNReal.one_lt_top)),
        MeasureTheory.integral_singleton, MeasureTheory.integral_singleton]
      simp only [p₁, p₂, Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul,
        abs_one, abs_neg, sphereHalfArea_def]
      norm_num
    | succ m' =>
      cases m' with
      | zero =>
        have h0_eq : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
        simp only [h0_eq]
        have hcont0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z.ofLp 0|) :=
          continuous_abs.comp ((continuous_apply (0 : Fin 2)).comp
            (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap.continuous)
        have hmeas : AEStronglyMeasurable
            (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z.ofLp 0|)
            (μHE[2 - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
          hcont0.aestronglyMeasurable
        rw [integral_sphere_eq_integral_sphericalCoord (by omega : 2 ≤ 2) hmeas]
        simp only [sphericalCoord_two_zero, sphericalJacobianFactor_two, mul_one]
        let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
        have he1_mp : MeasurePreserving e1 volume volume :=
          MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
        have he1_rest := he1_mp.restrict_preimage_emb
          e1.measurableEmbedding (Ico 0 (2 * Real.pi))
        have hpre1 : e1 ⁻¹' Ico 0 (2 * Real.pi) = sphericalBox 2 := by
          ext φ
          rw [mem_sphericalBox_iff]
          simp [e1]
        rw [hpre1] at he1_rest
        rw [← he1_rest.symm.map_eq, e1.symm.measurableEmbedding.integral_map]
        simp only [e1, MeasurableEquiv.funUnique_symm_apply, uniqueElim_const]
        have hIco : (Ico (0 : ℝ) (2 * Real.pi)) =ᵐ[volume] Ioc 0 (2 * Real.pi) :=
          Ico_ae_eq_Ioc
        have hint_eq : (∫ t in (0 : ℝ)..(2 * Real.pi), |Real.sin t|) =
            ∫ t in Ioc 0 (2 * Real.pi), |Real.sin t| :=
          intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        rw [MeasureTheory.setIntegral_congr_set (μ := volume)
          (f := fun t : ℝ ↦ |Real.sin t|) hIco, ← hint_eq]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (a := (0 : ℝ)) (b := Real.pi) (c := 2 * Real.pi)
          (Real.continuous_sin.abs.intervalIntegrable _ _)
          (Real.continuous_sin.abs.intervalIntegrable _ _)]
        have h1 : ∫ t in (0 : ℝ)..Real.pi, |Real.sin t| = 2 := by
          have hcongr : EqOn (fun t ↦ |Real.sin t|) Real.sin (uIcc 0 Real.pi) := by
            intro t ht
            rw [uIcc_of_le (le_of_lt Real.pi_pos)] at ht
            exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ht)
          rw [intervalIntegral.integral_congr hcongr, integral_sin]
          simp; ring
        have h2 : ∫ t in Real.pi..(2 * Real.pi), |Real.sin t| = 2 := by
          have hcongr : EqOn (fun t ↦ |Real.sin t|) (fun t ↦ -Real.sin t)
              (uIcc Real.pi (2 * Real.pi)) := by
            intro t ht
            rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
            have hsin : 0 ≤ Real.sin (t - Real.pi) :=
              Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
            rw [Real.sin_sub_pi] at hsin
            dsimp only
            exact abs_of_nonpos (by linarith)
          rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, integral_sin]
          simp; ring
        rw [h1, h2]
        simp only [sphereHalfArea_def]
        norm_num
        rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
          Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
          Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
        have hsq : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
        field_simp
        ring
      | succ m'' =>
        let z0 : Fin (m'' + 3) := ⟨0, by omega⟩
        have hinner_eq : ∀ z : EuclideanSpace ℝ (Fin (m'' + 3)),
            |z.ofLp z0| = abs (inner ℝ (EuclideanSpace.single z0 (1 : ℝ)) z) := by
          intro z
          congr 1
          simp only [PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply,
            RCLike.inner_apply, conj_trivial, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hfun_eq : (fun z : EuclideanSpace ℝ (Fin (m'' + 3)) ↦ |z.ofLp z0|) =
            fun z ↦ abs (inner ℝ (EuclideanSpace.single z0 (1 : ℝ)) z) :=
          funext hinner_eq
        rw [hfun_eq]
        have hg_int : IntegrableOn
            (fun t ↦ abs (‖EuclideanSpace.single z0 (1 : ℝ)‖ * Real.cos t) *
              Real.sin t ^ (m'' + 3 - 2))
            (Ioo 0 Real.pi) volume := by
          refine ((continuous_abs.comp (continuous_const.mul Real.continuous_cos)).mul
            (Real.continuous_sin.pow _)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        rw [integral_sphere_inner (by omega : 3 ≤ m'' + 3) (EuclideanSpace.single z0 1) abs hg_int]
        have hsub2 : m'' + 3 - 2 = m'' + 1 := by omega
        simp only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_one, one_mul,
          hsub2]
        rw [MeasureTheory.setIntegral_congr_set
          (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := Real.pi)),
          ← intervalIntegral.integral_of_le (μ := volume) (le_of_lt Real.pi_pos)]
        have hcont : Continuous (fun t ↦ |Real.cos t| * Real.sin t ^ (m'' + 1)) :=
          (continuous_abs.comp Real.continuous_cos).mul (Real.continuous_sin.pow _)
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (a := (0 : ℝ)) (b := Real.pi / 2) (c := Real.pi)
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
        have hleft : ∫ t in (0 : ℝ)..(Real.pi / 2), |Real.cos t| * Real.sin t ^ (m'' + 1) =
            1 / ((m'' : ℝ) + 2) := by
          have hcongr : EqOn (fun t ↦ |Real.cos t| * Real.sin t ^ (m'' + 1))
              (fun t ↦ Real.cos t * Real.sin t ^ (m'' + 1)) (uIcc 0 (Real.pi / 2)) := by
            intro t ht
            rw [uIcc_of_le (by positivity)] at ht
            dsimp only
            rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)]
          rw [intervalIntegral.integral_congr hcongr, integral_cos_mul_sin_pow_half_pi]
        have hright : ∫ t in (Real.pi / 2)..Real.pi, |Real.cos t| * Real.sin t ^ (m'' + 1) =
            1 / ((m'' : ℝ) + 2) := by
          have hcongr : EqOn (fun t ↦ |Real.cos t| * Real.sin t ^ (m'' + 1))
              (fun t ↦ -(Real.cos t * Real.sin t ^ (m'' + 1))) (uIcc (Real.pi / 2) Real.pi) := by
            intro t ht
            rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
            have hsin : 0 ≤ Real.sin (t - Real.pi / 2) :=
              Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩
            rw [Real.sin_sub_pi_div_two] at hsin
            dsimp only
            rw [abs_of_nonpos (by linarith), neg_mul]
          rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
            integral_cos_mul_sin_pow_pi]
          ring
        rw [hleft, hright, sphereArea_eq (by omega : 1 ≤ m'' + 3 - 1), sphereHalfArea_def]
        have hdim1 : (((m'' + 3 - 1 : ℕ) : ℝ) / 2) = ((m'' : ℝ) + 2) / 2 := by
          have : m'' + 3 - 1 = m'' + 2 := by omega
          rw [this]; push_cast; ring
        have hdim2 : (((m'' + 1 + 1 + 1 : ℕ) : ℝ) + 1) / 2 = ((m'' : ℝ) + 2) / 2 + 1 := by
          push_cast; ring
        have hdim3 : (((m'' + 1 + 1 + 1 : ℕ) : ℝ) - 1) / 2 = ((m'' : ℝ) + 2) / 2 := by
          push_cast; ring
        rw [hdim1, hdim2, hdim3, Real.Gamma_add_one (by positivity : ((m'' : ℝ) + 2) / 2 ≠ 0)]
        have hgamma_ne : Real.Gamma (((m'' : ℝ) + 2) / 2) ≠ 0 :=
          ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
        have hm_ne : (m'' : ℝ) + 2 ≠ 0 := by positivity
        field_simp
        ring

/-- Coordinate-sign orthogonality on $\mathbb{S}^{n-1}$ (`\eqref{eq:signOrthogonal}`):
$\int_{\mathbb{S}^{n-1}} z_i\,\mathrm{sign}(z_1)\,d\mu_{n-1} = 0$ for all $n \ge 2$ and
$i \ne 1$. -/
theorem integral_sphere_coord_mul_signReal_zero {n : ℕ} (hn : 2 ≤ n)
    (i : Fin n) (hi : i.1 ≠ 0) :
    ∫ z in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      z.ofLp i * signReal (z.ofLp ⟨0, by omega⟩) ∂μHE[n - 1] = 0 := by
  let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun z ↦ WithLp.toLp 2 fun j ↦ if j.1 = 0 then z.ofLp j else -z.ofLp j
      invFun := fun z ↦ WithLp.toLp 2 fun j ↦ if j.1 = 0 then z.ofLp j else -z.ofLp j
      left_inv := fun z ↦ by
        ext j; dsimp; split_ifs <;> simp
      right_inv := fun z ↦ by
        ext j; dsimp; split_ifs <;> simp
      map_add' := fun x y ↦ by
        ext j; dsimp; split_ifs <;> simp; ring
      map_smul' := fun c x ↦ by
        ext j; dsimp; split_ifs <;> simp
      norm_map' := fun z ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp; split_ifs <;> simp }
  have hsymm :
      ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        w.ofLp i * signReal (w.ofLp ⟨0, by omega⟩) ∂μHE[n - 1] =
        -(∫ z in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          z.ofLp i * signReal (z.ofLp ⟨0, by omega⟩) ∂μHE[n - 1]) := by
    conv_lhs =>
      rw [integral_sphere_comp_orthogonal U
        (fun w ↦ w.ofLp i * signReal (w.ofLp ⟨0, by omega⟩))]
    have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦
        (U z).ofLp i * signReal ((U z).ofLp ⟨0, by omega⟩)) =
        fun z ↦ -(z.ofLp i * signReal (z.ofLp ⟨0, by omega⟩)) := by
      ext z
      simp only [U, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, hi, ↓reduceIte, neg_mul]
    rw [hfun, integral_neg]
  linarith

end

end Papers.arxiv_2510_05386
