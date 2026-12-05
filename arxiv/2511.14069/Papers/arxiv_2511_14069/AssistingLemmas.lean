module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuoqing Zheng, Tao Liu, Xuyang Wu,
   "Primal-Dual Bundle Methods for Linear Equality-Constrained Problems", arXiv:2511.14069 (v1),
   https://arxiv.org/abs/2511.14069. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2511_14069.KKTDuality

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Primal and Dual Bundle Step Optimality and Summable Sequence Rates

First-order subdifferential optimality, quadratic growth, range inclusion, and unique subproblem
attainment for primal and dual proximal-bundle steps, together with convergence rates (`O(1 / k)`
ergodic average and `o(1 / k)` running minimum) for nonnegative summable sequences in
`arXiv:2511.14069v1` (*Primal-Dual Bundle Methods for Linear Equality-Constrained Problems* by
Zhuoqing Zheng, Tao Liu, and Xuyang Wu), verified under standard Lean axioms.

## Main declarations

* **Primal and dual bundle step optimality and unique attainment**:
  `exists_subgrad_of_isBMMPrimalStep`, `exists_subgrad_of_isBMMPrimalStep_zero_h`,
  `exists_subgrad_of_isBDAPrimalStep`, `exists_subgrad_of_isBDAPrimalStep_zero_h`,
  `exists_subgrad_of_isDAPrimalStep`, `exists_subgrad_of_isDAPrimalStep_zero_h`,
  `exists_subgrad_of_isMMPrimalStep`, `exists_subgrad_of_isMMPrimalStep_zero_h`,
  `isBMMDualStep_iff_isBDADualStep`, `isBDADualStep_quadratic_growth`,
  `isBDADualStep_mem_subdifferential`, `isBDADualStep_sub_mem_range`,
  `existsUnique_isBMMPrimalStep`, `existsUnique_isBDAPrimalStep`, `existsUnique_isBDADualStep`.
* **Nonnegative summable sequence convergence rates**:
  `runningMinFromOne`, `runningMin`, `summable_nonneg_rates`,
  `isLittleO_runningMin_of_runningMinFromOne`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.14069v1`):

* Section 2.2 & Appendix B: primal and dual bundle step
  first-order optimality, quadratic growth, range inclusion, and subproblem attainment, together
  with summable nonnegative sequence rates (`summable_nonneg_rates`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_14069

open Set Filter
open scoped RealInnerProductSpace Matrix Pointwise Topology NNReal

/-! ### 1. Primal and dual bundle step optimality and unique attainment -/

section BundleStepOptimality

variable {m n : ℕ}

private lemma neg_mem_subdifferential_of_isMinOn_add_quad {k : ℕ}
    {Φ : EuclideanSpace ℝ (Fin k) → EReal} {q C : EuclideanSpace ℝ (Fin k) → ℝ}
    {xNext gq : EuclideanSpace ℝ (Fin k)} (hbot : ∀ x, Φ x ≠ ⊥) (hdom : ∃ z₀, Φ z₀ ≠ ⊤)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin k) × ℝ | Φ p.1 ≤ (p.2 : EReal)})
    (hquad : ∀ d : EuclideanSpace ℝ (Fin k), ∀ t : ℝ,
      q (xNext + t • d) = q xNext + t * ⟪gq, d⟫ + t ^ 2 * C d)
    (hmin : IsMinOn (fun x ↦ Φ x + (q x : EReal)) Set.univ xNext) :
    Φ xNext ≠ ⊥ ∧ Φ xNext ≠ ⊤ ∧
      -gq ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin k))) Φ xNext := by
  obtain ⟨z₀, hz₀⟩ := hdom
  have hmin_u := isMinOn_univ_iff.mp hmin
  have hx_top : Φ xNext ≠ ⊤ := fun ht ↦ by
    have hle0 := hmin_u z₀
    rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hle0
    exact EReal.add_ne_top hz₀ (EReal.coe_ne_top _) hle0
  refine ⟨hbot xNext, hx_top,
    (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
      (innerₗ (EuclideanSpace ℝ (Fin k))) hbot hx_top).mpr fun z hz ↦ ?_⟩
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]
  have hstep : ∀ {t : ℝ}, 0 < t → t < 1 →
      (Φ xNext).toReal - ⟪gq, z - xNext⟫ ≤ (Φ z).toReal + t * C (z - xNext) := by
    intro t ht0 ht1
    set w : EuclideanSpace ℝ (Fin k) := (1 - t) • xNext + t • z
    have hw_eq : w = xNext + t • (z - xNext) := by simp only [w]; module
    have hcomb := TauCeti.le_coe_of_convex_epigraph hconv hx_top hz
      (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hle_w := (hmin_u w).trans (add_le_add_left hcomb (q w : EReal))
    conv_lhs at hle_w => rw [← EReal.coe_toReal hx_top (hbot xNext)]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hw_eq, hquad (z - xNext) t] at hle_w
    have hmul : 0 ≤ t * ((Φ z).toReal - (Φ xNext).toReal + ⟪gq, z - xNext⟫ +
        t * C (z - xNext)) := by linarith
    linarith [nonneg_of_mul_nonneg_right hmul ht0]
  by_contra! hgt
  set δ : ℝ := (Φ xNext).toReal - ⟪gq, z - xNext⟫ - (Φ z).toReal
  have hδ : 0 < δ := sub_pos.mpr hgt
  set M : ℝ := |C (z - xNext)| + 1
  have hM : 0 < M := by positivity
  set t : ℝ := min (1 / 2) (δ / (2 * M))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have htM : t * M ≤ δ / 2 := by
    have hle : t ≤ δ / (2 * M) := min_le_right _ _
    rw [div_mul_eq_div_div] at hle
    exact (le_div_iff₀ hM).mp hle
  have htC : t * C (z - xNext) ≤ t * M :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by simp [M])) ht0.le
  linarith [hstep ht0 ht1]

private lemma subdifferential_erealCompositeObj_eq {fHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} (hfHat : ConvexOn ℝ Set.univ fHat)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ (p.2 : EReal)})
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.erealCompositeObj fHat h) x =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) h x +
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (fHat z : EReal)) x := by
  obtain ⟨z₀, hz₀⟩ := hh_prop.exists_ne_top
  have hf_epi : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | (fHat q.1 : EReal) ≤ (q.2 : EReal)} :=
    by
    convert hfHat.convex_epigraph using 1
    ext ⟨z, r⟩
    simp [EReal.coe_le_coe_iff]
  have hcont := (continuous_of_convexOn_univ hfHat).continuousAt (x := z₀)
  have hqual : ∃ x₀ : EuclideanSpace ℝ (Fin n), h x₀ ≠ ⊤ ∧ (fHat x₀ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, (fHat w : EReal) ≤ (M : EReal) := by
    refine ⟨z₀, hz₀, EReal.coe_ne_top _, fHat z₀ + 1, ?_⟩
    filter_upwards [hcont.eventually (gt_mem_nhds (lt_add_one (fHat z₀)))] with w hw
    exact EReal.coe_le_coe_iff.mpr hw.le
  have hcomm : TauCeti.erealCompositeObj fHat h = h + (fun z ↦ (fHat z : EReal)) := by
    ext z; rw [TauCeti.erealCompositeObj_def, Pi.add_apply, add_comm]
  rw [hcomm]
  exact TauCeti.subdifferential_innerₗ_add_eq hh_conv hf_epi hh_prop.ne_bot
    (fun _ ↦ EReal.coe_ne_bot _) hqual x

private lemma bmm_quad_expansion (A : Matrix (Fin m) (Fin n) ℝ)
    (b vk : EuclideanSpace ℝ (Fin m)) (ρ c_p : ℝ) (xk xNext d : EuclideanSpace ℝ (Fin n))
    (t : ℝ) :
    (⟪vk, A.toEuclideanLin (xNext + t • d) - b⟫ +
        ρ / 2 * ‖A.toEuclideanLin (xNext + t • d) - b‖ ^ 2 +
        c_p / 2 * ‖(xNext + t • d) - xk‖ ^ 2) =
      (⟪vk, A.toEuclideanLin xNext - b⟫ + ρ / 2 * ‖A.toEuclideanLin xNext - b‖ ^ 2 +
          c_p / 2 * ‖xNext - xk‖ ^ 2) +
        t * ⟪c_p • (xNext - xk) + Aᵀ.toEuclideanLin vk +
            ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b), d⟫ +
        t ^ 2 * (ρ / 2 * ‖A.toEuclideanLin d‖ ^ 2 + c_p / 2 * ‖d‖ ^ 2) := by
  have hA : A.toEuclideanLin (xNext + t • d) - b =
      (A.toEuclideanLin xNext - b) + t • A.toEuclideanLin d := by
    rw [map_add, map_smul]; abel
  have hx : (xNext + t • d) - xk = (xNext - xk) + t • d := by abel
  have hadj1 : ⟪Aᵀ.toEuclideanLin vk, d⟫ = ⟪vk, A.toEuclideanLin d⟫ := by
    rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm]
  have hadj2 : ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b), d⟫ =
      ⟪A.toEuclideanLin xNext - b, A.toEuclideanLin d⟫ := by
    rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm]
  rw [hA, hx, inner_add_right, real_inner_smul_right, norm_add_sq_real, norm_add_sq_real,
    norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, real_inner_smul_right,
    real_inner_smul_right, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, hadj1, hadj2]
  ring

/-- First-order optimality condition for the BMM primal bundle step: there exist
`gHat ∈ ∂fHat(xNext)` and `s ∈ ∂h(xNext)` satisfying
`gHat + s + c_p • (xNext - xk) + Aᵀ v^k + ρ Aᵀ (A xNext - b) = 0`. -/
theorem exists_subgrad_of_isBMMPrimalStep {fHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ρ c_p : ℝ} {xk xNext : EuclideanSpace ℝ (Fin n)}
    {vk : EuclideanSpace ℝ (Fin m)} (hfHat : ConvexOn ℝ Set.univ fHat)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hstep : IsBMMPrimalStep fHat h A b ρ c_p xk vk xNext) :
    h xNext ≠ ⊥ ∧ h xNext ≠ ⊤ ∧
      ∃ gHat ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (fHat z : EReal)) xNext,
        ∃ s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) h xNext,
          gHat + s + c_p • (xNext - xk) + Aᵀ.toEuclideanLin vk +
            ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b) = 0 := by
  obtain ⟨z₀, hz₀⟩ := hh_prop.exists_ne_top
  have hmin : IsMinOn (fun x ↦ TauCeti.erealCompositeObj fHat h x +
      ((⟪vk, A.toEuclideanLin x - b⟫ + ρ / 2 * ‖A.toEuclideanLin x - b‖ ^ 2 +
        c_p / 2 * ‖x - xk‖ ^ 2 : ℝ) : EReal)) Set.univ xNext := by
    have hs := isBMMPrimalStep_iff.mp hstep
    convert hs using 1
    ext x
    simp only [augLagrangian_apply, EReal.coe_add, add_assoc]
  obtain ⟨hFbot, hFtop, hmem⟩ := neg_mem_subdifferential_of_isMinOn_add_quad
    (TauCeti.erealCompositeObj_ne_bot hh_prop.ne_bot)
    ⟨z₀, mt TauCeti.erealCompositeObj_eq_top_iff.mp hz₀⟩
    (convex_epigraph_erealCompositeObj hfHat hh_prop.ne_bot hh_conv)
    (bmm_quad_expansion A b vk ρ c_p xk xNext) hmin
  rw [subdifferential_erealCompositeObj_eq hfHat hh_prop hh_conv xNext, Set.mem_add] at hmem
  obtain ⟨s, hs, gHat, hgHat, hsum⟩ := hmem
  refine ⟨mt TauCeti.erealCompositeObj_eq_bot_iff.mpr hFbot,
    mt TauCeti.erealCompositeObj_eq_top_iff.mpr hFtop, gHat, hgHat, s, hs, ?_⟩
  have hzero := add_eq_zero_iff_eq_neg.mpr hsum
  abel_nf at hzero ⊢
  exact hzero

/-- First-order optimality condition for the BMM primal bundle step when `h = 0`. -/
theorem exists_subgrad_of_isBMMPrimalStep_zero_h {fHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {ρ c_p : ℝ}
    {xk xNext : EuclideanSpace ℝ (Fin n)} {vk : EuclideanSpace ℝ (Fin m)}
    (hfHat : ConvexOn ℝ Set.univ fHat)
    (hstep : IsBMMPrimalStep fHat 0 A b ρ c_p xk vk xNext) :
    ∃ gHat ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (fHat z : EReal)) xNext,
      gHat + c_p • (xNext - xk) + Aᵀ.toEuclideanLin vk +
        ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b) = 0 := by
  have hmin : IsMinOn (fun x ↦ (fHat x : EReal) +
      ((⟪vk, A.toEuclideanLin x - b⟫ + ρ / 2 * ‖A.toEuclideanLin x - b‖ ^ 2 +
        c_p / 2 * ‖x - xk‖ ^ 2 : ℝ) : EReal)) Set.univ xNext := by
    have hs := isBMMPrimalStep_iff.mp hstep
    convert hs using 1
    ext x
    simp only [augLagrangian_apply, TauCeti.erealCompositeObj_zero_right, EReal.coe_add, add_assoc]
  have hf_epi : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | (fHat p.1 : EReal) ≤ (p.2 : EReal)} :=
    by
    convert hfHat.convex_epigraph using 1
    ext ⟨z, r⟩
    simp [EReal.coe_le_coe_iff]
  obtain ⟨-, -, hmem⟩ := neg_mem_subdifferential_of_isMinOn_add_quad
    (fun _ ↦ EReal.coe_ne_bot _) ⟨0, EReal.coe_ne_top _⟩ hf_epi
    (bmm_quad_expansion A b vk ρ c_p xk xNext) hmin
  refine ⟨-(c_p • (xNext - xk) + Aᵀ.toEuclideanLin vk +
    ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b)), hmem, ?_⟩
  abel

/-- First-order optimality condition for the BDA primal bundle step: there exist
`gHat ∈ ∂fHat(xNext)` and `s ∈ ∂h(xNext)` satisfying
`gHat + s + c_p • (xNext - xk) + Aᵀ v^k = 0`. -/
theorem exists_subgrad_of_isBDAPrimalStep {fHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c_p : ℝ} {xk xNext : EuclideanSpace ℝ (Fin n)}
    {vk : EuclideanSpace ℝ (Fin m)} (hfHat : ConvexOn ℝ Set.univ fHat)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hstep : IsBDAPrimalStep fHat h A b c_p xk vk xNext) :
    h xNext ≠ ⊥ ∧ h xNext ≠ ⊤ ∧
      ∃ gHat ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (fHat z : EReal)) xNext,
        ∃ s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) h xNext,
          gHat + s + c_p • (xNext - xk) + Aᵀ.toEuclideanLin vk = 0 := by
  have hbmm : IsBMMPrimalStep fHat h A b 0 c_p xk vk xNext := by
    simpa [isBMMPrimalStep_iff, isBDAPrimalStep_iff] using hstep
  obtain ⟨hbot, htop, gHat, hgHat, s, hs, heq⟩ :=
    exists_subgrad_of_isBMMPrimalStep hfHat hh_prop hh_conv hbmm
  simp only [zero_smul, add_zero] at heq
  exact ⟨hbot, htop, gHat, hgHat, s, hs, heq⟩

/-- First-order optimality condition for the BDA primal bundle step when `h = 0`. -/
theorem exists_subgrad_of_isBDAPrimalStep_zero_h {fHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {c_p : ℝ}
    {xk xNext : EuclideanSpace ℝ (Fin n)} {vk : EuclideanSpace ℝ (Fin m)}
    (hfHat : ConvexOn ℝ Set.univ fHat)
    (hstep : IsBDAPrimalStep fHat 0 A b c_p xk vk xNext) :
    ∃ gHat ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (fHat z : EReal)) xNext,
      gHat + c_p • (xNext - xk) + Aᵀ.toEuclideanLin vk = 0 := by
  have hbmm : IsBMMPrimalStep fHat 0 A b 0 c_p xk vk xNext := by
    simpa [isBMMPrimalStep_iff, isBDAPrimalStep_iff] using hstep
  obtain ⟨gHat, hgHat, heq⟩ := exists_subgrad_of_isBMMPrimalStep_zero_h hfHat hbmm
  simp only [zero_smul, add_zero] at heq
  exact ⟨gHat, hgHat, heq⟩

/-- First-order optimality condition for the exact DA primal step: there exists `s ∈ ∂h(xNext)`
satisfying `gradient f xNext + s + Aᵀ v^k = 0`. -/
theorem exists_subgrad_of_isDAPrimalStep {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {vk : EuclideanSpace ℝ (Fin m)}
    {xNext : EuclideanSpace ℝ (Fin n)} (hf : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hstep : IsDAPrimalStep f h A b vk xNext) :
    h xNext ≠ ⊥ ∧ h xNext ≠ ⊤ ∧
      ∃ s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) h xNext,
         gradient f xNext + s + Aᵀ.toEuclideanLin vk = 0 := by
  have hbda := (isBDAPrimalStep_zero_iff f h A b 0 vk xNext).mpr hstep
  obtain ⟨hbot, htop, gHat, hgHat, s, hs, heq⟩ :=
    exists_subgrad_of_isBDAPrimalStep hf hh_prop hh_conv hbda
  rw [(mem_subdifferential_coe_iff_eq_gradient hf (hd xNext)).mp hgHat, zero_smul,
    add_zero] at heq
  exact ⟨hbot, htop, s, hs, heq⟩

/-- First-order optimality condition for the exact DA primal step when `h = 0`:
`gradient f xNext + Aᵀ v^k = 0`. -/
theorem exists_subgrad_of_isDAPrimalStep_zero_h {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {vk : EuclideanSpace ℝ (Fin m)} {xNext : EuclideanSpace ℝ (Fin n)}
    (hf : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hstep : IsDAPrimalStep f 0 A b vk xNext) :
    gradient f xNext + Aᵀ.toEuclideanLin vk = 0 := by
  have hbda := (isBDAPrimalStep_zero_iff f 0 A b 0 vk xNext).mpr hstep
  obtain ⟨gHat, hgHat, heq⟩ := exists_subgrad_of_isBDAPrimalStep_zero_h hf hbda
  rwa [(mem_subdifferential_coe_iff_eq_gradient hf (hd xNext)).mp hgHat, zero_smul,
    add_zero] at heq

/-- First-order optimality condition for the exact MM primal step: there exists `gF ∈ ∂F(xNext)`
satisfying `gF + Aᵀ v^k + ρ Aᵀ (A xNext - b) = 0`. -/
theorem exists_subgrad_of_isMMPrimalStep {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ρ : ℝ} {vk : EuclideanSpace ℝ (Fin m)}
    {xNext : EuclideanSpace ℝ (Fin n)} (hf : ConvexOn ℝ Set.univ f)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hstep : IsMMPrimalStep f h A b ρ vk xNext) :
    h xNext ≠ ⊥ ∧ h xNext ≠ ⊤ ∧
      ∃ gF ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.erealCompositeObj f h) xNext,
        gF + Aᵀ.toEuclideanLin vk + ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b) = 0 := by
  obtain ⟨z₀, hz₀⟩ := hh_prop.exists_ne_top
  have hmin : IsMinOn (fun x ↦ TauCeti.erealCompositeObj f h x +
      ((⟪vk, A.toEuclideanLin x - b⟫ + ρ / 2 * ‖A.toEuclideanLin x - b‖ ^ 2 +
        (0 : ℝ) / 2 * ‖x - 0‖ ^ 2 : ℝ) : EReal)) Set.univ xNext := by
    simpa [augLagrangian_apply] using isMMPrimalStep_iff.mp hstep
  obtain ⟨hFbot, hFtop, hmem⟩ := neg_mem_subdifferential_of_isMinOn_add_quad
    (TauCeti.erealCompositeObj_ne_bot hh_prop.ne_bot)
    ⟨z₀, mt TauCeti.erealCompositeObj_eq_top_iff.mp hz₀⟩
    (convex_epigraph_erealCompositeObj hf hh_prop.ne_bot hh_conv)
    (bmm_quad_expansion A b vk ρ 0 0 xNext) hmin
  simp only [zero_smul, zero_add] at hmem
  refine ⟨mt TauCeti.erealCompositeObj_eq_bot_iff.mpr hFbot,
    mt TauCeti.erealCompositeObj_eq_top_iff.mpr hFtop,
    -(Aᵀ.toEuclideanLin vk + ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b)), hmem, ?_⟩
  abel

/-- First-order optimality condition for the exact MM primal step when `h = 0`:
`gradient f xNext + Aᵀ v^k + ρ Aᵀ (A xNext - b) = 0`. -/
theorem exists_subgrad_of_isMMPrimalStep_zero_h {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {ρ : ℝ}
    {vk : EuclideanSpace ℝ (Fin m)} {xNext : EuclideanSpace ℝ (Fin n)}
    (hf : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hstep : IsMMPrimalStep f 0 A b ρ vk xNext) :
    gradient f xNext + Aᵀ.toEuclideanLin vk +
      ρ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b) = 0 := by
  have hbmm := (isBMMPrimalStep_zero_cp_iff f 0 A b ρ 0 vk xNext).mpr hstep
  obtain ⟨gHat, hgHat, heq⟩ := exists_subgrad_of_isBMMPrimalStep_zero_h hf hbmm
  rwa [(mem_subdifferential_coe_iff_eq_gradient hf (hd xNext)).mp hgHat, zero_smul,
    add_zero] at heq

/-- Definitional equivalence between `IsBMMDualStep` and `IsBDADualStep`. -/
theorem isBMMDualStep_iff_isBDADualStep
    {qRhoHat : EuclideanSpace ℝ (Fin m) → ℝ} {c_d : ℝ} {vk vNext : EuclideanSpace ℝ (Fin m)} :
    IsBMMDualStep qRhoHat c_d vk vNext ↔ IsBDADualStep qRhoHat c_d vk vNext := by
  rw [isBMMDualStep_iff, isBDADualStep_iff]

/-- Strong convexity quadratic growth inequality for the proximal dual bundle update
`IsBDADualStep qHat c_d vk vNext` when `qHat` is concave and `0 ≤ c_d`. -/
theorem isBDADualStep_quadratic_growth {qHat : EuclideanSpace ℝ (Fin m) → ℝ} {c_d : ℝ}
    {vk vNext : EuclideanSpace ℝ (Fin m)} (hq : ConcaveOn ℝ Set.univ qHat) (hcd : 0 ≤ c_d)
    (hstep : IsBDADualStep qHat c_d vk vNext) (v : EuclideanSpace ℝ (Fin m)) :
    (-qHat vNext + c_d / 2 * ‖vNext - vk‖ ^ 2) - (-qHat v + c_d / 2 * ‖v - vk‖ ^ 2) ≤
      -(c_d / 2) * ‖vNext - v‖ ^ 2 := by
  have hmin := isMinOn_univ_iff.mp (isBDADualStep_iff.mp hstep)
  have hφ : ConvexOn ℝ Set.univ (fun w ↦ -qHat w) := hq.neg
  have hline : ∀ {t : ℝ}, 0 < t → t < 1 →
      (-qHat vNext + c_d / 2 * ‖vNext - vk‖ ^ 2) - (-qHat v + c_d / 2 * ‖v - vk‖ ^ 2) ≤
        -(c_d / 2) * (1 - t) * ‖vNext - v‖ ^ 2 := by
    intro t ht0 ht1
    set w : EuclideanSpace ℝ (Fin m) := (1 - t) • vNext + t • v
    have hle := hmin w
    have hconv_w := hφ.2 (mem_univ vNext) (mem_univ v) (sub_nonneg.mpr ht1.le) ht0.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv_w
    have hnorm_w : ‖w - vk‖ ^ 2 =
        (1 - t) * ‖vNext - vk‖ ^ 2 + t * ‖v - vk‖ ^ 2 - t * (1 - t) * ‖vNext - v‖ ^ 2 := by
      have hw1 : w - vk = (vNext - vk) + t • ((v - vk) - (vNext - vk)) := by
        simp only [w]; module
      have hdiff : (v - vk) - (vNext - vk) = -(vNext - v) := by abel
      have hv_norm : ‖v - vk‖ ^ 2 =
          ‖vNext - vk‖ ^ 2 + 2 * ⟪vNext - vk, (v - vk) - (vNext - vk)⟫ + ‖vNext - v‖ ^ 2 := by
        calc
          ‖v - vk‖ ^ 2 = ‖(vNext - vk) + ((v - vk) - (vNext - vk))‖ ^ 2 := by
            congr 1; abel_nf
          _ = ‖vNext - vk‖ ^ 2 + 2 * ⟪vNext - vk, (v - vk) - (vNext - vk)⟫ +
                ‖(v - vk) - (vNext - vk)‖ ^ 2 := norm_add_sq_real _ _
          _ = _ := by rw [hdiff, norm_neg]
      rw [hw1, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le,
        mul_pow, hdiff, norm_neg]
      have h2inner : 2 * ⟪vNext - vk, -(vNext - v)⟫ =
          ‖v - vk‖ ^ 2 - ‖vNext - vk‖ ^ 2 - ‖vNext - v‖ ^ 2 := by
        rw [← hdiff]; linarith
      linarith [congrArg (fun u ↦ t * u) h2inner]
    have hquad_le : c_d / 2 * ‖w - vk‖ ^ 2 =
        (1 - t) * (c_d / 2 * ‖vNext - vk‖ ^ 2) + t * (c_d / 2 * ‖v - vk‖ ^ 2) -
          t * ((c_d / 2) * (1 - t) * ‖vNext - v‖ ^ 2) := by
      rw [hnorm_w]; ring
    have hmul : 0 ≤ t * ((-qHat v + c_d / 2 * ‖v - vk‖ ^ 2) -
        (-qHat vNext + c_d / 2 * ‖vNext - vk‖ ^ 2) -
        (c_d / 2) * (1 - t) * ‖vNext - v‖ ^ 2) := by
      linarith
    linarith [nonneg_of_mul_nonneg_right hmul ht0]
  by_contra! hgt
  set δ : ℝ := ((-qHat vNext + c_d / 2 * ‖vNext - vk‖ ^ 2) -
    (-qHat v + c_d / 2 * ‖v - vk‖ ^ 2)) - (-(c_d / 2) * ‖vNext - v‖ ^ 2)
  have hδ : 0 < δ := sub_pos.mpr hgt
  set M : ℝ := (c_d / 2) * ‖vNext - v‖ ^ 2 + 1
  have hM : 0 < M := by positivity
  set t : ℝ := min (1 / 2) (δ / (2 * M))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have htM : t * M ≤ δ / 2 := by
    have hle : t ≤ δ / (2 * M) := min_le_right _ _
    rw [div_mul_eq_div_div] at hle
    exact (le_div_iff₀ hM).mp hle
  have h1 : t * ((c_d / 2) * ‖vNext - v‖ ^ 2) ≤ t * M :=
    mul_le_mul_of_nonneg_left (by simp [M]) ht0.le
  have hexp : -(c_d / 2) * (1 - t) * ‖vNext - v‖ ^ 2 =
      -(c_d / 2) * ‖vNext - v‖ ^ 2 + t * ((c_d / 2) * ‖vNext - v‖ ^ 2) := by ring
  have hδ_eq : δ = ((-qHat vNext + c_d / 2 * ‖vNext - vk‖ ^ 2) -
      (-qHat v + c_d / 2 * ‖v - vk‖ ^ 2)) - (-(c_d / 2) * ‖vNext - v‖ ^ 2) := rfl
  linarith [hline ht0 ht1, hexp, hδ_eq]

/-- First-order subgradient optimality for the proximal dual bundle update:
`c_d • (vk - vNext) ∈ ∂(-qHat)(vNext)`. -/
theorem isBDADualStep_mem_subdifferential {qHat : EuclideanSpace ℝ (Fin m) → ℝ} {c_d : ℝ}
    {vk vNext : EuclideanSpace ℝ (Fin m)} (hq : ConcaveOn ℝ Set.univ qHat) (hcd : 0 ≤ c_d)
    (hstep : IsBDADualStep qHat c_d vk vNext) :
    c_d • (vk - vNext) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
        (fun w ↦ (-qHat w : EReal)) vNext := by
  have hfun : (fun w ↦ (-qHat w : EReal)) = fun w ↦ ((-qHat w : ℝ) : EReal) := by
    ext w; simp
  rw [hfun, TauCeti.mem_subdifferential_coe_iff]
  intro v
  have hqg := isBDADualStep_quadratic_growth hq hcd hstep v
  have hnorm : ‖vNext - vk‖ ^ 2 - ‖v - vk‖ ^ 2 + ‖vNext - v‖ ^ 2 =
      2 * ⟪v - vNext, vk - vNext⟫ := by
    have hv : v - vk = (v - vNext) + (vNext - vk) := by abel
    rw [hv, norm_add_sq_real, norm_sub_rev vNext v]
    have hinner : ⟪v - vNext, vk - vNext⟫ = -⟪v - vNext, vNext - vk⟫ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  rw [innerₗ_apply_apply, real_inner_smul_right]
  have hmul : c_d / 2 * ‖vNext - vk‖ ^ 2 - c_d / 2 * ‖v - vk‖ ^ 2 +
      c_d / 2 * ‖vNext - v‖ ^ 2 = c_d * ⟪v - vNext, vk - vNext⟫ := by
    calc
      c_d / 2 * ‖vNext - vk‖ ^ 2 - c_d / 2 * ‖v - vk‖ ^ 2 + c_d / 2 * ‖vNext - v‖ ^ 2
        = c_d / 2 * (‖vNext - vk‖ ^ 2 - ‖v - vk‖ ^ 2 + ‖vNext - v‖ ^ 2) := by ring
      _ = c_d * ⟪v - vNext, vk - vNext⟫ := by rw [hnorm]; ring
  linarith

/-- Under `0 < c_d` and `DualSubgradInRangeAssumption A qHat`, the dual bundle step increment
`vNext - vk` lies in `range(A)`. -/
theorem isBDADualStep_sub_mem_range {A : Matrix (Fin m) (Fin n) ℝ}
    {qHat : EuclideanSpace ℝ (Fin m) → ℝ} {c_d : ℝ} {vk vNext : EuclideanSpace ℝ (Fin m)}
    (hq : ConcaveOn ℝ Set.univ qHat) (hcd : 0 < c_d)
    (hrange : DualSubgradInRangeAssumption A qHat)
    (hstep : IsBDADualStep qHat c_d vk vNext) :
    vNext - vk ∈ LinearMap.range A.toEuclideanLin := by
  have hmem := dualSubgradInRangeAssumption_iff.mp hrange vNext
    (isBDADualStep_mem_subdifferential hq hcd.le hstep)
  have hsmul := (LinearMap.range A.toEuclideanLin).smul_mem (-c_d⁻¹) hmem
  rwa [smul_smul, neg_mul, inv_mul_cancel₀ hcd.ne', neg_one_smul, neg_sub] at hsmul

private lemma lowerSemicontinuous_erealCompositeObj {k : ℕ}
    {g : EuclideanSpace ℝ (Fin k) → ℝ} {ψ : EuclideanSpace ℝ (Fin k) → EReal}
    (hg : Continuous g) (hbot : ∀ z, ψ z ≠ ⊥) (hψ : LowerSemicontinuous ψ) :
    LowerSemicontinuous (TauCeti.erealCompositeObj g ψ) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · simp [isClosed_univ]
  rcases eq_or_ne y ⊥ with rfl | hy_bot
  · have hemp : TauCeti.erealCompositeObj g ψ ⁻¹' Iic ⊥ = ∅ := by
      ext z
      simp [mem_preimage, TauCeti.erealCompositeObj_ne_bot hbot z]
    rw [hemp]
    exact isClosed_empty
  lift y to ℝ using ⟨hy_top, hy_bot⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  simp only [mem_compl_iff, mem_preimage, mem_Iic, not_le,
    TauCeti.erealCompositeObj_def] at hz
  have hlt : ((y - g z : ℝ) : EReal) < ψ z := by
    rcases eq_or_ne (ψ z) ⊤ with htop | htop
    · rw [htop]; exact EReal.coe_lt_top _
    · rw [← EReal.coe_toReal htop (hbot z), ← EReal.coe_add, EReal.coe_lt_coe_iff] at hz
      rw [← EReal.coe_toReal htop (hbot z), EReal.coe_lt_coe_iff]
      linarith
  obtain ⟨u, hu1, hu2⟩ := exists_between hlt
  lift u to ℝ using ⟨ne_top_of_lt hu2, ne_bot_of_gt hu1⟩
  rw [EReal.coe_lt_coe_iff] at hu1
  have hev_g : ∀ᶠ w in 𝓝 z, y - g w < u :=
    ((continuous_const.sub hg).continuousAt).eventually (gt_mem_nhds hu1)
  have hev_ψ : ∀ᶠ w in 𝓝 z, (u : EReal) < ψ w := hψ z (u : EReal) hu2
  filter_upwards [hev_g, hev_ψ] with w hwg hwψ
  simp only [mem_compl_iff, mem_preimage, mem_Iic, not_le, TauCeti.erealCompositeObj_def]
  have hy_lt : (y : EReal) < ((g w + u : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
  refine hy_lt.trans_le ?_
  rw [EReal.coe_add]
  exact add_le_add_right hwψ.le (g w : EReal)

private lemma existsUnique_isMinOn_erealCompositeObj_add_prox {k : ℕ}
    {g : EuclideanSpace ℝ (Fin k) → ℝ} {ψ : EuclideanSpace ℝ (Fin k) → EReal} {c : ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hψ_prop : TauCeti.IsProper ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin k) × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    (hc : 0 < c) (x₀ : EuclideanSpace ℝ (Fin k)) :
    ∃! p : EuclideanSpace ℝ (Fin k),
      IsMinOn (fun z ↦ TauCeti.erealCompositeObj g ψ z + ((c / 2 * ‖z - x₀‖ ^ 2 : ℝ) : EReal))
        Set.univ p := by
  let Φ : EuclideanSpace ℝ (Fin k) → EReal := TauCeti.erealCompositeObj g ψ
  obtain ⟨z₀, hz₀⟩ := hψ_prop.exists_ne_top
  have hΦ_prop : TauCeti.IsProper Φ := TauCeti.isProper_iff.mpr
    ⟨TauCeti.erealCompositeObj_ne_bot hψ_prop.ne_bot, z₀,
      mt TauCeti.erealCompositeObj_eq_top_iff.mp hz₀⟩
  have hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin k) × ℝ | Φ p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_erealCompositeObj hg hψ_prop.ne_bot hψ_conv
  have hΦ_lsc : LowerSemicontinuous Φ :=
    lowerSemicontinuous_erealCompositeObj (continuous_of_convexOn_univ hg) hψ_prop.ne_bot hψ_lsc
  let τ : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.mp (inv_pos.mpr hc)
  have heq_obj : ∀ z : EuclideanSpace ℝ (Fin k),
      Φ z + (((edist x₀ z ^ 2 / (2 * (τ : ENNReal)) : ENNReal)) : EReal) =
        Φ z + ((c / 2 * ‖z - x₀‖ ^ 2 : ℝ) : EReal) := fun z ↦ by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x₀ z, dist_eq_norm, norm_sub_rev]
    congr 2
    change ‖z - x₀‖ ^ 2 / (2 * c⁻¹) = c / 2 * ‖z - x₀‖ ^ 2
    field_simp [hc.ne']
  have hiff : ∀ p : EuclideanSpace ℝ (Fin k),
      p ∈ TauCeti.moreauYosidaResolvent Φ τ x₀ ↔
        IsMinOn (fun z ↦ Φ z + ((c / 2 * ‖z - x₀‖ ^ 2 : ℝ) : EReal)) Set.univ p := fun p ↦ by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]
    simp_rw [heq_obj]
  simpa only [hiff] using
    TauCeti.existsUnique_mem_moreauYosidaResolvent hΦ_prop hΦ_conv hΦ_lsc hτ x₀

/-- Existence and uniqueness of the BMM primal bundle step `xNext` when `0 ≤ ρ` and `0 < c_p`. -/
theorem existsUnique_isBMMPrimalStep {fHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ρ c_p : ℝ} (hfHat : ConvexOn ℝ Set.univ fHat)
    (hh_prop : TauCeti.IsProper h) (hh_lsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hρ : 0 ≤ ρ) (hcp : 0 < c_p) (xk : EuclideanSpace ℝ (Fin n))
    (vk : EuclideanSpace ℝ (Fin m)) :
    ∃! xNext : EuclideanSpace ℝ (Fin n), IsBMMPrimalStep fHat h A b ρ c_p xk vk xNext := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    fHat z + ⟪vk, A.toEuclideanLin z - b⟫ + ρ / 2 * ‖A.toEuclideanLin z - b‖ ^ 2
  have hg_aff : ConvexOn ℝ Set.univ (fun z ↦ ⟪vk, A.toEuclideanLin z - b⟫) := by
    refine ⟨convex_univ, fun x _ y _ a d ha hd had ↦ ?_⟩
    dsimp only
    have hcomb : A.toEuclideanLin (a • x + d • y) - b =
        a • (A.toEuclideanLin x - b) + d • (A.toEuclideanLin y - b) := by
      rw [map_add, map_smul, map_smul]
      calc
        a • A.toEuclideanLin x + d • A.toEuclideanLin y - b
          = a • A.toEuclideanLin x + d • A.toEuclideanLin y - (a + d) • b := by
            rw [had, one_smul]
        _ = _ := by module
    rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp [smul_eq_mul]
  have hg_pen : ConvexOn ℝ Set.univ (fun z ↦ ρ / 2 * ‖A.toEuclideanLin z - b‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a d ha hd had ↦ ?_⟩
    simp only [smul_eq_mul]
    have hcomb : A.toEuclideanLin (a • x + d • y) - b =
        a • (A.toEuclideanLin x - b) + d • (A.toEuclideanLin y - b) := by
      rw [map_add, map_smul, map_smul]
      calc
        a • A.toEuclideanLin x + d • A.toEuclideanLin y - b
          = a • A.toEuclideanLin x + d • A.toEuclideanLin y - (a + d) • b := by
            rw [had, one_smul]
        _ = _ := by module
    set ux := A.toEuclideanLin x - b
    set uy := A.toEuclideanLin y - b
    have htri : ‖a • ux + d • uy‖ ≤ a * ‖ux‖ + d * ‖uy‖ := (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hd]
    have hsq : ‖a • ux + d • uy‖ ^ 2 ≤ a * ‖ux‖ ^ 2 + d * ‖uy‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hdiff : a * ‖ux‖ ^ 2 + d * ‖uy‖ ^ 2 - (a * ‖ux‖ + d * ‖uy‖) ^ 2 =
          a * d * (‖ux‖ - ‖uy‖) ^ 2 := by
        linear_combination (a * ‖ux‖ ^ 2 + d * ‖uy‖ ^ 2) * had.symm
      nlinarith [sq_nonneg (‖ux‖ - ‖uy‖), mul_nonneg ha hd]
    rw [hcomb]
    calc
      ρ / 2 * ‖a • ux + d • uy‖ ^ 2 ≤ ρ / 2 * (a * ‖ux‖ ^ 2 + d * ‖uy‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = a * (ρ / 2 * ‖ux‖ ^ 2) + d * (ρ / 2 * ‖uy‖ ^ 2) := by ring
  have hg_conv : ConvexOn ℝ Set.univ g := (hfHat.add hg_aff).add hg_pen
  have heq : ∀ z : EuclideanSpace ℝ (Fin n),
      TauCeti.erealCompositeObj g h z = augLagrangian fHat h A b ρ z vk := fun z ↦ by
    simp only [g, TauCeti.erealCompositeObj_def, augLagrangian_apply, EReal.coe_add, add_assoc]
    congr 1
    ac_rfl
  have hex := existsUnique_isMinOn_erealCompositeObj_add_prox hg_conv hh_prop hh_lsc hh_conv
    hcp xk
  simpa only [isBMMPrimalStep_iff, heq] using hex

/-- Existence and uniqueness of the BDA primal bundle step `xNext` when `0 < c_p`. -/
theorem existsUnique_isBDAPrimalStep {fHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {c_p : ℝ} (hfHat : ConvexOn ℝ Set.univ fHat)
    (hh_prop : TauCeti.IsProper h) (hh_lsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hcp : 0 < c_p) (xk : EuclideanSpace ℝ (Fin n)) (vk : EuclideanSpace ℝ (Fin m)) :
    ∃! xNext : EuclideanSpace ℝ (Fin n), IsBDAPrimalStep fHat h A b c_p xk vk xNext := by
  have hex := existsUnique_isBMMPrimalStep (A := A) (b := b) hfHat hh_prop hh_lsc hh_conv
    (le_rfl : (0 : ℝ) ≤ 0) hcp xk vk
  simpa only [isBMMPrimalStep_iff, isBDAPrimalStep_iff, augLagrangian_zero_rho] using hex

/-- Existence and uniqueness of the proximal dual bundle step `vNext` when `qHat` is concave and
`0 < c_d`. -/
theorem existsUnique_isBDADualStep {qHat : EuclideanSpace ℝ (Fin m) → ℝ} {c_d : ℝ}
    (hq : ConcaveOn ℝ Set.univ qHat) (hcd : 0 < c_d) (vk : EuclideanSpace ℝ (Fin m)) :
    ∃! vNext : EuclideanSpace ℝ (Fin m), IsBDADualStep qHat c_d vk vNext := by
  have h0_prop : TauCeti.IsProper (0 : EuclideanSpace ℝ (Fin m) → EReal) :=
    TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.zero_ne_bot, 0, EReal.zero_ne_top⟩
  have h0_lsc : LowerSemicontinuous (0 : EuclideanSpace ℝ (Fin m) → EReal) :=
    lowerSemicontinuous_const
  have h0_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin m) × ℝ |
      (0 : EReal) ≤ (p.2 : EReal)} := by
    rintro ⟨v₁, r₁⟩ hr₁ ⟨v₂, r₂⟩ hr₂ a d ha hd had
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
    positivity
  have hex := existsUnique_isMinOn_erealCompositeObj_add_prox hq.neg h0_prop h0_lsc h0_conv
    hcd vk
  have hiff : ∀ p : EuclideanSpace ℝ (Fin m),
      IsMinOn (fun z ↦ TauCeti.erealCompositeObj (-qHat) 0 z +
        ((c_d / 2 * ‖z - vk‖ ^ 2 : ℝ) : EReal)) Set.univ p ↔
      IsBDADualStep qHat c_d vk p := fun p ↦ by
    rw [isBDADualStep_iff, isMinOn_univ_iff, isMinOn_univ_iff]
    refine forall_congr' fun z ↦ ?_
    simp only [TauCeti.erealCompositeObj_zero_right, Pi.neg_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
  simpa only [hiff] using hex

end BundleStepOptimality

/-! ### 2. Summable nonnegative sequence convergence rates -/

section SummableRates

/-- Running minimum `min_{1 ≤ t ≤ k} a_t` for `k ≥ 1` (defaulting to `0` at `k = 0`). -/
def runningMinFromOne (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  if hk : 1 ≤ k then (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) a else 0

theorem runningMinFromOne_def (a : ℕ → ℝ) :
    runningMinFromOne a = fun k ↦
      if hk : 1 ≤ k then (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) a else 0 := by rfl

theorem runningMinFromOne_of_le (a : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    runningMinFromOne a k = (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) a := by
  simp [runningMinFromOne, hk]

@[simp, grind =] theorem runningMinFromOne_zero (a : ℕ → ℝ) : runningMinFromOne a 0 = 0 := by
  simp [runningMinFromOne]

theorem runningMinFromOne_le (a : ℕ → ℝ) {t k : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k) :
    runningMinFromOne a k ≤ a t := by
  rw [runningMinFromOne_of_le a (ht1.trans htk)]
  exact Finset.inf'_le a (Finset.mem_Icc.mpr ⟨ht1, htk⟩)

theorem runningMinFromOne_nonneg {a : ℕ → ℝ} (ha : ∀ t, 1 ≤ t → 0 ≤ a t) (k : ℕ) :
    0 ≤ runningMinFromOne a k := by
  by_cases hk : 1 ≤ k
  · rw [runningMinFromOne_of_le a hk]
    exact Finset.le_inf' _ _ fun t ht ↦ ha t (Finset.mem_Icc.mp ht).1
  · have hk0 : k = 0 := Nat.lt_one_iff.mp (not_le.mp hk)
    simp [hk0]

/-- Running minimum `min_{t ≤ k} a_t` over `t ∈ {0, ..., k}`. -/
def runningMin (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.Iic k).inf' Finset.nonempty_Iic a

theorem runningMin_def (a : ℕ → ℝ) :
    runningMin a = fun k ↦ (Finset.Iic k).inf' Finset.nonempty_Iic a := by rfl

@[simp, grind =] theorem runningMin_apply (a : ℕ → ℝ) (k : ℕ) :
    runningMin a k = (Finset.Iic k).inf' Finset.nonempty_Iic a := by rfl

theorem runningMin_le (a : ℕ → ℝ) {t k : ℕ} (htk : t ≤ k) : runningMin a k ≤ a t :=
  Finset.inf'_le a (Finset.mem_Iic.mpr htk)

theorem runningMin_le_runningMinFromOne (a : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    runningMin a k ≤ runningMinFromOne a k := by
  rw [runningMinFromOne_of_le a hk]
  exact Finset.le_inf' _ _ fun t ht ↦ runningMin_le a (Finset.mem_Icc.mp ht).2

theorem runningMin_nonneg {a : ℕ → ℝ} (ha : ∀ t, 0 ≤ a t) (k : ℕ) :
    0 ≤ runningMin a k :=
  Finset.le_inf' _ _ fun t _ ↦ ha t

/-- Nonnegative sequences `a : ℕ → ℝ` with uniformly bounded partial sums `∑_{t=1}^K a_t ≤ B`
are summable, converge to `0`, have `O(1 / k)` ergodic average, and satisfy `o(1 / k)` running
minimum decay `k * min_{1 ≤ t ≤ k} a_t → 0` (and `min_{t ≤ k} a_t = o(1 / k)` when `0 ≤ a 0`). -/
theorem summable_nonneg_rates {a : ℕ → ℝ} {B : ℝ} (ha : ∀ t : ℕ, 1 ≤ t → 0 ≤ a t)
    (hsum : ∀ K : ℕ, 1 ≤ K → (∑ t ∈ Finset.Icc 1 K, a t) ≤ B) :
    Summable (fun t : ℕ ↦ a (t + 1)) ∧
      Filter.Tendsto a Filter.atTop (𝓝 0) ∧
      (∀ k : ℕ, 1 ≤ k → (1 / (k : ℝ)) * (∑ t ∈ Finset.Icc 1 k, a t) ≤ B / (k : ℝ)) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, a t)
        (fun k : ℕ ↦ 1 / (k : ℝ)) ∧
      Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) * runningMinFromOne a k) Filter.atTop (𝓝 0) ∧
      Asymptotics.IsLittleO Filter.atTop (runningMinFromOne a) (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  have hB0 : 0 ≤ B := by
    have h1 := hsum 1 le_rfl
    rw [Finset.Icc_self, Finset.sum_singleton] at h1
    exact (ha 1 le_rfl).trans h1
  have hrange_eq : ∀ K : ℕ, 1 ≤ K →
      (∑ i ∈ Finset.range K, a (i + 1)) = ∑ t ∈ Finset.Icc 1 K, a t := fun K _ ↦ by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun t ↦ a t) 0 K 1, zero_add]
    rfl
  have hsummable : Summable (fun t : ℕ ↦ a (t + 1)) := by
    refine summable_of_sum_range_le (c := B) (fun t ↦ ha (t + 1) (Nat.succ_pos t)) fun K ↦ ?_
    rcases eq_or_ne K 0 with rfl | hK
    · simpa using hB0
    · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
      rw [hrange_eq K hK1]
      exact hsum K hK1
  have htend_a : Filter.Tendsto a Filter.atTop (𝓝 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hsummable.tendsto_atTop_zero
  have havg : ∀ k : ℕ, 1 ≤ k → (1 / (k : ℝ)) * (∑ t ∈ Finset.Icc 1 k, a t) ≤ B / (k : ℝ) := by
    intro k hk
    have hmul := mul_le_mul_of_nonneg_left (hsum k hk) (by positivity : 0 ≤ 1 / (k : ℝ))
    simpa [div_eq_mul_inv, mul_comm] using hmul
  have hbigO : Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, a t)
      (fun k : ℕ ↦ 1 / (k : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨B, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hnonneg_sum : 0 ≤ ∑ t ∈ Finset.Icc 1 k, a t :=
      Finset.sum_nonneg fun t ht ↦ ha t (Finset.mem_Icc.mp ht).1
    have hk_pos : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg hk_pos hnonneg_sum), Real.norm_of_nonneg hk_pos]
    simpa [div_eq_mul_inv, mul_comm] using havg k hk
  let S : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, a (i + 1)
  have hS_lim : Filter.Tendsto S Filter.atTop (𝓝 (∑' i, a (i + 1))) :=
    hsummable.hasSum.tendsto_sum_nat
  have hhalf_atTop : Filter.Tendsto (fun k : ℕ ↦ k / 2) Filter.atTop Filter.atTop :=
    Nat.tendsto_div_const_atTop (by norm_num)
  have htail_lim : Filter.Tendsto (fun k : ℕ ↦ 2 * (S k - S (k / 2))) Filter.atTop (𝓝 0) := by
    have hsub := hS_lim.sub (hS_lim.comp hhalf_atTop)
    simpa using hsub.const_mul 2
  have htend_min : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) * runningMinFromOne a k)
      Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_lim
      (Filter.Eventually.of_forall fun k ↦ mul_nonneg (Nat.cast_nonneg k)
        (runningMinFromOne_nonneg ha k)) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hdiv_le : k / 2 ≤ k := Nat.div_le_self k 2
    have hsub_eq : S k - S (k / 2) = ∑ i ∈ Finset.Ico (k / 2) k, a (i + 1) := by
      simpa [S] using (Finset.sum_Ico_eq_sub (fun i ↦ a (i + 1)) hdiv_le).symm
    have hmin_le_sum : ((k - k / 2 : ℕ) : ℝ) * runningMinFromOne a k ≤ S k - S (k / 2) := by
      rw [hsub_eq]
      have hcard : ((Finset.Ico (k / 2) k).card : ℝ) * runningMinFromOne a k ≤
          ∑ i ∈ Finset.Ico (k / 2) k, a (i + 1) := by
        simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum (Finset.Ico (k / 2) k) _ _
          fun i hi ↦ runningMinFromOne_le a (Nat.succ_pos i)
            (Nat.succ_le_of_lt (Finset.mem_Ico.mp hi).2)
      simpa [Nat.card_Ico] using hcard
    have hk_le_two : (k : ℝ) ≤ 2 * ((k - k / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show k ≤ 2 * (k - k / 2) by omega)
    calc
      (k : ℝ) * runningMinFromOne a k
        ≤ (2 * ((k - k / 2 : ℕ) : ℝ)) * runningMinFromOne a k :=
          mul_le_mul_of_nonneg_right hk_le_two (runningMinFromOne_nonneg ha k)
      _ = 2 * (((k - k / 2 : ℕ) : ℝ) * runningMinFromOne a k) := by ring
      _ ≤ 2 * (S k - S (k / 2)) := mul_le_mul_of_nonneg_left hmin_le_sum (by norm_num)
  have hlittleO : Asymptotics.IsLittleO Filter.atTop (runningMinFromOne a)
      (fun k : ℕ ↦ 1 / (k : ℝ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · refine htend_min.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk_ne]
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk hdiv0
      have hk_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
      linarith
  exact ⟨hsummable, htend_a, havg, hbigO, htend_min, hlittleO⟩

/-- When `0 ≤ a t` for all `t ≥ 0` and `runningMinFromOne a = o(1 / k)`, the full running minimum
`runningMin a` (`min_{t ≤ k} a_t`) also satisfies `runningMin a = o(1 / k)`. -/
theorem isLittleO_runningMin_of_runningMinFromOne {a : ℕ → ℝ} (ha : ∀ t, 0 ≤ a t)
    (ho : Asymptotics.IsLittleO Filter.atTop (runningMinFromOne a) (fun k : ℕ ↦ 1 / (k : ℝ))) :
    Asymptotics.IsLittleO Filter.atTop (runningMin a) (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  refine Asymptotics.IsBigO.trans_isLittleO ?_ ho
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [one_mul, Real.norm_of_nonneg (runningMin_nonneg ha k),
    Real.norm_of_nonneg (runningMinFromOne_nonneg (fun t _ ↦ ha t) k)]
  exact runningMin_le_runningMinFromOne a hk

end SummableRates

end Papers.arxiv_2511_14069
