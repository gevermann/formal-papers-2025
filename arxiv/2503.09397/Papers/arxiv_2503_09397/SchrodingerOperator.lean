module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Simonov, "Smoothness of solutions to
   the initial-boundary value problem for the telegraph equation on the half-line with a locally
   summable potential", arXiv:2503.09397, https://arxiv.org/abs/2503.09397. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Papers.arxiv_2503_09397.CarathODE

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Maximal and Minimal Matrix Schrödinger Operators on the Half-Line

Construction and basic adjoint theory for the matrix Schrödinger differential expression
$-y'' + q(x) y$ in $\mathcal{H} = L^2((0,\infty); \mathbb{C}^n)$ with a locally summable
Hermitian matrix potential $q \in L_{1,\mathrm{loc}}([0,\infty); \mathbb{M}^n_{\mathbb{C}})$:

* Maximal domain `maxDomain` and maximal operator `LMaxOp`, together with uniqueness of the
  continuous Carathéodory representative `maxRep`, its derivative `maxRepDeriv`, and boundary
  evaluation linear maps `evalZero`, `evalDerivZero`, `evalBoundary`.
* Compactly supported minimal domain `minDomain`, preminimal operator `LMinOp`, and closed minimal
  operator `L0Op := (LMinOp hq).closure`.
* Naimark's density and adjoint theorems: `dense_domain_LMinOp`, `LMinOp_isFormalAdjoint`,
  `LMinOp_adjoint_eq_LMaxOp`, `L0Op_isFormalAdjoint`, `dense_domain_L0Op`, `L0Op_isClosed`,
  and `L0Op_adjoint_eq_LMaxOp` ($L_0^* = L_{\max}$).
* Positive-definiteness predicate `IsPositiveDefiniteL0`, boundary-value surjectivity via compactly
  supported elements (`exists_compact_maxDomain_with_boundary`, `evalBoundary_surjective`),
  compact-support Lagrange identity (`lagrange_identity_compact_right`), and vanishing of boundary
  values on $\mathrm{Dom}\,L_0$ (`evalZero_eq_zero_of_mem_L0Op`,
  `evalDerivZero_eq_zero_of_mem_L0Op`).

## Main declarations

* `Papers.arxiv_2503_09397.maxDomain`, `Papers.arxiv_2503_09397.LMaxOp`,
  `Papers.arxiv_2503_09397.maxRep`, `Papers.arxiv_2503_09397.maxRepDeriv`,
  `Papers.arxiv_2503_09397.evalZero`, `Papers.arxiv_2503_09397.evalDerivZero`,
  `Papers.arxiv_2503_09397.evalBoundary`.
* `Papers.arxiv_2503_09397.minDomain`, `Papers.arxiv_2503_09397.LMinOp`,
  `Papers.arxiv_2503_09397.L0Op`.
* `Papers.arxiv_2503_09397.LMinOp_isFormalAdjoint`,
  `Papers.arxiv_2503_09397.dense_domain_LMinOp`,
  `Papers.arxiv_2503_09397.LMinOp_adjoint_eq_LMaxOp`,
  `Papers.arxiv_2503_09397.L0Op_isFormalAdjoint`,
  `Papers.arxiv_2503_09397.dense_domain_L0Op`,
  `Papers.arxiv_2503_09397.L0Op_isClosed`,
  `Papers.arxiv_2503_09397.L0Op_adjoint_eq_LMaxOp`.
* `Papers.arxiv_2503_09397.IsPositiveDefiniteL0`,
  `Papers.arxiv_2503_09397.exists_compact_maxDomain_with_boundary`,
  `Papers.arxiv_2503_09397.evalBoundary_surjective`,
  `Papers.arxiv_2503_09397.lagrange_identity_compact_right`,
  `Papers.arxiv_2503_09397.evalZero_eq_zero_of_mem_L0Op`,
  `Papers.arxiv_2503_09397.evalDerivZero_eq_zero_of_mem_L0Op`.
* `Papers.arxiv_2503_09397.kerLMax`, `Papers.arxiv_2503_09397.evalZeroKer`,
  `Papers.arxiv_2503_09397.dirichletDomain`, `Papers.arxiv_2503_09397.LDirichlet`,
  `Papers.arxiv_2503_09397.L0Op_le_LDirichlet`.

## Source correspondence

* `main.tex` (`arXiv:2503.09397`):
  Section 2, definitions of $L_{\min}$, $L_{\max}$, $L_0$, and $L_0^* =
  L_{\max}$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Interval LinearPMap Topology

/-! ### 1. Auxiliary $L^2((0,\infty))$ Integrability and Half-Line Carathéodory Helpers -/

/-- Every function in `HalfLineL2 n` is Bochner integrable on every compact interval `[a, b]`
with `a ≥ 0`. -/
theorem integrableOn_Icc_of_halfLineL2 {n : ℕ} (g : HalfLineL2 n) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (g : ℝ → Vec n) (Icc a b) volume := by
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun x hx ↦ ha.trans_lt hx.1
  have hfin : (volume.restrict (Ioi (0 : ℝ))) (Ioo a b) ≠ ⊤ := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2 hsub]
    exact measure_Ioo_lt_top.ne
  have hint : IntegrableOn (g : ℝ → Vec n) (Ioo a b) (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_Lp_of_measure_ne_top g one_le_two hfin
  have hIoo : IntegrableOn (g : ℝ → Vec n) (Ioo a b) volume := by
    rwa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.2 hsub]
      at hint
  exact IntegrableOn.congr_set_ae hIoo Ioo_ae_eq_Icc.symm

/-- Every function in `HalfLineL2 n` is locally integrable on `[0, ∞)`. -/
theorem locallyIntegrableOn_halfLineL2 {n : ℕ} (g : HalfLineL2 n) :
    LocallyIntegrableOn (g : ℝ → Vec n) (Ici (0 : ℝ)) volume := by
  intro x _
  refine ⟨Icc 0 (x + 1), ?_, integrableOn_Icc_of_halfLineL2 g le_rfl⟩
  exact mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, by simp, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩

theorem isCarathODESolOn_congr_ae_f {n : ℕ} {q : ℝ → Mat n} {f₁ f₂ y y' : ℝ → Vec n}
    {a b : ℝ} (ha : 0 ≤ a) (h : IsCarathODESolOn q f₁ a b y y')
    (hf : f₁ =ᵐ[volume.restrict (Ioi (0 : ℝ))] f₂) :
    IsCarathODESolOn q f₂ a b y y' := by
  rcases h with ⟨hab, hcy, hcy', hiy, hiy'⟩
  refine ⟨hab, hcy, hcy', hiy, fun x hx ↦ ?_⟩
  rw [hiy' x hx]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 hf] with s hs hmem
  rw [uIoc_of_le hx.1] at hmem
  rw [hs (ha.trans_lt hmem.1)]

theorem isCarathODESolHalfLine_congr_ae_f {n : ℕ} {q : ℝ → Mat n} {f₁ f₂ y y' : ℝ → Vec n}
    (h : IsCarathODESolHalfLine q f₁ y y')
    (hf : f₁ =ᵐ[volume.restrict (Ioi (0 : ℝ))] f₂) :
    IsCarathODESolHalfLine q f₂ y y' :=
  fun b hb ↦ isCarathODESolOn_congr_ae_f le_rfl (h b hb) hf

theorem isCarathODESolHalfLine_zero {n : ℕ} {q : ℝ → Mat n} :
    IsCarathODESolHalfLine q ((0 : HalfLineL2 n) : ℝ → Vec n) 0 0 :=
  isCarathODESolHalfLine_congr_ae_f (fun _ hb ↦ isCarathODESolOn_zero hb)
    (Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioi (0 : ℝ)))).symm

theorem isCarathODESolHalfLine_add {n : ℕ} {q : ℝ → Mat n}
    {y₁ y₁' y₂ y₂' : ℝ → Vec n} {g₁ g₂ : HalfLineL2 n}
    (hq : IsLocallySummablePotential q)
    (h₁ : IsCarathODESolHalfLine q (g₁ : ℝ → Vec n) y₁ y₁')
    (h₂ : IsCarathODESolHalfLine q (g₂ : ℝ → Vec n) y₂ y₂') :
    IsCarathODESolHalfLine q ((g₁ + g₂ : HalfLineL2 n) : ℝ → Vec n) (y₁ + y₂) (y₁' + y₂') := by
  refine isCarathODESolHalfLine_congr_ae_f (fun b hb ↦ ?_) (Lp.coeFn_add g₁ g₂).symm
  exact (h₁ b hb).add (h₂ b hb) hq le_rfl (integrableOn_Icc_of_halfLineL2 g₁ le_rfl)
    (integrableOn_Icc_of_halfLineL2 g₂ le_rfl)

theorem isCarathODESolHalfLine_smul {n : ℕ} {q : ℝ → Mat n}
    {y y' : ℝ → Vec n} {g : HalfLineL2 n} (c : ℂ)
    (h : IsCarathODESolHalfLine q (g : ℝ → Vec n) y y') :
    IsCarathODESolHalfLine q ((c • g : HalfLineL2 n) : ℝ → Vec n) (c • y) (c • y') :=
  isCarathODESolHalfLine_congr_ae_f (fun b hb ↦ (h b hb).smul c) (Lp.coeFn_smul c g).symm

private lemma ae_Ioi_of_ae_Ioo {p : ℝ → Prop}
    (h : ∀ N : ℕ, ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) (N + 1 : ℝ)), p x) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), p x := by
  have hunion : Ioi (0 : ℝ) = ⋃ N : ℕ, Ioo (0 : ℝ) (N + 1 : ℝ) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun hx ↦ ⟨Nat.floor x, hx, Nat.lt_floor_add_one x⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hunion, ae_restrict_iUnion_iff]
  exact h

private lemma ae_Ioi_of_ae_Ioo_inv {p : ℝ → Prop}
    (h : ∀ N : ℕ, ∀ᵐ x ∂volume.restrict (Ioo (1 / (N + 2 : ℝ)) (N + 2 : ℝ)), p x) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), p x := by
  have hunion : Ioi (0 : ℝ) = ⋃ N : ℕ, Ioo (1 / (N + 2 : ℝ)) (N + 2 : ℝ) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    constructor
    · intro hx
      obtain ⟨N, hN⟩ := exists_nat_gt (max x x⁻¹)
      refine ⟨N, ?_, lt_of_le_of_lt (le_max_left x x⁻¹) (lt_trans hN (by linarith))⟩
      have h1 : x⁻¹ < (N + 2 : ℝ) :=
        lt_of_le_of_lt (le_max_right x x⁻¹) (lt_trans hN (by linarith))
      rw [div_lt_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_right h1 hx
      rw [inv_mul_cancel₀ hx.ne', mul_comm] at hmul
      exact hmul
    · rintro ⟨N, h1, _⟩
      exact lt_trans (by positivity) h1
  rw [hunion, ae_restrict_iUnion_iff]
  exact h

/-- Uniqueness of the continuous Carathéodory representative `(y, y')` on `[0, ∞)` and the
$L^2$ image `g = -y'' + q y` for two half-line Carathéodory solutions agreeing a.e. on `(0, ∞)`. -/
theorem carathODESolHalfLine_unique_rep_and_rhs {n : ℕ} {q : ℝ → Mat n}
    {y₁ y₁' y₂ y₂' : ℝ → Vec n} {g₁ g₂ : HalfLineL2 n}
    (hq : IsLocallySummablePotential q)
    (h₁ : IsCarathODESolHalfLine q (g₁ : ℝ → Vec n) y₁ y₁')
    (h₂ : IsCarathODESolHalfLine q (g₂ : ℝ → Vec n) y₂ y₂')
    (hae : y₁ =ᵐ[volume.restrict (Ioi (0 : ℝ))] y₂) :
    (∀ x ≥ 0, y₁ x = y₂ x ∧ y₁' x = y₂' x) ∧ g₁ = g₂ := by
  have hy_eq : ∀ x ≥ 0, y₁ x = y₂ x := fun x hx ↦ by
    have hb : (0 : ℝ) < x + 1 := by linarith
    have hae_Ioo : y₁ =ᵐ[volume.restrict (Ioo 0 (x + 1))] y₂ :=
      ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.1) hae
    have hae_Icc : y₁ =ᵐ[volume.restrict (Icc 0 (x + 1))] y₂ := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact Measure.eqOn_Icc_of_ae_eq (μ := volume) hb.ne hae_Icc
      (h₁ (x + 1) hb.le).2.1 (h₂ (x + 1) hb.le).2.1 ⟨hx, by linarith⟩
  have hy'_pos : ∀ x > 0, y₁' x = y₂' x := fun x hx ↦ by
    have hb : (0 : ℝ) < x + 1 := by linarith
    have hd₁ := (h₁ (x + 1) hb.le).hasDerivAt_y ⟨hx, by linarith⟩
    have hd₂ := (h₂ (x + 1) hb.le).hasDerivAt_y ⟨hx, by linarith⟩
    have hev : y₁ =ᶠ[𝓝 x] y₂ := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact hy_eq t ht.le
    exact hd₁.unique (hd₂.congr_of_eventuallyEq hev)
  have hy'_eq : ∀ x ≥ 0, y₁' x = y₂' x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · have hae' : y₁' =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] y₂' := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hy'_pos t ht.1
      exact Measure.eqOn_Icc_of_ae_eq (μ := volume) (by norm_num) hae'
        (h₁ 1 zero_le_one).2.2.1 (h₂ 1 zero_le_one).2.2.1 ⟨le_rfl, zero_le_one⟩
    · exact hy'_pos x hpos
  have hg_eq : g₁ = g₂ := by
    apply Lp.ext
    refine ae_Ioi_of_ae_Ioo fun N ↦ ?_
    have hb : (0 : ℝ) ≤ (N + 1 : ℝ) := by positivity
    have hd₁ := (h₁ (N + 1) hb).ae_hasDerivAt_y' hq le_rfl
      ((integrableOn_Icc_of_halfLineL2 g₁ le_rfl).mono_set Ioo_subset_Icc_self)
    have hd₂ := (h₂ (N + 1) hb).ae_hasDerivAt_y' hq le_rfl
      ((integrableOn_Icc_of_halfLineL2 g₂ le_rfl).mono_set Ioo_subset_Icc_self)
    filter_upwards [hd₁, hd₂, ae_restrict_mem measurableSet_Ioo] with x hx₁ hx₂ hmem
    have hev : y₁' =ᶠ[𝓝 x] y₂' := by
      filter_upwards [Ioi_mem_nhds hmem.1] with t ht
      exact hy'_eq t ht.le
    have huniq := hx₁.unique (hx₂.congr_of_eventuallyEq hev)
    rw [hy_eq x hmem.1.le] at huniq
    exact sub_right_inj.1 huniq
  exact ⟨fun x hx ↦ ⟨hy_eq x hx, hy'_eq x hx⟩, hg_eq⟩

/-! ### 2. Maximal Schrödinger Operator `LMaxOp` and Boundary Evaluations -/

/-- The maximal domain $\mathrm{Dom}\,L_{\max} = \{y \in L^2((0,\infty);\mathbb{C}^n) \cap
W^2_{1,\mathrm{loc}}([0,\infty);\mathbb{C}^n) \mid -y'' + q y \in L^2((0,\infty);\mathbb{C}^n)\}$
characterized via half-line Carathéodory solutions. -/
def maxDomain {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    Submodule ℂ (HalfLineL2 n) where
  carrier := {u : HalfLineL2 n | ∃ (y y' : ℝ → Vec n) (g : HalfLineL2 n),
    IsCarathODESolHalfLine q (g : ℝ → Vec n) y y' ∧
    (u : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] y}
  zero_mem' := ⟨0, 0, 0, isCarathODESolHalfLine_zero,
    Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioi (0 : ℝ)))⟩
  add_mem' := by
    rintro u₁ u₂ ⟨y₁, y₁', g₁, h₁, hae₁⟩ ⟨y₂, y₂', g₂, h₂, hae₂⟩
    refine ⟨y₁ + y₂, y₁' + y₂', g₁ + g₂, isCarathODESolHalfLine_add hq h₁ h₂, ?_⟩
    exact (Lp.coeFn_add u₁ u₂).trans (hae₁.add hae₂)
  smul_mem' := by
    rintro c u ⟨y, y', g, h, hae⟩
    refine ⟨c • y, c • y', c • g, isCarathODESolHalfLine_smul c h, ?_⟩
    exact (Lp.coeFn_smul c u).trans (hae.const_smul c)

@[simp]
theorem mem_maxDomain_iff {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (u : HalfLineL2 n) :
    u ∈ maxDomain hq ↔
      ∃ (y y' : ℝ → Vec n) (g : HalfLineL2 n),
        IsCarathODESolHalfLine q (g : ℝ → Vec n) y y' ∧
        (u : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] y := Iff.rfl

/-- The maximal matrix Schrödinger operator $L_{\max} y = -y'' + q y$ on `maxDomain hq`. -/
def LMaxOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    HalfLineL2 n →ₗ.[ℂ] HalfLineL2 n where
  domain := maxDomain hq
  toFun :=
    { toFun := fun u ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec u.2))
      map_add' := fun u₁ u₂ ↦ by
        have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (u₁ + u₂).2))
        have hs₁ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec u₁.2))
        have hs₂ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec u₂.2))
        have hadd := isCarathODESolHalfLine_add hq hs₁.1 hs₂.1
        have hae := hs.2.symm.trans ((Lp.coeFn_add u₁.1 u₂.1).trans (hs₁.2.add hs₂.2))
        exact (carathODESolHalfLine_unique_rep_and_rhs hq hs.1 hadd hae).2
      map_smul' := fun c u ↦ by
        have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (c • u).2))
        have hs₁ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec u.2))
        have hsm := isCarathODESolHalfLine_smul c hs₁.1
        have hae := hs.2.symm.trans ((Lp.coeFn_smul c u.1).trans (hs₁.2.const_smul c))
        exact (carathODESolHalfLine_unique_rep_and_rhs hq hs.1 hsm hae).2 }

theorem LMaxOp_domain {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    (LMaxOp hq).domain = maxDomain hq := rfl

/-- The canonical continuous representative on `[0, ∞)` of an element `u ∈ (LMaxOp hq).domain`. -/
def maxRep {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    (u : (LMaxOp hq).domain) : ℝ → Vec n :=
  Classical.choose u.2

/-- The canonical continuous first derivative on `[0, ∞)` of `u ∈ (LMaxOp hq).domain`. -/
def maxRepDeriv {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    (u : (LMaxOp hq).domain) : ℝ → Vec n :=
  Classical.choose (Classical.choose_spec u.2)

theorem isCarathODESolHalfLine_maxRep {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    (u : (LMaxOp hq).domain) :
    IsCarathODESolHalfLine q (LMaxOp hq u : ℝ → Vec n) (maxRep u) (maxRepDeriv u) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec u.2))).1

theorem ae_eq_maxRep {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    (u : (LMaxOp hq).domain) :
    ((u : HalfLineL2 n) : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] maxRep u :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec u.2))).2

/-- Identification of `maxRep u`, `maxRepDeriv u`, and `LMaxOp hq u` from any half-line
Carathéodory solution representing `u`. -/
theorem maxRep_eq_of_sol {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    {u : (LMaxOp hq).domain} {y y' : ℝ → Vec n} {g : HalfLineL2 n}
    (hsol : IsCarathODESolHalfLine q (g : ℝ → Vec n) y y')
    (hae : ((u : HalfLineL2 n) : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] y) :
    (∀ x ≥ 0, maxRep u x = y x ∧ maxRepDeriv u x = y' x) ∧ LMaxOp hq u = g :=
  carathODESolHalfLine_unique_rep_and_rhs hq (isCarathODESolHalfLine_maxRep u) hsol
    ((ae_eq_maxRep u).symm.trans hae)

theorem maxRep_continuousOn {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    (u : (LMaxOp hq).domain) {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (maxRep u) (Icc 0 b) :=
  (isCarathODESolHalfLine_maxRep u b hb).2.1

theorem maxRepDeriv_continuousOn {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    (u : (LMaxOp hq).domain) {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (maxRepDeriv u) (Icc 0 b) :=
  (isCarathODESolHalfLine_maxRep u b hb).2.2.1

/-- Every element of `(LMaxOp hq).domain` belongs locally to $W^2_1([a, b]; \mathbb{C}^n)$. -/
theorem maxRep_isInW21On {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    (u : (LMaxOp hq).domain) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IsInW21On a b (maxRep u) := by
  have hsol := (isCarathODESolHalfLine_maxRep u b (ha.trans hab)).mono hq le_rfl
    (integrableOn_Icc_of_halfLineL2 (LMaxOp hq u) le_rfl) ha hab le_rfl
  exact hsol.isInW21On hq ha
    ((integrableOn_Icc_of_halfLineL2 (LMaxOp hq u) ha).mono_set Ioo_subset_Icc_self)

theorem maxRep_zero {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    {x : ℝ} (hx : 0 ≤ x) :
    maxRep (0 : (LMaxOp hq).domain) x = 0 :=
  ((maxRep_eq_of_sol (u := (0 : (LMaxOp hq).domain)) isCarathODESolHalfLine_zero
    (Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioi (0 : ℝ))))).1 x hx).1

theorem maxRepDeriv_zero {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    {x : ℝ} (hx : 0 ≤ x) :
    maxRepDeriv (0 : (LMaxOp hq).domain) x = 0 :=
  ((maxRep_eq_of_sol (u := (0 : (LMaxOp hq).domain)) isCarathODESolHalfLine_zero
    (Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioi (0 : ℝ))))).1 x hx).2

theorem maxRep_add {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    (u v : (LMaxOp hq).domain) {x : ℝ} (hx : 0 ≤ x) :
    maxRep (u + v) x = maxRep u x + maxRep v x :=
  ((maxRep_eq_of_sol (u := u + v)
    (isCarathODESolHalfLine_add hq (isCarathODESolHalfLine_maxRep u)
      (isCarathODESolHalfLine_maxRep v))
    ((Lp.coeFn_add u.1 v.1).trans ((ae_eq_maxRep u).add (ae_eq_maxRep v)))).1 x hx).1

theorem maxRepDeriv_add {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    (u v : (LMaxOp hq).domain) {x : ℝ} (hx : 0 ≤ x) :
    maxRepDeriv (u + v) x = maxRepDeriv u x + maxRepDeriv v x :=
  ((maxRep_eq_of_sol (u := u + v)
    (isCarathODESolHalfLine_add hq (isCarathODESolHalfLine_maxRep u)
      (isCarathODESolHalfLine_maxRep v))
    ((Lp.coeFn_add u.1 v.1).trans ((ae_eq_maxRep u).add (ae_eq_maxRep v)))).1 x hx).2

theorem maxRep_smul {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    (c : ℂ) (u : (LMaxOp hq).domain) {x : ℝ} (hx : 0 ≤ x) :
    maxRep (c • u) x = c • maxRep u x :=
  ((maxRep_eq_of_sol (u := c • u)
    (isCarathODESolHalfLine_smul c (isCarathODESolHalfLine_maxRep u))
    ((Lp.coeFn_smul c u.1).trans ((ae_eq_maxRep u).const_smul c))).1 x hx).1

theorem maxRepDeriv_smul {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    (c : ℂ) (u : (LMaxOp hq).domain) {x : ℝ} (hx : 0 ≤ x) :
    maxRepDeriv (c • u) x = c • maxRepDeriv u x :=
  ((maxRep_eq_of_sol (u := c • u)
    (isCarathODESolHalfLine_smul c (isCarathODESolHalfLine_maxRep u))
    ((Lp.coeFn_smul c u.1).trans ((ae_eq_maxRep u).const_smul c))).1 x hx).2

theorem maxRep_neg {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    (u : (LMaxOp hq).domain) {x : ℝ} (hx : 0 ≤ x) :
    maxRep (-u) x = -maxRep u x := by
  have h : -u = (-1 : ℂ) • u := (neg_one_smul ℂ u).symm
  rw [h, maxRep_smul (-1 : ℂ) u hx, neg_one_smul]

theorem maxRepDeriv_neg {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    (u : (LMaxOp hq).domain) {x : ℝ} (hx : 0 ≤ x) :
    maxRepDeriv (-u) x = -maxRepDeriv u x := by
  have h : -u = (-1 : ℂ) • u := (neg_one_smul ℂ u).symm
  rw [h, maxRepDeriv_smul (-1 : ℂ) u hx, neg_one_smul]

theorem maxRep_sub {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    (u v : (LMaxOp hq).domain) {x : ℝ} (hx : 0 ≤ x) :
    maxRep (u - v) x = maxRep u x - maxRep v x := by
  rw [sub_eq_add_neg, maxRep_add u (-v) hx, maxRep_neg v hx, sub_eq_add_neg]

theorem maxRepDeriv_sub {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    (u v : (LMaxOp hq).domain) {x : ℝ} (hx : 0 ≤ x) :
    maxRepDeriv (u - v) x = maxRepDeriv u x - maxRepDeriv v x := by
  rw [sub_eq_add_neg, maxRepDeriv_add u (-v) hx, maxRepDeriv_neg v hx, sub_eq_add_neg]

/-- Boundary value evaluation `u ↦ y(0)` on `(LMaxOp hq).domain`. -/
def evalZero {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    (LMaxOp hq).domain →ₗ[ℂ] Vec n where
  toFun u := maxRep u 0
  map_add' u v := maxRep_add u v le_rfl
  map_smul' c u := by simpa using maxRep_smul c u le_rfl

@[simp]
theorem evalZero_apply {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (u : (LMaxOp hq).domain) :
    evalZero hq u = maxRep u 0 := rfl

/-- Boundary derivative evaluation `u ↦ y'(0)` on `(LMaxOp hq).domain`. -/
def evalDerivZero {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    (LMaxOp hq).domain →ₗ[ℂ] Vec n where
  toFun u := maxRepDeriv u 0
  map_add' u v := maxRepDeriv_add u v le_rfl
  map_smul' c u := by simpa using maxRepDeriv_smul c u le_rfl

@[simp]
theorem evalDerivZero_apply {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (u : (LMaxOp hq).domain) :
    evalDerivZero hq u = maxRepDeriv u 0 := rfl

/-- Combined Cauchy boundary evaluation `u ↦ (y(0), y'(0))` on `(LMaxOp hq).domain`. -/
def evalBoundary {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    (LMaxOp hq).domain →ₗ[ℂ] Vec n × Vec n :=
  (evalZero hq).prod (evalDerivZero hq)

@[simp]
theorem evalBoundary_apply {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (u : (LMaxOp hq).domain) :
    evalBoundary hq u = (maxRep u 0, maxRepDeriv u 0) := rfl

/-! ### 3. Minimal Operator `LMinOp`, Compact Extension Constructor, and Lagrange Identity -/

/-- The preminimal domain $\mathrm{Dom}\,L_{\min}$: elements of `maxDomain hq` whose continuous
representative vanishes outside a compact subinterval `[a, b] ⊂ (0, ∞)`. -/
def minDomain {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    Submodule ℂ (HalfLineL2 n) where
  carrier := {u : HalfLineL2 n | ∃ hu : u ∈ (LMaxOp hq).domain,
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ x ≥ 0, x ∉ Ioo a b → maxRep ⟨u, hu⟩ x = 0}
  zero_mem' := ⟨(LMaxOp hq).domain.zero_mem, 1, 2, by norm_num, by norm_num,
    fun _ hx _ ↦ maxRep_zero hx⟩
  add_mem' := by
    rintro u₁ u₂ ⟨hu₁, a₁, b₁, ha₁, hab₁, hv₁⟩ ⟨hu₂, a₂, b₂, ha₂, hab₂, hv₂⟩
    refine ⟨(LMaxOp hq).domain.add_mem hu₁ hu₂, min a₁ a₂, max b₁ b₂, lt_min ha₁ ha₂,
      lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hab₁ (le_max_left _ _)), fun x hx hnot ↦ ?_⟩
    have hnot₁ : x ∉ Ioo a₁ b₁ := fun h ↦
      hnot ⟨lt_of_le_of_lt (min_le_left _ _) h.1, lt_of_lt_of_le h.2 (le_max_left _ _)⟩
    have hnot₂ : x ∉ Ioo a₂ b₂ := fun h ↦
      hnot ⟨lt_of_le_of_lt (min_le_right _ _) h.1, lt_of_lt_of_le h.2 (le_max_right _ _)⟩
    have hadd := maxRep_add ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hx
    change maxRep ⟨u₁ + u₂, _⟩ x = _ at hadd
    rw [hadd, hv₁ x hx hnot₁, hv₂ x hx hnot₂, add_zero]
  smul_mem' := by
    rintro c u ⟨hu, a, b, ha, hab, hv⟩
    refine ⟨(LMaxOp hq).domain.smul_mem c hu, a, b, ha, hab, fun x hx hnot ↦ ?_⟩
    have hsm := maxRep_smul c ⟨u, hu⟩ hx
    change maxRep ⟨c • u, _⟩ x = _ at hsm
    rw [hsm, hv x hx hnot, smul_zero]

@[simp]
theorem mem_minDomain_iff {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (u : HalfLineL2 n) :
    u ∈ minDomain hq ↔
      ∃ hu : u ∈ (LMaxOp hq).domain,
        ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ x ≥ 0, x ∉ Ioo a b → maxRep ⟨u, hu⟩ x = 0 := Iff.rfl

theorem minDomain_le_maxDomain {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    minDomain hq ≤ (LMaxOp hq).domain :=
  fun _ hu ↦ hu.1

/-- The preminimal matrix Schrödinger operator $L_{\min} = L_{\max}|_{\mathrm{Dom}\,L_{\min}}$. -/
def LMinOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    HalfLineL2 n →ₗ.[ℂ] HalfLineL2 n :=
  (LMaxOp hq).domRestrict (minDomain hq)

@[simp]
theorem LMinOp_domain {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    (LMinOp hq).domain = minDomain hq := by
  rw [LMinOp, LinearPMap.domRestrict_domain, inf_eq_left.mpr (minDomain_le_maxDomain hq)]

theorem LMinOp_le_LMaxOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    LMinOp hq ≤ LMaxOp hq :=
  LinearPMap.domRestrict_le

theorem LMinOp_apply {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (u : (LMinOp hq).domain) :
    LMinOp hq u = LMaxOp hq ⟨(u : HalfLineL2 n), (LMinOp_le_LMaxOp hq).1 u.2⟩ :=
  (LMinOp_le_LMaxOp hq).2 rfl

/-- If `maxRep u` vanishes on `[b, ∞)` (`b ≥ 0`), then `maxRepDeriv u` vanishes on `[b, ∞)` and
`LMaxOp hq u` vanishes a.e. on `(b, ∞)`. -/
theorem maxRep_vanish_right_implies {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    {u : (LMaxOp hq).domain} {b : ℝ} (hb : 0 ≤ b) (hv : ∀ x ≥ b, maxRep u x = 0) :
    (∀ x ≥ b, maxRepDeriv u x = 0) ∧
    (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), b ≤ x → (LMaxOp hq u : ℝ → Vec n) x = 0) := by
  have hd_pos : ∀ x > b, maxRepDeriv u x = 0 := fun x hx ↦ by
    have hd1 := (isCarathODESolHalfLine_maxRep u (x + 1) (by linarith)).hasDerivAt_y
      ⟨hb.trans_lt hx, by linarith⟩
    have hd2 : HasDerivAt (maxRep u) 0 x :=
      (hasDerivAt_const x (0 : Vec n)).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hx] with t ht; exact hv t ht.le)
    exact hd1.unique hd2
  have hd_ge : ∀ x ≥ b, maxRepDeriv u x = 0 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hgt
    · have hae : maxRepDeriv u =ᵐ[volume.restrict (Icc b (b + 1))] 0 := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hd_pos t ht.1
      have hc : ContinuousOn (maxRepDeriv u) (Icc b (b + 1)) :=
        (maxRepDeriv_continuousOn u (by linarith)).mono (Icc_subset_Icc_left hb)
      exact Measure.eqOn_Icc_of_ae_eq (μ := volume) (by linarith) hae hc continuousOn_const
        ⟨le_rfl, by linarith⟩
    · exact hd_pos x hgt
  refine ⟨hd_ge, ae_Ioi_of_ae_Ioo fun N ↦ ?_⟩
  have hN : (0 : ℝ) ≤ (N + 1 : ℝ) := by positivity
  have hder := (isCarathODESolHalfLine_maxRep u (N + 1) hN).ae_hasDerivAt_y' hq le_rfl
    ((integrableOn_Icc_of_halfLineL2 (LMaxOp hq u) le_rfl).mono_set Ioo_subset_Icc_self)
  have hneb : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) (N + 1 : ℝ)), x ≠ b :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  filter_upwards [hder, hneb] with x hx hne hbx
  have hgt : b < x := lt_of_le_of_ne hbx hne.symm
  have hd0 : HasDerivAt (maxRepDeriv u) 0 x :=
    (hasDerivAt_const x (0 : Vec n)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hgt] with t ht; exact hd_ge t ht.le)
  have heq := hx.unique hd0
  rw [hv x hbx, map_zero, zero_sub, neg_eq_zero] at heq
  exact heq

/-- If `maxRep u` vanishes outside `(a, b)` (`0 < a < b`), then `maxRepDeriv u` vanishes outside
`(a, b)` on `[0, ∞)` and `LMaxOp hq u` vanishes a.e. outside `(a, b)`. -/
theorem maxRep_vanish_outside_Ioo_implies {n : ℕ} {q : ℝ → Mat n}
    {hq : IsLocallySummablePotential q} {u : (LMaxOp hq).domain} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hv : ∀ x ≥ 0, x ∉ Ioo a b → maxRep u x = 0) :
    (∀ x ≥ 0, x ∉ Ioo a b → maxRepDeriv u x = 0) ∧
    (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ∉ Ioo a b → (LMaxOp hq u : ℝ → Vec n) x = 0) := by
  have hright := maxRep_vanish_right_implies (ha.le.trans hab.le)
    (fun x hx ↦ hv x (ha.le.trans (hab.le.trans hx)) (fun h ↦ not_lt.mpr hx h.2))
  have hd_left_open : ∀ x ∈ Ioo 0 a, maxRepDeriv u x = 0 := fun x hx ↦ by
    have hd1 := (isCarathODESolHalfLine_maxRep u a ha.le).hasDerivAt_y hx
    have hd2 : HasDerivAt (maxRep u) 0 x :=
      (hasDerivAt_const x (0 : Vec n)).congr_of_eventuallyEq
        (by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
            exact hv t ht.1.le (fun h ↦ not_lt.mpr ht.2.le h.1))
    exact hd1.unique hd2
  have hd_left : ∀ x ∈ Icc 0 a, maxRepDeriv u x = 0 := fun x hx ↦ by
    have hae : maxRepDeriv u =ᵐ[volume.restrict (Icc 0 a)] 0 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hd_left_open t ht
    exact Measure.eqOn_Icc_of_ae_eq (μ := volume) ha.ne hae
      (maxRepDeriv_continuousOn u ha.le) continuousOn_const hx
  have hd_all : ∀ x ≥ 0, x ∉ Ioo a b → maxRepDeriv u x = 0 := fun x hx hnot ↦ by
    by_cases hxa : x ≤ a
    · exact hd_left x ⟨hx, hxa⟩
    · exact hright.1 x (by by_contra hlt; exact hnot ⟨lt_of_not_ge hxa, lt_of_not_ge hlt⟩)
  refine ⟨hd_all, ?_⟩
  have hae_left : ∀ᵐ x ∂volume.restrict (Ioo 0 a), (LMaxOp hq u : ℝ → Vec n) x = 0 := by
    have hder := (isCarathODESolHalfLine_maxRep u a ha.le).ae_hasDerivAt_y' hq le_rfl
      ((integrableOn_Icc_of_halfLineL2 (LMaxOp hq u) le_rfl).mono_set Ioo_subset_Icc_self)
    filter_upwards [hder, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hd0 : HasDerivAt (maxRepDeriv u) 0 x :=
      (hasDerivAt_const x (0 : Vec n)).congr_of_eventuallyEq
        (by filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with t ht
            exact hd_left t (Ioo_subset_Icc_self ht))
    have heq := hx.unique hd0
    rw [hv x hmem.1.le (fun h ↦ not_lt.mpr hmem.2.le h.1), map_zero, zero_sub, neg_eq_zero] at heq
    exact heq
  have hae_left' : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      x < a → (LMaxOp hq u : ℝ → Vec n) x = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hae_left] with x hx hx0 hxa
    exact hx ⟨hx0, hxa⟩
  have hnea : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ≠ a :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  filter_upwards [hae_left', hright.2, hnea] with x hxl hxr hne hnot
  by_cases hxa : x < a
  · exact hxl hxa
  · exact hxr (by
      by_contra hlt
      exact hnot ⟨lt_of_le_of_ne (not_lt.mp hxa) hne.symm, lt_of_not_ge hlt⟩)

private lemma memLp_indicator_Ioo {n : ℕ} {f : ℝ → Vec n} {a b : ℝ}
    (ha : 0 ≤ a) (hf : MemLp f 2 (volume.restrict (Ioo a b))) :
    MemLp ((Ioo a b).indicator f) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ ha.trans_lt hx.1
  have hf' : MemLp f 2 ((volume.restrict (Ioi (0 : ℝ))).restrict (Ioo a b)) := by
    rwa [Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.2 hsub]
  exact (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hf'

private lemma continuousOn_zeroExtIcc {n : ℕ} {y : ℝ → Vec n} {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hcy : ContinuousOn y (Icc a b))
    (hya : 0 < a → y a = 0) (hyb : y b = 0) :
    ContinuousOn (fun x ↦ if x ∈ Icc a b then y x else 0) (Icc 0 c) := by
  let yext : ℝ → Vec n := fun x ↦ if x ∈ Icc a b then y x else 0
  have hc_mid : ContinuousOn yext (Icc a b) :=
    hcy.congr fun x hx ↦ by simp only [yext, hx, ↓reduceIte]
  have hc_right : ContinuousOn yext (Ici b) := by
    have h0 : ContinuousOn (fun _ : ℝ ↦ (0 : Vec n)) (Ici b) := continuousOn_const
    refine h0.congr fun x hx ↦ ?_
    by_cases hxb : x ≤ b
    · have heq : x = b := le_antisymm hxb hx
      subst heq
      have hmem : x ∈ Icc a x := right_mem_Icc.2 hab
      simp only [yext, hmem, ↓reduceIte, hyb]
    · have hnot : x ∉ Icc a b := fun h ↦ hxb h.2
      simp only [yext, hnot, ↓reduceIte]
  have hc_left : ContinuousOn yext (Icc 0 a) := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have : Icc (0 : ℝ) 0 = {0} := Icc_self 0
      rw [this]; exact continuousOn_singleton yext 0
    · have h0 : ContinuousOn (fun _ : ℝ ↦ (0 : Vec n)) (Icc 0 a) := continuousOn_const
      refine h0.congr fun x hx ↦ ?_
      by_cases hax : a ≤ x
      · have heq : x = a := le_antisymm hx.2 hax
        subst heq
        have hmem : x ∈ Icc x b := left_mem_Icc.2 hab
        simp only [yext, hmem, ↓reduceIte, hya ha_pos]
      · have hnot : x ∉ Icc a b := fun h ↦ hax h.1
        simp only [yext, hnot, ↓reduceIte]
  have hunion : ContinuousOn yext ((Icc 0 a ∪ Icc a b) ∪ Ici b) :=
    (hc_left.union_of_isClosed hc_mid isClosed_Icc isClosed_Icc).union_of_isClosed
      hc_right (isClosed_Icc.union isClosed_Icc) isClosed_Ici
  refine hunion.mono fun x hx ↦ ?_
  by_cases hxa : x ≤ a
  · exact Or.inl (Or.inl ⟨hx.1, hxa⟩)
  · by_cases hxb : x ≤ b
    · exact Or.inl (Or.inr ⟨le_of_not_ge hxa, hxb⟩)
    · exact Or.inr (le_of_not_ge hxb)

private lemma intervalIntegral_zeroExt_Icc {n : ℕ} {g : ℝ → Vec n} {a b x : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hx : 0 ≤ x) (hg : IntervalIntegrable g volume a b) :
    ∫ s in (0 : ℝ)..x, (if s ∈ Ioo a b then g s else 0) =
      if x ≤ a then 0 else if x ≤ b then ∫ s in a..x, g s else ∫ s in a..b, g s := by
  let h : ℝ → Vec n := fun s ↦ if s ∈ Ioo a b then g s else 0
  have hh_eq : h = (Ioo a b).indicator g := funext fun s ↦ by
    by_cases hs : s ∈ Ioo a b
    · simp only [h, hs, ↓reduceIte, indicator_of_mem hs]
    · simp only [h, hs, ↓reduceIte, indicator_of_notMem hs]
  have hh_int : ∀ u v : ℝ, IntervalIntegrable h volume u v := fun u v ↦ by
    have hIoo : IntegrableOn g (Ioo a b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hg
    exact (hh_eq ▸ (integrable_indicator_iff measurableSet_Ioo).2 hIoo).intervalIntegrable
  have hzero_left : ∫ s in (0 : ℝ)..a, h s = 0 := by
    trans ∫ _ in (0 : ℝ)..a, (0 : Vec n)
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le ha] at hs; simp [h, not_lt.mpr hs.2]
    · exact intervalIntegral.integral_zero
  by_cases hxa : x ≤ a
  · simp only [hxa, ↓reduceIte]
    trans ∫ _ in (0 : ℝ)..x, (0 : Vec n)
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le hx] at hs; simp [not_lt.mpr (hs.2.trans hxa)]
    · exact intervalIntegral.integral_zero
  · simp only [hxa, ↓reduceIte]
    have hax : a ≤ x := le_of_not_ge hxa
    by_cases hxb : x ≤ b
    · simp only [hxb, ↓reduceIte]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hh_int 0 a) (hh_int a x),
        hzero_left, zero_add]
      refine intervalIntegral.integral_congr_ae ?_
      have hnex : ∀ᵐ s : ℝ, s ≠ x := by simp [ae_iff, measure_singleton]
      filter_upwards [hnex] with s hs hmem
      rw [uIoc_of_le hax] at hmem
      simp [h, hmem.1, lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hs) hxb]
    · simp only [hxb, ↓reduceIte]
      have hbx : b ≤ x := le_of_not_ge hxb
      rw [← intervalIntegral.integral_add_adjacent_intervals (hh_int 0 b) (hh_int b x),
        ← intervalIntegral.integral_add_adjacent_intervals (hh_int 0 a) (hh_int a b),
        hzero_left, zero_add]
      have h2 : ∫ s in a..b, h s = ∫ s in a..b, g s := by
        refine intervalIntegral.integral_congr_ae ?_
        have hneb : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
        filter_upwards [hneb] with s hs hmem
        rw [uIoc_of_le hab] at hmem; simp [h, hmem.1, lt_of_le_of_ne hmem.2 hs]
      have h3 : ∫ s in b..x, h s = 0 := by
        trans ∫ _ in b..x, (0 : Vec n)
        · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
          rw [uIoc_of_le hbx] at hs; simp [h, not_lt.mpr hs.1.le]
        · exact intervalIntegral.integral_zero
      rw [h2, h3, add_zero]

private lemma zeroExt_ftc_eq {n : ℕ} {u v : ℝ → Vec n} {a b x : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hx : 0 ≤ x)
    (hv : IntervalIntegrable v volume a b)
    (hftc : ∀ t ∈ Icc a b, u t - u a = ∫ s in a..t, v s)
    (hua : 0 < a → u a = 0) (hub : u b = 0) :
    (if x ∈ Icc a b then u x else 0) - (if (0 : ℝ) ∈ Icc a b then u 0 else 0) =
      ∫ s in (0 : ℝ)..x, (if s ∈ Ioo a b then v s else 0) := by
  rw [intervalIntegral_zeroExt_Icc ha hab hx hv]
  by_cases hxa : x ≤ a
  · simp only [hxa, ↓reduceIte]
    rcases eq_or_lt_of_le ha with rfl | hpos
    · have hx0 : x = 0 := le_antisymm hxa hx
      subst hx0; exact sub_self _
    · have h0not : (0 : ℝ) ∉ Icc a b := fun h ↦ not_le.mpr hpos h.1
      simp only [h0not, ↓reduceIte, sub_zero]
      by_cases hax : a ≤ x
      · have heq : x = a := le_antisymm hxa hax
        subst heq
        have hmem : x ∈ Icc x b := left_mem_Icc.2 hab
        simp only [hmem, ↓reduceIte, hua hpos]
      · have hnot : x ∉ Icc a b := fun h ↦ hax h.1
        simp only [hnot, ↓reduceIte]
  · simp only [hxa, ↓reduceIte]
    have hax : a ≤ x := le_of_not_ge hxa
    by_cases hxb : x ≤ b
    · have hxmem : x ∈ Icc a b := ⟨hax, hxb⟩
      simp only [hxb, hxmem, ↓reduceIte]
      rw [← hftc x hxmem]
      rcases eq_or_lt_of_le ha with rfl | hpos
      · have h0mem : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.2 hab
        simp only [h0mem, ↓reduceIte]
      · have h0not : (0 : ℝ) ∉ Icc a b := fun h ↦ not_le.mpr hpos h.1
        simp only [h0not, ↓reduceIte, hua hpos]
    · have hxnot : x ∉ Icc a b := fun h ↦ hxb h.2
      simp only [hxb, hxnot, ↓reduceIte]
      rw [← hftc b (right_mem_Icc.2 hab), hub]
      rcases eq_or_lt_of_le ha with rfl | hpos
      · have h0mem : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.2 hab
        simp only [h0mem, ↓reduceIte]
      · have h0not : (0 : ℝ) ∉ Icc a b := fun h ↦ not_le.mpr hpos h.1
        simp only [h0not, ↓reduceIte, hua hpos]

/-- Extension-by-zero constructor: any Carathéodory solution `(y, y')` of `-y'' + q y = f` on
`[a, b]` (`0 ≤ a < b`) with `f ∈ L²(a, b)`, vanishing at `b` (and at `a` whenever `a > 0`),
extends by zero to an element of `(LMaxOp hq).domain`. -/
theorem exists_maxDomain_of_compact_sol {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) {f y y' : ℝ → Vec n} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hsol : IsCarathODESolOn q f a b y y')
    (hya : 0 < a → y a = 0 ∧ y' a = 0) (hyb : y b = 0) (hy'b : y' b = 0) :
    ∃ u : (LMaxOp hq).domain,
      (∀ x ≥ 0, maxRep u x = if x ∈ Icc a b then y x else 0) ∧
      (∀ x ≥ 0, maxRepDeriv u x = if x ∈ Icc a b then y' x else 0) ∧
      ((LMaxOp hq u : HalfLineL2 n) : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (Ioo a b).indicator f := by
  let yext : ℝ → Vec n := fun x ↦ if x ∈ Icc a b then y x else 0
  let y'ext : ℝ → Vec n := fun x ↦ if x ∈ Icc a b then y' x else 0
  let fext : ℝ → Vec n := (Ioo a b).indicator f
  have hnea : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
  have hneb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  have hne_ab : ∀ᵐ x : ℝ, x ≠ a ∧ x ≠ b := by
    filter_upwards [hnea, hneb] with x h1 h2
    exact ⟨h1, h2⟩
  have hmem_y : MemLp yext 2 (volume.restrict (Ioi (0 : ℝ))) := by
    have hIoo : MemLp y 2 (volume.restrict (Ioo a b)) := by
      have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hsol.2.1
      refine MemLp.of_bound
        ((hsol.2.1.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hM x (Ioo_subset_Icc_self hx)
    refine (memLp_indicator_Ioo ha hIoo).ae_eq ?_
    filter_upwards [ae_restrict_of_ae hne_ab] with x ⟨hna, hnb⟩
    by_cases h1 : x ∈ Ioo a b
    · simp only [indicator_of_mem h1, yext, mem_Icc, h1.1.le, h1.2.le, and_self, ↓reduceIte]
    · have h2 : x ∉ Icc a b := fun h ↦
        h1 ⟨lt_of_le_of_ne h.1 hna.symm, lt_of_le_of_ne h.2 hnb⟩
      simp only [indicator_of_notMem h1, yext, h2, ↓reduceIte]
  have hmem_f : MemLp fext 2 (volume.restrict (Ioi (0 : ℝ))) := memLp_indicator_Ioo ha hf
  let g : HalfLineL2 n := hmem_f.toLp fext
  have hg_ae : (g : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fext :=
    MemLp.coeFn_toLp hmem_f
  have hfin_Ioo : IntegrableOn f (Ioo a b) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
    exact hf.integrable one_le_two
  have hint_rhs : IntervalIntegrable (fun s ↦ qCLM q s (y s) - f s) volume a b := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 ?_
    have hqab := hq.integrableOn_Icc ha hab.le
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hsol.2.1
    have hqy : IntegrableOn (fun s ↦ qCLM q s (y s)) (Icc a b) volume := by
      have hmeas : AEStronglyMeasurable (fun s ↦ qCLM q s (y s)) (volume.restrict (Icc a b)) :=
        (isBoundedBilinearMap_apply.continuous).comp_aestronglyMeasurable
          (hqab.aestronglyMeasurable.prodMk (hsol.2.1.aestronglyMeasurable measurableSet_Icc))
      refine (hqab.norm.mul_const (max M 0)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _))
    exact hqy.sub (IntegrableOn.congr_set_ae hfin_Ioo Ioo_ae_eq_Icc.symm)
  have hhalf_fext : IsCarathODESolHalfLine q fext yext y'ext := fun c hc ↦ by
    refine ⟨hc, continuousOn_zeroExtIcc ha hab.le hsol.2.1 (fun h ↦ (hya h).1) hyb,
      continuousOn_zeroExtIcc ha hab.le hsol.2.2.1 (fun h ↦ (hya h).2) hy'b, ?_, ?_⟩
    · intro x hx
      rw [zeroExt_ftc_eq ha hab.le hx.1 (hsol.2.2.1.intervalIntegrable_of_Icc hab.le)
        hsol.2.2.2.1 (fun h ↦ (hya h).1) hyb]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne_ab] with s ⟨hna, hnb⟩ _
      by_cases hs : s ∈ Ioo a b
      · simp only [y'ext, mem_Icc, hs.1.le, hs.2.le, and_self, ↓reduceIte, hs]
      · have hs' : s ∉ Icc a b := fun h ↦
          hs ⟨lt_of_le_of_ne h.1 hna.symm, lt_of_le_of_ne h.2 hnb⟩
        simp only [y'ext, hs', hs, ↓reduceIte]
    · intro x hx
      rw [zeroExt_ftc_eq ha hab.le hx.1 hint_rhs hsol.2.2.2.2 (fun h ↦ (hya h).2) hy'b]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne_ab] with s ⟨hna, hnb⟩ _
      by_cases hs : s ∈ Ioo a b
      · simp only [yext, fext, indicator_of_mem hs, mem_Icc, hs.1.le, hs.2.le, and_self,
          ↓reduceIte, hs]
      · have hs' : s ∉ Icc a b := fun h ↦
          hs ⟨lt_of_le_of_ne h.1 hna.symm, lt_of_le_of_ne h.2 hnb⟩
        simp only [yext, fext, indicator_of_notMem hs, hs', hs, ↓reduceIte, map_zero, sub_self]
  have hhalf_g : IsCarathODESolHalfLine q (g : ℝ → Vec n) yext y'ext :=
    isCarathODESolHalfLine_congr_ae_f hhalf_fext hg_ae.symm
  let u_lp : HalfLineL2 n := hmem_y.toLp yext
  have hu_ae : (u_lp : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] yext :=
    MemLp.coeFn_toLp hmem_y
  let u : (LMaxOp hq).domain := ⟨u_lp, ⟨yext, y'ext, g, hhalf_g, hu_ae⟩⟩
  have heq := maxRep_eq_of_sol (u := u) hhalf_g hu_ae
  refine ⟨u, fun x hx ↦ (heq.1 x hx).1, fun x hx ↦ (heq.1 x hx).2, ?_⟩
  rw [heq.2]
  exact hg_ae

/-- Rewriting an $L^2((0,\infty);\mathbb{C}^n)$ inner product as an interval integral over `[a, b]`
when the product vanishes a.e. outside `(a, b)`. -/
theorem inner_halfLineL2_eq_intervalIntegral {n : ℕ} {u v : HalfLineL2 n} {f g : ℝ → Vec n}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : (u : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] f)
    (hv : (v : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] g)
    (hvan : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ∉ Ioo a b → f x = 0 ∨ g x = 0) :
    ⟪u, v⟫_ℂ = ∫ x in a..b, ⟪f x, g x⟫_ℂ := by
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ ha.trans_lt hx.1
  rw [L2.inner_def]
  have hcongr : ∫ x in Ioi (0 : ℝ), ⟪(u : ℝ → Vec n) x, (v : ℝ → Vec n) x⟫_ℂ =
      ∫ x in Ioi (0 : ℝ), (Ioo a b).indicator (fun x ↦ ⟪f x, g x⟫_ℂ) x := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 hu,
      (ae_restrict_iff' measurableSet_Ioi).1 hv,
      (ae_restrict_iff' measurableSet_Ioi).1 hvan] with x hx1 hx2 hx3 hpos
    rw [hx1 hpos, hx2 hpos]
    by_cases hmem : x ∈ Ioo a b
    · simp [hmem]
    · simp only [indicator_of_notMem hmem]
      rcases hx3 hpos hmem with hf0 | hg0
      · rw [hf0, inner_zero_left]
      · rw [hg0, inner_zero_right]
  rw [hcongr, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.2 hsub,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]

/-- Lagrange (Green) identity on `(LMaxOp hq).domain` when the right factor vanishes for `x ≥ b`. -/
theorem lagrange_identity_compact_right {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (u v : (LMaxOp hq).domain) {b : ℝ} (hb : 0 < b) (hv : ∀ x ≥ b, maxRep v x = 0) :
    ⟪(u : HalfLineL2 n), LMaxOp hq v⟫_ℂ - ⟪LMaxOp hq u, (v : HalfLineL2 n)⟫_ℂ =
      ⟪evalZero hq u, evalDerivZero hq v⟫_ℂ - ⟪evalDerivZero hq u, evalZero hq v⟫_ℂ := by
  have hvan := maxRep_vanish_right_implies hb.le hv
  have hsub : Ioo (0 : ℝ) b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ hx.1
  have hI1 : ⟪(u : HalfLineL2 n), LMaxOp hq v⟫_ℂ =
      ∫ x in (0 : ℝ)..b, ⟪maxRep u x, (LMaxOp hq v : ℝ → Vec n) x⟫_ℂ := by
    refine inner_halfLineL2_eq_intervalIntegral le_rfl hb.le (ae_eq_maxRep u) EventuallyEq.rfl ?_
    filter_upwards [hvan.2, ae_restrict_mem measurableSet_Ioi] with x hx hpos hnot
    exact Or.inr (hx (by by_contra hlt; exact hnot ⟨hpos, lt_of_not_ge hlt⟩))
  have hI2 : ⟪LMaxOp hq u, (v : HalfLineL2 n)⟫_ℂ =
      ∫ x in (0 : ℝ)..b, ⟪(LMaxOp hq u : ℝ → Vec n) x, maxRep v x⟫_ℂ := by
    refine inner_halfLineL2_eq_intervalIntegral le_rfl hb.le EventuallyEq.rfl (ae_eq_maxRep v) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hpos hnot
    exact Or.inr (hv x (by by_contra hlt; exact hnot ⟨hpos, lt_of_not_ge hlt⟩))
  have hInt1 : IntervalIntegrable (fun x ↦ ⟪maxRep u x, (LMaxOp hq v : ℝ → Vec n) x⟫_ℂ)
      volume 0 b := by
    have h1 : IntegrableOn (fun x ↦ ⟪(u.1 : ℝ → Vec n) x, (LMaxOp hq v : ℝ → Vec n) x⟫_ℂ)
        (Ioo 0 b) volume :=
      (L2.integrable_inner (𝕜 := ℂ) (u : HalfLineL2 n) (LMaxOp hq v)).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).2 (h1.congr_fun_ae ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_eq_maxRep u)] with x hx
    rw [hx]
  have hInt2 : IntervalIntegrable (fun x ↦ ⟪(LMaxOp hq u : ℝ → Vec n) x, maxRep v x⟫_ℂ)
      volume 0 b := by
    have h1 : IntegrableOn (fun x ↦ ⟪(LMaxOp hq u : ℝ → Vec n) x, (v.1 : ℝ → Vec n) x⟫_ℂ)
        (Ioo 0 b) volume :=
      (L2.integrable_inner (𝕜 := ℂ) (LMaxOp hq u) (v : HalfLineL2 n)).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).2 (h1.congr_fun_ae ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_eq_maxRep v)] with x hx
    rw [hx]
  rw [hI1, hI2, ← intervalIntegral.integral_sub hInt1 hInt2]
  have hL := lagrange_identity_Icc_of_isHermitianPotential hq le_rfl hherm
    (integrableOn_Icc_of_halfLineL2 (LMaxOp hq u) le_rfl)
    (integrableOn_Icc_of_halfLineL2 (LMaxOp hq v) le_rfl)
    (isCarathODESolHalfLine_maxRep u b hb.le)
    (isCarathODESolHalfLine_maxRep v b hb.le)
  rw [hL, hv b le_rfl, hvan.1 b le_rfl, inner_zero_right, inner_zero_right, sub_self, zero_sub,
    neg_sub]
  rfl

/-- `LMaxOp hq` is a formal adjoint of `LMinOp hq`. -/
theorem LMaxOp_isFormalAdjoint_LMinOp {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q) :
    (LMaxOp hq).IsFormalAdjoint (LMinOp hq) := by
  intro u v
  have hv_mem : (v : HalfLineL2 n) ∈ minDomain hq := by simpa [LMinOp_domain] using v.2
  obtain ⟨hv_dom, a, b, ha, hab, hv⟩ := hv_mem
  let v' : (LMaxOp hq).domain := ⟨(v : HalfLineL2 n), hv_dom⟩
  have hL := lagrange_identity_compact_right hq hherm u v' (ha.trans hab)
    (fun x hx ↦ hv x (ha.le.trans (hab.le.trans hx)) (fun h ↦ not_lt.mpr hx h.2))
  have hv_all := maxRep_vanish_outside_Ioo_implies ha hab hv
  have hv0 : evalZero hq v' = 0 := hv 0 le_rfl (fun h ↦ not_lt.mpr ha.le h.1)
  have hv'0 : evalDerivZero hq v' = 0 := hv_all.1 0 le_rfl (fun h ↦ not_lt.mpr ha.le h.1)
  rw [hv0, hv'0, inner_zero_right, inner_zero_right, sub_self] at hL
  rw [LMinOp_apply]
  exact (sub_eq_zero.1 hL).symm

/-- The preminimal operator `LMinOp hq` is symmetric (formally self-adjoint). -/
theorem LMinOp_isFormalAdjoint {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q) :
    (LMinOp hq).IsFormalAdjoint (LMinOp hq) :=
  (LMaxOp_isFormalAdjoint_LMinOp hq hherm).mono (LMinOp_le_LMaxOp hq) le_rfl

/-! ### 4. Naimark Density, Adjoint $L_{\min}^* = L_0^* = L_{\max}$, and Boundary Surjectivity -/

/-- Core Naimark regularity lemma: if `w, g ∈ HalfLineL2 n` satisfy
`⟪LMinOp u, w⟫ = ⟪u, g⟫` for all `u ∈ Dom LMinOp`, then on every compact subinterval
`[a, b] ⊂ (0, ∞)` the function `w` agrees a.e. with a Carathéodory solution of `-y'' + q y = g`. -/
private lemma exists_carathODESolOn_of_adjoint_pair {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    {w g : HalfLineL2 n}
    (hadj : ∀ u : (LMinOp hq).domain,
      ⟪LMinOp hq u, w⟫_ℂ = ⟪(u : HalfLineL2 n), g⟫_ℂ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ y y' : ℝ → Vec n,
      IsCarathODESolOn q (g : ℝ → Vec n) a b y y' ∧
      (w : ℝ → Vec n) =ᵐ[volume.restrict (Ioo a b)] y := by
  let μab : Measure ℝ := volume.restrict (Ioo a b)
  let Lab := Lp (Vec n) 2 μab
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ ha.trans hx.1
  have : IsFiniteMeasure μab := ⟨by simp [μab]⟩
  have hmem_cont : ∀ h : ℝ → Vec n, ContinuousOn h (Icc a b) → MemLp h 2 μab := fun h hc ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine MemLp.of_bound
      ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hM x (Ioo_subset_Icc_self hx)
  let K := HomogSolSubmodule hq ha.le hab.le
  let embedFn : K → (ℝ → Vec n) := fun u x ↦ (u.1 (projIcc a b hab.le x)).1
  have hembed_mem : ∀ u : K, MemLp (embedFn u) 2 μab := fun u ↦
    hmem_cont (embedFn u)
      (continuous_fst.comp (u.1.continuous.comp continuous_projIcc)).continuousOn
  let embedK : K →ₗ[ℂ] Lab :=
    { toFun := fun u ↦ (hembed_mem u).toLp (embedFn u)
      map_add' := fun u₁ u₂ ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hembed_mem (u₁ + u₂)),
          MemLp.coeFn_toLp (hembed_mem u₁), MemLp.coeFn_toLp (hembed_mem u₂),
          Lp.coeFn_add ((hembed_mem u₁).toLp _) ((hembed_mem u₂).toLp _)] with x h12 h1 h2 hadd
        rw [h12, hadd, Pi.add_apply, h1, h2]; rfl
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hembed_mem (c • u)), MemLp.coeFn_toLp (hembed_mem u),
          Lp.coeFn_smul c ((hembed_mem u).toLp _)] with x hcu hu hsm
        rw [hcu, RingHom.id_apply, hsm, Pi.smul_apply, hu]; rfl }
  let KL2 : Submodule ℂ Lab := LinearMap.range embedK
  have : FiniteDimensional ℂ K := finiteDimensional_homogSolSubmodule hq ha.le hab.le
  have : FiniteDimensional ℂ KL2 := FiniteDimensional.of_surjective embedK.rangeRestrict
    (fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩)
  have hKL2_closed : _root_.IsClosed (KL2 : Set Lab) := Submodule.isClosed_of_finiteDimensional KL2
  let _ : CompleteSpace KL2 := hKL2_closed.completeSpace_coe
  let _ : KL2.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace KL2
  obtain ⟨v, v', hv_sol, _, _⟩ := exists_carathODESolOn hq ha.le hab.le (left_mem_Icc.2 hab.le)
    (integrableOn_Icc_of_halfLineL2 g ha.le) 0 0
  have hw_mem : MemLp (w : ℝ → Vec n) 2 μab :=
    (Lp.memLp w).mono_measure (Measure.restrict_mono hsub le_rfl)
  let wL2 : Lab := hw_mem.toLp (w : ℝ → Vec n)
  let vL2 : Lab := (hmem_cont v hv_sol.2.1).toLp v
  have hmem_oo : wL2 - vL2 ∈ KL2ᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro fL2 hfL2
    have hf_Ioo : IntegrableOn (fL2 : ℝ → Vec n) (Ioo a b) volume :=
      (Lp.memLp fL2).integrable one_le_two
    have hf_int : IntegrableOn (fL2 : ℝ → Vec n) (Icc a b) volume :=
      IntegrableOn.congr_set_ae hf_Ioo Ioo_ae_eq_Icc.symm
    have hhherm : ∀ᵐ x ∂volume.restrict (Ioo a b), (q x).IsHermitian :=
      ae_restrict_of_ae_restrict_of_subset hsub hherm
    have horth : ∀ k k' : ℝ → Vec n, IsCarathODESolOn q 0 a b k k' →
        ∫ x in a..b, ⟪k x, (fL2 : ℝ → Vec n) x⟫_ℂ = 0 := fun k k' hk ↦ by
      let ku : K := ⟨⟨fun x ↦ (k x.1, k' x.1),
        continuousOn_iff_continuous_domRestrict.1 (hk.2.1.prodMk hk.2.2.1)⟩,
        ⟨k, k', hk, fun _ ↦ rfl⟩⟩
      have h0 : ⟪embedK ku, fL2⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal KL2 fL2).mp hfL2 (embedK ku) ⟨ku, rfl⟩
      rw [← h0, L2.inner_def, intervalIntegral.integral_of_le hab.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (MemLp.coeFn_toLp (hembed_mem ku))]
        with x hx hmem
      have hproj : projIcc a b hab.le x = ⟨x, Ioo_subset_Icc_self hmem⟩ :=
        projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)
      change ⟪k x, (fL2 : ℝ → Vec n) x⟫_ℂ = ⟪((hembed_mem ku).toLp (embedFn ku) : ℝ → Vec n) x, _⟫_ℂ
      rw [hx hmem]
      change ⟪k x, _⟫_ℂ = ⟪(ku.1 (projIcc a b hab.le x)).1, _⟫_ℂ
      rw [hproj]; rfl
    obtain ⟨z, z', hz_sol, hza, hz'a, hzb, hz'b⟩ :=
      (exists_carathODESolOn_zero_ends_iff hq ha.le hab.le hhherm hf_int).2 horth
    obtain ⟨u_max, hu_rep, _, hu_img⟩ := exists_maxDomain_of_compact_sol hq ha.le hab
      (Lp.memLp fL2) hz_sol (fun _ ↦ ⟨hza, hz'a⟩) hzb hz'b
    have hu_van : ∀ x ≥ 0, x ∉ Ioo a b → maxRep u_max x = 0 := fun x hx hnot ↦ by
      rw [hu_rep x hx]
      split_ifs with hIcc
      · rcases eq_or_lt_of_le hIcc.1 with rfl | hgt
        · exact hza
        · exact (le_antisymm hIcc.2 (not_lt.mp fun hlt ↦ hnot ⟨hgt, hlt⟩)) ▸ hzb
      · rfl
    have hu_min : (u_max : HalfLineL2 n) ∈ (LMinOp hq).domain := by
      rw [LMinOp_domain]; exact ⟨u_max.2, a, b, ha, hab, hu_van⟩
    let u : (LMinOp hq).domain := ⟨(u_max : HalfLineL2 n), hu_min⟩
    have h1 : ⟪fL2, wL2⟫_ℂ = ⟪LMinOp hq u, w⟫_ℂ := by
      rw [LMinOp_apply, inner_halfLineL2_eq_intervalIntegral ha.le hab.le hu_img EventuallyEq.rfl
        (by filter_upwards with x hnot; exact Or.inl (indicator_of_notMem hnot _)),
        L2.inner_def, intervalIntegral.integral_of_le hab.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (MemLp.coeFn_toLp hw_mem)]
        with x hx hmem
      rw [hx hmem, indicator_of_mem hmem]
    have h2 : ⟪(u : HalfLineL2 n), g⟫_ℂ = ∫ x in a..b, ⟪z x, (g : ℝ → Vec n) x⟫_ℂ := by
      have h2' : ⟪(u : HalfLineL2 n), g⟫_ℂ = ∫ x in a..b, ⟪maxRep u_max x, (g : ℝ → Vec n) x⟫_ℂ :=
        inner_halfLineL2_eq_intervalIntegral ha.le hab.le (ae_eq_maxRep u_max) EventuallyEq.rfl
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hpos hnot
              exact Or.inl (hu_van x hpos.le hnot))
      rw [h2']
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      rw [hu_rep x (ha.le.trans hx.1)]
      simp only [hx, ↓reduceIte]
    have h3 : ⟪fL2, vL2⟫_ℂ = ∫ x in a..b, ⟪(fL2 : ℝ → Vec n) x, v x⟫_ℂ := by
      rw [L2.inner_def, intervalIntegral.integral_of_le hab.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
        (MemLp.coeFn_toLp (hmem_cont v hv_sol.2.1))] with x hx hmem
      rw [hx hmem]
    have hInt_zg : IntervalIntegrable (fun x ↦ ⟪z x, (g : ℝ → Vec n) x⟫_ℂ) volume a b := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_sol.2.1
      have hgI := integrableOn_Icc_of_halfLineL2 g (b := b) ha.le
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 <|
        (hgI.norm.const_mul (max M 0)).mono'
          (continuous_inner.comp_aestronglyMeasurable
            ((hz_sol.2.1.aestronglyMeasurable measurableSet_Icc).prodMk
              hgI.aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hM x hx).trans (le_max_left M 0)) (norm_nonneg _))
    have hInt_fv : IntervalIntegrable (fun x ↦ ⟪(fL2 : ℝ → Vec n) x, v x⟫_ℂ) volume a b := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_sol.2.1
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 <|
        (hf_int.norm.mul_const (max M 0)).mono'
          (continuous_inner.comp_aestronglyMeasurable
            (hf_int.aestronglyMeasurable.prodMk
              (hv_sol.2.1.aestronglyMeasurable measurableSet_Icc))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 0)) (norm_nonneg _))
    have hL := lagrange_identity_Icc hq ha.le hhherm hf_int
      (integrableOn_Icc_of_halfLineL2 g ha.le) hz_sol hv_sol
    simp only [hza, hz'a, hzb, hz'b, inner_zero_left, sub_self,
      intervalIntegral.integral_sub hInt_zg hInt_fv] at hL
    rw [inner_sub_right, h1, hadj u, h2, h3]
    exact sub_eq_zero.mpr (sub_eq_zero.mp hL)
  rw [Submodule.orthogonal_orthogonal] at hmem_oo
  obtain ⟨ku, hku⟩ := hmem_oo
  obtain ⟨k, k', hk_sol, hku_eq⟩ := ku.2
  have hsol_vk : IsCarathODESolOn q (g : ℝ → Vec n) a b (v + k) (v' + k') := by
    simpa only [add_zero] using hv_sol.add hk_sol hq ha.le
      (integrableOn_Icc_of_halfLineL2 g ha.le) integrableOn_zero
  refine ⟨v + k, v' + k', hsol_vk, ?_⟩
  have hae_diff : ((wL2 - vL2 : Lab) : ℝ → Vec n) =ᵐ[μab] (embedK ku : ℝ → Vec n) :=
    Filter.EventuallyEq.of_eq (congrArg (fun x : Lab ↦ (x : ℝ → Vec n)) hku.symm)
  filter_upwards [hae_diff, Lp.coeFn_sub wL2 vL2, MemLp.coeFn_toLp hw_mem,
    MemLp.coeFn_toLp (hmem_cont v hv_sol.2.1), MemLp.coeFn_toLp (hembed_mem ku),
    ae_restrict_mem measurableSet_Ioo] with x hdiff hsub_fn hw_fn hv_fn hk_fn hmem
  have hproj : projIcc a b hab.le x = ⟨x, Ioo_subset_Icc_self hmem⟩ :=
    projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)
  have h1 : (w : ℝ → Vec n) x - v x = k x := by
    rw [← hw_fn, ← hv_fn, ← Pi.sub_apply, ← hsub_fn, hdiff]
    change ((hembed_mem ku).toLp (embedFn ku) : ℝ → Vec n) x = k x
    rw [hk_fn]
    change (ku.1 (projIcc a b hab.le x)).1 = k x
    rw [hproj, hku_eq ⟨x, Ioo_subset_Icc_self hmem⟩]
  exact eq_add_of_sub_eq' (by simpa [add_comm] using h1)

/-- The preminimal domain $\mathrm{Dom}\,L_{\min}$ is dense in $L^2((0,\infty); \mathbb{C}^n)$. -/
theorem dense_domain_LMinOp {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q) :
    Dense ((LMinOp hq).domain : Set (HalfLineL2 n)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro w hw
  have hadj : ∀ u : (LMinOp hq).domain,
      ⟪LMinOp hq u, (0 : HalfLineL2 n)⟫_ℂ = ⟪(u : HalfLineL2 n), w⟫_ℂ := fun u ↦ by
    rw [inner_zero_right]
    exact ((Submodule.mem_orthogonal _ w).mp hw (u : HalfLineL2 n) u.2).symm
  apply Lp.ext
  have hae_zero : (w : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
    refine ae_Ioi_of_ae_Ioo_inv fun N ↦ ?_
    set a' : ℝ := 1 / (N + 2 : ℝ)
    set b' : ℝ := (N + 2 : ℝ)
    have ha : 0 < a' := by positivity
    have hb'2 : (2 : ℝ) ≤ b' := by simp [b']
    have hab : a' < b' := lt_of_le_of_lt (div_le_one_of_le₀ (by linarith) (by positivity))
      (by linarith)
    obtain ⟨y, y', hy_sol, hy_ae⟩ := exists_carathODESolOn_of_adjoint_pair hq hherm hadj ha hab
    have hy_ae0 : y =ᵐ[volume.restrict (Icc a' b')] 0 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact hy_ae.symm.trans (ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ ha.trans hx.1)
        (Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioi (0 : ℝ)))))
    have hy0 : ∀ x ∈ Icc a' b', y x = 0 := fun x hx ↦
      Measure.eqOn_Icc_of_ae_eq (μ := volume) hab.ne hy_ae0 hy_sol.2.1 continuousOn_const hx
    have hy'0 : ∀ x ∈ Ioo a' b', y' x = 0 := fun x hx ↦
      (hy_sol.hasDerivAt_y hx).unique ((hasDerivAt_const x (0 : Vec n)).congr_of_eventuallyEq
        (by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
          exact hy0 t (Ioo_subset_Icc_self ht)))
    have hder := hy_sol.ae_hasDerivAt_y' hq ha.le
      ((integrableOn_Icc_of_halfLineL2 w ha.le).mono_set Ioo_subset_Icc_self)
    filter_upwards [hder, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hd0 : HasDerivAt y' 0 x :=
      (hasDerivAt_const x (0 : Vec n)).congr_of_eventuallyEq
        (by filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with t ht; exact hy'0 t ht)
    have heq := hx.unique hd0
    rw [hy0 x (Ioo_subset_Icc_self hmem), map_zero, zero_sub, neg_eq_zero] at heq
    exact heq
  exact hae_zero.trans (Lp.coeFn_zero (Vec n) 2 (volume.restrict (Ioi (0 : ℝ)))).symm

/-- **Naimark's adjoint theorem**: the adjoint of the preminimal operator equals the maximal
operator, $L_{\min}^* = L_{\max}$. -/
theorem LMinOp_adjoint_eq_LMaxOp {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q) :
    (LMinOp hq)† = LMaxOp hq := by
  have hd : Dense ((LMinOp hq).domain : Set (HalfLineL2 n)) := dense_domain_LMinOp hq hherm
  have hle : LMaxOp hq ≤ (LMinOp hq)† :=
    (LMaxOp_isFormalAdjoint_LMinOp hq hherm).symm.le_adjoint hd
  refine le_antisymm ?_ hle
  refine ⟨fun w hw ↦ ?_, fun x y hxy ↦ (hle.2 hxy.symm).symm⟩
  let wdom : (LMinOp hq)†.domain := ⟨w, hw⟩
  let g : HalfLineL2 n := (LMinOp hq)† wdom
  have hadj : ∀ u : (LMinOp hq).domain, ⟪LMinOp hq u, w⟫_ℂ = ⟪(u : HalfLineL2 n), g⟫_ℂ :=
    fun u ↦ (LinearPMap.adjoint_isFormalAdjoint hd).symm u wdom
  obtain ⟨y0, y0', hy0_sol, hy0_ae⟩ :=
    exists_carathODESolOn_of_adjoint_pair hq hherm hadj zero_lt_one (by norm_num : (1 : ℝ) < 2)
  obtain ⟨yL, yL', hyL_sol, hyL1, hyL'1⟩ := exists_carathODESolOn hq le_rfl zero_le_one
    (right_mem_Icc.2 zero_le_one) (integrableOn_Icc_of_halfLineL2 g le_rfl) (y0 1) (y0' 1)
  obtain ⟨Y, Y', hY_half, hY0, hY'0, _⟩ := existsUnique_carathODESolHalfLine hq
    (locallyIntegrableOn_halfLineL2 g) (yL 0) (yL' 0)
  have hY1 : Y 1 = y0 1 ∧ Y' 1 = y0' 1 := by
    have huniq := isCarathODESolOn_unique hq le_rfl (integrableOn_Icc_of_halfLineL2 g le_rfl)
      (left_mem_Icc.2 zero_le_one) (hY_half 1 zero_le_one) hyL_sol hY0 hY'0 1
      (right_mem_Icc.2 zero_le_one)
    exact ⟨huniq.1.trans hyL1, huniq.2.trans hyL'1⟩
  have hae_all : (w : ℝ → Vec n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] Y := by
    refine ae_Ioi_of_ae_Ioo_inv fun N ↦ ?_
    set a' : ℝ := 1 / (N + 2 : ℝ)
    set b' : ℝ := (N + 2 : ℝ)
    have ha' : 0 < a' := by positivity
    have ha'1 : a' ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hb'2 : (2 : ℝ) ≤ b' := by simp [b']
    have hab' : a' < b' := lt_of_le_of_lt ha'1 (by linarith)
    obtain ⟨z, z', hz_sol, hz_ae⟩ := exists_carathODESolOn_of_adjoint_pair hq hherm hadj ha' hab'
    have hsub12 : Ioo (1 : ℝ) 2 ⊆ Ioo a' b' := fun x hx ↦
      ⟨lt_of_le_of_lt ha'1 hx.1, lt_of_lt_of_le hx.2 hb'2⟩
    have hwz : (w : ℝ → Vec n) =ᵐ[volume.restrict (Ioo (1 : ℝ) 2)] z :=
      ae_restrict_of_ae_restrict_of_subset hsub12 hz_ae
    have hzy0_ae : z =ᵐ[volume.restrict (Icc (1 : ℝ) 2)] y0 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact hwz.symm.trans hy0_ae
    have hzy0 : ∀ x ∈ Icc (1 : ℝ) 2, z x = y0 x := fun x hx ↦
      Measure.eqOn_Icc_of_ae_eq (μ := volume) (by norm_num) hzy0_ae
        (hz_sol.2.1.mono (Icc_subset_Icc ha'1 hb'2)) hy0_sol.2.1 hx
    have hzy0'_open : ∀ x ∈ Ioo (1 : ℝ) 2, z' x = y0' x := fun x hx ↦ by
      have hd1 := hz_sol.hasDerivAt_y (hsub12 hx)
      have hd2 := hy0_sol.hasDerivAt_y hx
      have hev : z =ᶠ[𝓝 x] y0 := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht; exact hzy0 t (Ioo_subset_Icc_self ht)
      exact hd1.unique (hd2.congr_of_eventuallyEq hev)
    have hzy0'_ae : z' =ᵐ[volume.restrict (Icc (1 : ℝ) 2)] y0' := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hzy0'_open x hx
    have hzy0'1 : z' 1 = y0' 1 := Measure.eqOn_Icc_of_ae_eq (μ := volume) (by norm_num) hzy0'_ae
      (hz_sol.2.2.1.mono (Icc_subset_Icc ha'1 hb'2)) hy0_sol.2.2.1 ⟨le_rfl, by norm_num⟩
    have hY_ab' : IsCarathODESolOn q (g : ℝ → Vec n) a' b' Y Y' :=
      (hY_half b' (ha'.le.trans hab'.le)).mono hq le_rfl
        (integrableOn_Icc_of_halfLineL2 g le_rfl) ha'.le hab'.le le_rfl
    have hYz : ∀ x ∈ Icc a' b', Y x = z x := fun x hx ↦
      (isCarathODESolOn_unique hq ha'.le (integrableOn_Icc_of_halfLineL2 g ha'.le)
        ⟨ha'1, by linarith⟩ hY_ab' hz_sol (hY1.1.trans (hzy0 1 ⟨le_rfl, by norm_num⟩).symm)
        (hY1.2.trans hzy0'1.symm) x hx).1
    filter_upwards [hz_ae, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    exact hx.trans (hYz x (Ioo_subset_Icc_self hmem)).symm
  exact ⟨Y, Y', g, hY_half, hae_all⟩

theorem LMinOp_isClosable {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q) :
    (LMinOp hq).IsClosable :=
  (LMinOp_isFormalAdjoint hq hherm).isClosable (dense_domain_LMinOp hq hherm)

/-- The closed minimal matrix Schrödinger operator $L_0 = \overline{L_{\min}}$. -/
def L0Op {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    HalfLineL2 n →ₗ.[ℂ] HalfLineL2 n :=
  (LMinOp hq).closure

theorem LMinOp_le_L0Op {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    LMinOp hq ≤ L0Op hq :=
  (LMinOp hq).le_closure

theorem L0Op_isClosed {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q) :
    (L0Op hq).IsClosed :=
  (LMinOp_isClosable hq hherm).closure_isClosed

theorem dense_domain_L0Op {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q) :
    Dense ((L0Op hq).domain : Set (HalfLineL2 n)) :=
  LinearPMap.dense_closure_domain (dense_domain_LMinOp hq hherm)

theorem L0Op_isFormalAdjoint {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q) :
    (L0Op hq).IsFormalAdjoint (L0Op hq) :=
  (LMinOp_isFormalAdjoint hq hherm).closure

/-- The adjoint of the closed minimal operator $L_0$ equals the maximal operator:
$L_0^* = L_{\max}$. -/
theorem L0Op_adjoint_eq_LMaxOp {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q) :
    (L0Op hq)† = LMaxOp hq :=
  ((LMinOp_isClosable hq hherm).adjoint_closure (dense_domain_LMinOp hq hherm)).trans
    (LMinOp_adjoint_eq_LMaxOp hq hherm)

theorem L0Op_le_LMaxOp {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q) :
    L0Op hq ≤ LMaxOp hq := by
  rw [← L0Op_adjoint_eq_LMaxOp hq hherm]
  exact (L0Op_isFormalAdjoint hq hherm).le_adjoint (dense_domain_L0Op hq hherm)

theorem LMaxOp_isClosed {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q) :
    (LMaxOp hq).IsClosed := by
  rw [← LMinOp_adjoint_eq_LMaxOp hq hherm]
  exact LinearPMap.adjoint_isClosed (dense_domain_LMinOp hq hherm)

/-- Positive-definiteness of the minimal matrix Schrödinger operator $L_0$: there exists a strictly
positive constant $c > 0$ such that $\mathrm{Re}\langle u, L_0 u\rangle \ge c \|u\|^2$ for
all $u \in \mathrm{Dom}\,L_0$. -/
def IsPositiveDefiniteL0 {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) : Prop :=
  ∃ c : ℝ, 0 < c ∧ (L0Op hq).HasLowerBound c

theorem isPositiveDefiniteL0_def {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    IsPositiveDefiniteL0 hq = (∃ c : ℝ, 0 < c ∧ (L0Op hq).HasLowerBound c) := rfl

@[simp, grind =]
theorem isPositiveDefiniteL0_iff {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    IsPositiveDefiniteL0 hq ↔ ∃ c : ℝ, 0 < c ∧ (L0Op hq).HasLowerBound c := Iff.rfl

theorem isPositiveDefiniteL0_iff_LMinOp {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) :
    IsPositiveDefiniteL0 hq ↔ ∃ c : ℝ, 0 < c ∧ (LMinOp hq).HasLowerBound c := by
  simp only [isPositiveDefiniteL0_iff, L0Op, LinearPMap.hasLowerBound_closure_iff]

/-- Boundary-value surjectivity via compactly supported elements in `(LMaxOp hq).domain`: for every
`(c₀, c₁) : Vec n × Vec n` there exists `w ∈ (LMaxOp hq).domain` vanishing on `[1, ∞)` with
`w(0) = c₀` and `w'(0) = c₁`. -/
theorem exists_compact_maxDomain_with_boundary {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q) (c₀ c₁ : Vec n) :
    ∃ w : (LMaxOp hq).domain,
      evalZero hq w = c₀ ∧ evalDerivZero hq w = c₁ ∧ ∀ x ≥ 1, maxRep w x = 0 := by
  have hhherm : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), (q x).IsHermitian :=
    ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1) hherm
  obtain ⟨f, y, y', _, hf_lp, hsol, hy0, hy'0, hy1, hy'1⟩ :=
    exists_carathODESolOn_right_zero_of_hermitian hq le_rfl zero_lt_one hhherm c₀ c₁
  obtain ⟨w, hw_rep, hw_deriv, _⟩ :=
    exists_maxDomain_of_compact_sol hq le_rfl zero_lt_one hf_lp hsol
      (fun h ↦ False.elim (lt_irrefl 0 h)) hy1 hy'1
  refine ⟨w, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [evalZero_apply, hw_rep 0 le_rfl]; simpa [zero_le_one] using hy0
  · rw [evalDerivZero_apply, hw_deriv 0 le_rfl]; simpa [zero_le_one] using hy'0
  · rw [hw_rep x (zero_le_one.trans hx)]
    split_ifs with hIcc
    · exact (le_antisymm hIcc.2 hx) ▸ hy1
    · rfl

/-- The Cauchy boundary map `u ↦ (u(0), u'(0))` on `(LMaxOp hq).domain` is surjective onto
`Vec n × Vec n`. -/
theorem evalBoundary_surjective {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q) :
    Function.Surjective (evalBoundary hq) := by
  rintro ⟨c₀, c₁⟩
  obtain ⟨w, h0, h1, _⟩ := exists_compact_maxDomain_with_boundary hq hherm c₀ c₁
  exact ⟨w, Prod.ext h0 h1⟩

private lemma inner_LMaxOp_eq_of_mem_L0Op {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (u : (L0Op hq).domain) (w : (LMaxOp hq).domain) :
    ⟪(u : HalfLineL2 n), LMaxOp hq w⟫_ℂ =
      ⟪LMaxOp hq ⟨(u : HalfLineL2 n), (L0Op_le_LMaxOp hq hherm).1 u.2⟩, (w : HalfLineL2 n)⟫_ℂ := by
  have hle := L0Op_le_LMaxOp hq hherm
  have hL0 : LMaxOp hq ⟨(u : HalfLineL2 n), hle.1 u.2⟩ = L0Op hq u := (hle.2 rfl).symm
  rw [hL0]
  have hadj := LinearPMap.adjoint_isFormalAdjoint (dense_domain_L0Op hq hherm)
  have heq : (L0Op hq)† = LMaxOp hq := L0Op_adjoint_eq_LMaxOp hq hherm
  let w' : (L0Op hq)†.domain := ⟨(w : HalfLineL2 n), by rw [heq]; exact w.2⟩
  have hw' : (L0Op hq)† w' = LMaxOp hq w := (le_of_eq heq).2 rfl
  rw [← hw']
  exact (hadj.symm u w').symm

/-- Every element in the domain of the closed minimal operator $L_0$ satisfies $y(0) = 0$. -/
theorem evalZero_eq_zero_of_mem_L0Op {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (u : (L0Op hq).domain) :
    evalZero hq ⟨(u : HalfLineL2 n), (L0Op_le_LMaxOp hq hherm).1 u.2⟩ = 0 := by
  let uMax : (LMaxOp hq).domain := ⟨(u : HalfLineL2 n), (L0Op_le_LMaxOp hq hherm).1 u.2⟩
  obtain ⟨w, hw0, hw'0, hsupp⟩ :=
    exists_compact_maxDomain_with_boundary hq hherm 0 (evalZero hq uMax)
  have hL := lagrange_identity_compact_right hq hherm uMax w zero_lt_one hsupp
  rw [inner_LMaxOp_eq_of_mem_L0Op hq hherm u w, sub_self, hw0, hw'0, inner_zero_right,
    sub_zero] at hL
  exact inner_self_eq_zero.mp hL.symm

/-- Every element in the domain of the closed minimal operator $L_0$ satisfies $y'(0) = 0$. -/
theorem evalDerivZero_eq_zero_of_mem_L0Op {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) (hherm : IsHermitianPotential q)
    (u : (L0Op hq).domain) :
    evalDerivZero hq ⟨(u : HalfLineL2 n), (L0Op_le_LMaxOp hq hherm).1 u.2⟩ = 0 := by
  let uMax : (LMaxOp hq).domain := ⟨(u : HalfLineL2 n), (L0Op_le_LMaxOp hq hherm).1 u.2⟩
  obtain ⟨w, hw0, hw'0, hsupp⟩ :=
    exists_compact_maxDomain_with_boundary hq hherm (evalDerivZero hq uMax) 0
  have hL := lagrange_identity_compact_right hq hherm uMax w zero_lt_one hsupp
  rw [inner_LMaxOp_eq_of_mem_L0Op hq hherm u w, sub_self, hw0, hw'0, inner_zero_right,
    zero_sub, eq_comm, neg_eq_zero] at hL
  exact inner_self_eq_zero.mp hL

/-! ### 7. Maximal Kernel $\mathcal{K}$, Dirichlet Realization, and $L^2$ Helpers -/

/-- The kernel $\mathcal{K} = \ker L_{\max} = \{y \in \mathrm{Dom}\,L_{\max} \mid -y'' + q y = 0\}$.
-/
def kerLMax {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    Submodule ℂ (HalfLineL2 n) where
  carrier := {u : HalfLineL2 n | ∃ hu : u ∈ (LMaxOp hq).domain, LMaxOp hq ⟨u, hu⟩ = 0}
  zero_mem' := ⟨(LMaxOp hq).domain.zero_mem, LinearPMap.map_zero (LMaxOp hq)⟩
  add_mem' := by
    rintro u v ⟨hu, hLu⟩ ⟨hv, hLv⟩; refine ⟨(LMaxOp hq).domain.add_mem hu hv, ?_⟩
    change LMaxOp hq (⟨u, hu⟩ + ⟨v, hv⟩) = 0; rw [LinearPMap.map_add, hLu, hLv, add_zero]
  smul_mem' := by
    rintro c u ⟨hu, hLu⟩; refine ⟨(LMaxOp hq).domain.smul_mem c hu, ?_⟩
    change LMaxOp hq (c • ⟨u, hu⟩) = 0; rw [LinearPMap.map_smul, hLu, smul_zero]

@[simp]
theorem mem_kerLMax_iff {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (u : HalfLineL2 n) :
    u ∈ kerLMax hq ↔ ∃ hu : u ∈ (LMaxOp hq).domain, LMaxOp hq ⟨u, hu⟩ = 0 := Iff.rfl

theorem kerLMax_le_LMaxOp_domain {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    kerLMax hq ≤ (LMaxOp hq).domain := fun _ hu ↦ hu.1

/-- Restriction of boundary evaluation `u ↦ u(0)` to $\mathcal{K} = \ker L_{\max}$. -/
def evalZeroKer {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    kerLMax hq →ₗ[ℂ] Vec n where
  toFun u := evalZero hq ⟨(u : HalfLineL2 n), u.2.1⟩
  map_add' u v := maxRep_add ⟨u.1, u.2.1⟩ ⟨v.1, v.2.1⟩ le_rfl
  map_smul' c u := by simpa using maxRep_smul c ⟨u.1, u.2.1⟩ le_rfl

@[simp]
theorem evalZeroKer_apply {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (u : kerLMax hq) :
    evalZeroKer hq u = evalZero hq ⟨(u : HalfLineL2 n), u.2.1⟩ := rfl

/-- The Dirichlet domain $\mathrm{Dom}\,L_{\mathrm{Dir}} = \{u \in \mathrm{Dom}\,L_{\max} \mid
u(0) = 0\}$. -/
def dirichletDomain {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    Submodule ℂ (HalfLineL2 n) where
  carrier := {u : HalfLineL2 n | ∃ hu : u ∈ (LMaxOp hq).domain, evalZero hq ⟨u, hu⟩ = 0}
  zero_mem' := ⟨(LMaxOp hq).domain.zero_mem, map_zero (evalZero hq)⟩
  add_mem' := by
    rintro u v ⟨hu, hu0⟩ ⟨hv, hv0⟩; refine ⟨(LMaxOp hq).domain.add_mem hu hv, ?_⟩
    change evalZero hq (⟨u, hu⟩ + ⟨v, hv⟩) = 0; rw [map_add, hu0, hv0, add_zero]
  smul_mem' := by
    rintro c u ⟨hu, hu0⟩; refine ⟨(LMaxOp hq).domain.smul_mem c hu, ?_⟩
    change evalZero hq (c • ⟨u, hu⟩) = 0; rw [map_smul, hu0, smul_zero]

@[simp]
theorem mem_dirichletDomain_iff {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (u : HalfLineL2 n) :
    u ∈ dirichletDomain hq ↔ ∃ hu : u ∈ (LMaxOp hq).domain, evalZero hq ⟨u, hu⟩ = 0 := Iff.rfl

theorem dirichletDomain_le_LMaxOp_domain {n : ℕ} {q : ℝ → Mat n}
    (hq : IsLocallySummablePotential q) :
    dirichletDomain hq ≤ (LMaxOp hq).domain := fun _ hu ↦ hu.1

/-- The Dirichlet realization $L_{\mathrm{Dir}} = L_{\max}|_{\{u \mid u(0) = 0\}}$. -/
def LDirichlet {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    HalfLineL2 n →ₗ.[ℂ] HalfLineL2 n :=
  (LMaxOp hq).domRestrict (dirichletDomain hq)

theorem LDirichlet_domain {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    (LDirichlet hq).domain = dirichletDomain hq := by
  rw [LDirichlet, LinearPMap.domRestrict_domain,
    inf_eq_left.mpr (dirichletDomain_le_LMaxOp_domain hq)]

theorem LDirichlet_le_LMaxOp {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q) :
    LDirichlet hq ≤ LMaxOp hq := LinearPMap.domRestrict_le

theorem L0Op_le_LDirichlet {n : ℕ} {q : ℝ → Mat n} (hq : IsLocallySummablePotential q)
    (hherm : IsHermitianPotential q) : L0Op hq ≤ LDirichlet hq := by
  refine ⟨fun u hu ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [LDirichlet_domain]
    exact ⟨(L0Op_le_LMaxOp hq hherm).1 hu, evalZero_eq_zero_of_mem_L0Op hq hherm ⟨u, hu⟩⟩
  · rw [(LDirichlet_le_LMaxOp hq).2 (x := y)
      (y := ⟨(y : HalfLineL2 n), (LDirichlet_le_LMaxOp hq).1 y.2⟩) rfl]
    exact (L0Op_le_LMaxOp hq hherm).2 hxy

theorem halfLineL2_norm_sq_eq_integral {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    (u : (LMaxOp hq).domain) :
    Integrable (fun x ↦ ‖maxRep u x‖ ^ 2) (volume.restrict (Ioi (0 : ℝ))) ∧
      ‖(u : HalfLineL2 n)‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ‖maxRep u x‖ ^ 2 := by
  have hint0 := Complex.reCLM.integrable_comp
    (L2.integrable_inner (𝕜 := ℂ) (u : HalfLineL2 n) (u : HalfLineL2 n))
  have hae : (fun x ↦ (⟪((u : HalfLineL2 n) : ℝ → Vec n) x,
      ((u : HalfLineL2 n) : ℝ → Vec n) x⟫_ℂ).re) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x ↦ ‖maxRep u x‖ ^ 2 := by
    filter_upwards [ae_eq_maxRep u] with x hx
    rw [hx]; simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (maxRep u x)
  refine ⟨hint0.congr hae, ?_⟩
  have h0 : ‖(u : HalfLineL2 n)‖ ^ 2 = (⟪(u : HalfLineL2 n), (u : HalfLineL2 n)⟫_ℂ).re := by
    simpa only [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) (u : HalfLineL2 n)).symm
  rw [h0, L2.inner_def]
  exact (Complex.reCLM.integral_comp_comm
    (L2.integrable_inner (𝕜 := ℂ) (u : HalfLineL2 n) (u : HalfLineL2 n))).symm.trans
    (MeasureTheory.integral_congr_ae hae)

theorem intervalIntegral_norm_sq_le_halfLineL2 {n : ℕ} {q : ℝ → Mat n}
    {hq : IsLocallySummablePotential q} (u : (LMaxOp hq).domain) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, ‖maxRep u x‖ ^ 2 ≤ ‖(u : HalfLineL2 n)‖ ^ 2 := by
  have ⟨hint, hnorm⟩ := halfLineL2_norm_sq_eq_integral u
  rw [hnorm, intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ hx ↦ ha.trans_lt hx.1)

theorem integrableOn_qCLM_maxRep {n : ℕ} {q : ℝ → Mat n} {hq : IsLocallySummablePotential q}
    (u : (LMaxOp hq).domain) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun s ↦ qCLM q s (maxRep u s)) (Icc a b) volume := by
  have hqab := hq.integrableOn_Icc ha hab
  have hcy := (maxRep_continuousOn u (ha.trans hab)).mono (Icc_subset_Icc_left ha)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcy
  refine (hqab.norm.mul_const (max M 0)).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hqab.aestronglyMeasurable.prodMk (hcy.aestronglyMeasurable measurableSet_Icc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _))

end Papers.arxiv_2503_09397

