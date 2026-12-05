module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Pere, "On the compatibility
   conditions of finite deformations", arXiv:2509.10525 (v1), https://arxiv.org/abs/2509.10525.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Orthotropic
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Linearized Riemann Curvature, Double-Curl Compatibility, and Cauchy–Green Strain Recovery

Formalization of the linearization of the Christoffel–Riemann curvature compatibility condition,
its three-dimensional reformulation via the symmetric double-curl incompatibility operator, the
pullback and pushforward metric identities for the right and left Cauchy–Green deformation tensors,
and the recovery of the Green–Lagrange and Saint–Venant compatibility equations under standard Lean
axioms.

## Main declarations

- `linearizedRiemannCov`, `linearizedRiemann`: covariant and raised-index linearized
  Christoffel–Riemann curvature tensors of a metric second-derivative jet.
- `linearizedRiemannCov_antisymm_ip`, `linearizedRiemannCov_antisymm_lq`,
  `linearizedRiemannCov_self_ip`, `linearizedRiemannCov_self_lq`: skew-symmetry and diagonal
  vanishing under index exchanges `(i, p)` and `(l, q)`.
- `riemannOfJet_eq_linearizedRiemann_of_dg_zero`,
  `linearizedRiemannCov_eq_neg_half_saintVenantCompatibility`: exact agreement with
  `TauCeti.Manifold.riemannOfJet` at vanishing metric first jet and with
  `Elasticity.saintVenantCompatibility`.
- `leviCivita`, `incompatibilityCurl`, `incompatibilityCurl_eq_linearizedRiemannCov`,
  `linearizedRiemann_eq_zero_iff_incompatibilityCurl_eq_zero`: three-dimensional double-curl
  operator `∇ × T × ∇`, double-dual equivalence with `linearizedRiemannCov`, and vanishing
  equivalence with `linearizedRiemann` for invertible metrics.
- `leftCauchyGreen`, `metricPullback`, `metricPushforward`, `dotProduct_metricPullback`,
  `dotProduct_metricPushforward`, `metricPullback_one_eq_rightCauchyGreen`,
  `metricPushforward_one_eq_leftCauchyGreen_inv`: deformed and reference line-element quadratic
  forms and Euclidean specializations `Ḡ = C` and `ḡ = b⁻¹`.
- `incompatibilityCurl_greenStVenant_eq_zero`, `incompatibilityCurl_greenStVenant_decomp`,
  `incompatibilityCurl_infinitesimalStrain_eq_zero`: passage from `∇ × C × ∇ = 0` to
  `∇ × E × ∇ = 0`, nonlinear decomposition `E = A + (1/2) Hᵀ H`, and exact Saint–Venant
  compatibility `∇ × A × ∇ = 0` for arbitrary symmetric third-order displacement jets.

## Source correspondence

- `PB_Cikk_en.tex` (`arXiv:2509.10525v1`):
  - Section 3, lines 124–128, `\eqref{eq:gorb_tenzor_linearizalva}`:
    `linearizedRiemannCov`, `linearizedRiemann`, `linearizedRiemannCov_antisymm_ip`,
    `linearizedRiemannCov_antisymm_lq`, `linearizedRiemannCov_self_ip`,
    `linearizedRiemannCov_self_lq`, `riemannOfJet_eq_linearizedRiemann_of_dg_zero`,
    `linearizedRiemannCov_eq_neg_half_saintVenantCompatibility`.
  - Section 3, lines 129–136, `\eqref{eq:linearizalt_kompat_felt}`:
    `leviCivita`, `incompatibilityCurl`, `incompatibilityCurl_eq_linearizedRiemannCov`,
    `linearizedRiemann_eq_zero_iff_incompatibilityCurl_eq_zero`.
  - Section 3, lines 138–159:
    `leftCauchyGreen`, `metricPullback`, `metricPushforward`, `dotProduct_metricPullback`,
    `dotProduct_metricPushforward`, `dotProduct_metricPushforward_mulVec`,
    `metricPullback_one_eq_rightCauchyGreen`, `metricPushforward_one_eq_leftCauchyGreen_inv`.
  - Section 3, lines 160–171, and Section 1, `\eqref{eq:saint-venant}`:
    `metricCauchyStrain_metricPullback_one`, `incompatibilityCurl_greenStVenant_eq_zero`,
    `incompatibilityCurl_greenStVenant_decomp`, `incompatibilityCurl_infinitesimalStrain_eq_zero`,
    `coordPartial_warpingDisplacement`, `coordPartial2_warpingQuad_zero`,
    `incompatibilityCurl_warpingLinearStrainHessian`,
    `incompatibilityCurl_warpingQuadHessian_ne_zero`, `riemannOfJet_warpingMetric_eq_zero`.
-/

public section

namespace Papers.arxiv_2509_10525

open Matrix
open scoped Matrix

/-! ### 1. Linearized Christoffel–Riemann Curvature Tensor and Jet Bridge -/

section LinearizedRiemann

/-- Covariant linearized Christoffel–Riemann curvature tensor
`(1 / 2) * (∂_l ∂_p g_{iq} - ∂_l ∂_i g_{pq} - ∂_q ∂_p g_{li} + ∂_q ∂_i g_{lp})`,
where `ddg a b c d` denotes the second partial derivative `∂² g_{cd} / (∂x^a ∂x^b)`. -/
noncomputable def linearizedRiemannCov {ι : Type*} (ddg : ι → ι → ι → ι → ℝ)
    (q l p i : ι) : ℝ :=
  (1 / 2 : ℝ) * (ddg l p i q - ddg l i p q - ddg q p l i + ddg q i l p)

/-- Defining formula for `linearizedRiemannCov`. -/
theorem linearizedRiemannCov_def {ι : Type*} (ddg : ι → ι → ι → ι → ℝ) (q l p i : ι) :
    linearizedRiemannCov ddg q l p i =
      (1 / 2 : ℝ) * (ddg l p i q - ddg l i p q - ddg q p l i + ddg q i l p) := by
  rfl

/-- Mixed `(1, 3)` linearized Christoffel–Riemann curvature tensor
`R^m_{lpi} ≈ ∑_q R_{qlpi} g^{qm}` obtained by raising the first covariant index with `ginv`. -/
noncomputable def linearizedRiemann {ι : Type*} [Fintype ι] (ginv : Matrix ι ι ℝ)
    (ddg : ι → ι → ι → ι → ℝ) (m l p i : ι) : ℝ :=
  ∑ q : ι, linearizedRiemannCov ddg q l p i * ginv q m

/-- Defining formula for `linearizedRiemann`. -/
theorem linearizedRiemann_def {ι : Type*} [Fintype ι] (ginv : Matrix ι ι ℝ)
    (ddg : ι → ι → ι → ι → ℝ) (m l p i : ι) :
    linearizedRiemann ginv ddg m l p i =
      ∑ q : ι, linearizedRiemannCov ddg q l p i * ginv q m := by
  rfl

/-- Exchanging `i` and `p` reverses the sign of `linearizedRiemannCov`. -/
theorem linearizedRiemannCov_antisymm_ip {ι : Type*} (ddg : ι → ι → ι → ι → ℝ)
    (q l p i : ι) :
    linearizedRiemannCov ddg q l p i = -linearizedRiemannCov ddg q l i p := by
  simp only [linearizedRiemannCov_def]
  ring

/-- When the metric is symmetric (`ddg a b c d = ddg a b d c`), exchanging `l` and `q` reverses
the sign of `linearizedRiemannCov`. -/
theorem linearizedRiemannCov_antisymm_lq {ι : Type*} {ddg : ι → ι → ι → ι → ℝ}
    (hsymm : ∀ a b c d, ddg a b c d = ddg a b d c) (q l p i : ι) :
    linearizedRiemannCov ddg q l p i = -linearizedRiemannCov ddg l q p i := by
  simp only [linearizedRiemannCov_def]
  rw [hsymm q p i l, hsymm q i p l, hsymm l p q i, hsymm l i q p]
  ring

/-- `linearizedRiemannCov` vanishes identically whenever `i = p`. -/
@[simp, grind =]
theorem linearizedRiemannCov_self_ip {ι : Type*} (ddg : ι → ι → ι → ι → ℝ) (q l p : ι) :
    linearizedRiemannCov ddg q l p p = 0 := by
  simp only [linearizedRiemannCov_def]
  ring

/-- For a symmetric metric (`ddg a b c d = ddg a b d c`), `linearizedRiemannCov` vanishes
identically whenever `l = q`. -/
theorem linearizedRiemannCov_self_lq {ι : Type*} {ddg : ι → ι → ι → ι → ℝ}
    (hsymm : ∀ a b c d, ddg a b c d = ddg a b d c) (q p i : ι) :
    linearizedRiemannCov ddg q q p i = 0 := by
  simp only [linearizedRiemannCov_def]
  rw [hsymm q p i q, hsymm q i p q]
  ring

/-- Exchanging `i` and `p` reverses the sign of the raised-index `linearizedRiemann`. -/
theorem linearizedRiemann_antisymm_ip {ι : Type*} [Fintype ι] (ginv : Matrix ι ι ℝ)
    (ddg : ι → ι → ι → ι → ℝ) (m l p i : ι) :
    linearizedRiemann ginv ddg m l p i = -linearizedRiemann ginv ddg m l i p := by
  simp only [linearizedRiemann_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [linearizedRiemannCov_antisymm_ip ddg q l p i, neg_mul]

/-- The raised-index `linearizedRiemann` vanishes identically when `i = p`. -/
@[simp, grind =]
theorem linearizedRiemann_self_ip {ι : Type*} [Fintype ι] (ginv : Matrix ι ι ℝ)
    (ddg : ι → ι → ι → ι → ℝ) (m l p : ι) :
    linearizedRiemann ginv ddg m l p p = 0 := by
  simp [linearizedRiemann_def]

/-- When the metric first derivatives vanish (`dg = 0`), `TauCeti.Manifold.christoffelOfJet`
vanishes identically. -/
@[simp]
theorem christoffelOfJet_zero_dg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι ℝ) (i j k : ι) :
    TauCeti.Manifold.christoffelOfJet g 0 i j k = 0 := by
  simp [TauCeti.Manifold.christoffelOfJet_def]

/-- When `dg = 0`, `TauCeti.Manifold.christoffelDerivOfJet` reduces to the pure second-jet
contraction against `g⁻¹`. -/
theorem christoffelDerivOfJet_zero_dg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι ℝ) (ddg : ι → ι → ι → ι → ℝ) (m i j k : ι) :
    TauCeti.Manifold.christoffelDerivOfJet g 0 ddg m i j k =
      ∑ q : ι, g⁻¹ k q * ((1 / 2 : ℝ) * (ddg m i j q + ddg m j i q - ddg m q i j)) := by
  simp [TauCeti.Manifold.christoffelDerivOfJet_def, one_div]

/-- Exact linearization identity: when the metric `g` is symmetric, its first-derivative jet
vanishes (`dg = 0`), and mixed partial derivatives commute, `TauCeti.Manifold.riemannOfJet`
coincides with `linearizedRiemann g⁻¹ ddg`. -/
theorem riemannOfJet_eq_linearizedRiemann_of_dg_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : Matrix ι ι ℝ} {ddg : ι → ι → ι → ι → ℝ} (hg : g.IsSymm)
    (hcomm : ∀ a b c d, ddg a b c d = ddg b a c d)
    (hsymm : ∀ a b c d, ddg a b c d = ddg a b d c) (m l p i : ι) :
    TauCeti.Manifold.riemannOfJet g 0 ddg p i l m = linearizedRiemann g⁻¹ ddg m l p i := by
  have hginv : g⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hg.eq]
  rw [TauCeti.Manifold.riemannOfJet_def]
  simp only [christoffelOfJet_zero_dg, mul_zero, sub_self, Finset.sum_const_zero, add_zero,
    christoffelDerivOfJet_zero_dg, linearizedRiemann_def, linearizedRiemannCov_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hginv_mq : g⁻¹ m q = g⁻¹ q m := by
    simpa only [transpose_apply] using congrFun (congrFun hginv.symm m) q
  rw [hginv_mq, hcomm p i l q, hcomm p l i q, hcomm i l p q, hcomm p q i l, hcomm i q p l,
    hsymm q p i l, hsymm q i p l]
  ring

/-- Direct algebraic relation between `linearizedRiemannCov` and
`Elasticity.saintVenantCompatibility` for symmetric second-derivative metric arrays. -/
theorem linearizedRiemannCov_eq_neg_half_saintVenantCompatibility {ι : Type*}
    {ddg : ι → ι → ι → ι → ℝ} (hcomm : ∀ a b c d, ddg a b c d = ddg b a c d)
    (hsymm : ∀ a b c d, ddg a b c d = ddg a b d c) (q l p i : ι) :
    linearizedRiemannCov ddg q l p i =
      -(1 / 2 : ℝ) * Elasticity.saintVenantCompatibility ddg i l q p := by
  rw [linearizedRiemannCov_def, Elasticity.saintVenantCompatibility_def]
  rw [hcomm i l q p, hsymm l i q p, hsymm q p i l, hcomm i q l p]
  ring

/-- Transposed-pair form relating `linearizedRiemannCov` to `Elasticity.saintVenantCompatibility`
when the strain indices precede the differentiation indices. -/
theorem linearizedRiemannCov_eq_saintVenantCompatibility_swap {ι : Type*}
    {ddg : ι → ι → ι → ι → ℝ} (hcomm : ∀ a b c d, ddg a b c d = ddg b a c d)
    (hsymm : ∀ a b c d, ddg a b c d = ddg a b d c) (q l p i : ι) :
    linearizedRiemannCov ddg q l p i =
      (1 / 2 : ℝ) *
        Elasticity.saintVenantCompatibility (fun a b c d ↦ ddg c d a b) q i p l := by
  rw [linearizedRiemannCov_def, Elasticity.saintVenantCompatibility_def]
  rw [hcomm p l q i, hsymm l p q i, hsymm q i p l, hcomm i l q p, hsymm l i q p, hsymm q p i l]
  ring

/-- For an invertible metric matrix `g` (`IsUnit g.det`), all raised-index components
`linearizedRiemann g⁻¹ ddg m l p i` vanish if and only if all covariant components
`linearizedRiemannCov ddg q l p i` vanish. -/
theorem linearizedRiemann_eq_zero_iff_linearizedRiemannCov_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g : Matrix ι ι ℝ} (hg : IsUnit g.det) (ddg : ι → ι → ι → ι → ℝ) :
    (∀ m l p i, linearizedRiemann g⁻¹ ddg m l p i = 0) ↔
      (∀ q l p i, linearizedRiemannCov ddg q l p i = 0) := by
  refine ⟨fun h r l p i ↦ ?_, fun h m l p i ↦ ?_⟩
  · have hzero : ∑ m : ι, linearizedRiemann g⁻¹ ddg m l p i * g m r = 0 := by
      simp [h]
    have hmul : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hg
    have hcontract :
        (∑ m : ι, linearizedRiemann g⁻¹ ddg m l p i * g m r) =
          linearizedRiemannCov ddg r l p i := by
      calc ∑ m : ι, linearizedRiemann g⁻¹ ddg m l p i * g m r
          = ∑ m : ι, ∑ q : ι, linearizedRiemannCov ddg q l p i * (g⁻¹ q m * g m r) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [linearizedRiemann_def, Finset.sum_mul]
            exact Finset.sum_congr rfl fun q _ ↦ mul_assoc _ _ _
        _ = ∑ q : ι, linearizedRiemannCov ddg q l p i * ∑ m : ι, g⁻¹ q m * g m r := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ q : ι, linearizedRiemannCov ddg q l p i * (1 : Matrix ι ι ℝ) q r := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            have hqr : (g⁻¹ * g) q r = (1 : Matrix ι ι ℝ) q r := by rw [hmul]
            rw [← hqr, Matrix.mul_apply]
        _ = linearizedRiemannCov ddg r l p i := by
            simp [Matrix.one_apply]
    exact hcontract.symm.trans hzero
  · simp [linearizedRiemann_def, h]

end LinearizedRiemann

/-! ### 2. Three-Dimensional Levi-Civita Symbol and Double-Curl Incompatibility Operator -/

section IncompatibilityCurl

/-- Three-dimensional Levi-Civita alternating permutation symbol `ε_{abc}` on `Fin 3`, taking
value `1` on even permutations `(0,1,2), (1,2,0), (2,0,1)`, `-1` on odd permutations
`(0,2,1), (2,1,0), (1,0,2)`, and `0` when any two indices coincide. -/
def leviCivita (a b c : Fin 3) : ℝ :=
  match a.val, b.val, c.val with
  | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
  | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
  | _, _, _ => 0

/-- Defining formula for `leviCivita`. -/
theorem leviCivita_def (a b c : Fin 3) :
    leviCivita a b c =
      match a.val, b.val, c.val with
      | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
      | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
      | _, _, _ => 0 := by
  rfl

@[simp, grind =] theorem leviCivita_012 : leviCivita 0 1 2 = 1 := by rfl
@[simp, grind =] theorem leviCivita_120 : leviCivita 1 2 0 = 1 := by rfl
@[simp, grind =] theorem leviCivita_201 : leviCivita 2 0 1 = 1 := by rfl
@[simp, grind =] theorem leviCivita_021 : leviCivita 0 2 1 = -1 := by rfl
@[simp, grind =] theorem leviCivita_210 : leviCivita 2 1 0 = -1 := by rfl
@[simp, grind =] theorem leviCivita_102 : leviCivita 1 0 2 = -1 := by rfl

@[simp, grind =]
theorem leviCivita_self_left (a c : Fin 3) : leviCivita a a c = 0 := by
  fin_cases a <;> fin_cases c <;> rfl

@[simp, grind =]
theorem leviCivita_self_right (a b : Fin 3) : leviCivita a b b = 0 := by
  fin_cases a <;> fin_cases b <;> rfl

@[simp, grind =]
theorem leviCivita_self_outer (a b : Fin 3) : leviCivita a b a = 0 := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Swapping the last two indices negates `leviCivita`. -/
theorem leviCivita_swap_right (a b c : Fin 3) : leviCivita a c b = -leviCivita a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivita_def]

/-- First cyclic successor `a ↦ (a + 1) mod 3` on `Fin 3`, mapping `0 ↦ 1, 1 ↦ 2, 2 ↦ 0`. -/
def cyclicFirst : Fin 3 → Fin 3 := ![1, 2, 0]

/-- Defining formula for `cyclicFirst`. -/
theorem cyclicFirst_def : cyclicFirst = ![1, 2, 0] := by rfl

/-- Second cyclic successor `a ↦ (a + 2) mod 3` on `Fin 3`, mapping `0 ↦ 2, 1 ↦ 0, 2 ↦ 1`. -/
def cyclicSecond : Fin 3 → Fin 3 := ![2, 0, 1]

/-- Defining formula for `cyclicSecond`. -/
theorem cyclicSecond_def : cyclicSecond = ![2, 0, 1] := by rfl

@[simp] theorem cyclicFirst_zero : cyclicFirst 0 = 1 := by rfl
@[simp] theorem cyclicFirst_one : cyclicFirst 1 = 2 := by rfl
@[simp] theorem cyclicFirst_two : cyclicFirst 2 = 0 := by rfl
@[simp] theorem cyclicSecond_zero : cyclicSecond 0 = 2 := by rfl
@[simp] theorem cyclicSecond_one : cyclicSecond 1 = 0 := by rfl
@[simp] theorem cyclicSecond_two : cyclicSecond 2 = 1 := by rfl

private theorem sum_leviCivita_mul (a : Fin 3) (F : Fin 3 → Fin 3 → ℝ) :
    (∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c * F b c) =
      F (cyclicFirst a) (cyclicSecond a) - F (cyclicSecond a) (cyclicFirst a) := by
  fin_cases a <;>
    simp [Fin.sum_univ_three, leviCivita_def, cyclicFirst_def, cyclicSecond_def] <;>
    ring

private theorem antisymm3_eq_sum_leviCivita {F : Fin 3 → Fin 3 → ℝ}
    (hF : ∀ x y, F x y = -F y x) (q l : Fin 3) :
    F q l = ∑ a : Fin 3, leviCivita a l q * F (cyclicSecond a) (cyclicFirst a) := by
  have hdiag (x : Fin 3) : F x x = 0 := by linarith [hF x x]
  fin_cases q <;> fin_cases l <;>
    simp [Fin.sum_univ_three, leviCivita_def, cyclicFirst_def, cyclicSecond_def, hdiag,
      hF 0 1, hF 1 2, hF 2 0]

/-- Three-dimensional double-curl incompatibility operator `∇ × T × ∇` acting on a tensor
second-derivative array `ddT b e c f = ∂_b ∂_e T_{cf}`, with `(a, d)` entry
`∑_{b,c,e,f} ε_{abc} ε_{def} ∂_b ∂_e T_{cf}`. -/
noncomputable def incompatibilityCurl
    (ddT : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a d ↦
    ∑ b : Fin 3, ∑ c : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3,
      leviCivita a b c * leviCivita d e f * ddT b e c f

/-- Defining formula for `incompatibilityCurl`. -/
theorem incompatibilityCurl_def (ddT : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    incompatibilityCurl ddT =
      Matrix.of fun a d ↦
        ∑ b : Fin 3, ∑ c : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3,
          leviCivita a b c * leviCivita d e f * ddT b e c f := by
  rfl

@[simp, grind =]
theorem incompatibilityCurl_apply (ddT : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (a d : Fin 3) :
    incompatibilityCurl ddT a d =
      ∑ b : Fin 3, ∑ c : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3,
        leviCivita a b c * leviCivita d e f * ddT b e c f := by
  rfl

/-- Explicit 4-term expansion of each entry of `incompatibilityCurl` via cyclic index pairs. -/
theorem incompatibilityCurl_apply_eq_alternating
    (ddT : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (a d : Fin 3) :
    incompatibilityCurl ddT a d =
      ddT (cyclicFirst a) (cyclicFirst d) (cyclicSecond a) (cyclicSecond d) -
        ddT (cyclicFirst a) (cyclicSecond d) (cyclicSecond a) (cyclicFirst d) -
        ddT (cyclicSecond a) (cyclicFirst d) (cyclicFirst a) (cyclicSecond d) +
        ddT (cyclicSecond a) (cyclicSecond d) (cyclicFirst a) (cyclicFirst d) := by
  have hinner (b c : Fin 3) :
      (∑ e : Fin 3, ∑ f : Fin 3, leviCivita a b c * leviCivita d e f * ddT b e c f) =
        leviCivita a b c *
          (ddT b (cyclicFirst d) c (cyclicSecond d) -
            ddT b (cyclicSecond d) c (cyclicFirst d)) := by
    calc (∑ e : Fin 3, ∑ f : Fin 3, leviCivita a b c * leviCivita d e f * ddT b e c f)
        = leviCivita a b c *
            ∑ e : Fin 3, ∑ f : Fin 3, leviCivita d e f * ddT b e c f := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ ↦ mul_assoc _ _ _
      _ = leviCivita a b c *
            (ddT b (cyclicFirst d) c (cyclicSecond d) -
              ddT b (cyclicSecond d) c (cyclicFirst d)) := by
          rw [sum_leviCivita_mul d (fun e f ↦ ddT b e c f)]
  rw [incompatibilityCurl_apply]
  simp only [hinner]
  rw [sum_leviCivita_mul a]
  ring

/-- `incompatibilityCurl` vanishes on zero second-derivative jets (such as any constant tensor,
including the identity metric `I`). -/
@[simp, grind =]
theorem incompatibilityCurl_zero :
    incompatibilityCurl (0 : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  ext a d
  simp

/-- Additivity of `incompatibilityCurl`. -/
theorem incompatibilityCurl_add (ddT₁ ddT₂ : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    incompatibilityCurl (ddT₁ + ddT₂) =
      incompatibilityCurl ddT₁ + incompatibilityCurl ddT₂ := by
  ext a d
  simp only [incompatibilityCurl_apply_eq_alternating, Pi.add_apply, Matrix.add_apply]
  ring

/-- Subtraction linearity of `incompatibilityCurl`. -/
theorem incompatibilityCurl_sub (ddT₁ ddT₂ : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    incompatibilityCurl (ddT₁ - ddT₂) =
      incompatibilityCurl ddT₁ - incompatibilityCurl ddT₂ := by
  ext a d
  simp only [incompatibilityCurl_apply_eq_alternating, Pi.sub_apply, Matrix.sub_apply]
  ring

/-- Scalar-multiplication linearity of `incompatibilityCurl`. -/
theorem incompatibilityCurl_smul (c : ℝ) (ddT : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    incompatibilityCurl (c • ddT) = c • incompatibilityCurl ddT := by
  ext a d
  simp only [incompatibilityCurl_apply_eq_alternating, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Pointwise scalar-multiplication linearity `incompatibilityCurl (fun b e ↦ c • ddT b e) =
c • incompatibilityCurl ddT`. -/
theorem incompatibilityCurl_smul_fun (c : ℝ)
    (ddT : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    incompatibilityCurl (fun b e ↦ c • ddT b e) = c • incompatibilityCurl ddT :=
  incompatibilityCurl_smul c ddT

/-- When `ddT` is symmetric in both its differentiation indices and its tensor indices, the
matrix `incompatibilityCurl ddT` is symmetric. -/
theorem isSymm_incompatibilityCurl {ddT : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hcomm : ∀ b e c f, ddT b e c f = ddT e b c f)
    (hsymm : ∀ b e c f, ddT b e c f = ddT b e f c) :
    (incompatibilityCurl ddT).IsSymm := by
  ext a d
  simp only [transpose_apply, incompatibilityCurl_apply_eq_alternating]
  rw [hcomm (cyclicFirst d) (cyclicFirst a), hsymm (cyclicFirst a) (cyclicFirst d),
    hcomm (cyclicFirst d) (cyclicSecond a), hsymm (cyclicSecond a) (cyclicFirst d),
    hcomm (cyclicSecond d) (cyclicFirst a), hsymm (cyclicFirst a) (cyclicSecond d),
    hcomm (cyclicSecond d) (cyclicSecond a), hsymm (cyclicSecond a) (cyclicSecond d)]
  ring

/-- Three-dimensional double-dual identity: for any symmetric metric second-derivative array `ddg`,
every `(a, d)` entry of `incompatibilityCurl ddg` equals `-2` times the covariant linearized
Riemann component `linearizedRiemannCov ddg (cyclicSecond a) (cyclicFirst a)
(cyclicSecond d) (cyclicFirst d)`. -/
theorem incompatibilityCurl_eq_linearizedRiemannCov
    {ddg : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : ∀ b e c f, ddg b e c f = ddg b e f c) (a d : Fin 3) :
    incompatibilityCurl ddg a d =
      -2 * linearizedRiemannCov ddg
        (cyclicSecond a) (cyclicFirst a) (cyclicSecond d) (cyclicFirst d) := by
  have h0 := incompatibilityCurl_apply_eq_alternating ddg a d
  have hdef := linearizedRiemannCov_def ddg
    (cyclicSecond a) (cyclicFirst a) (cyclicSecond d) (cyclicFirst d)
  have h1 := hsymm (cyclicFirst a) (cyclicFirst d) (cyclicSecond a) (cyclicSecond d)
  have h2 := hsymm (cyclicFirst a) (cyclicSecond d) (cyclicSecond a) (cyclicFirst d)
  linarith

/-- Explicit `(0, 0)` component identity `(∇ × g × ∇)_{00} = -2 R_{2121}^{lin}`. -/
theorem incompatibilityCurl_00_eq_linearizedRiemannCov
    {ddg : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : ∀ b e c f, ddg b e c f = ddg b e f c) :
    incompatibilityCurl ddg 0 0 = -2 * linearizedRiemannCov ddg 2 1 2 1 :=
  incompatibilityCurl_eq_linearizedRiemannCov hsymm 0 0

/-- Inverse three-dimensional double-dual identity reconstructing every component of
`linearizedRiemannCov ddg` from `incompatibilityCurl ddg`. -/
theorem linearizedRiemannCov_eq_sum_incompatibilityCurl
    {ddg : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : ∀ b e c f, ddg b e c f = ddg b e f c) (q l p i : Fin 3) :
    linearizedRiemannCov ddg q l p i =
      -(1 / 2 : ℝ) * ∑ a : Fin 3, ∑ d : Fin 3,
        leviCivita a l q * leviCivita d i p * incompatibilityCurl ddg a d := by
  have h1 :
      linearizedRiemannCov ddg q l p i =
        ∑ a : Fin 3, leviCivita a l q *
          linearizedRiemannCov ddg (cyclicSecond a) (cyclicFirst a) p i :=
    antisymm3_eq_sum_leviCivita (fun x y ↦ linearizedRiemannCov_antisymm_lq hsymm x y p i) q l
  have h2 (a : Fin 3) :
      linearizedRiemannCov ddg (cyclicSecond a) (cyclicFirst a) p i =
        ∑ d : Fin 3, leviCivita d i p *
          linearizedRiemannCov ddg
            (cyclicSecond a) (cyclicFirst a) (cyclicSecond d) (cyclicFirst d) :=
    antisymm3_eq_sum_leviCivita
      (fun x y ↦ linearizedRiemannCov_antisymm_ip ddg (cyclicSecond a) (cyclicFirst a) x y) p i
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [h2 a, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [incompatibilityCurl_eq_linearizedRiemannCov hsymm a d]
  ring

/-- In three dimensions, for a symmetric metric second-derivative jet `ddg`, all components of
`linearizedRiemannCov ddg` vanish if and only if `incompatibilityCurl ddg = 0`. -/
theorem linearizedRiemannCov_eq_zero_iff_incompatibilityCurl_eq_zero
    {ddg : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : ∀ b e c f, ddg b e c f = ddg b e f c) :
    (∀ q l p i, linearizedRiemannCov ddg q l p i = 0) ↔ incompatibilityCurl ddg = 0 := by
  refine ⟨fun h ↦ ?_, fun h q l p i ↦ ?_⟩
  · ext a d
    rw [Matrix.zero_apply, incompatibilityCurl_eq_linearizedRiemannCov hsymm a d, h, mul_zero]
  · rw [linearizedRiemannCov_eq_sum_incompatibilityCurl hsymm q l p i, h]
    simp

/-- Main three-dimensional linearized compatibility equivalence: for an invertible metric matrix
`g` (`IsUnit g.det`) and symmetric metric second-derivative jet `ddg`, the raised-index linearized
Riemann curvature `linearizedRiemann g⁻¹ ddg` vanishes identically if and only if the double-curl
`incompatibilityCurl ddg` (`∇ × g × ∇`) vanishes. -/
theorem linearizedRiemann_eq_zero_iff_incompatibilityCurl_eq_zero
    {g : Matrix (Fin 3) (Fin 3) ℝ} {ddg : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsUnit g.det) (hsymm : ∀ b e c f, ddg b e c f = ddg b e f c) :
    (∀ m l p i, linearizedRiemann g⁻¹ ddg m l p i = 0) ↔ incompatibilityCurl ddg = 0 :=
  (linearizedRiemann_eq_zero_iff_linearizedRiemannCov_eq_zero hg ddg).trans
    (linearizedRiemannCov_eq_zero_iff_incompatibilityCurl_eq_zero hsymm)

end IncompatibilityCurl

/-! ### 3. Metric Pullbacks, Pushforwards, and Right/Left Cauchy–Green Tensors -/

section CauchyGreenMetrics

/-- Left Cauchy–Green (Finger) deformation tensor `b = F * Fᵀ` associated with a deformation
gradient matrix `F : Matrix m n ℝ`. -/
def leftCauchyGreen {m n : Type*} [Fintype n] (F : Matrix m n ℝ) : Matrix m m ℝ :=
  F * Fᵀ

/-- Defining formula for `leftCauchyGreen`. -/
theorem leftCauchyGreen_def {m n : Type*} [Fintype n] (F : Matrix m n ℝ) :
    leftCauchyGreen F = F * Fᵀ := by
  rfl

@[simp, grind =]
theorem leftCauchyGreen_apply {m n : Type*} [Fintype n] (F : Matrix m n ℝ) (i j : m) :
    leftCauchyGreen F i j = ∑ k : n, F i k * F j k := by
  simp [leftCauchyGreen_def, Matrix.mul_apply]

@[simp, grind =]
theorem leftCauchyGreen_zero {m n : Type*} [Fintype n] :
    leftCauchyGreen (0 : Matrix m n ℝ) = 0 := by
  simp [leftCauchyGreen_def]

@[simp, grind =]
theorem leftCauchyGreen_one {n : Type*} [Fintype n] [DecidableEq n] :
    leftCauchyGreen (1 : Matrix n n ℝ) = 1 := by
  simp [leftCauchyGreen_def]

/-- The left Cauchy–Green tensor `F * Fᵀ` is symmetric. -/
theorem isSymm_leftCauchyGreen {m n : Type*} [Fintype n] (F : Matrix m n ℝ) :
    (leftCauchyGreen F).IsSymm := by
  rw [Matrix.IsSymm, leftCauchyGreen_def, transpose_mul, transpose_transpose]

/-- Duality between `leftCauchyGreen` and `Matrix.rightCauchyGreen` under matrix transposition. -/
theorem leftCauchyGreen_transpose {m n : Type*} [Fintype m] (F : Matrix m n ℝ) :
    leftCauchyGreen Fᵀ = Matrix.rightCauchyGreen F := by
  rw [leftCauchyGreen_def, transpose_transpose, Matrix.rightCauchyGreen_def]

/-- Pullback metric tensor `Ḡ = Fᵀ * g * F` on the initial configuration induced by a spatial
metric `g` on the current configuration and deformation gradient `F`. -/
def metricPullback {m n : Type*} [Fintype m] (F : Matrix m n ℝ) (g : Matrix m m ℝ) :
    Matrix n n ℝ :=
  Fᵀ * g * F

/-- Defining formula for `metricPullback`. -/
theorem metricPullback_def {m n : Type*} [Fintype m] (F : Matrix m n ℝ) (g : Matrix m m ℝ) :
    metricPullback F g = Fᵀ * g * F := by
  rfl

@[simp, grind =]
theorem metricPullback_apply {m n : Type*} [Fintype m] (F : Matrix m n ℝ)
    (g : Matrix m m ℝ) (i j : n) :
    metricPullback F g i j = ∑ a : m, ∑ b : m, F a i * g a b * F b j := by
  simp only [metricPullback_def, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Symmetry of `metricPullback F g` when `g` is symmetric. -/
theorem isSymm_metricPullback {m n : Type*} [Fintype m] (F : Matrix m n ℝ)
    {g : Matrix m m ℝ} (hg : g.IsSymm) :
    (metricPullback F g).IsSymm := by
  rw [Matrix.IsSymm, metricPullback_def, transpose_mul, transpose_mul, transpose_transpose,
    hg.eq, Matrix.mul_assoc]

/-- Pushforward metric tensor `ḡ = F⁻ᵀ * G * F⁻¹` on the current configuration induced by a
reference metric `G` on the initial configuration and square deformation gradient `F`. -/
noncomputable def metricPushforward {n : Type*} [Fintype n] [DecidableEq n]
    (F G : Matrix n n ℝ) : Matrix n n ℝ :=
  (F⁻¹)ᵀ * G * F⁻¹

/-- Defining formula for `metricPushforward`. -/
theorem metricPushforward_def {n : Type*} [Fintype n] [DecidableEq n]
    (F G : Matrix n n ℝ) :
    metricPushforward F G = (F⁻¹)ᵀ * G * F⁻¹ := by
  rfl

/-- `metricPushforward F G` coincides with `metricPullback F⁻¹ G`. -/
theorem metricPushforward_eq_metricPullback_inv {n : Type*} [Fintype n] [DecidableEq n]
    (F G : Matrix n n ℝ) :
    metricPushforward F G = metricPullback F⁻¹ G := by
  rfl

/-- Symmetry of `metricPushforward F G` when `G` is symmetric. -/
theorem isSymm_metricPushforward {n : Type*} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℝ) {G : Matrix n n ℝ} (hG : G.IsSymm) :
    (metricPushforward F G).IsSymm :=
  isSymm_metricPullback F⁻¹ hG

/-- Deformed squared line-element identity `dl² = (F dR) · g (F dR) = dR · (Fᵀ g F) dR`. -/
theorem dotProduct_metricPullback {m n : Type*} [Fintype m] [Fintype n]
    (F : Matrix m n ℝ) (g : Matrix m m ℝ) (dR : n → ℝ) :
    (F.mulVec dR) ⬝ᵥ (g.mulVec (F.mulVec dR)) =
      dR ⬝ᵥ ((metricPullback F g).mulVec dR) := by
  rw [metricPullback_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec dR Fᵀ, Matrix.vecMul_transpose]

/-- Undeformed squared line-element identity `(F⁻¹ dr) · G (F⁻¹ dr) = dr · (F⁻ᵀ G F⁻¹) dr`
expressed in terms of the current-configuration line element `dr`. -/
theorem dotProduct_metricPushforward {n : Type*} [Fintype n] [DecidableEq n]
    (F G : Matrix n n ℝ) (dr : n → ℝ) :
    (F⁻¹.mulVec dr) ⬝ᵥ (G.mulVec (F⁻¹.mulVec dr)) =
      dr ⬝ᵥ ((metricPushforward F G).mulVec dr) :=
  dotProduct_metricPullback F⁻¹ G dr

/-- Full reference-to-current line-element invariance `dL² = dR · G dR = dr · ḡ dr` under
`dr = F dR` for an invertible deformation gradient `F` (`IsUnit F.det`). -/
theorem dotProduct_metricPushforward_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : IsUnit F.det) (G : Matrix n n ℝ) (dR : n → ℝ) :
    dR ⬝ᵥ (G.mulVec dR) =
      (F.mulVec dR) ⬝ᵥ ((metricPushforward F G).mulVec (F.mulVec dR)) := by
  have hinv : F⁻¹.mulVec (F.mulVec dR) = dR := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul F hF, Matrix.one_mulVec]
  rw [← dotProduct_metricPushforward F G (F.mulVec dR), hinv]

/-- In orthonormal Cartesian coordinates on the current configuration (`g = 1`), the pullback
metric `metricPullback F 1` equals the right Cauchy–Green deformation tensor `C = Fᵀ * F`. -/
@[simp]
theorem metricPullback_one_eq_rightCauchyGreen {m n : Type*} [Fintype m] [DecidableEq m]
    (F : Matrix m n ℝ) :
    metricPullback F 1 = Matrix.rightCauchyGreen F := by
  rw [metricPullback_def, Matrix.mul_one, Matrix.rightCauchyGreen_def]

/-- In orthonormal Cartesian coordinates on the initial configuration (`G = 1`), for an invertible
deformation gradient `F` (`IsUnit F.det`), the pushforward metric `metricPushforward F 1` equals
the inverse `(leftCauchyGreen F)⁻¹` of the left Cauchy–Green deformation tensor `b = F * Fᵀ`. -/
theorem metricPushforward_one_eq_leftCauchyGreen_inv {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : IsUnit F.det) :
    metricPushforward F 1 = (leftCauchyGreen F)⁻¹ := by
  rw [metricPushforward_def, Matrix.mul_one, leftCauchyGreen_def]
  have hFt : IsUnit Fᵀ.det := by simpa only [det_transpose] using hF
  have hright : (F * Fᵀ) * ((F⁻¹)ᵀ * F⁻¹) = 1 := by
    rw [Matrix.transpose_nonsing_inv, Matrix.mul_assoc, ← Matrix.mul_assoc Fᵀ Fᵀ⁻¹ F⁻¹,
      Matrix.mul_nonsing_inv Fᵀ hFt, Matrix.one_mul, Matrix.mul_nonsing_inv F hF]
  exact (Matrix.inv_eq_right_inv hright).symm

/-- Comparing the pullback metric `metricPullback F 1` against the Euclidean reference metric `1`
via `Elasticity.metricCauchyStrain` yields `Matrix.greenStVenant F`. -/
theorem metricCauchyStrain_metricPullback_one {n : Type*} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℝ) :
    Elasticity.metricCauchyStrain (metricPullback F 1) 1 = Matrix.greenStVenant F := by
  rw [metricPullback_one_eq_rightCauchyGreen,
    Elasticity.metricCauchyStrain_rightCauchyGreen_eq_greenStVenant]

end CauchyGreenMetrics

/-! ### 4. Green–Lagrange and Saint–Venant Compatibility Recovery -/

section SaintVenantRecovery

/-- Replacing the deformed metric `C` by `E = (1/2)(C - I)` (`Elasticity.metricCauchyStrain C 1`)
whose constant part `I` has zero second derivatives scales `incompatibilityCurl` by `1 / 2`. -/
theorem incompatibilityCurl_metricCauchyStrain_const
    (ddC : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    incompatibilityCurl (fun b e ↦ Elasticity.metricCauchyStrain (ddC b e) 0) =
      (1 / 2 : ℝ) • incompatibilityCurl ddC := by
  have hfun : (fun b e ↦ Elasticity.metricCauchyStrain (ddC b e) 0) =
      fun b e ↦ (1 / 2 : ℝ) • ddC b e := by
    funext b e
    simp [Elasticity.metricCauchyStrain_def]
  rw [hfun, incompatibilityCurl_smul_fun]

/-- Vanishing of the right Cauchy–Green double-curl `∇ × C × ∇ = 0` implies vanishing of the
Green–Lagrange strain double-curl `∇ × E × ∇ = 0`, where `∂² E = (1/2) ∂² C`. -/
theorem incompatibilityCurl_greenStVenant_eq_zero
    {ddC : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ} (hC : incompatibilityCurl ddC = 0) :
    incompatibilityCurl (fun b e ↦ (1 / 2 : ℝ) • ddC b e) = 0 := by
  rw [incompatibilityCurl_smul_fun, hC, smul_zero]

/-- Equivalence between `∇ × C × ∇ = 0` and `∇ × E × ∇ = 0` for `∂² E = (1/2) ∂² C`. -/
theorem incompatibilityCurl_greenStVenant_eq_zero_iff
    (ddC : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    incompatibilityCurl (fun b e ↦ (1 / 2 : ℝ) • ddC b e) = 0 ↔
      incompatibilityCurl ddC = 0 := by
  rw [incompatibilityCurl_smul_fun, smul_eq_zero]
  simp

/-- Exact finite-to-infinitesimal strain decomposition
`Matrix.greenStVenant (1 + H) = Matrix.infinitesimalStrain H + (1 / 2) • (Hᵀ * H)` from
`Matrix.greenStVenant_sub_infinitesimalStrain`. -/
theorem greenStVenant_eq_infinitesimalStrain_add_quad {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) :
    Matrix.greenStVenant (1 + H) =
      Matrix.infinitesimalStrain H + (1 / 2 : ℝ) • (Hᵀ * H) :=
  eq_add_of_sub_eq' (Matrix.greenStVenant_sub_infinitesimalStrain H)

/-- Decomposition of `∇ × E × ∇` induced by `E = A + (1/2) Hᵀ H`: if the second-derivative array
`ddE` decomposes as `ddE b e = ddA b e + (1/2) • ddQuad b e`, then `incompatibilityCurl ddE`
splits into `incompatibilityCurl ddA + (1/2) • incompatibilityCurl ddQuad`. -/
theorem incompatibilityCurl_greenStVenant_decomp
    {ddE ddA ddQuad : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hE : ∀ b e, ddE b e = ddA b e + (1 / 2 : ℝ) • ddQuad b e) :
    incompatibilityCurl ddE =
      incompatibilityCurl ddA + (1 / 2 : ℝ) • incompatibilityCurl ddQuad := by
  have hfun : ddE = ddA + (1 / 2 : ℝ) • ddQuad := by
    funext b e
    exact hE b e
  rw [hfun, incompatibilityCurl_add, incompatibilityCurl_smul]

/-- Recovery of the linear Saint–Venant compatibility equation `∇ × A × ∇ = 0`: for any
third-derivative displacement array `dddu : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ` (`dddu b e j i =
∂_b ∂_e ∂_j u_i`) symmetric in its three spatial differentiation indices `(b, e, j)`, the
infinitesimal strain second-derivative array `ddA b e = Matrix.infinitesimalStrain (∂_b ∂_e H)`
satisfies `incompatibilityCurl ddA = 0` identically, routed directly through
`Elasticity.saintVenantCompatibility_eq_zero_of_symm_hessian` and `linearizedRiemannCov`. -/
theorem incompatibilityCurl_infinitesimalStrain_eq_zero
    (dddu : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (h12 : ∀ a b c i, dddu a b c i = dddu b a c i)
    (h23 : ∀ a b c i, dddu a b c i = dddu a c b i) :
    incompatibilityCurl
        (fun b e ↦ Matrix.infinitesimalStrain (Matrix.of fun i j ↦ dddu b e j i)) = 0 := by
  let ddA : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun b e ↦ Matrix.infinitesimalStrain (Matrix.of fun i j ↦ dddu b e j i)
  have hsymm : ∀ b e c f, ddA b e c f = ddA b e f c := by
    intro b e c f
    simp only [ddA, Matrix.infinitesimalStrain_apply, Matrix.of_apply]
    ring
  have hcomm : ∀ b e c f, ddA b e c f = ddA e b c f := by
    intro b e c f
    simp only [ddA, Matrix.infinitesimalStrain_apply, Matrix.of_apply, h12 b e f c, h12 b e c f]
  refine (linearizedRiemannCov_eq_zero_iff_incompatibilityCurl_eq_zero hsymm).mp ?_
  intro q l p i
  rw [linearizedRiemannCov_eq_saintVenantCompatibility_swap hcomm hsymm q l p i]
  let u3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b c d ↦ dddu c d b a
  have hu23 : ∀ a b c d, u3 a b c d = u3 a c b d := by
    intro a b c d
    dsimp only [u3]
    rw [h23 c d b a, h12 c b d a, h23 b c d a]
  have hu34 : ∀ a b c d, u3 a b c d = u3 a b d c := by
    intro a b c d
    exact h12 c d b a
  have hfun : (fun a b c d ↦ ddA c d a b) = fun a b c d ↦ (u3 a b c d + u3 b a c d) / 2 := by
    funext a b c d
    simp only [ddA, u3, Matrix.infinitesimalStrain_apply, Matrix.of_apply]
    ring
  rw [hfun, Elasticity.saintVenantCompatibility_eq_zero_of_symm_hessian u3 hu23 hu34 q i p l,
    mul_zero]

end SaintVenantRecovery


end Papers.arxiv_2509_10525

