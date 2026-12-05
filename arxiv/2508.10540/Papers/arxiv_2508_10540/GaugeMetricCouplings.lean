module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Barros e Sá, "Improper currents in
   theories with local invariance", arXiv:2508.10540 (v1), https://arxiv.org/abs/2508.10540.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.VariationalCalculus
public import Papers.arxiv_2508_10540.VariationalJet
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Section 4 (Part I): Split Gauge/Matter Theories and Covariant Pairing Identities

Formalizes the gauge+matter Lagrangian split (`\eqref{204}`–`\eqref{214}`), non-abelian gauge
covariant derivatives and integration-by-parts pairing (`\eqref{224}`, `\eqref{labu}`), and
metric diffeomorphism variations with Levi-Civita covariant divergence
(`\eqref{labu0}`–`\eqref{241}`)
from Section 4 of Nuno Barros e Sá, *"Improper currents in theories with local invariance"*
(`arXiv:2508.10540v1`), under standard Lean axioms.

## Main Definitions and Theorems

* `splitJetRestrict`, `splitLagrangian`, `eulerLagrangeExpr_splitLagrangian_matter`,
  `eulerLagrangeExpr_splitLagrangian_gauge`: split Lagrangian `L = L_g(A) + L_m(A, φ_m)`.
* `lieStructureConstants`, `lieStructureConstants_skew_right`, `gaugeCovariantDeriv`,
  `gaugeCovariantDiv`, `gaugeCovariantDiv_eq_adjoint_of_skew`,
  `gauge_pairing_eq_div_sub_covariantDiv`: non-abelian gauge covariant pairing identity.
* `metricComp`, `diffeoMetricVariation`, `neg_diffeoMetricVariation_eq_christoffel`,
  `diffeoMetricVariation_eq_neg_lieDeriv`, `metricCovariantCurrent`,
  `tensorDensityCovariantDiv`, `metric_pairing_eq_div_sub_covariantDiv`: Levi-Civita metric
  diffeomorphism pairing identity.

Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open MeasureTheory Topology Filter
open scoped ContDiff

private theorem spacetimeDiv_pairing {D A : ℕ}
    (J : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ) {x : EuclideanSpace ℝ (Fin D)}
    (hJ : ∀ a μ, DifferentiableAt ℝ (J a μ) x) (hε : ∀ a, DifferentiableAt ℝ (ε a) x) :
    spacetimeDiv (fun μ y ↦ ∑ a : Fin A, J a μ y * ε a y) x =
      ∑ a : Fin A, spacetimeDiv (J a) x * ε a x +
        ∑ a : Fin A, ∑ μ : Fin D, J a μ x * partialDeriv μ (ε a) x := by
  simp only [spacetimeDiv_apply]
  have hμ : ∀ μ : Fin D, partialDeriv μ (fun y ↦ ∑ a : Fin A, J a μ y * ε a y) x =
      ∑ a : Fin A, (partialDeriv μ (J a μ) x * ε a x + J a μ x * partialDeriv μ (ε a) x) :=
    fun μ ↦ by
      rw [partialDeriv_sum μ Finset.univ fun a _ ↦ (hJ a μ).fun_mul (hε a)]
      exact Finset.sum_congr rfl fun a _ ↦ partialDeriv_mul μ (hJ a μ) (hε a)
  simp_rw [hμ, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]; congr 1; exact Finset.sum_comm

/-! ### 1. Split Gauge + Matter Lagrangian and Equations of Motion -/

/-- Restricts an order-`n` jet fiber of `M + N_m` fields to the first `M` gauge/metric fields. -/
def splitJetRestrict {D M N_m n : ℕ} (j : JetFiber D (M + N_m) n) : JetFiber D M n :=
  fun I k μ ↦ j (Fin.castAdd N_m I) k μ

/-- Pointwise evaluation equation for `splitJetRestrict`. -/
@[simp]
theorem splitJetRestrict_apply {D M N_m n : ℕ} (j : JetFiber D (M + N_m) n)
    (I : Fin M) (k : Fin (n + 1)) (μ : Fin k → Fin D) :
    splitJetRestrict j I k μ = j (Fin.castAdd N_m I) k μ := rfl

/-- `splitJetRestrict` as a continuous linear map between finite-dimensional jet fibers. -/
noncomputable def splitJetRestrictCLM (D M N_m n : ℕ) :
    JetFiber D (M + N_m) n →L[ℝ] JetFiber D M n where
  toFun := splitJetRestrict
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun I ↦ continuous_pi fun k ↦ continuous_pi fun μ ↦
    (continuous_apply μ).comp ((continuous_apply k).comp (continuous_apply (Fin.castAdd N_m I)))

/-- `splitJetRestrictCLM` coincides pointwise with `splitJetRestrict`. -/
@[simp]
theorem splitJetRestrictCLM_apply (D M N_m n : ℕ) (j : JetFiber D (M + N_m) n) :
    splitJetRestrictCLM D M N_m n j = splitJetRestrict j := rfl

/-- Split Lagrangian `L = L_g(A) + L_m(A, φ_m)` (Eq. 204). -/
def splitLagrangian {D M N_m n : ℕ}
    (L_g : JetFiber D M n → ℝ) (L_m : JetFiber D (M + N_m) n → ℝ)
    (j : JetFiber D (M + N_m) n) : ℝ :=
  L_g (splitJetRestrict j) + L_m j

/-- Pointwise evaluation equation for `splitLagrangian`. -/
@[simp]
theorem splitLagrangian_apply {D M N_m n : ℕ}
    (L_g : JetFiber D M n → ℝ) (L_m : JetFiber D (M + N_m) n → ℝ)
    (j : JetFiber D (M + N_m) n) :
    splitLagrangian L_g L_m j = L_g (splitJetRestrict j) + L_m j := rfl

/-- Restricting the jet prolongation of `Fin.append A φ` gives the jet prolongation of `A`. -/
@[simp]
theorem splitJetRestrict_jetProlongation {D M N_m n : ℕ}
    (A : Fin M → EuclideanSpace ℝ (Fin D) → ℝ)
    (φ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    splitJetRestrict (jetProlongation (n := n) (Fin.append A φ) x) =
      jetProlongation (n := n) A x := by
  ext I k μ; simp [splitJetRestrict_apply, jetProlongation_apply, Fin.append_left]

private theorem splitJetRestrict_jetUnit_natAdd {D M N_m n : ℕ}
    (I : Fin N_m) (k : Fin (n + 1)) (α : Fin k → Fin D) :
    splitJetRestrict (jetUnit (D := D) (N := M + N_m) (n := n) (Fin.natAdd M I) k α) = 0 := by
  ext I' k' μ'
  have hne : Fin.castAdd N_m I' ≠ Fin.natAdd M I := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  rw [splitJetRestrict_apply, jetUnit_apply_of_ne_field hne]; rfl

private theorem splitJetRestrict_jetUnit_castAdd {D M N_m n : ℕ}
    (I : Fin M) (k : Fin (n + 1)) (α : Fin k → Fin D) :
    splitJetRestrict (jetUnit (D := D) (N := M + N_m) (n := n) (Fin.castAdd N_m I) k α) =
      jetUnit (D := D) (N := M) (n := n) I k α := by
  ext I' k' μ'
  have hinj : (Fin.castAdd N_m I' = Fin.castAdd N_m I) ↔ I' = I :=
    ⟨fun h ↦ Fin.ext (by have hv := congrArg Fin.val h; simpa using hv), fun h ↦ by subst h; rfl⟩
  rw [splitJetRestrict_apply, jetUnit_apply, jetUnit_apply, if_congr hinj rfl rfl]

private theorem fderiv_splitLagrangian_apply {D M N_m n : ℕ}
    {L_g : JetFiber D M n → ℝ} {L_m : JetFiber D (M + N_m) n → ℝ}
    (hLg : ContDiff ℝ ∞ L_g) (hLm : ContDiff ℝ ∞ L_m)
    (j v : JetFiber D (M + N_m) n) :
    fderiv ℝ (splitLagrangian L_g L_m) j v =
      fderiv ℝ L_g (splitJetRestrict j) (splitJetRestrict v) + fderiv ℝ L_m j v := by
  have hsplit : HasFDerivAt (splitLagrangian L_g L_m)
      (((fderiv ℝ L_g (splitJetRestrict j)).comp (splitJetRestrictCLM D M N_m n)) +
        fderiv ℝ L_m j) j :=
    ((hLg.differentiable (by simp) _).hasFDerivAt.comp j
      (splitJetRestrictCLM D M N_m n).hasFDerivAt).add
      (hLm.differentiable (by simp) j).hasFDerivAt
  rw [hsplit.fderiv]; rfl

/-- The matter Euler–Lagrange equations for the split Lagrangian `L_g + L_m` depend solely on
`L_m` (Eq. 208). -/
theorem eulerLagrangeExpr_splitLagrangian_matter {D M N_m n : ℕ}
    {L_g : JetFiber D M n → ℝ} {L_m : JetFiber D (M + N_m) n → ℝ}
    (hLg : ContDiff ℝ ∞ L_g) (hLm : ContDiff ℝ ∞ L_m)
    (A : Fin M → EuclideanSpace ℝ (Fin D) → ℝ)
    (φ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ)
    (I : Fin N_m) (x : EuclideanSpace ℝ (Fin D)) :
    eulerLagrangeExpr (splitLagrangian L_g L_m) (Fin.append A φ) (Fin.natAdd M I) x =
      eulerLagrangeExpr L_m (Fin.append A φ) (Fin.natAdd M I) x := by
  simp only [eulerLagrangeExpr_apply]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (Finset.sum_congr rfl fun μ _ ↦ ?_)
  rw [show (fun y ↦ lagrangianJetPartial (splitLagrangian L_g L_m) (Fin.natAdd M I) k μ
        (jetProlongation (Fin.append A φ) y)) =
      fun y ↦ lagrangianJetPartial L_m (Fin.natAdd M I) k μ
        (jetProlongation (Fin.append A φ) y) from funext fun y ↦ by
    simp only [lagrangianJetPartial_apply, symmetrizeTensor_apply]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [fderiv_splitLagrangian_apply hLg hLm, splitJetRestrict_jetUnit_natAdd, map_zero, zero_add]]

/-- The gauge-field Euler–Lagrange expressions for `L = L_g + L_m` equal the sum of the
`L_g` and `L_m` functional derivatives (`main.tex:210-214`). -/
theorem eulerLagrangeExpr_splitLagrangian_gauge {D M N_m n : ℕ}
    {L_g : JetFiber D M n → ℝ} {L_m : JetFiber D (M + N_m) n → ℝ}
    (hLg : ContDiff ℝ ∞ L_g) (hLm : ContDiff ℝ ∞ L_m)
    {A : Fin M → EuclideanSpace ℝ (Fin D) → ℝ}
    {φ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    (hA : ∀ a, ContDiff ℝ ∞ (A a)) (hφ : ∀ J, ContDiff ℝ ∞ (φ J))
    (I : Fin M) (x : EuclideanSpace ℝ (Fin D)) :
    eulerLagrangeExpr (splitLagrangian L_g L_m) (Fin.append A φ) (Fin.castAdd N_m I) x =
      eulerLagrangeExpr L_g A I x +
        eulerLagrangeExpr L_m (Fin.append A φ) (Fin.castAdd N_m I) x := by
  have hAφ : ∀ K, ContDiff ℝ ∞ (Fin.append A φ K) := Fin.addCases
    (fun a ↦ by simpa [Fin.append_left] using hA a)
    (fun b ↦ by simpa [Fin.append_right] using hφ b)
  simp only [eulerLagrangeExpr_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_add]; congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [show (fun y ↦ lagrangianJetPartial (splitLagrangian L_g L_m) (Fin.castAdd N_m I) k μ
        (jetProlongation (Fin.append A φ) y)) =
      fun y ↦ lagrangianJetPartial L_g I k μ (jetProlongation A y) +
        lagrangianJetPartial L_m (Fin.castAdd N_m I) k μ
          (jetProlongation (Fin.append A φ) y) from funext fun y ↦ by
    simp only [lagrangianJetPartial_apply, ← symmetrizeTensor_add]
    congr 1; ext α
    rw [fderiv_splitLagrangian_apply hLg hLm, splitJetRestrict_jetProlongation,
      splitJetRestrict_jetUnit_castAdd],
    iteratedPartial_add μ (contDiff_top_lagrangianJetPartial_comp hLg hA I k μ)
      (contDiff_top_lagrangianJetPartial_comp hLm hAφ (Fin.castAdd N_m I) k μ) x]

/-! ### 2. Non-Abelian Gauge Covariant Derivative and Pairing Identity -/

/-- Structure constants `C^a_{bc}` of a finite-dimensional real Lie algebra `𝔤` with respect to
a basis `b : Module.Basis (Fin A) ℝ 𝔤`, defined by `⁅b b_idx, b c⁆ = ∑ a, C a b_idx c • b a`. -/
noncomputable def lieStructureConstants {A : ℕ} (𝔤 : Type*)
    [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis (Fin A) ℝ 𝔤) (a b_idx c : Fin A) : ℝ :=
  b.repr ⁅b b_idx, b c⁆ a

/-- Pointwise evaluation equation for `lieStructureConstants`. -/
theorem lieStructureConstants_apply {A : ℕ} (𝔤 : Type*)
    [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis (Fin A) ℝ 𝔤) (a b_idx c : Fin A) :
    lieStructureConstants 𝔤 b a b_idx c = b.repr ⁅b b_idx, b c⁆ a := rfl

/-- Structure constants induced by a Lie-algebra basis are antisymmetric in their last two
indices (`C a b c = -C a c b`). -/
theorem lieStructureConstants_skew_right {A : ℕ} (𝔤 : Type*)
    [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis (Fin A) ℝ 𝔤) (a b_idx c : Fin A) :
    lieStructureConstants 𝔤 b a b_idx c = -lieStructureConstants 𝔤 b a c b_idx := by
  rw [lieStructureConstants_apply, lieStructureConstants_apply,
    ← lie_skew (b b_idx) (b c), map_neg, Finsupp.coe_neg, Pi.neg_apply]

/-- Gauge covariant derivative `D_μ ε^a = ∂_μ ε^a + g ∑_{b,c} C^{abc} A_μ^b ε^c` (Eq. 224). -/
noncomputable def gaugeCovariantDeriv {D A : ℕ} (g_coup : ℝ)
    (C : Fin A → Fin A → Fin A → ℝ) (A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ : Fin D) (a : Fin A) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  partialDeriv μ (ε a) x + g_coup * ∑ b : Fin A, ∑ c : Fin A, C a b c * A_field b μ x * ε c x

/-- Pointwise evaluation equation for `gaugeCovariantDeriv`. -/
theorem gaugeCovariantDeriv_apply {D A : ℕ} (g_coup : ℝ)
    (C : Fin A → Fin A → Fin A → ℝ) (A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ : Fin D) (a : Fin A) (x : EuclideanSpace ℝ (Fin D)) :
    gaugeCovariantDeriv g_coup C A_field ε μ a x =
      partialDeriv μ (ε a) x +
        g_coup * ∑ b : Fin A, ∑ c : Fin A, C a b c * A_field b μ x * ε c x := rfl

/-- Coadjoint gauge covariant divergence
`D^*_μ \mathcal{J}_a^μ = ∂_μ \mathcal{J}_a^μ - g ∑_{μ,b,c} C^{cba} A_μ^b \mathcal{J}_c^μ`
dual to `gaugeCovariantDeriv`. -/
noncomputable def gaugeCovariantDiv {D A : ℕ} (g_coup : ℝ)
    (C : Fin A → Fin A → Fin A → ℝ) (A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (Jcov : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (a : Fin A) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  spacetimeDiv (Jcov a) x -
    g_coup * ∑ μ : Fin D, ∑ b : Fin A, ∑ c : Fin A, C c b a * A_field b μ x * Jcov c μ x

/-- Pointwise evaluation equation for `gaugeCovariantDiv`. -/
theorem gaugeCovariantDiv_apply {D A : ℕ} (g_coup : ℝ)
    (C : Fin A → Fin A → Fin A → ℝ) (A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (Jcov : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (a : Fin A) (x : EuclideanSpace ℝ (Fin D)) :
    gaugeCovariantDiv g_coup C A_field Jcov a x =
      spacetimeDiv (Jcov a) x -
        g_coup * ∑ μ : Fin D, ∑ b : Fin A, ∑ c : Fin A, C c b a * A_field b μ x * Jcov c μ x :=
  rfl

/-- When the structure constants are `(1,3)`-antisymmetric (`C c b a = -C a b c`, as in a
compact semisimple Lie algebra with an invariant orthonormal basis), `gaugeCovariantDiv` agrees
with the adjoint-form divergence
`∂_μ \mathcal{J}_a^μ + g ∑_{μ,b,c} C^{abc} A_μ^b \mathcal{J}_c^μ`. -/
theorem gaugeCovariantDiv_eq_adjoint_of_skew {D A : ℕ} (g_coup : ℝ)
    (C : Fin A → Fin A → Fin A → ℝ) (hskew : ∀ a b c : Fin A, C c b a = -C a b c)
    (A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (Jcov : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (a : Fin A) (x : EuclideanSpace ℝ (Fin D)) :
    gaugeCovariantDiv g_coup C A_field Jcov a x =
      spacetimeDiv (Jcov a) x +
        g_coup * ∑ μ : Fin D, ∑ b : Fin A, ∑ c : Fin A, C a b c * A_field b μ x * Jcov c μ x := by
  rw [gaugeCovariantDiv_apply, show (∑ μ : Fin D, ∑ b : Fin A, ∑ c : Fin A,
      C c b a * A_field b μ x * Jcov c μ x) =
      -(∑ μ : Fin D, ∑ b : Fin A, ∑ c : Fin A, C a b c * A_field b μ x * Jcov c μ x) from by
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ by rw [hskew]; ring, mul_neg, sub_neg_eq_add]

/-- Non-abelian gauge pairing integration-by-parts identity (Eq. 228, `\eqref{labu}`):
`∑_{a,μ} \mathcal{J}_a^μ D_μ ε^a =
  ∂_μ (\sum_a \mathcal{J}_a^μ ε^a) - ∑_a (D_μ \mathcal{J}_a^μ) ε^a`. -/
theorem gauge_pairing_eq_div_sub_covariantDiv {D A : ℕ} (g_coup : ℝ)
    (C : Fin A → Fin A → Fin A → ℝ) (A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (Jcov : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ) {x : EuclideanSpace ℝ (Fin D)}
    (hJ : ∀ a μ, DifferentiableAt ℝ (Jcov a μ) x) (hε : ∀ a, DifferentiableAt ℝ (ε a) x) :
    ∑ a : Fin A, ∑ μ : Fin D, Jcov a μ x * gaugeCovariantDeriv g_coup C A_field ε μ a x =
      spacetimeDiv (fun μ y ↦ ∑ a : Fin A, Jcov a μ y * ε a y) x -
        ∑ a : Fin A, gaugeCovariantDiv g_coup C A_field Jcov a x * ε a x := by
  rw [spacetimeDiv_pairing Jcov ε hJ hε]
  have hswap : (∑ a : Fin A, ∑ μ : Fin D, Jcov a μ x *
        (g_coup * ∑ b : Fin A, ∑ c : Fin A, C a b c * A_field b μ x * ε c x)) =
      ∑ c : Fin A, (g_coup * ∑ μ : Fin D, ∑ b : Fin A, ∑ a : Fin A,
        C a b c * A_field b μ x * Jcov a μ x) * ε c x := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    have h1 : ∀ μ : Fin D, (∑ a : Fin A, ∑ b : Fin A, ∑ c : Fin A,
          Jcov a μ x * (g_coup * (C a b c * A_field b μ x * ε c x))) =
        ∑ c : Fin A, ∑ b : Fin A, ∑ a : Fin A,
          g_coup * (C a b c * A_field b μ x * Jcov a μ x) * ε c x := fun μ ↦ by
      rw [Finset.sum_comm]
      rw [show (∑ b : Fin A, ∑ a : Fin A, ∑ c : Fin A,
          Jcov a μ x * (g_coup * (C a b c * A_field b μ x * ε c x))) =
        ∑ b : Fin A, ∑ c : Fin A, ∑ a : Fin A,
          g_coup * (C a b c * A_field b μ x * Jcov a μ x) * ε c x from
        Finset.sum_congr rfl fun b _ ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring]
      exact Finset.sum_comm
    simp_rw [h1]; exact Finset.sum_comm
  simp_rw [gaugeCovariantDeriv_apply, gaugeCovariantDiv_apply, mul_add, Finset.sum_add_distrib,
    sub_mul, Finset.sum_sub_distrib, hswap]
  ring

/-! ### 3. Diffeomorphism Metric Variation and Levi-Civita Covariant Divergence -/

/-- Coordinate metric components `g_{μν}(x) = g(x)(e_μ, e_ν)` of a bilinear metric field on
`EuclideanSpace ℝ (Fin D)`. -/
noncomputable def metricComp {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  g x (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1)

/-- Pointwise evaluation equation for `metricComp`. -/
@[simp]
theorem metricComp_apply {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    metricComp g μ ν x = g x (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1) := rfl

/-- Symmetry of coordinate metric components for a symmetric bilinear metric field. -/
theorem metricComp_symm {D : ℕ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hsymm : (g x).toBilinForm.IsSymm) (μ ν : Fin D) :
    metricComp g μ ν x = metricComp g ν μ x :=
  ContinuousLinearMap.isSymm_toBilinForm_iff.mp hsymm _ _

/-- Coordinate partial derivatives of `metricComp g μ ν` coincide with directional derivatives
of the bilinear metric field `g`. -/
theorem partialDeriv_metricComp {D : ℕ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hg : DifferentiableAt ℝ g x) (χ μ ν : Fin D) :
    partialDeriv χ (metricComp g μ ν) x = fderiv ℝ g x (EuclideanSpace.single χ 1)
      (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1) := by
  rw [partialDeriv_apply]
  exact TauCeti.fderiv_clm_apply_const_apply₂ hg
    (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1) (EuclideanSpace.single χ 1)

/-- Smoothness of coordinate metric components for a `C^∞` metric field `g`. -/
theorem contDiff_top_metricComp {D : ℕ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ}
    (hg : ContDiff ℝ ∞ g) (μ ν : Fin D) : ContDiff ℝ ∞ (metricComp g μ ν) :=
  (hg.clm_apply contDiff_const).clm_apply contDiff_const

/-- Diffeomorphism variation `δg_{μν} = -(∇_μ ε_ν + ∇_ν ε_μ)` of the metric tensor expressed via
`TauCeti.Manifold.christoffelFirstKind` (Eq. 233, `\eqref{labu0}`). -/
noncomputable def diffeoMetricVariation {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (ε : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -(∑ χ : Fin D, (TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single χ 1)
        (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1) +
       TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single χ 1)
        (EuclideanSpace.single ν 1) (EuclideanSpace.single μ 1)) * ε χ x +
    ∑ χ : Fin D, metricComp g χ μ x * partialDeriv ν (ε χ) x +
    ∑ χ : Fin D, metricComp g χ ν x * partialDeriv μ (ε χ) x)

/-- Pointwise evaluation equation for `diffeoMetricVariation` (Eq. 233). -/
theorem neg_diffeoMetricVariation_eq_christoffel {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (ε : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    -diffeoMetricVariation g ε μ ν x =
      ∑ χ : Fin D, (TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single χ 1)
          (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1) +
         TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single χ 1)
          (EuclideanSpace.single ν 1) (EuclideanSpace.single μ 1)) * ε χ x +
        ∑ χ : Fin D, metricComp g χ μ x * partialDeriv ν (ε χ) x +
        ∑ χ : Fin D, metricComp g χ ν x * partialDeriv μ (ε χ) x := by
  simp [diffeoMetricVariation]

/-- Compatibility with the Lie derivative: for any smooth symmetric metric `g`,
`δg_{μν} = -(ε^χ ∂_χ g_{μν} + g_{χμ} ∂_ν ε^χ + g_{χν} ∂_μ ε^χ)`. -/
theorem diffeoMetricVariation_eq_neg_lieDeriv {D : ℕ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ}
    (ε : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) {x : EuclideanSpace ℝ (Fin D)}
    (hg : DifferentiableAt ℝ g x) (hsymm : ∀ᶠ y in 𝓝 x, (g y).toBilinForm.IsSymm)
    (μ ν : Fin D) :
    diffeoMetricVariation g ε μ ν x =
      -(∑ χ : Fin D, partialDeriv χ (metricComp g μ ν) x * ε χ x +
        ∑ χ : Fin D, metricComp g χ μ x * partialDeriv ν (ε χ) x +
        ∑ χ : Fin D, metricComp g χ ν x * partialDeriv μ (ε χ) x) := by
  simp only [diffeoMetricVariation]; congr 1; congr 2
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [TauCeti.Manifold.christoffelFirstKind_add_christoffelFirstKind hsymm
    (EuclideanSpace.single χ 1) (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1),
    partialDeriv_metricComp hg χ μ ν]

/-- Symmetry of `diffeoMetricVariation g ε μ ν x` in `(μ, ν)`. -/
theorem diffeoMetricVariation_symm {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (ε : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    diffeoMetricVariation g ε μ ν x = diffeoMetricVariation g ε ν μ x := by
  simp only [diffeoMetricVariation]
  have h1 : (∑ χ : Fin D, (TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single χ 1)
          (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1) +
         TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single χ 1)
          (EuclideanSpace.single ν 1) (EuclideanSpace.single μ 1)) * ε χ x) =
      ∑ χ : Fin D, (TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single χ 1)
          (EuclideanSpace.single ν 1) (EuclideanSpace.single μ 1) +
         TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single χ 1)
          (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1)) * ε χ x :=
    Finset.sum_congr rfl fun χ _ ↦ by ring
  rw [h1]; ring

/-- Metric covariantly conserved current
`\mathcal{J}_χ^μ = -2 ∑_ν E_g^{μν} g_{νχ}` (Eq. 241). -/
noncomputable def metricCovariantCurrent {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (E_g : Fin D → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (χ μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -2 * ∑ ν : Fin D, E_g μ ν x * metricComp g ν χ x

/-- Pointwise evaluation equation for `metricCovariantCurrent`. -/
theorem metricCovariantCurrent_apply {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (E_g : Fin D → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (χ μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    metricCovariantCurrent g E_g χ μ x = -2 * ∑ ν : Fin D, E_g μ ν x * metricComp g ν χ x := rfl

/-- Smoothness of `metricCovariantCurrent` for smooth `g` and `E_g`. -/
theorem contDiff_top_metricCovariantCurrent {D : ℕ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ}
    {E_g : Fin D → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hE : ∀ μ ν, ContDiff ℝ ∞ (E_g μ ν)) (χ μ : Fin D) :
    ContDiff ℝ ∞ (metricCovariantCurrent g E_g χ μ) :=
  contDiff_const.mul <| ContDiff.sum fun ν _ ↦ (hE μ ν).mul (contDiff_top_metricComp hg ν χ)

/-- Levi-Civita covariant divergence of a `(1,1)` tensor density of weight `+1`,
`∇_μ \mathcal{J}_χ^μ = ∂_μ \mathcal{J}_χ^μ - ∑_{μ,ρ} Γ^ρ_{μχ} \mathcal{J}_ρ^μ`,
using `TauCeti.Manifold.christoffelSecondKind`. -/
noncomputable def tensorDensityCovariantDiv {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (Jcov : Fin D → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (χ : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  spacetimeDiv (Jcov χ) x -
    ∑ μ : Fin D, ∑ ρ : Fin D, (TauCeti.Manifold.christoffelSecondKind g x
      (EuclideanSpace.single μ 1) (EuclideanSpace.single χ 1) ρ) * Jcov ρ μ x

/-- Pointwise evaluation equation for `tensorDensityCovariantDiv`. -/
theorem tensorDensityCovariantDiv_apply {D : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (Jcov : Fin D → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (χ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    tensorDensityCovariantDiv g Jcov χ x = spacetimeDiv (Jcov χ) x -
      ∑ μ : Fin D, ∑ ρ : Fin D, (TauCeti.Manifold.christoffelSecondKind g x
        (EuclideanSpace.single μ 1) (EuclideanSpace.single χ 1) ρ) * Jcov ρ μ x := rfl

private theorem sum_euclideanSpace_coord_smul_single {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) :
    ∑ ρ : Fin D, v ρ • EuclideanSpace.single ρ (1 : ℝ) = v := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

/-- Metric diffeomorphism pairing integration-by-parts identity (Eq. 237):
for any differentiable symmetric nondegenerate metric `g` and symmetric `E_g^{μν}`,
`∑_{μ,ν} E_g^{μν} δg_{μν} = ∂_μ (\sum_χ \mathcal{J}_χ^μ ε^χ) - ∑_χ (∇_μ \mathcal{J}_χ^μ) ε^χ`. -/
theorem metric_pairing_eq_div_sub_covariantDiv {D : ℕ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ}
    (E_g : Fin D → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (ε : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) {x : EuclideanSpace ℝ (Fin D)}
    (hg : DifferentiableAt ℝ g x) (hsymm : ∀ᶠ y in 𝓝 x, (g y).toBilinForm.IsSymm)
    (hnd : (g x).toBilinForm.Nondegenerate) (hEsymm : ∀ μ ν, E_g μ ν x = E_g ν μ x)
    (hJdiff : ∀ χ μ, DifferentiableAt ℝ (metricCovariantCurrent g E_g χ μ) x)
    (hε : ∀ χ, DifferentiableAt ℝ (ε χ) x) :
    ∑ μ : Fin D, ∑ ν : Fin D, E_g μ ν x * diffeoMetricVariation g ε μ ν x =
      spacetimeDiv (fun μ y ↦ ∑ χ : Fin D, metricCovariantCurrent g E_g χ μ y * ε χ y) x -
        ∑ χ : Fin D, tensorDensityCovariantDiv g (metricCovariantCurrent g E_g) χ x * ε χ x := by
  have hgsymm_x : (g x).toBilinForm.IsSymm := hsymm.self_of_nhds
  have hderiv_pair :
      ∑ χ : Fin D, ∑ μ : Fin D, metricCovariantCurrent g E_g χ μ x * partialDeriv μ (ε χ) x =
        -(∑ μ : Fin D, ∑ ν : Fin D, E_g μ ν x *
            ∑ χ : Fin D, metricComp g χ μ x * partialDeriv ν (ε χ) x +
          ∑ μ : Fin D, ∑ ν : Fin D, E_g μ ν x *
            ∑ χ : Fin D, metricComp g χ ν x * partialDeriv μ (ε χ) x) := by
    have ht1 : (∑ μ : Fin D, ∑ ν : Fin D, E_g μ ν x *
          ∑ χ : Fin D, metricComp g χ μ x * partialDeriv ν (ε χ) x) =
        ∑ χ : Fin D, ∑ ν : Fin D,
          (∑ μ : Fin D, E_g ν μ x * metricComp g μ χ x) * partialDeriv ν (ε χ) x := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      have hs : ∀ ν : Fin D, (∑ μ : Fin D, ∑ χ : Fin D,
            E_g μ ν x * (metricComp g χ μ x * partialDeriv ν (ε χ) x)) =
          ∑ χ : Fin D, ∑ μ : Fin D, E_g ν μ x * metricComp g μ χ x * partialDeriv ν (ε χ) x :=
        fun ν ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun μ _ ↦ by
            rw [hEsymm μ ν, metricComp_symm hgsymm_x χ μ]; ring
      simp_rw [hs]; exact Finset.sum_comm
    have ht2 : (∑ μ : Fin D, ∑ ν : Fin D, E_g μ ν x *
          ∑ χ : Fin D, metricComp g χ ν x * partialDeriv μ (ε χ) x) =
        ∑ χ : Fin D, ∑ μ : Fin D,
          (∑ ν : Fin D, E_g μ ν x * metricComp g ν χ x) * partialDeriv μ (ε χ) x := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      have hs : ∀ μ : Fin D, (∑ ν : Fin D, ∑ χ : Fin D,
            E_g μ ν x * (metricComp g χ ν x * partialDeriv μ (ε χ) x)) =
          ∑ χ : Fin D, ∑ ν : Fin D, E_g μ ν x * metricComp g ν χ x * partialDeriv μ (ε χ) x :=
        fun μ ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by
            rw [metricComp_symm hgsymm_x χ ν]; ring
      simp_rw [hs]; exact Finset.sum_comm
    rw [ht1, ht2, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [metricCovariantCurrent_apply]; ring
  have hchrist_pair : ∀ χ : Fin D,
      (∑ μ : Fin D, ∑ ρ : Fin D, (TauCeti.Manifold.christoffelSecondKind g x
          (EuclideanSpace.single μ 1) (EuclideanSpace.single χ 1) ρ) *
        metricCovariantCurrent g E_g ρ μ x) =
      -(∑ μ : Fin D, ∑ ν : Fin D, E_g μ ν x * partialDeriv χ (metricComp g μ ν) x) := fun χ ↦ by
    have hcontr : ∀ μ ν : Fin D,
        (∑ ρ : Fin D, (TauCeti.Manifold.christoffelSecondKind g x
            (EuclideanSpace.single μ 1) (EuclideanSpace.single χ 1) ρ) * metricComp g ν ρ x) =
          TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single μ 1)
            (EuclideanSpace.single χ 1) (EuclideanSpace.single ν 1) := fun μ ν ↦ by
      let v := TauCeti.Manifold.christoffelSecondKind g x
        (EuclideanSpace.single μ 1) (EuclideanSpace.single χ 1)
      calc
        ∑ ρ : Fin D, v ρ * metricComp g ν ρ x =
            ∑ ρ : Fin D, v ρ * (g x (EuclideanSpace.single ρ 1) (EuclideanSpace.single ν 1)) :=
          Finset.sum_congr rfl fun ρ _ ↦ by rw [metricComp_symm hgsymm_x ν ρ, metricComp_apply]
        _ = g x (∑ ρ : Fin D, v ρ • EuclideanSpace.single ρ (1 : ℝ))
              (EuclideanSpace.single ν 1) := by
          simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul,
            Pi.smul_apply, smul_eq_mul]
        _ = g x v (EuclideanSpace.single ν 1) := by rw [sum_euclideanSpace_coord_smul_single]
        _ = _ := TauCeti.Manifold.apply_christoffelSecondKind hnd _ _ _
    have hstep1 : (∑ μ : Fin D, ∑ ρ : Fin D, (TauCeti.Manifold.christoffelSecondKind g x
            (EuclideanSpace.single μ 1) (EuclideanSpace.single χ 1) ρ) *
          metricCovariantCurrent g E_g ρ μ x) =
        ∑ μ : Fin D, ∑ ν : Fin D, (-2 : ℝ) * E_g μ ν x *
          TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single μ 1)
            (EuclideanSpace.single χ 1) (EuclideanSpace.single ν 1) := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      simp only [metricCovariantCurrent_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ν _ ↦ by rw [← hcontr μ ν, Finset.mul_sum]; congr 1; ext; ring
    have hswap : (∑ μ : Fin D, ∑ ν : Fin D, E_g μ ν x * fderiv ℝ g x (EuclideanSpace.single ν 1)
          (EuclideanSpace.single μ 1) (EuclideanSpace.single χ 1)) =
        ∑ μ : Fin D, ∑ ν : Fin D, E_g μ ν x * fderiv ℝ g x (EuclideanSpace.single μ 1)
          (EuclideanSpace.single χ 1) (EuclideanSpace.single ν 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [hEsymm ν μ, TauCeti.fderiv_apply_apply_comm
        (hsymm.mono fun _ h a b ↦ ContinuousLinearMap.isSymm_toBilinForm_iff.mp h a b)]
    rw [hstep1, show (∑ μ : Fin D, ∑ ν : Fin D, (-2 : ℝ) * E_g μ ν x *
          TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single μ 1)
            (EuclideanSpace.single χ 1) (EuclideanSpace.single ν 1)) =
        ∑ μ : Fin D, ∑ ν : Fin D, E_g μ ν x * (fderiv ℝ g x (EuclideanSpace.single ν 1)
            (EuclideanSpace.single μ 1) (EuclideanSpace.single χ 1) -
          fderiv ℝ g x (EuclideanSpace.single μ 1) (EuclideanSpace.single χ 1)
            (EuclideanSpace.single ν 1) -
          fderiv ℝ g x (EuclideanSpace.single χ 1) (EuclideanSpace.single μ 1)
            (EuclideanSpace.single ν 1)) from
      Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by
        rw [TauCeti.Manifold.christoffelFirstKind_apply]; ring]
    simp only [mul_sub, Finset.sum_sub_distrib, partialDeriv_metricComp hg, hswap, sub_self,
      zero_sub]
  have hlie1 : (∑ μ : Fin D, ∑ ν : Fin D, E_g μ ν x *
        ∑ χ : Fin D, partialDeriv χ (metricComp g μ ν) x * ε χ x) =
      ∑ χ : Fin D, (∑ μ : Fin D, ∑ ν : Fin D,
        E_g μ ν x * partialDeriv χ (metricComp g μ ν) x) * ε χ x := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [show (∑ μ : Fin D, ∑ ν : Fin D, ∑ χ : Fin D,
          E_g μ ν x * (partialDeriv χ (metricComp g μ ν) x * ε χ x)) =
        ∑ μ : Fin D, ∑ χ : Fin D, ∑ ν : Fin D,
          E_g μ ν x * partialDeriv χ (metricComp g μ ν) x * ε χ x from
      Finset.sum_congr rfl fun μ _ ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring]
    exact Finset.sum_comm
  rw [spacetimeDiv_pairing (metricCovariantCurrent g E_g) ε hJdiff hε]
  simp_rw [tensorDensityCovariantDiv_apply, sub_mul, Finset.sum_sub_distrib, hchrist_pair,
    diffeoMetricVariation_eq_neg_lieDeriv ε hg hsymm, mul_neg, Finset.sum_neg_distrib, mul_add,
    Finset.sum_add_distrib]
  rw [add_assoc, neg_add, ← hderiv_pair, hlie1]
  simp_rw [neg_mul, Finset.sum_neg_distrib]; ring

end Papers.arxiv_2508_10540
