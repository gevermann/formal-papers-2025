module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheraz Ahmed Khan, Ramon Codina, Hauke
   Gravenkamp, "A variational multiscale approach to goal-oriented error estimation in finite
   element analysis of convection-diffusion-reaction equation problems", arXiv:2505.02946,
   https://arxiv.org/abs/2505.02946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02946.OSGSPrimal

/-!
# Dual Convection-Diffusion-Reaction Problem and OSGS Stabilization

Formalization of Section 3 of Khan, Codina, and Gravenkamp (`arXiv:2505.02946`):

1. **Quantity of interest `Q` and strong dual CDR problem**: linear goal functional
   `Q(v) = \langle q, v \rangle = \int_\Omega q v d\mu`, additive decomposition over measurable
   element partitions, strong adjoint boundary value problem `\mathcal{L}^* z = q` in `\Omega`
   with `z = 0` on `\Gamma`, and pointwise dual residual `\mathcal{R}^* z = q - \mathcal{L}^* z`.
2. **Weak dual formulation, adjoint identity, and Lax–Milgram well-posedness**: dual bilinear
   form `B^*(z, v) = \int_\Omega (k \nabla z \cdot \nabla v - (a \cdot \nabla z) v + s z v) d\mu`,
   continuous bilinear operator `cdrDualFormL`, global adjoint identity `B^*(z, v) = B(v, z)` on
   `H^1_0(\Omega)` for divergence-free convection, unconditional coercivity and unique weak
   solvability, primal–dual reciprocity `Q(u) = L(z)`, strong-to-weak Green's identity, and
   conforming Galerkin dual approximations.
3. **Variational multiscale OSGS stabilization of the dual problem**: dual subgrid-scale
   approximation `z'_h|_K = \tau_K P^\perp(\mathcal{R}^* z_h)|_K` with the same stabilization
   parameter `\tau`, stabilized dual forms `B^*_{\mathrm{stab}}(z_h, v_h)` and
   `Q_{\mathrm{stab}}(v_h)`, equivalence with the residual-stabilized formulation, strong-dual
   consistency, and stabilized dual Galerkin orthogonality.
4. **Implicit dual projection system and static condensation**: coupled two-field system for
   `(z_h, \xi_{h,\mathrm{d}}) \in V_h \times W_h` with `\xi_{h,\mathrm{d}} = P_h(q - \mathcal{L}^*
   z_h)` and Schur-complement static condensation
   `(K^* + P^*_\tau (M^*)^{-1} D^*) z_n = Q_\tau + P^*_\tau (M^*)^{-1} Q`.

## Main declarations

* `Papers.«arxiv-2505.02946».cdrQoI`, `Papers.«arxiv-2505.02946».cdrQoI_eq_setIntegral`,
  `Papers.«arxiv-2505.02946».cdrQoI_eq_sum_elemInner`,
  `Papers.«arxiv-2505.02946».IsStrongDualCDR`, `Papers.«arxiv-2505.02946».cdrDualResidual`.
* `Papers.«arxiv-2505.02946».cdrDualForm`, `Papers.«arxiv-2505.02946».cdrDualFormL`,
  `Papers.«arxiv-2505.02946».cdrDualForm_eq_cdrPrimalForm`,
  `Papers.«arxiv-2505.02946».isCoercive_cdrDualFormL_of_poincare`,
  `Papers.«arxiv-2505.02946».isCoercive_cdrDualFormL_of_subset_ball`,
  `Papers.«arxiv-2505.02946».IsWeakDualCDR`, `Papers.«arxiv-2505.02946».weakDualCDR`,
  `Papers.«arxiv-2505.02946».existsUnique_isWeakDualCDR`,
  `Papers.«arxiv-2505.02946».cdrQoI_eq_cdrForcing_of_isWeak`,
  `Papers.«arxiv-2505.02946».cdrDualForm_eq_setIntegral_cdrAdjointOp`,
  `Papers.«arxiv-2505.02946».isWeakDualCDR_of_isStrongDualCDR`,
  `Papers.«arxiv-2505.02946».IsGalerkinDualCDR`, `Papers.«arxiv-2505.02946».galerkinDualCDR`,
  `Papers.«arxiv-2505.02946».existsUnique_isGalerkinDualCDR`,
  `Papers.«arxiv-2505.02946».cdrDualForm_sub_galerkin_eq_zero`,
  `Papers.«arxiv-2505.02946».cdrQoI_eq_cdrForcing_of_isGalerkin`.
* `Papers.«arxiv-2505.02946».osgsDualBilinearForm`,
  `Papers.«arxiv-2505.02946».osgsDualLinearForm`,
  `Papers.«arxiv-2505.02946».IsOSGSDualSolution`,
  `Papers.«arxiv-2505.02946».isOSGSDualSolution_iff_bilinear_eq_linear`,
  `Papers.«arxiv-2505.02946».osgsDualBilinearForm_eq_linear_of_exact`,
  `Papers.«arxiv-2505.02946».osgsDualBilinearForm_sub_eq_zero`.
* `Papers.«arxiv-2505.02946».IsCoupledOSGSDualSystem`,
  `Papers.«arxiv-2505.02946».isOSGSDualSolution_iff_coupled`,
  `Papers.«arxiv-2505.02946».isCoupledOSGSDualMatrixSystem_iff_condensed`.

## Source correspondence

* `main.tex`:
  * Section 3.1 (`\label{linfunc}`, `\label{strdual}`): `cdrQoI`, `IsStrongDualCDR`,
    `cdrDualResidual`.
  * Section 3.2 (`\label{varforadj}`): `cdrDualForm`, `cdrDualFormL`,
    `cdrDualForm_eq_cdrPrimalForm`, `IsWeakDualCDR`, `existsUnique_isWeakDualCDR`,
    `IsGalerkinDualCDR`, `existsUnique_isGalerkinDualCDR`.
  * Section 3.3 (`\label{coarsescaleadj}`, `\label{finescaleadj}`, `\label{dual-stab-fe}`,
    `\label{sgsapprdual}`, `\label{stabformdual}`, `\label{ferrord}`):
    `osgsDualBilinearForm`, `osgsDualLinearForm`, `IsOSGSDualSolution`,
    `osgsDualBilinearForm_eq_linear_of_exact`, `osgsDualBilinearForm_sub_eq_zero`.
  * Section 3.4 (`\label{projcompdual}`, `\label{disceq1dual}`, `\label{disceq2dual}`):
    `IsCoupledOSGSDualSystem`, `isOSGSDualSolution_iff_coupled`,
    `isCoupledOSGSDualMatrixSystem_iff_condensed`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2505_02946

open InnerProductSpace Laplacian MeasureTheory Matrix Metric Set TopologicalSpace
open scoped Gradient InnerProductSpace Matrix Topology

/-! ### 1. Quantity of Interest Functional and Strong Dual CDR Problem -/

section StrongDualAndQoI

variable {ι : Type*} [Fintype ι]

/-- Strong homogeneous Dirichlet boundary value problem for the adjoint CDR operator:
`\mathcal{L}^* z = q` in `\Omega` with `z = 0` on `\Gamma = \partial \Omega`. -/
def IsStrongDualCDR (Omega : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (w_q w_z : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ContDiffOn ℝ 2 w_z Omega ∧
    ContinuousOn w_z (closure Omega) ∧
    (∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)), w_z x = 0) ∧
    ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), cdrAdjointOp k a s w_z x = w_q x

/-- Definitional unfolding of `IsStrongDualCDR`. -/
theorem isStrongDualCDR_def (Omega : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (w_q w_z : EuclideanSpace ℝ ι → ℝ) :
    IsStrongDualCDR Omega k a s w_q w_z ↔
      ContDiffOn ℝ 2 w_z Omega ∧
        ContinuousOn w_z (closure Omega) ∧
        (∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)), w_z x = 0) ∧
        ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), cdrAdjointOp k a s w_z x = w_q x :=
  Iff.rfl

/-- Equivalence between `IsStrongDualCDR` with velocity `a` and `IsStrongPrimalCDR` with
reversed velocity `-a`. -/
theorem isStrongDualCDR_iff_isStrongPrimalCDR_neg (Omega : Opens (EuclideanSpace ℝ ι)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (w_q w_z : EuclideanSpace ℝ ι → ℝ) :
    IsStrongDualCDR Omega k a s w_q w_z ↔ IsStrongPrimalCDR Omega k (-a) s w_q w_z := by
  simp only [isStrongDualCDR_def, isStrongPrimalCDR_def, cdrAdjointOp_eq_cdrStrongOp_neg]

/-- Pointwise strong dual CDR residual `\mathcal{R}^* z = q - \mathcal{L}^* z`. -/
def cdrDualResidual (q : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (z : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  q x - cdrAdjointOp k a s z x

/-- Definitional unfolding of `cdrDualResidual`. -/
theorem cdrDualResidual_def (q : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (z : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    cdrDualResidual q k a s z x = q x - cdrAdjointOp k a s z x :=
  rfl

/-- Identification of the dual residual with the primal residual under reversed velocity `-a`. -/
@[simp, grind =]
theorem cdrDualResidual_eq_cdrResidual_neg (q : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (z : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    cdrDualResidual q k a s z x = cdrResidual q k (-a) s z x := by
  rw [cdrDualResidual_def, cdrResidual_def, cdrAdjointOp_eq_cdrStrongOp_neg]

end StrongDualAndQoI

section QuantityOfInterest

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Linear quantity-of-interest functional
`Q(v) = \langle q, v \rangle = \int_\Omega q(x) v(x) d\mu(x)` on `H^1_0(\Omega)`. -/
def cdrQoI (q : Lp ℝ 2 (mu.restrict Omega)) : StrongDual ℝ (TauCeti.W1p0 mu Omega 2) :=
  cdrForcing q

/-- Definitional unfolding of `cdrQoI`. -/
theorem cdrQoI_def (q : Lp ℝ 2 (mu.restrict Omega)) :
    cdrQoI q = cdrForcing q :=
  rfl

/-- Set-integral representation `Q(v) = \int_\Omega q(x) v(x) d\mu(x)`. -/
theorem cdrQoI_eq_setIntegral (q : Lp ℝ 2 (mu.restrict Omega)) (v : TauCeti.W1p0 mu Omega 2) :
    cdrQoI q v =
      ∫ x in Omega, q x * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu :=
  cdrForcing_eq_setIntegral q v

/-- Linearity of `cdrQoI` under subtraction: `Q(u) - Q(v) = Q(u - v)`. -/
theorem cdrQoI_sub (q : Lp ℝ 2 (mu.restrict Omega)) (u v : TauCeti.W1p0 mu Omega 2) :
    cdrQoI q u - cdrQoI q v = cdrQoI q (u - v) :=
  (map_sub (cdrQoI q) u v).symm

/-- Element-wise sum decomposition of `Q(v)` over a measurable partition of `\Omega`. -/
theorem cdrQoI_eq_sum_elemInner {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    (q : Lp ℝ 2 (mu.restrict Omega)) (v : TauCeti.W1p0 mu Omega 2) :
    cdrQoI q v =
      ∑ K ∈ mesh, elemInner mu (cell K) q (TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)) := by
  have hint : IntegrableOn (fun x ↦ q x * TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x)
      Omega mu :=
    (L2.integrable_inner (𝕜 := ℝ) q (TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2))).congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  rw [cdrQoI_eq_setIntegral, ← brokenInner_eq_setIntegral hpart hint, brokenInner_def]

end QuantityOfInterest

/-! ### 2. Weak Dual Formulation, Adjoint Identity, and Lax–Milgram Solvability -/

section WeakDualFormulation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

omit [DecidableEq ι] in
private lemma ha_neg_bound_of {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {beta : ℝ}
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta) :
    ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖(-a) x‖ ≤ beta := fun x hx ↦ by
  rw [Pi.neg_apply, norm_neg]
  exact ha_bound x hx

/-- Weak dual CDR bilinear form
`B^*(z, v) = \int_\Omega (k \nabla z \cdot \nabla v - (a \cdot \nabla z) v + s z v) d\mu` on
`H^1_0(\Omega)`. -/
def cdrDualForm (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (z v : TauCeti.W1p0 mu Omega 2) : ℝ :=
  cdrPrimalForm k (-a) s z v

/-- Definitional unfolding of `cdrDualForm`. -/
theorem cdrDualForm_def (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (z v : TauCeti.W1p0 mu Omega 2) :
    cdrDualForm k a s z v = cdrPrimalForm k (-a) s z v :=
  rfl

/-- Explicit set-integral formula for `B^*(z, v)` on `H^1_0(\Omega)`. -/
theorem cdrDualForm_eq_setIntegral (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (z v : TauCeti.W1p0 mu Omega 2) :
    cdrDualForm k a s z v = ∫ x in Omega,
      (k * ⟪TauCeti.W1p.gradient (z : TauCeti.W1p mu Omega 2) x,
            TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ -
        ⟪a x, TauCeti.W1p.gradient (z : TauCeti.W1p mu Omega 2) x⟫_ℝ *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x +
        s * TauCeti.W1p.value (z : TauCeti.W1p mu Omega 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) ∂mu := by
  rw [cdrDualForm_def, cdrPrimalForm_eq_setIntegral]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.neg_apply, inner_neg_left]
  ring

/-- Continuous bilinear form `cdrDualFormL : H^1_0(\Omega) →L[ℝ] StrongDual ℝ (H^1_0(\Omega))`
associated with `B^*`. -/
def cdrDualFormL (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta) :
    TauCeti.W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (TauCeti.W1p0 mu Omega 2) :=
  cdrPrimalFormL k s ha_meas.neg (beta := beta) fun x hx ↦ by
    rw [Pi.neg_apply, norm_neg]
    exact ha_bound x hx

/-- Definitional unfolding of `cdrDualFormL`. -/
theorem cdrDualFormL_def (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta) :
    cdrDualFormL k s ha_meas ha_bound =
      cdrPrimalFormL k s ha_meas.neg (beta := beta) (fun x hx ↦ by
        rw [Pi.neg_apply, norm_neg]
        exact ha_bound x hx) :=
  rfl

/-- Evaluation identity for `cdrDualFormL`. -/
@[simp, grind =]
theorem cdrDualFormL_apply (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (z v : TauCeti.W1p0 mu Omega 2) :
    cdrDualFormL k s ha_meas ha_bound z v = cdrDualForm k a s z v := by
  rw [cdrDualFormL_def, cdrDualForm_def, cdrPrimalFormL_apply]

/-- **Global adjoint identity `B^*(z, v) = B(v, z)` on `H^1_0(\Omega)`**: when `a` is
essentially bounded and weakly divergence-free on `\Omega`, `cdrDualForm k a s z v =
cdrPrimalForm k a s v z` for all `z, v \in H^1_0(\Omega)`. -/
theorem cdrDualForm_eq_cdrPrimalForm (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a) (z v : TauCeti.W1p0 mu Omega 2) :
    cdrDualForm k a s z v = cdrPrimalForm k a s v z :=
  cdrPrimalForm_neg_swap k s ha_meas ha_bound hdiv v z

/-- Diagonal energy identity for `cdrDualForm` with divergence-free convection:
`B^*(v, v) = k \|\nabla v\|_{L^2(\Omega)}^2 + s \|v\|_{L^2(\Omega)}^2`. -/
theorem cdrDualForm_self_eq_of_isWeakDivFreeOn (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a) (v : TauCeti.W1p0 mu Omega 2) :
    cdrDualForm k a s v v =
      k * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖ ^ 2 +
        s * ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ^ 2 :=
  cdrPrimalForm_self_eq_of_isWeakDivFreeOn k s ha_meas.neg
    (ha_neg_bound_of ha_bound) hdiv.neg v

/-- **Unconditional coercivity of `cdrDualFormL` under Poincaré inequality**: for any `k > 0`,
`s \ge 0`, and bounded weakly divergence-free velocity `a`, `cdrDualFormL` is coercive on
`H^1_0(\Omega)` with constant `k / (P^2 + 1)`. -/
theorem isCoercive_cdrDualFormL_of_poincare {k s P : ℝ} (hk : 0 < k) (hs : 0 ≤ s)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    (hpoincare : ∀ v : TauCeti.W1p0 mu Omega 2,
      ‖TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)‖ ≤
        P * ‖TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2)‖) :
    IsCoercive (cdrDualFormL k s ha_meas ha_bound) := by
  rw [cdrDualFormL_def]
  exact isCoercive_cdrPrimalFormL_of_poincare hk hs ha_meas.neg
    (ha_neg_bound_of ha_bound) hdiv.neg hpoincare

/-- Coercivity of `cdrDualFormL` on any ball-contained Euclidean domain (with Lebesgue measure)
for any `k > 0`, `s \ge 0`, and bounded weakly divergence-free velocity `a`. -/
theorem isCoercive_cdrDualFormL_of_subset_ball {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R k s : ℝ}
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c R)
    (hk : 0 < k) (hs : 0 ≤ s)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (ha_meas : AEStronglyMeasurable a (volume.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn volume Omega a) :
    IsCoercive (cdrDualFormL (mu := volume) (Omega := Omega) k s ha_meas ha_bound) :=
  isCoercive_cdrDualFormL_of_poincare hk hs ha_meas ha_bound hdiv
    (fun v ↦ TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hOmega v.2)

/-- Weak dual CDR variational problem predicate on `V = H^1_0(\Omega)`: find `z \in V` such
that `B^*(z, v) = Q(v)` for all `v \in V`. -/
def IsWeakDualCDR (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega)) (z : TauCeti.W1p0 mu Omega 2) : Prop :=
  ∀ v : TauCeti.W1p0 mu Omega 2, cdrDualForm k a s z v = cdrQoI q v

/-- Definitional unfolding of `IsWeakDualCDR`. -/
theorem isWeakDualCDR_def (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega)) (z : TauCeti.W1p0 mu Omega 2) :
    IsWeakDualCDR k a s q z ↔
      ∀ v : TauCeti.W1p0 mu Omega 2, cdrDualForm k a s z v = cdrQoI q v :=
  Iff.rfl

private lemma isWeakDualCDR_iff_isWeakPrimalCDR_neg (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega)) (z : TauCeti.W1p0 mu Omega 2) :
    IsWeakDualCDR k a s q z ↔ IsWeakPrimalCDR k (-a) s q z := by
  simp only [isWeakDualCDR_def, isWeakPrimalCDR_def, cdrDualForm_def, cdrQoI_def]

/-- Weak dual CDR solution produced by Lax–Milgram from coercivity of `cdrDualFormL`. -/
def weakDualCDR {k : ℝ} {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrDualFormL k s ha_meas ha_bound))
    (q : Lp ℝ 2 (mu.restrict Omega)) : TauCeti.W1p0 mu Omega 2 :=
  hcoer.solutionOfFunctional (cdrQoI q)

/-- Existence and uniqueness of the weak dual CDR solution in `H^1_0(\Omega)` whenever
`cdrDualFormL` is coercive. -/
theorem existsUnique_isWeakDualCDR {k : ℝ} {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrDualFormL k s ha_meas ha_bound))
    (q : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! z : TauCeti.W1p0 mu Omega 2, IsWeakDualCDR k a s q z := by
  simpa only [IsWeakDualCDR, cdrDualFormL_apply] using
    hcoer.existsUnique_forall_eq (cdrQoI q)

/-- `weakDualCDR` satisfies `IsWeakDualCDR`. -/
theorem isWeakDualCDR_weakDualCDR {k : ℝ} {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrDualFormL k s ha_meas ha_bound))
    (q : Lp ℝ 2 (mu.restrict Omega)) :
    IsWeakDualCDR k a s q (weakDualCDR hcoer q) := by
  intro v
  rw [← cdrDualFormL_apply k s ha_meas ha_bound]
  exact hcoer.apply_solutionOfFunctional_eq (cdrQoI q) v

/-- **Continuous primal–dual reciprocity**: if `u` solves the weak primal problem `B(u, ·) = L`
and `z` solves the weak dual problem `B^*(z, ·) = Q` for bounded weakly divergence-free `a`,
then `Q(u) = L(z)`. -/
theorem cdrQoI_eq_cdrForcing_of_isWeak {k : ℝ}
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    {f q : Lp ℝ 2 (mu.restrict Omega)} {u z : TauCeti.W1p0 mu Omega 2}
    (hu : IsWeakPrimalCDR k a s f u) (hz : IsWeakDualCDR k a s q z) :
    cdrQoI q u = cdrForcing f z := by
  calc
    cdrQoI q u = cdrDualForm k a s z u := (hz u).symm
    _ = cdrPrimalForm k a s u z := cdrDualForm_eq_cdrPrimalForm k s ha_meas ha_bound hdiv z u
    _ = cdrForcing f z := hu z

/-- **Green's identity for the formal adjoint CDR operator**: if `z \in H^1_0(\Omega)` agrees a.e.
on `\Omega` with a `C^2(\Omega)` function `w_z` whose Laplacian lies in `L^2(\Omega)`, then for
every `v \in H^1_0(\Omega)`, `B^*(z, v) = \int_\Omega (\mathcal{L}^* w_z) v d\mu`. -/
theorem cdrDualForm_eq_setIntegral_cdrAdjointOp (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {z : TauCeti.W1p0 mu Omega 2} {w_z : EuclideanSpace ℝ ι → ℝ}
    (hw_z : ContDiffOn ℝ 2 w_z Omega)
    (hz : TauCeti.W1p.value (z : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict Omega] w_z)
    (hΔ : MemLp (Δ w_z) 2 (mu.restrict Omega))
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (v : TauCeti.W1p0 mu Omega 2) :
    cdrDualForm k a s z v =
      ∫ x in Omega, cdrAdjointOp k a s w_z x *
        TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu := by
  rw [cdrDualForm_def, cdrPrimalForm_eq_setIntegral_cdrStrongOp k (-a) s hw_z hz hΔ
    ha_meas.neg (ha_neg_bound_of ha_bound) v]
  simp only [cdrAdjointOp_eq_cdrStrongOp_neg]

/-- Every classical/strong dual CDR solution on a bounded domain `Omega` (with
`\Delta w_z \in L^2(\Omega)`) is a weak dual CDR solution in `H^1_0(\Omega)`. -/
theorem isWeakDualCDR_of_isStrongDualCDR
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {q : Lp ℝ 2 (mu.restrict Omega)} {w_q w_z : EuclideanSpace ℝ ι → ℝ}
    (hw_q : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), w_q x = q x)
    (hstrong : IsStrongDualCDR Omega k a s w_q w_z)
    (hΔ : MemLp (Δ w_z) 2 (mu.restrict Omega))
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta) :
    ∃ z : TauCeti.W1p0 mu Omega 2,
      TauCeti.W1p.value (z : TauCeti.W1p mu Omega 2) =ᵐ[mu.restrict Omega] w_z ∧
        IsWeakDualCDR k a s q z := by
  have hprim := (isStrongDualCDR_iff_isStrongPrimalCDR_neg Omega k a s w_q w_z).mp hstrong
  obtain ⟨z, hz_ae, hz_weak⟩ := isWeakPrimalCDR_of_isStrongPrimalCDR hb k (-a) s
    hw_q hprim hΔ ha_meas.neg (ha_neg_bound_of ha_bound)
  exact ⟨z, hz_ae, (isWeakDualCDR_iff_isWeakPrimalCDR_neg k a s q z).mpr hz_weak⟩

/-- Conforming Galerkin finite element approximation predicate for the dual CDR problem on a
closed subspace `V_h \le H^1_0(\Omega)`: find `z_h \in V_h` such that
`B^*(z_h, v_h) = Q(v_h)` for all `v_h \in V_h`. -/
def IsGalerkinDualCDR (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega)) (z_h : TauCeti.W1p0 mu Omega 2) : Prop :=
  z_h ∈ V_h ∧ ∀ v_h ∈ V_h, cdrDualForm k a s z_h v_h = cdrQoI q v_h

/-- Definitional unfolding of `IsGalerkinDualCDR`. -/
theorem isGalerkinDualCDR_def (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega)) (z_h : TauCeti.W1p0 mu Omega 2) :
    IsGalerkinDualCDR V_h k a s q z_h ↔
      z_h ∈ V_h ∧ ∀ v_h ∈ V_h, cdrDualForm k a s z_h v_h = cdrQoI q v_h :=
  Iff.rfl

/-- Discrete Galerkin dual CDR solution on a complete subspace `V_h \le H^1_0(\Omega)`. -/
def galerkinDualCDR {k : ℝ} {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrDualFormL k s ha_meas ha_bound))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (q : Lp ℝ 2 (mu.restrict Omega)) : TauCeti.W1p0 mu Omega 2 :=
  (hcoer.galerkinSolution V_h (cdrQoI q)).1

/-- Existence and uniqueness of the discrete Galerkin dual CDR solution in `V_h`. -/
theorem existsUnique_isGalerkinDualCDR {k : ℝ}
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrDualFormL k s ha_meas ha_bound))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (q : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! z_h : TauCeti.W1p0 mu Omega 2, IsGalerkinDualCDR V_h k a s q z_h := by
  simpa only [IsGalerkinDualCDR, cdrDualFormL_apply] using
    hcoer.existsUnique_mem_forall_eq V_h (cdrQoI q)

/-- `galerkinDualCDR` satisfies `IsGalerkinDualCDR`. -/
theorem isGalerkinDualCDR_galerkinDualCDR {k : ℝ}
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrDualFormL k s ha_meas ha_bound))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (q : Lp ℝ 2 (mu.restrict Omega)) :
    IsGalerkinDualCDR V_h k a s q (galerkinDualCDR hcoer V_h q) :=
  ⟨(hcoer.galerkinSolution V_h (cdrQoI q)).2, fun v_h hv_h ↦ by
    rw [← cdrDualFormL_apply k s ha_meas ha_bound]
    exact hcoer.apply_galerkinSolution_eq V_h (cdrQoI q) hv_h⟩

/-- **Dual Galerkin orthogonality**: `B^*(z - z_h, v_h) = 0` for all `v_h \in V_h`. -/
theorem cdrDualForm_sub_galerkin_eq_zero {k : ℝ}
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    {ha_meas : AEStronglyMeasurable a (mu.restrict Omega)}
    {beta : ℝ} {ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta}
    (hcoer : IsCoercive (cdrDualFormL k s ha_meas ha_bound))
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) [CompleteSpace V_h]
    (q : Lp ℝ 2 (mu.restrict Omega)) {v_h : TauCeti.W1p0 mu Omega 2} (hv_h : v_h ∈ V_h) :
    cdrDualForm k a s (weakDualCDR hcoer q - galerkinDualCDR hcoer V_h q) v_h = 0 := by
  rw [← cdrDualFormL_apply k s ha_meas ha_bound]
  exact hcoer.apply_solutionOfFunctional_sub_galerkinSolution_eq_zero V_h (cdrQoI q) hv_h

/-- **Discrete Galerkin primal–dual reciprocity**: if `u_h` solves the Galerkin primal problem and
`z_h` solves the Galerkin dual problem on the same subspace `V_h` for bounded weakly
divergence-free `a`, then `Q(u_h) = L(z_h)`. -/
theorem cdrQoI_eq_cdrForcing_of_isGalerkin
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) {k : ℝ}
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    {f q : Lp ℝ 2 (mu.restrict Omega)} {u_h z_h : TauCeti.W1p0 mu Omega 2}
    (hu_h : IsGalerkinPrimalCDR V_h k a s f u_h)
    (hz_h : IsGalerkinDualCDR V_h k a s q z_h) :
    cdrQoI q u_h = cdrForcing f z_h := by
  calc
    cdrQoI q u_h = cdrDualForm k a s z_h u_h := (hz_h.2 u_h hu_h.1).symm
    _ = cdrPrimalForm k a s u_h z_h :=
      cdrDualForm_eq_cdrPrimalForm k s ha_meas ha_bound hdiv z_h u_h
    _ = cdrForcing f z_h := hu_h.2 z_h hz_h.1

end WeakDualFormulation

/-! ### 3. Variational Multiscale OSGS Formulation of the Dual Problem -/

section StabilizedDualOSGS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

omit [DecidableEq ι] in
/-- Stabilized dual OSGS linear functional
`Q_{\mathrm{stab}}(v_h) = Q(v_h) - \sum_K \langle \tau_K P^\perp q, \mathcal{L}_h v_h
\rangle_K`. -/
def osgsDualLinearForm (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (v_h : TauCeti.W1p0 mu Omega 2) : ℝ :=
  cdrQoI q v_h - osgsStabPairing mu mesh cell τ W_h q (L_h v_h)

omit [DecidableEq ι] in
/-- Definitional unfolding of `osgsDualLinearForm`. -/
theorem osgsDualLinearForm_def (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (v_h : TauCeti.W1p0 mu Omega 2) :
    osgsDualLinearForm q mesh cell τ W_h L_h v_h =
      cdrQoI q v_h - osgsStabPairing mu mesh cell τ W_h q (L_h v_h) :=
  rfl

omit [DecidableEq ι] in
private lemma osgsDualLinearForm_eq_primal (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (v_h : TauCeti.W1p0 mu Omega 2) :
    osgsDualLinearForm q mesh cell τ W_h L_h v_h =
      osgsPrimalLinearForm q mesh cell τ W_h L_h v_h := by
  rw [osgsDualLinearForm_def, osgsPrimalLinearForm_def, cdrQoI_def]

/-- Stabilized dual OSGS bilinear form
`B^*_{\mathrm{stab}}(z_h, v_h) = B^*(z_h, v_h) - \sum_K \langle \tau_K P^\perp(\mathcal{L}_h^*
z_h), \mathcal{L}_h v_h \rangle_K`. -/
def osgsDualBilinearForm (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h v_h : TauCeti.W1p0 mu Omega 2) : ℝ :=
  cdrDualForm k a s z_h v_h -
    osgsStabPairing mu mesh cell τ W_h (L_h_star z_h) (L_h v_h)

/-- Definitional unfolding of `osgsDualBilinearForm`. -/
theorem osgsDualBilinearForm_def (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h v_h : TauCeti.W1p0 mu Omega 2) :
    osgsDualBilinearForm k a s mesh cell τ W_h L_h_star L_h z_h v_h =
      cdrDualForm k a s z_h v_h -
        osgsStabPairing mu mesh cell τ W_h (L_h_star z_h) (L_h v_h) :=
  rfl

private lemma osgsDualBilinearForm_eq_primal (k : ℝ)
    (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h v_h : TauCeti.W1p0 mu Omega 2) :
    osgsDualBilinearForm k a s mesh cell τ W_h L_h_star L_h z_h v_h =
      osgsPrimalBilinearForm k (-a) s mesh cell τ W_h L_h_star L_h z_h v_h := by
  rw [osgsDualBilinearForm_def, osgsPrimalBilinearForm_def, cdrDualForm_def]

/-- Residual-stabilized discrete OSGS dual solution predicate: find `z_h \in V_h` such that
`B^*(z_h, v_h) + \sum_K \langle \tau_K P^\perp(q - \mathcal{L}_h^* z_h), \mathcal{L}_h v_h
\rangle_K = Q(v_h)` for all `v_h \in V_h`. -/
def IsOSGSDualSolution (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h : TauCeti.W1p0 mu Omega 2) : Prop :=
  z_h ∈ V_h ∧ ∀ v_h ∈ V_h,
    cdrDualForm k a s z_h v_h +
        osgsStabPairing mu mesh cell τ W_h (q - L_h_star z_h) (L_h v_h) =
      cdrQoI q v_h

/-- Definitional unfolding of `IsOSGSDualSolution`. -/
theorem isOSGSDualSolution_def (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h : TauCeti.W1p0 mu Omega 2) :
    IsOSGSDualSolution V_h k a s q mesh cell τ W_h L_h_star L_h z_h ↔
      z_h ∈ V_h ∧ ∀ v_h ∈ V_h,
        cdrDualForm k a s z_h v_h +
            osgsStabPairing mu mesh cell τ W_h (q - L_h_star z_h) (L_h v_h) =
          cdrQoI q v_h :=
  Iff.rfl

private lemma isOSGSDualSolution_iff_primal
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h : TauCeti.W1p0 mu Omega 2) :
    IsOSGSDualSolution V_h k a s q mesh cell τ W_h L_h_star L_h z_h ↔
      IsOSGSPrimalSolution V_h k (-a) s q mesh cell τ W_h L_h_star L_h z_h := by
  simp only [isOSGSDualSolution_def, isOSGSPrimalSolution_def, cdrDualForm_def, cdrQoI_def]

/-- **Equivalence of residual-stabilized and `B^*_{\mathrm{stab}} = Q_{\mathrm{stab}}` dual OSGS
forms**: for any measurable partition of `\Omega`, `z_h` solves `IsOSGSDualSolution` if and only if
`z_h \in V_h` and `B^*_{\mathrm{stab}}(z_h, v_h) = Q_{\mathrm{stab}}(v_h)` for all
`v_h \in V_h`. -/
theorem isOSGSDualSolution_iff_bilinear_eq_linear
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h : TauCeti.W1p0 mu Omega 2) :
    IsOSGSDualSolution V_h k a s q mesh cell τ W_h L_h_star L_h z_h ↔
      z_h ∈ V_h ∧ ∀ v_h ∈ V_h,
        osgsDualBilinearForm k a s mesh cell τ W_h L_h_star L_h z_h v_h =
          osgsDualLinearForm q mesh cell τ W_h L_h v_h := by
  simp_rw [isOSGSDualSolution_iff_primal, osgsDualBilinearForm_eq_primal,
    osgsDualLinearForm_eq_primal]
  exact isOSGSPrimalSolution_iff_bilinear_eq_linear V_h k (-a) s q hpart τ W_h L_h_star L_h z_h

/-- Left subtractivity of `osgsDualBilinearForm` on a measurable partition of `\Omega`. -/
theorem osgsDualBilinearForm_sub_left (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z₁ z₂ v : TauCeti.W1p0 mu Omega 2) :
    osgsDualBilinearForm k a s mesh cell τ W_h L_h_star L_h (z₁ - z₂) v =
      osgsDualBilinearForm k a s mesh cell τ W_h L_h_star L_h z₁ v -
        osgsDualBilinearForm k a s mesh cell τ W_h L_h_star L_h z₂ v := by
  simp_rw [osgsDualBilinearForm_eq_primal]
  exact osgsPrimalBilinearForm_sub_left k s ha_meas.neg
    (ha_neg_bound_of ha_bound) hpart τ W_h L_h_star L_h z₁ z₂ v

/-- **Consistency of the stabilized dual OSGS formulation**: if `z` solves the weak dual CDR
problem `B^*(z, v) = Q(v)` and satisfies the strong dual residual identity
`\mathcal{L}_h^* z = q` in `L^2(\Omega)`, then
`B^*_{\mathrm{stab}}(z, v) = Q_{\mathrm{stab}}(v)` for every `v \in H^1_0(\Omega)`. -/
theorem osgsDualBilinearForm_eq_linear_of_exact
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    {z : TauCeti.W1p0 mu Omega 2} (hweak : IsWeakDualCDR k a s q z)
    (hstrong : L_h_star z = q) (v : TauCeti.W1p0 mu Omega 2) :
    osgsDualBilinearForm k a s mesh cell τ W_h L_h_star L_h z v =
      osgsDualLinearForm q mesh cell τ W_h L_h v := by
  rw [osgsDualBilinearForm_eq_primal, osgsDualLinearForm_eq_primal]
  exact osgsPrimalBilinearForm_eq_linear_of_exact k (-a) s q mesh cell τ W_h
    L_h_star L_h ((isWeakDualCDR_iff_isWeakPrimalCDR_neg k a s q z).mp hweak) hstrong v

/-- **Stabilized dual Galerkin orthogonality**: when `z` is a consistent exact dual solution
(`B^*(z, ·) = Q` and `\mathcal{L}_h^* z = q`) and `z_h` solves the stabilized dual OSGS
formulation, `B^*_{\mathrm{stab}}(z - z_h, v_h) = 0` for all `v_h \in V_h`. -/
theorem osgsDualBilinearForm_sub_eq_zero
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    {z z_h : TauCeti.W1p0 mu Omega 2} (hweak : IsWeakDualCDR k a s q z)
    (hstrong : L_h_star z = q)
    (hosgs : IsOSGSDualSolution V_h k a s q mesh cell τ W_h L_h_star L_h z_h)
    {v_h : TauCeti.W1p0 mu Omega 2} (hv_h : v_h ∈ V_h) :
    osgsDualBilinearForm k a s mesh cell τ W_h L_h_star L_h (z - z_h) v_h = 0 := by
  rw [osgsDualBilinearForm_eq_primal]
  exact osgsPrimalBilinearForm_sub_eq_zero V_h k s ha_meas.neg
    (ha_neg_bound_of ha_bound) q hpart τ W_h L_h_star L_h
    ((isWeakDualCDR_iff_isWeakPrimalCDR_neg k a s q z).mp hweak) hstrong
    ((isOSGSDualSolution_iff_primal V_h k a s q mesh cell τ W_h L_h_star L_h z_h).mp hosgs)
    hv_h

end StabilizedDualOSGS

/-! ### 4. Implicit Dual Projection System and Static Condensation -/

section ImplicitDualSystem

variable {ι : Type*} [Fintype ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Coupled two-field implicit OSGS dual system for
`(z_h, \xi_{h,\mathrm{d}}) \in V_h \times W_h`, where
`\xi_{h,\mathrm{d}} = P_h(q - \mathcal{L}_h^* z_h)` is the `L^2` projection of the dual
finite element residual onto `W_h`. -/
def IsCoupledOSGSDualSystem [DecidableEq ι] (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega)))
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h : TauCeti.W1p0 mu Omega 2) (ξ_hd : Lp ℝ 2 (mu.restrict Omega)) : Prop :=
  z_h ∈ V_h ∧ ξ_hd ∈ W_h ∧
    (∀ v_h ∈ V_h,
      cdrDualForm k a s z_h v_h -
          (∑ K ∈ mesh, τ K * elemInner mu (cell K) (L_h_star z_h) (L_h v_h)) -
          (∑ K ∈ mesh, τ K * elemInner mu (cell K) ξ_hd (L_h v_h)) =
        cdrQoI q v_h - (∑ K ∈ mesh, τ K * elemInner mu (cell K) q (L_h v_h))) ∧
    (∀ ζ_h ∈ W_h,
      brokenInner mu mesh cell (L_h_star z_h) ζ_h + brokenInner mu mesh cell ξ_hd ζ_h =
        brokenInner mu mesh cell q ζ_h)

/-- Definitional unfolding of `IsCoupledOSGSDualSystem`. -/
theorem isCoupledOSGSDualSystem_def [DecidableEq ι]
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega)))
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h : TauCeti.W1p0 mu Omega 2) (ξ_hd : Lp ℝ 2 (mu.restrict Omega)) :
    IsCoupledOSGSDualSystem V_h k a s q mesh cell τ W_h L_h_star L_h z_h ξ_hd ↔
      z_h ∈ V_h ∧ ξ_hd ∈ W_h ∧
        (∀ v_h ∈ V_h,
          cdrDualForm k a s z_h v_h -
              (∑ K ∈ mesh, τ K * elemInner mu (cell K) (L_h_star z_h) (L_h v_h)) -
              (∑ K ∈ mesh, τ K * elemInner mu (cell K) ξ_hd (L_h v_h)) =
            cdrQoI q v_h - (∑ K ∈ mesh, τ K * elemInner mu (cell K) q (L_h v_h))) ∧
        (∀ ζ_h ∈ W_h,
          brokenInner mu mesh cell (L_h_star z_h) ζ_h + brokenInner mu mesh cell ξ_hd ζ_h =
            brokenInner mu mesh cell q ζ_h) :=
  Iff.rfl

private lemma isCoupledOSGSDualSystem_iff_primal [DecidableEq ι]
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} (mesh : Finset ιK) (cell : ιK → Set (EuclideanSpace ℝ ι)) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega)))
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h : TauCeti.W1p0 mu Omega 2) (ξ_hd : Lp ℝ 2 (mu.restrict Omega)) :
    IsCoupledOSGSDualSystem V_h k a s q mesh cell τ W_h L_h_star L_h z_h ξ_hd ↔
      IsCoupledOSGSPrimalSystem V_h k (-a) s q mesh cell τ W_h L_h_star L_h z_h ξ_hd := by
  simp only [isCoupledOSGSDualSystem_def, isCoupledOSGSPrimalSystem_def, cdrDualForm_def,
    cdrQoI_def]

/-- **Equivalence of the single-field dual OSGS formulation and the coupled implicit dual
projection system**: `z_h` solves `IsOSGSDualSolution` if and only if there exists
`\xi_{h,\mathrm{d}} \in W_h` solving `IsCoupledOSGSDualSystem`. -/
theorem isOSGSDualSolution_iff_coupled [DecidableEq ι]
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (k : ℝ) (a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (q : Lp ℝ 2 (mu.restrict Omega))
    {ιK : Type*} {mesh : Finset ιK} {cell : ιK → Set (EuclideanSpace ℝ ι)}
    (hpart : IsMeasurablePartition mu Omega mesh cell) (τ : ιK → ℝ)
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (L_h_star L_h : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega))
    (z_h : TauCeti.W1p0 mu Omega 2) :
    IsOSGSDualSolution V_h k a s q mesh cell τ W_h L_h_star L_h z_h ↔
      ∃ ξ_hd : Lp ℝ 2 (mu.restrict Omega),
        IsCoupledOSGSDualSystem V_h k a s q mesh cell τ W_h L_h_star L_h z_h ξ_hd := by
  simp_rw [isOSGSDualSolution_iff_primal, isCoupledOSGSDualSystem_iff_primal]
  exact isOSGSPrimalSolution_iff_coupled V_h k (-a) s q hpart τ W_h L_h_star L_h z_h

omit [Fintype ι] [mu.IsAddHaarMeasure] in
/-- **Static condensation of the dual implicit projection degrees of freedom**: for the block
dual matrix system `[[K^*, -P^*_\tau], [D^*, M^*]] [z_n, \xi_{n,\mathrm{d}}]^T = [Q_\tau, Q]^T`
with invertible dual mass matrix `M^*`, eliminating `\xi_{n,\mathrm{d}}` yields the condensed
system `(K^* + P^*_\tau (M^*)^{-1} D^*) z_n = Q_\tau + P^*_\tau (M^*)^{-1} Q`. -/
theorem isCoupledOSGSDualMatrixSystem_iff_condensed {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] {K_star : Matrix n n ℝ} {P_star_τ : Matrix n m ℝ}
    {D_star : Matrix m n ℝ} {M_star : Matrix m m ℝ} (hM : IsUnit M_star.det)
    (Q_τ z_n : n → ℝ) (Q_vec ξ_nd : m → ℝ) :
    IsCoupledOSGSMatrixSystem K_star P_star_τ D_star M_star Q_τ z_n Q_vec ξ_nd ↔
      (K_star + P_star_τ * M_star⁻¹ * D_star) *ᵥ z_n =
          Q_τ + (P_star_τ * M_star⁻¹) *ᵥ Q_vec ∧
        ξ_nd = M_star⁻¹ *ᵥ (Q_vec - D_star *ᵥ z_n) :=
  isCoupledOSGSMatrixSystem_iff_condensed hM Q_τ z_n Q_vec ξ_nd

omit [Fintype ι] [mu.IsAddHaarMeasure] in
/-- Adjoint block-matrix correspondence between the statically condensed primal matrix
`K + P_\tau M^{-1} D` and dual matrix `K^* + P^*_\tau (M^*)^{-1} D^*` when `K^* = K^T`,
`P^*_\tau = -D^T`, `D^* = -P_\tau^T`, and `(M^*)^T = M`. -/
theorem dualCondensedMatrix_eq_transpose {n m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix n n ℝ) (P_τ : Matrix n m ℝ) (D : Matrix m n ℝ) (M : Matrix m m ℝ) :
    Kᵀ + (-Dᵀ) * (Mᵀ)⁻¹ * (-P_τᵀ) = (K + P_τ * M⁻¹ * D)ᵀ := by
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [Matrix.mul_assoc]

end ImplicitDualSystem

end Papers.arxiv_2505_02946

end
