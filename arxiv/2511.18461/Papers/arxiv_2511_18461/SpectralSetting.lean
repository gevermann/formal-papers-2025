module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461 (v1), https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Order.Cadlag

import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Spectral Setting, Fractional Power Spaces, Semigroup Propagators, and Skorokhod $J_1$ Metric

Formalizes Section 2.3 and Section 3.1 deterministic operator/drift estimates of Wu and Shu
(`arXiv:2511.18461v1`): positive operators with discrete spectrum (Hypothesis 2.1), fractional
power spaces $H^\sigma = D(A^\sigma)$ isometric to $H$, spectral projections $P_N, Q_N$, analytic
semigroup propagators and smoothing bounds (Eqs. (2.2) and (3.4)), Lipschitz drift $F$ and
conjugated drift $G$ (Hypothesis 2.2), and càdlàg space $D([0, T], E)$ with the uniform ($d_U$)
and Skorokhod $J_1$ ($d_{J_1}$) metrics.

## Main declarations

- `DiscretePositiveOperator`, `DiscretePositiveOperator.opA`, `DiscretePositiveOperator.opA_basis`:
  Hypothesis 2.1 (`hyp:2.1`) — positive operator $A$ with discrete spectrum.
- `fractionalDomainSubmodule`, `FractionalPowerSpace`, `fracPowerEquiv`, `fracPowerIso`, `inclH`,
  `basisFrac`: fractional power space $H^\sigma = D(A^\sigma)$ with $\|u\|_\sigma = \|A^\sigma u\|$.
- `projP`, `projQ`, `lowModeSubspace`, `highModeSubspace`, `projPSub`, `projQSub`,
  `isCompl_low_high`, `finiteDimensional_lowModeSubspace`: spectral projections and splitting.
- `expNegAOnFrac`, `expNegAFromH`, `expNegALow`, `expNegALowFromH`, `expNegAHigh`,
  `expNegAHighFromH`, `norm_expNegAFromH_le`, `norm_expNegALowFromH_le`, `norm_expNegAHigh_le`,
  `norm_expNegAHighFromH_le`: semigroup propagators and smoothing bounds Eqs. (2.2) and (3.4).
- `IsNonlinearDrift`, `conjDrift`, `IsNonlinearDrift.conjDrift`,
  `IsNonlinearDrift.norm_conjDrift_sub_le`: Hypothesis 2.2 (`hyp:2.2`, `3-2.1`) and $G$.
- `StrictTimeChangeIcc`, `CadlagPathIcc`, `uniformDistIcc`, `skorokhodJ1DistIcc`,
  `skorokhodJ1DistIcc_le_uniformDistIcc`: càdlàg paths $D([0, T], E)$ with $d_U$ and $d_{J_1}$.

## Source correspondence

- `inertial_manifolds251010.tex` (`arXiv:2511.18461v1`):
  - `\label{hyp:2.1}` (lines 194–200): `DiscretePositiveOperator`, `opA`, `opA_basis`.
  - Fractional domain $D(A^\sigma)$ (line 201): `FractionalPowerSpace`, `fracPowerIso`, `inclH`.
  - `\label{hyp:2.2}`, `\label{3-2.1}` (lines 202–210, 298, 370): `IsNonlinearDrift`, `conjDrift`.
  - `\label{3-2.2}` (lines 211–220): `projP`, `projQ`, `norm_expNegALowFromH_le`,
    `norm_expNegALow_le_of_nonpos`, `norm_expNegAHigh_le`, `norm_expNegAHighFromH_le`.
  - `\label{3-3.4}` (lines 318–323): `norm_expNegAFromH_le`.
  - Skorokhod $J_1$ and uniform metrics (lines 222–227): `uniformDistIcc`, `skorokhodJ1DistIcc`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace lp

namespace Papers.arxiv_2511_18461

/-! ### 1. Positive Operator with Discrete Spectrum (Hypothesis 2.1) -/

section DiscreteOperator

private def mkLp (p : ℝ≥0∞) (f : ℕ → ℝ) (hf : Memℓp f p) : ℓ^p(ℕ, ℝ) := ⟨f, hf⟩
@[simp] private lemma mkLp_coe (p : ℝ≥0∞) (f : ℕ → ℝ) (hf : Memℓp f p) :
    (mkLp p f hf : ℕ → ℝ) = f := rfl
@[simp] private lemma mul_linfty_apply (d₁ d₂ : ℓ^∞(ℕ, ℝ)) (k : ℕ) :
    (d₁ * d₂) k = d₁ k * d₂ k := rfl

/-- Hypothesis 2.1 (`\label{hyp:2.1}`): positive operator $A$ with discrete spectrum on $H$. -/
structure DiscretePositiveOperator (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  /-- Orthonormal eigenbasis `{e_k}_{k ∈ ℕ}` of `H`. -/
  basis : HilbertBasis ℕ ℝ H
  /-- Eigenvalues `0 < λ_0 ≤ λ_1 ≤ ⋯` (0-indexed: paper's `λ_{k+1}` is `eig k`). -/
  eig : ℕ → ℝ
  /-- Strict positivity `0 < λ_k`. -/
  eig_pos : ∀ k, 0 < eig k
  /-- Nondecreasing ordering `λ_0 ≤ λ_1 ≤ ⋯`. -/
  eig_mono : Monotone eig
  /-- Divergence `lim_{k → ∞} λ_k = +∞`. -/
  eig_tendsto : Tendsto eig atTop atTop

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma DiscretePositiveOperator.eig_nonneg (A : DiscretePositiveOperator H) (k : ℕ) :
    0 ≤ A.eig k := (A.eig_pos k).le
lemma DiscretePositiveOperator.eig_ne_zero (A : DiscretePositiveOperator H) (k : ℕ) :
    A.eig k ≠ 0 := (A.eig_pos k).ne'
lemma DiscretePositiveOperator.eig_zero_le (A : DiscretePositiveOperator H) (k : ℕ) :
    A.eig 0 ≤ A.eig k := A.eig_mono (Nat.zero_le k)

private def weightedSubmodule (b : HilbertBasis ℕ ℝ H) (w : ℕ → ℝ) : Submodule ℝ H where
  carrier := {x : H | Memℓp (fun k ↦ w k * b.repr x k) 2}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero, lp.coeFn_zero, Pi.zero_apply, mul_zero]
    exact zero_memℓp
  add_mem' hx hy := by
    simp only [Set.mem_ofPred_eq, map_add, lp.coeFn_add, Pi.add_apply, mul_add]; exact hx.add hy
  smul_mem' c {x} hx := by
    have h_eq : (fun k ↦ w k * b.repr (c • x) k) = c • fun k ↦ w k * b.repr x k := by
      ext k; simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [Set.mem_ofPred_eq, h_eq]; exact hx.const_smul c

/-- Domain submodule $D(A) = \{x \in H \mid (\lambda_k \langle e_k, x \rangle)_k \in \ell^2\}$. -/
def DiscretePositiveOperator.opADomain (A : DiscretePositiveOperator H) : Submodule ℝ H :=
  weightedSubmodule A.basis A.eig

@[simp] lemma DiscretePositiveOperator.mem_opADomain_iff (A : DiscretePositiveOperator H) {x : H} :
    x ∈ A.opADomain ↔ Memℓp (fun k ↦ A.eig k * A.basis.repr x k) 2 := by rfl

/-- Canonical unbounded operator $A : D(A) \subseteq H \to H$ (`LinearPMap`). -/
noncomputable def DiscretePositiveOperator.opA (A : DiscretePositiveOperator H) : H →ₗ.[ℝ] H where
  domain := A.opADomain
  toFun :=
    { toFun := fun x ↦ A.basis.repr.symm (mkLp 2 (fun k ↦ A.eig k * A.basis.repr x.1 k) x.2)
      map_add' := fun x y ↦ by
        rw [← map_add]; congr 1; apply lp.ext; funext k; simp [mkLp, mul_add]; rfl
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, ← map_smul]; congr 1; apply lp.ext; funext k
        simp only [mkLp, Submodule.coe_smul_of_tower, map_smul, lp.coeFn_smul]
        exact mul_left_comm _ _ _ }

@[simp] lemma DiscretePositiveOperator.opA_domain (A : DiscretePositiveOperator H) :
    A.opA.domain = A.opADomain := by rfl

lemma DiscretePositiveOperator.basis_mem_opADomain (A : DiscretePositiveOperator H) (k : ℕ) :
    A.basis k ∈ A.opA.domain := by
  rw [opA_domain, mem_opADomain_iff]
  have h_eq : (fun j ↦ A.eig j * A.basis.repr (A.basis k) j) =
      ⇑(lp.single 2 k (A.eig k) : ℓ²(ℕ, ℝ)) := by
    ext j; rw [A.basis.repr_self]; by_cases hjk : j = k <;> simp [lp.single_apply, hjk]
  rw [h_eq]; exact lp.memℓp _

/-- Eigenvalue action $A e_k = \lambda_k e_k$ on each basis vector (Hypothesis 2.1). -/
theorem DiscretePositiveOperator.opA_basis (A : DiscretePositiveOperator H) (k : ℕ) :
    A.opA ⟨A.basis k, A.basis_mem_opADomain k⟩ = A.eig k • A.basis k := by
  change A.basis.repr.symm (mkLp 2 _ (A.basis_mem_opADomain k)) = A.eig k • A.basis k
  have h_lp : mkLp 2 (fun j ↦ A.eig j * A.basis.repr (A.basis k) j) (A.basis_mem_opADomain k) =
      A.eig k • (lp.single 2 k (1 : ℝ) : ℓ²(ℕ, ℝ)) := by
    ext j; simp only [mkLp_coe, A.basis.repr_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hjk : j = k <;> simp [lp.single_apply, hjk]
  rw [h_lp, map_smul, A.basis.repr_symm_single]

end DiscreteOperator

/-! ### 2. Fractional Power Space $H^\sigma = D(A^\sigma)$ -/

section FractionalPowerSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def eigWeight (A : DiscretePositiveOperator H) (σ : ℝ) (k : ℕ) : ℝ :=
  (A.eig k) ^ (max σ 0)

private lemma eigWeight_pos (A : DiscretePositiveOperator H) (σ : ℝ) (k : ℕ) :
    0 < eigWeight A σ k := Real.rpow_pos_of_pos (A.eig_pos k) _

private lemma inv_eigWeight_le (A : DiscretePositiveOperator H) (σ : ℝ) (k : ℕ) :
    |(eigWeight A σ k)⁻¹| ≤ (A.eig 0) ^ (-max σ 0) := by
  rw [abs_of_pos (inv_pos.mpr (eigWeight_pos A σ k)), eigWeight, ← Real.rpow_neg (A.eig_nonneg k)]
  exact Real.rpow_le_rpow_of_nonpos (A.eig_pos 0) (A.eig_zero_le k)
    (neg_nonpos.mpr (le_max_right _ _))

private lemma memℓp_inv_eigWeight_mul (A : DiscretePositiveOperator H) (σ : ℝ) (w : ℓ²(ℕ, ℝ)) :
    Memℓp (fun k ↦ (eigWeight A σ k)⁻¹ * w k) 2 := by
  have h_bdd : Memℓp (fun k ↦ (eigWeight A σ k)⁻¹) ∞ := memℓp_infty ⟨(A.eig 0) ^ (-max σ 0), by
    rintro _ ⟨k, rfl⟩; simpa [Real.norm_eq_abs] using inv_eigWeight_le A σ k⟩
  have h_eq : (fun k ↦ (eigWeight A σ k)⁻¹ * w k) =
      ⇑(lp.diagonalCLM (p := 2) (mkLp ∞ _ h_bdd) w) := by ext k; simp
  rw [h_eq]; exact lp.memℓp _

/-- Domain submodule $D(A^\sigma) \subseteq H$ (Section 2.3, line 201), clamped via `max σ 0` for
$\sigma < 0$ so $D(A^\sigma)$ is unconditionally complete while agreeing with $\lambda_k^\sigma$
for all $\sigma \ge 0$. -/
noncomputable def fractionalDomainSubmodule (A : DiscretePositiveOperator H) (σ : ℝ) :
    Submodule ℝ H := weightedSubmodule A.basis (eigWeight A σ)

theorem mem_fractionalDomainSubmodule_iff (A : DiscretePositiveOperator H) {σ : ℝ} (hσ : 0 ≤ σ)
    {x : H} : x ∈ fractionalDomainSubmodule A σ ↔
      Memℓp (fun k ↦ (A.eig k) ^ σ * A.basis.repr x k) 2 := by
  change Memℓp (fun k ↦ eigWeight A σ k * A.basis.repr x k) 2 ↔ _
  simp_rw [eigWeight, max_eq_left hσ]

theorem opADomain_eq_fractionalDomainSubmodule_one (A : DiscretePositiveOperator H) :
    A.opA.domain = fractionalDomainSubmodule A 1 := by
  ext x; rw [A.opA_domain, A.mem_opADomain_iff, mem_fractionalDomainSubmodule_iff A zero_le_one]
  simp [Real.rpow_one]

/-- Fractional power space $H^\sigma = D(A^\sigma)$ with norm $\|u\|_\sigma = \|A^\sigma u\|$. -/
@[ext]
structure FractionalPowerSpace (A : DiscretePositiveOperator H) (σ : ℝ) where
  /-- Underlying vector in `H`. -/
  val : H
  /-- Spectral summability `val ∈ fractionalDomainSubmodule A σ`. -/
  property : val ∈ fractionalDomainSubmodule A σ

instance instZeroFractionalPowerSpace (A : DiscretePositiveOperator H) (σ : ℝ) :
    Zero (FractionalPowerSpace A σ) := ⟨⟨0, (fractionalDomainSubmodule A σ).zero_mem⟩⟩
instance instAddFractionalPowerSpace (A : DiscretePositiveOperator H) (σ : ℝ) :
    Add (FractionalPowerSpace A σ) :=
  ⟨fun u v ↦ ⟨u.val + v.val, (fractionalDomainSubmodule A σ).add_mem u.property v.property⟩⟩
instance instNegFractionalPowerSpace (A : DiscretePositiveOperator H) (σ : ℝ) :
    Neg (FractionalPowerSpace A σ) :=
  ⟨fun u ↦ ⟨-u.val, (fractionalDomainSubmodule A σ).neg_mem u.property⟩⟩
instance instSubFractionalPowerSpace (A : DiscretePositiveOperator H) (σ : ℝ) :
    Sub (FractionalPowerSpace A σ) :=
  ⟨fun u v ↦ ⟨u.val - v.val, (fractionalDomainSubmodule A σ).sub_mem u.property v.property⟩⟩
instance instSMulRealFractionalPowerSpace (A : DiscretePositiveOperator H) (σ : ℝ) :
    SMul ℝ (FractionalPowerSpace A σ) :=
  ⟨fun c u ↦ ⟨c • u.val, (fractionalDomainSubmodule A σ).smul_mem c u.property⟩⟩

@[simp] lemma FractionalPowerSpace.val_zero {A : DiscretePositiveOperator H} {σ : ℝ} :
    (0 : FractionalPowerSpace A σ).val = 0 := by rfl
@[simp] lemma FractionalPowerSpace.val_add {A : DiscretePositiveOperator H} {σ : ℝ}
    (u v : FractionalPowerSpace A σ) : (u + v).val = u.val + v.val := by rfl
@[simp] lemma FractionalPowerSpace.val_neg {A : DiscretePositiveOperator H} {σ : ℝ}
    (u : FractionalPowerSpace A σ) : (-u).val = -u.val := by rfl
@[simp] lemma FractionalPowerSpace.val_sub {A : DiscretePositiveOperator H} {σ : ℝ}
    (u v : FractionalPowerSpace A σ) : (u - v).val = u.val - v.val := by rfl
@[simp] lemma FractionalPowerSpace.val_smul {A : DiscretePositiveOperator H} {σ : ℝ}
    (c : ℝ) (u : FractionalPowerSpace A σ) : (c • u).val = c • u.val := by rfl

instance instAddCommGroupFractionalPowerSpace (A : DiscretePositiveOperator H) (σ : ℝ) :
    AddCommGroup (FractionalPowerSpace A σ) where
  add_assoc u v w := by ext; exact add_assoc u.val v.val w.val
  zero_add u := by ext; exact zero_add u.val
  add_zero u := by ext; exact add_zero u.val
  nsmul n u := ⟨n • u.val, by
    simpa [Nat.cast_smul_eq_nsmul] using
      (fractionalDomainSubmodule A σ).smul_mem (n : ℝ) u.property⟩
  nsmul_zero u := by ext; exact zero_nsmul u.val
  nsmul_succ n u := by ext; exact succ_nsmul u.val n
  zsmul n u := ⟨n • u.val, by
    simpa [Int.cast_smul_eq_zsmul] using
      (fractionalDomainSubmodule A σ).smul_mem (n : ℝ) u.property⟩
  zsmul_zero' u := by ext; exact zero_zsmul u.val
  zsmul_succ' n u := by ext; exact SubNegMonoid.zsmul_succ' n u.val
  zsmul_neg' n u := by ext; exact SubNegMonoid.zsmul_neg' n u.val
  neg_add_cancel u := by ext; exact neg_add_cancel u.val
  add_comm u v := by ext; exact add_comm u.val v.val
  sub_eq_add_neg u v := by ext; exact sub_eq_add_neg u.val v.val

instance instModuleFractionalPowerSpace (A : DiscretePositiveOperator H) (σ : ℝ) :
    Module ℝ (FractionalPowerSpace A σ) where
  one_smul u := by ext; exact one_smul ℝ u.val
  mul_smul a b u := by ext; exact mul_smul a b u.val
  smul_zero a := by ext; exact smul_zero a
  smul_add a u v := by ext; exact smul_add a u.val v.val
  add_smul a b u := by ext; exact add_smul a b u.val
  zero_smul u := by ext; exact zero_smul ℝ u.val

/-- Linear bijection $A^\sigma : D(A^\sigma) \simeq_{\mathbb{R}} H$. -/
noncomputable def fracPowerEquiv (A : DiscretePositiveOperator H) (σ : ℝ) :
    FractionalPowerSpace A σ ≃ₗ[ℝ] H where
  toFun u := A.basis.repr.symm (mkLp 2 (fun k ↦ eigWeight A σ k * A.basis.repr u.val k) u.property)
  map_add' u v := by rw [← map_add]; congr 1; apply lp.ext; funext k; simp [mkLp, mul_add]; rfl
  map_smul' c u := by
    simp only [RingHom.id_apply, ← map_smul]; congr 1; apply lp.ext; funext k
    simp only [mkLp, FractionalPowerSpace.val_smul, map_smul, lp.coeFn_smul]
    exact mul_left_comm _ _ _
  invFun y :=
    let hw := memℓp_inv_eigWeight_mul A σ (A.basis.repr y)
    ⟨A.basis.repr.symm (mkLp 2 (fun k ↦ (eigWeight A σ k)⁻¹ * A.basis.repr y k) hw), by
      change Memℓp _ 2
      have h_eq : (fun k ↦ eigWeight A σ k * A.basis.repr
          (A.basis.repr.symm (mkLp 2 (fun j ↦ (eigWeight A σ j)⁻¹ * A.basis.repr y j) hw)) k) =
          ⇑(A.basis.repr y) := by
        ext k; simp only [LinearIsometryEquiv.apply_symm_apply, mkLp_coe]
        exact mul_inv_cancel_left₀ (eigWeight_pos A σ k).ne' (A.basis.repr y k)
      rw [h_eq]; exact lp.memℓp (A.basis.repr y)⟩
  left_inv u := by
    ext; apply A.basis.repr.injective; apply lp.ext; funext k
    simp only [LinearIsometryEquiv.apply_symm_apply, mkLp_coe]
    exact inv_mul_cancel_left₀ (eigWeight_pos A σ k).ne' (A.basis.repr u.val k)
  right_inv y := by
    apply A.basis.repr.injective; apply lp.ext; funext k
    simp only [LinearIsometryEquiv.apply_symm_apply, mkLp_coe]
    exact mul_inv_cancel_left₀ (eigWeight_pos A σ k).ne' (A.basis.repr y k)

noncomputable instance instNormedAddCommGroupFractionalPowerSpace
    (A : DiscretePositiveOperator H) (σ : ℝ) : NormedAddCommGroup (FractionalPowerSpace A σ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u ↦ ‖fracPowerEquiv A σ u‖
      map_zero' := by simp
      neg' := fun u ↦ by simp
      add_le' := fun u v ↦ by simpa only [map_add] using norm_add_le _ _
      eq_zero_of_map_eq_zero' := fun u hu ↦
        (fracPowerEquiv A σ).map_eq_zero_iff.mp (norm_eq_zero.mp hu) }

noncomputable instance instInnerProductSpaceFractionalPowerSpace
    (A : DiscretePositiveOperator H) (σ : ℝ) : InnerProductSpace ℝ (FractionalPowerSpace A σ) where
  norm_smul_le c u := by
    change ‖fracPowerEquiv A σ (c • u)‖ ≤ ‖c‖ * ‖fracPowerEquiv A σ u‖; rw [map_smul, norm_smul]
  inner u v := ⟪fracPowerEquiv A σ u, fracPowerEquiv A σ v⟫
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (fracPowerEquiv A σ u)
  conj_inner_symm u v := by
    simpa using real_inner_comm (fracPowerEquiv A σ u) (fracPowerEquiv A σ v)
  add_left u v w := by
    change ⟪fracPowerEquiv A σ (u + v), fracPowerEquiv A σ w⟫ = _; rw [map_add, inner_add_left]
  smul_left u v c := by
    change ⟪fracPowerEquiv A σ (c • u), fracPowerEquiv A σ v⟫ = _; rw [map_smul, inner_smul_left]

/-- Linear isometric equivalence $A^\sigma : D(A^\sigma) \simeq_{\ell i} H$. -/
noncomputable def fracPowerIso (A : DiscretePositiveOperator H) (σ : ℝ) :
    FractionalPowerSpace A σ ≃ₗᵢ[ℝ] H := { fracPowerEquiv A σ with norm_map' := fun _ ↦ rfl }

@[simp] lemma coe_fracPowerIso (A : DiscretePositiveOperator H) (σ : ℝ) :
    (fracPowerIso A σ : FractionalPowerSpace A σ → H) = fracPowerEquiv A σ := by rfl
theorem FractionalPowerSpace.norm_def {A : DiscretePositiveOperator H} {σ : ℝ}
    (u : FractionalPowerSpace A σ) : ‖u‖ = ‖fracPowerIso A σ u‖ := by rfl
theorem FractionalPowerSpace.inner_def {A : DiscretePositiveOperator H} {σ : ℝ}
    (u v : FractionalPowerSpace A σ) : ⟪u, v⟫ = ⟪fracPowerIso A σ u, fracPowerIso A σ v⟫ := by rfl

/-- Composite linear isometry $D(A^\sigma) \simeq_{\ell i} \ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def fracPowerL2Iso (A : DiscretePositiveOperator H) (σ : ℝ) :
    FractionalPowerSpace A σ ≃ₗᵢ[ℝ] ℓ²(ℕ, ℝ) := (fracPowerIso A σ).trans A.basis.repr

@[simp] lemma fracPowerL2Iso_apply (A : DiscretePositiveOperator H) (σ : ℝ)
    (u : FractionalPowerSpace A σ) (k : ℕ) :
    fracPowerL2Iso A σ u k = (A.eig k) ^ (max σ 0) * A.basis.repr u.val k := by
  change A.basis.repr (A.basis.repr.symm (mkLp 2 _ u.property)) k = _; simp [eigWeight]

lemma fracPowerL2Iso_apply_of_nonneg (A : DiscretePositiveOperator H) {σ : ℝ} (hσ : 0 ≤ σ)
    (u : FractionalPowerSpace A σ) (k : ℕ) :
    fracPowerL2Iso A σ u k = (A.eig k) ^ σ * A.basis.repr u.val k := by
  rw [fracPowerL2Iso_apply, max_eq_left hσ]

instance instCompleteSpaceFractionalPowerSpace (A : DiscretePositiveOperator H) (σ : ℝ) :
    CompleteSpace (FractionalPowerSpace A σ) :=
  (fracPowerL2Iso A σ).toIsometryEquiv.completeSpace_iff.mpr inferInstance

instance instSeparableSpaceFractionalPowerSpace (A : DiscretePositiveOperator H) (σ : ℝ) :
    TopologicalSpace.SeparableSpace (FractionalPowerSpace A σ) := by
  have _ : TopologicalSpace.SeparableSpace ℓ²(ℕ, ℝ) := lp.separableSpace (by norm_num)
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense ℓ²(ℕ, ℝ)
  exact ⟨(fracPowerL2Iso A σ).symm '' s, hs_count.image _,
    (fracPowerL2Iso A σ).symm.surjective.denseRange.dense_image
      (fracPowerL2Iso A σ).symm.continuous hs_dense⟩

instance instSecondCountableTopologyFractionalPowerSpace (A : DiscretePositiveOperator H) (σ : ℝ) :
    SecondCountableTopology (FractionalPowerSpace A σ) :=
  UniformSpace.secondCountable_of_separable (FractionalPowerSpace A σ)
noncomputable instance instMeasurableSpaceFractionalPowerSpace
    (A : DiscretePositiveOperator H) (σ : ℝ) : MeasurableSpace (FractionalPowerSpace A σ) :=
  borel (FractionalPowerSpace A σ)
instance instBorelSpaceFractionalPowerSpace (A : DiscretePositiveOperator H) (σ : ℝ) :
    BorelSpace (FractionalPowerSpace A σ) := ⟨rfl⟩

/-- Continuous linear inclusion $D(A^\sigma) \hookrightarrow H$ for $\sigma \ge 0$. -/
noncomputable def inclH (A : DiscretePositiveOperator H) {σ : ℝ} (hσ : 0 ≤ σ) :
    FractionalPowerSpace A σ →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := FractionalPowerSpace.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    ((A.eig 0) ^ (-σ))
    (fun u ↦ by
      have h_bdd : Memℓp (fun k ↦ (eigWeight A σ k)⁻¹) ∞ := memℓp_infty ⟨(A.eig 0) ^ (-max σ 0), by
        rintro _ ⟨k, rfl⟩; simpa [Real.norm_eq_abs] using inv_eigWeight_le A σ k⟩
      let d : ℓ^∞(ℕ, ℝ) := mkLp ∞ _ h_bdd
      have h_eq : A.basis.repr u.val = lp.diagonalCLM (p := 2) d (fracPowerL2Iso A σ u) := by
        ext k; simp only [lp.diagonalCLM_apply, fracPowerL2Iso_apply, d, mkLp_coe]
        exact (inv_mul_cancel_left₀ (eigWeight_pos A σ k).ne' _).symm
      have hd_norm : ‖d‖ ≤ (A.eig 0) ^ (-σ) := by
        rw [← max_eq_left hσ]
        refine lp.norm_le_of_forall_le (Real.rpow_nonneg (A.eig_nonneg 0) _) fun k ↦ ?_
        simpa [d, mkLp_coe, Real.norm_eq_abs] using inv_eigWeight_le A σ k
      calc ‖u.val‖ = ‖A.basis.repr u.val‖ := (A.basis.repr.norm_map u.val).symm
        _ = ‖lp.diagonalCLM (p := 2) d (fracPowerL2Iso A σ u)‖ := by rw [h_eq]
        _ ≤ ‖lp.diagonalCLM (p := 2) d‖ * ‖fracPowerL2Iso A σ u‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖d‖ * ‖u‖ := by rw [lp.norm_diagonalCLM, (fracPowerL2Iso A σ).norm_map]
        _ ≤ (A.eig 0) ^ (-σ) * ‖u‖ := mul_le_mul_of_nonneg_right hd_norm (norm_nonneg u))

@[simp] theorem inclH_val (A : DiscretePositiveOperator H) {σ : ℝ} (hσ : 0 ≤ σ)
    (u : FractionalPowerSpace A σ) : inclH A hσ u = u.val := by rfl

theorem norm_inclH_le (A : DiscretePositiveOperator H) {σ : ℝ} (hσ : 0 ≤ σ)
    (u : FractionalPowerSpace A σ) : ‖inclH A hσ u‖ ≤ (A.eig 0) ^ (-σ) * ‖u‖ :=
  (inclH A hσ).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (A.eig_nonneg 0) _) _) u

/-- Lift of the $k$-th eigenvector $e_k$ into $D(A^\sigma)$. -/
noncomputable def basisFrac (A : DiscretePositiveOperator H) (σ : ℝ) (k : ℕ) :
    FractionalPowerSpace A σ where
  val := A.basis k
  property := by
    change Memℓp _ 2
    have h_eq : (fun j ↦ eigWeight A σ j * A.basis.repr (A.basis k) j) =
        ⇑(lp.single 2 k (eigWeight A σ k) : ℓ²(ℕ, ℝ)) := by
      ext j; rw [A.basis.repr_self]; by_cases hjk : j = k <;> simp [lp.single_apply, hjk]
    rw [h_eq]; exact lp.memℓp _

@[simp] theorem val_basisFrac (A : DiscretePositiveOperator H) (σ : ℝ) (k : ℕ) :
    (basisFrac A σ k).val = A.basis k := by rfl

theorem norm_basisFrac (A : DiscretePositiveOperator H) {σ : ℝ} (hσ : 0 ≤ σ) (k : ℕ) :
    ‖basisFrac A σ k‖ = (A.eig k) ^ σ := by
  have h_iso : fracPowerL2Iso A σ (basisFrac A σ k) =
      (lp.single 2 k ((A.eig k) ^ (max σ 0)) : ℓ²(ℕ, ℝ)) := by
    ext j; rw [fracPowerL2Iso_apply, val_basisFrac, A.basis.repr_self]
    by_cases hjk : j = k <;> simp [lp.single_apply, hjk]
  rw [← (fracPowerL2Iso A σ).norm_map, h_iso, max_eq_left hσ,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (A.eig_nonneg k) _)]

end FractionalPowerSpace

/-! ### 3. Spectral Projections $P_N, Q_N$ and Semigroup Propagators -/

section ProjectionsAndPropagators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def liftDiagOnFrac (A : DiscretePositiveOperator H) (σ : ℝ) (d : ℓ^∞(ℕ, ℝ)) :
    FractionalPowerSpace A σ →L[ℝ] FractionalPowerSpace A σ :=
  ((fracPowerL2Iso A σ).symm.toContinuousLinearEquiv : ℓ²(ℕ, ℝ) →L[ℝ] FractionalPowerSpace A σ).comp
    ((lp.diagonalCLM (p := 2) d).comp
      ((fracPowerL2Iso A σ).toContinuousLinearEquiv : FractionalPowerSpace A σ →L[ℝ] ℓ²(ℕ, ℝ)))

private noncomputable def liftDiagFromH (A : DiscretePositiveOperator H) (σ : ℝ) (d : ℓ^∞(ℕ, ℝ)) :
    H →L[ℝ] FractionalPowerSpace A σ :=
  ((fracPowerL2Iso A σ).symm.toContinuousLinearEquiv : ℓ²(ℕ, ℝ) →L[ℝ] FractionalPowerSpace A σ).comp
    ((lp.diagonalCLM (p := 2) d).comp (A.basis.repr.toContinuousLinearEquiv : H →L[ℝ] ℓ²(ℕ, ℝ)))

@[simp] private lemma fracPowerL2Iso_liftDiagOnFrac (A : DiscretePositiveOperator H) (σ : ℝ)
    (d : ℓ^∞(ℕ, ℝ)) (u : FractionalPowerSpace A σ) :
    fracPowerL2Iso A σ (liftDiagOnFrac A σ d u) =
      lp.diagonalCLM (p := 2) d (fracPowerL2Iso A σ u) := by simp [liftDiagOnFrac]

@[simp] private lemma fracPowerL2Iso_liftDiagFromH (A : DiscretePositiveOperator H) (σ : ℝ)
    (d : ℓ^∞(ℕ, ℝ)) (y : H) :
    fracPowerL2Iso A σ (liftDiagFromH A σ d y) = lp.diagonalCLM (p := 2) d (A.basis.repr y) := by
  simp [liftDiagFromH]

private lemma liftDiagOnFrac_comp (A : DiscretePositiveOperator H) (σ : ℝ) (d₁ d₂ : ℓ^∞(ℕ, ℝ)) :
    (liftDiagOnFrac A σ d₁).comp (liftDiagOnFrac A σ d₂) = liftDiagOnFrac A σ (d₁ * d₂) := by
  ext u : 1; apply (fracPowerL2Iso A σ).injective; apply lp.ext; funext k; simp [mul_assoc]

private lemma liftDiagOnFrac_comp_fromH (A : DiscretePositiveOperator H) (σ : ℝ)
    (d₁ d₂ : ℓ^∞(ℕ, ℝ)) :
    (liftDiagOnFrac A σ d₁).comp (liftDiagFromH A σ d₂) = liftDiagFromH A σ (d₁ * d₂) := by
  ext y : 1; apply (fracPowerL2Iso A σ).injective; apply lp.ext; funext k; simp [mul_assoc]

private lemma norm_liftDiagOnFrac_le (A : DiscretePositiveOperator H) (σ : ℝ) (d : ℓ^∞(ℕ, ℝ))
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ k, |d k| ≤ C) : ‖liftDiagOnFrac A σ d‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  calc ‖liftDiagOnFrac A σ d u‖ = ‖lp.diagonalCLM (p := 2) d (fracPowerL2Iso A σ u)‖ := by
        rw [← (fracPowerL2Iso A σ).norm_map, fracPowerL2Iso_liftDiagOnFrac]
    _ ≤ ‖lp.diagonalCLM (p := 2) d‖ * ‖fracPowerL2Iso A σ u‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖d‖ * ‖u‖ := by rw [lp.norm_diagonalCLM, (fracPowerL2Iso A σ).norm_map]
    _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_right
        (lp.norm_le_of_forall_le hC fun k ↦ by simpa [Real.norm_eq_abs] using hd k) (norm_nonneg u)

private lemma norm_liftDiagFromH_le (A : DiscretePositiveOperator H) (σ : ℝ) (d : ℓ^∞(ℕ, ℝ))
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ k, |d k| ≤ C) : ‖liftDiagFromH A σ d‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun y ↦ ?_
  calc ‖liftDiagFromH A σ d y‖ = ‖lp.diagonalCLM (p := 2) d (A.basis.repr y)‖ := by
        rw [← (fracPowerL2Iso A σ).norm_map, fracPowerL2Iso_liftDiagFromH]
    _ ≤ ‖lp.diagonalCLM (p := 2) d‖ * ‖A.basis.repr y‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖d‖ * ‖y‖ := by rw [lp.norm_diagonalCLM, A.basis.repr.norm_map]
    _ ≤ C * ‖y‖ := mul_le_mul_of_nonneg_right
        (lp.norm_le_of_forall_le hC fun k ↦ by simpa [Real.norm_eq_abs] using hd k) (norm_nonneg y)

private lemma tendsto_diagonalCLM_apply {α : Type*} {l : Filter α} {d : α → ℓ^∞(ℕ, ℝ)}
    {d₀ : ℓ^∞(ℕ, ℝ)} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ᶠ a in l, ∀ k, |d a k| ≤ C)
    (hpt : ∀ k, Tendsto (fun a ↦ d a k) l (𝓝 (d₀ k))) (w : ℓ²(ℕ, ℝ)) :
    Tendsto (fun a ↦ lp.diagonalCLM (p := 2) (d a) w) l (𝓝 (lp.diagonalCLM (p := 2) d₀ w)) := by
  refine lp.tendsto_apply_of_tendsto_apply_single (by norm_num) (hC.mono fun a ha ↦ by
    rw [lp.norm_diagonalCLM]
    exact lp.norm_le_of_forall_le hC0 fun k ↦ by simpa [Real.norm_eq_abs] using ha k)
    (fun k x ↦ ?_) w
  let S := lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 k
  have hS : ∀ b : ℓ^∞(ℕ, ℝ), lp.diagonalCLM (p := 2) b (lp.single 2 k x) = S (b k * x) :=
    fun b ↦ by simp [S]
  simp_rw [hS]; exact (S.continuous.tendsto _).comp ((hpt k).mul_const x)

private noncomputable def mkRangeLpInfty (N : ℕ) (f : ℕ → ℝ) : ℓ^∞(ℕ, ℝ) :=
  ∑ k ∈ Finset.range N, f k • (lp.single ∞ k (1 : ℝ) : ℓ^∞(ℕ, ℝ))

@[simp] private lemma mkRangeLpInfty_apply (N : ℕ) (f : ℕ → ℝ) (k : ℕ) :
    mkRangeLpInfty N f k = if k < N then f k else 0 := by
  simp only [mkRangeLpInfty, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.single_apply, smul_eq_mul]
  by_cases hk : k < N
  · rw [Finset.sum_eq_single k]; · simp [hk]
    · intro j _ hjk; simp [hjk.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj ↦ by
      simp [show k ≠ j from fun h ↦ hk (h ▸ Finset.mem_range.mp hj)]

private noncomputable def lowMask (N : ℕ) : ℓ^∞(ℕ, ℝ) := mkRangeLpInfty N (fun _ ↦ 1)
private noncomputable def highMask (N : ℕ) : ℓ^∞(ℕ, ℝ) :=
  mkLp ∞ (fun k ↦ if N ≤ k then 1 else 0)
    (memℓp_infty ⟨1, by rintro _ ⟨k, rfl⟩; dsimp; split_ifs <;> norm_num⟩)

/-- Orthogonal projection $P_N$ onto the first $N$ eigenmodes in $D(A^\sigma)$ (Section 2.3). -/
noncomputable def projP (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) :
    FractionalPowerSpace A σ →L[ℝ] FractionalPowerSpace A σ :=
  ((fracPowerL2Iso A σ).symm.toContinuousLinearEquiv : ℓ²(ℕ, ℝ) →L[ℝ] FractionalPowerSpace A σ).comp
    ((lp.diagonalTruncation (p := 2) (1 : ℓ^∞(ℕ, ℝ)) (Finset.range N)).comp
      ((fracPowerL2Iso A σ).toContinuousLinearEquiv : FractionalPowerSpace A σ →L[ℝ] ℓ²(ℕ, ℝ)))

/-- Complementary orthogonal projection $Q_N = I - P_N$ onto modes $k \ge N$ (Section 2.3). -/
noncomputable def projQ (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) :
    FractionalPowerSpace A σ →L[ℝ] FractionalPowerSpace A σ :=
  ContinuousLinearMap.id ℝ (FractionalPowerSpace A σ) - projP A σ N

private lemma projP_eq_liftDiag (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) :
    projP A σ N = liftDiagOnFrac A σ (lowMask N) := by
  ext u : 1; apply (fracPowerL2Iso A σ).injective; apply lp.ext; funext k
  simp [projP, liftDiagOnFrac, lowMask, Finset.mem_range]

private lemma projQ_eq_liftDiag (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) :
    projQ A σ N = liftDiagOnFrac A σ (highMask N) := by
  ext u : 1; apply (fracPowerL2Iso A σ).injective; apply lp.ext; funext k
  simp only [projQ, sub_apply, ContinuousLinearMap.id_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
    projP_eq_liftDiag, fracPowerL2Iso_liftDiagOnFrac, lp.diagonalCLM_apply, lowMask, highMask,
    mkRangeLpInfty_apply, mkLp_coe]
  by_cases hk : k < N <;> simp [hk, not_le.mpr, le_of_not_gt]

@[simp] theorem projP_add_projQ (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (u : FractionalPowerSpace A σ) : projP A σ N u + projQ A σ N u = u := add_sub_cancel _ _

@[simp] theorem projP_idem (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (u : FractionalPowerSpace A σ) : projP A σ N (projP A σ N u) = projP A σ N u := by
  have h : (projP A σ N).comp (projP A σ N) = projP A σ N := by
    rw [projP_eq_liftDiag, liftDiagOnFrac_comp]; congr 1; apply lp.ext; funext k
    simp only [mul_linfty_apply, lowMask, mkRangeLpInfty_apply]; split_ifs <;> ring
  exact DFunLike.congr_fun h u

@[simp] theorem projQ_idem (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (u : FractionalPowerSpace A σ) : projQ A σ N (projQ A σ N u) = projQ A σ N u := by
  have h : (projQ A σ N).comp (projQ A σ N) = projQ A σ N := by
    rw [projQ_eq_liftDiag, liftDiagOnFrac_comp]; congr 1; apply lp.ext; funext k
    simp only [mul_linfty_apply, highMask, mkLp_coe]; split_ifs <;> ring
  exact DFunLike.congr_fun h u

@[simp] theorem projP_projQ (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (u : FractionalPowerSpace A σ) : projP A σ N (projQ A σ N u) = 0 := by
  rw [projQ, sub_apply, map_sub, ContinuousLinearMap.id_apply, projP_idem, sub_self]

@[simp] theorem projQ_projP (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (u : FractionalPowerSpace A σ) : projQ A σ N (projP A σ N u) = 0 := by
  rw [projQ, sub_apply, ContinuousLinearMap.id_apply, projP_idem, sub_self]

theorem norm_projP_le_one (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) :
    ‖projP A σ N‖ ≤ 1 := by
  rw [projP_eq_liftDiag]; exact norm_liftDiagOnFrac_le A σ _ zero_le_one fun k ↦ by
    simp only [lowMask, mkRangeLpInfty_apply]; split_ifs <;> norm_num

theorem norm_projQ_le_one (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) :
    ‖projQ A σ N‖ ≤ 1 := by
  rw [projQ_eq_liftDiag]; exact norm_liftDiagOnFrac_le A σ _ zero_le_one fun k ↦ by
    simp only [highMask, mkLp_coe]; split_ifs <;> norm_num

/-- Finite-dimensional low-mode subspace $P_N D(A^\sigma)$. -/
noncomputable def lowModeSubspace (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) :
    Submodule ℝ (FractionalPowerSpace A σ) := LinearMap.range (projP A σ N).toLinearMap

/-- Complementary high-mode subspace $Q_N D(A^\sigma)$. -/
noncomputable def highModeSubspace (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) :
    Submodule ℝ (FractionalPowerSpace A σ) := LinearMap.range (projQ A σ N).toLinearMap

lemma mem_lowModeSubspace_iff {A : DiscretePositiveOperator H} {σ : ℝ} {N : ℕ}
    {u : FractionalPowerSpace A σ} : u ∈ lowModeSubspace A σ N ↔ projP A σ N u = u :=
  ⟨by rintro ⟨v, rfl⟩; exact projP_idem A σ N v, fun hu ↦ ⟨u, hu⟩⟩
lemma mem_highModeSubspace_iff {A : DiscretePositiveOperator H} {σ : ℝ} {N : ℕ}
    {u : FractionalPowerSpace A σ} : u ∈ highModeSubspace A σ N ↔ projQ A σ N u = u :=
  ⟨by rintro ⟨v, rfl⟩; exact projQ_idem A σ N v, fun hu ↦ ⟨u, hu⟩⟩

theorem isCompl_low_high (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) :
    IsCompl (lowModeSubspace A σ N) (highModeSubspace A σ N) where
  disjoint := by
    rw [Submodule.disjoint_def]; intro u hl hh
    rw [← mem_lowModeSubspace_iff.mp hl, ← mem_highModeSubspace_iff.mp hh, projP_projQ]
  codisjoint := by
    rw [codisjoint_iff_le_sup]; intro u _
    rw [← projP_add_projQ A σ N u]; exact Submodule.add_mem_sup ⟨u, rfl⟩ ⟨u, rfl⟩

/-- Coordinate linear equivalence
$P_N D(A^\sigma) \simeq_{\mathbb{R}} (\mathrm{Fin}\,N \to \mathbb{R})$. -/
noncomputable def lowModeEquivFin (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) :
    lowModeSubspace A σ N ≃ₗ[ℝ] (Fin N → ℝ) where
  toFun ξ i := fracPowerL2Iso A σ ξ.1 i.1
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  invFun c := ⟨(fracPowerL2Iso A σ).symm
      (∑ i : Fin N, c i • (lp.single 2 i.1 (1 : ℝ) : ℓ²(ℕ, ℝ))), by
    rw [mem_lowModeSubspace_iff]; apply (fracPowerL2Iso A σ).injective
    rw [projP_eq_liftDiag, fracPowerL2Iso_liftDiagOnFrac, LinearIsometryEquiv.apply_symm_apply]
    apply lp.ext; funext k
    simp only [lp.diagonalCLM_apply, lowMask, mkRangeLpInfty_apply, lp.coeFn_sum, Finset.sum_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k < N
    · simp [hk]
    · simp only [hk, ↓reduceIte, zero_mul]; symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [lp.single_apply, show k ≠ i.1 from fun h ↦ hk (h ▸ i.2)]⟩
  left_inv ξ := by
    ext : 1; apply (fracPowerL2Iso A σ).injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← mem_lowModeSubspace_iff.mp ξ.2]; symm
    change fracPowerL2Iso A σ ((fracPowerL2Iso A σ).symm
      (lp.diagonalTruncation (p := 2) 1 (Finset.range N) (fracPowerL2Iso A σ ξ.1))) = _
    rw [LinearIsometryEquiv.apply_symm_apply, lp.diagonalTruncation_apply_eq_sum_single,
      ← Fin.sum_univ_eq_sum_range]; simp
  right_inv c := by
    ext i; change fracPowerL2Iso A σ ((fracPowerL2Iso A σ).symm _) i.1 = c i
    rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]; · simp [lp.single_apply]
    · intro j _ hji; simp [lp.single_apply, Fin.val_ne_of_ne hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi

instance finiteDimensional_lowModeSubspace (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) :
    FiniteDimensional ℝ (lowModeSubspace A σ N) := Module.Finite.equiv (lowModeEquivFin A σ N).symm
instance separableSpace_lowModeSubspace (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) :
    TopologicalSpace.SeparableSpace (lowModeSubspace A σ N) :=
  TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- Bounded projection onto the subtype `lowModeSubspace A σ N`. -/
noncomputable def projPSub (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) :
    FractionalPowerSpace A σ →L[ℝ] lowModeSubspace A σ N :=
  (projP A σ N).codRestrict (lowModeSubspace A σ N) fun u ↦ ⟨u, rfl⟩
/-- Bounded projection onto the subtype `highModeSubspace A σ N`. -/
noncomputable def projQSub (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) :
    FractionalPowerSpace A σ →L[ℝ] highModeSubspace A σ N :=
  (projQ A σ N).codRestrict (highModeSubspace A σ N) fun u ↦ ⟨u, rfl⟩

@[simp] theorem coe_projPSub (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (u : FractionalPowerSpace A σ) :
    (projPSub A σ N u : FractionalPowerSpace A σ) = projP A σ N u := by rfl
@[simp] theorem coe_projQSub (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (u : FractionalPowerSpace A σ) :
    (projQSub A σ N u : FractionalPowerSpace A σ) = projQ A σ N u := by rfl
@[simp] theorem projPSub_coe_low (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (ξ : lowModeSubspace A σ N) : projPSub A σ N (ξ : FractionalPowerSpace A σ) = ξ :=
  Subtype.ext (mem_lowModeSubspace_iff.mp ξ.2)
@[simp] theorem projPSub_coe_high (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (η : highModeSubspace A σ N) : projPSub A σ N (η : FractionalPowerSpace A σ) = 0 :=
  Subtype.ext <| by
    rw [coe_projPSub, Submodule.coe_zero, ← mem_highModeSubspace_iff.mp η.2, projP_projQ]
@[simp] theorem projQSub_coe_high (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (η : highModeSubspace A σ N) : projQSub A σ N (η : FractionalPowerSpace A σ) = η :=
  Subtype.ext (mem_highModeSubspace_iff.mp η.2)
@[simp] theorem projQSub_coe_low (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (ξ : lowModeSubspace A σ N) : projQSub A σ N (ξ : FractionalPowerSpace A σ) = 0 :=
  Subtype.ext <| by
    rw [coe_projQSub, Submodule.coe_zero, ← mem_lowModeSubspace_iff.mp ξ.2, projQ_projP]

private lemma rpow_mul_exp_le_high {σ μ lam t : ℝ} (hσ : 0 ≤ σ) (hμ : 0 < μ) (hlam : μ ≤ lam)
    (ht : 0 < t) : lam ^ σ * Real.exp (-lam * t) ≤ ((σ / t) ^ σ + μ ^ σ) * Real.exp (-μ * t) := by
  have hlam0 : 0 < lam := lt_of_lt_of_le hμ hlam
  have hst_nn : 0 ≤ (σ / t) ^ σ := Real.rpow_nonneg (div_nonneg hσ ht.le) _
  have hμ_nn : 0 ≤ μ ^ σ := Real.rpow_nonneg hμ.le _
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · simp only [Real.rpow_zero, one_mul]
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans
      (le_mul_of_one_le_left (Real.exp_nonneg _) (by norm_num))
  · by_cases h_le : lam ≤ σ / t
    · exact mul_le_mul ((Real.rpow_le_rpow hlam0.le h_le hσ).trans (le_add_of_nonneg_right hμ_nn))
        (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _) (add_nonneg hst_nn hμ_nn)
    · push Not at h_le
      let m := max μ (σ / t)
      have hm_pos : 0 < m := lt_of_lt_of_le hμ (le_max_left _ _)
      have hm_le : m ≤ lam := max_le hlam h_le.le
      have h_div : lam / m ≤ Real.exp ((lam - m) / m) := by
        rw [show lam / m = (lam - m) / m + 1 by field_simp; ring]; exact Real.add_one_le_exp _
      have h_rpow : (lam / m) ^ σ ≤ Real.exp (lam * t - m * t) := by
        calc (lam / m) ^ σ ≤ (Real.exp ((lam - m) / m)) ^ σ :=
              Real.rpow_le_rpow (div_nonneg hlam0.le hm_pos.le) h_div hσ
          _ = Real.exp (((lam - m) / m) * σ) := (Real.exp_mul _ _).symm
          _ ≤ Real.exp (lam * t - m * t) := by
              rw [Real.exp_le_exp]
              have hσm : σ / m ≤ t := (div_le_iff₀ hm_pos).mpr
                ((div_le_iff₀ ht).mp (le_max_right μ (σ / t)) |>.trans_eq (mul_comm _ _))
              calc (lam - m) / m * σ = (lam - m) * (σ / m) := by ring
                _ ≤ (lam - m) * t := mul_le_mul_of_nonneg_left hσm (sub_nonneg.mpr hm_le)
                _ = lam * t - m * t := by ring
      rw [Real.div_rpow hlam0.le hm_pos.le] at h_rpow
      have h_step : lam ^ σ * Real.exp (-lam * t) ≤ m ^ σ * Real.exp (-m * t) := by
        calc lam ^ σ * Real.exp (-lam * t)
            ≤ Real.exp (lam * t - m * t) * m ^ σ * Real.exp (-lam * t) :=
              mul_le_mul_of_nonneg_right ((div_le_iff₀ (Real.rpow_pos_of_pos hm_pos σ)).mp h_rpow)
                (Real.exp_nonneg _)
          _ = m ^ σ * (Real.exp (lam * t - m * t) * Real.exp (-lam * t)) := by ring
          _ = m ^ σ * Real.exp (-m * t) := by rw [← Real.exp_add]; ring_nf
      have hm_pow : m ^ σ ≤ (σ / t) ^ σ + μ ^ σ := by
        dsimp only [m]; rcases max_choice μ (σ / t) with hm_eq | hm_eq <;> rw [hm_eq]
        · exact le_add_of_nonneg_left hst_nn
        · exact le_add_of_nonneg_right hμ_nn
      exact h_step.trans (mul_le_mul hm_pow
        (Real.exp_le_exp.mpr (by nlinarith [le_max_left μ (σ / t)]))
        (Real.exp_nonneg _) (add_nonneg hst_nn hμ_nn))

private lemma rpow_mul_exp_neg_le_const (A : DiscretePositiveOperator H) (σ : ℝ) {t : ℝ}
    (ht : 0 < t) : ∃ C ≥ 0, ∀ {lam : ℝ}, A.eig 0 ≤ lam → |lam ^ σ * Real.exp (-lam * t)| ≤ C := by
  by_cases hσ : 0 ≤ σ
  · refine ⟨((σ / t) ^ σ + (A.eig 0) ^ σ) * Real.exp (-A.eig 0 * t),
      mul_nonneg (add_nonneg (Real.rpow_nonneg (div_nonneg hσ ht.le) _)
        (Real.rpow_nonneg (A.eig_nonneg 0) _)) (Real.exp_nonneg _), fun {lam} hlam ↦ ?_⟩
    rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le (A.eig_pos 0) hlam) _)
      (Real.exp_pos _))]
    exact rpow_mul_exp_le_high hσ (A.eig_pos 0) hlam ht
  · push Not at hσ
    refine ⟨(A.eig 0) ^ σ, Real.rpow_nonneg (A.eig_nonneg 0) _, fun {lam} hlam ↦ ?_⟩
    rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le (A.eig_pos 0) hlam) _)
      (Real.exp_pos _))]
    exact (mul_le_mul (Real.rpow_le_rpow_of_nonpos (A.eig_pos 0) hlam hσ.le)
      (Real.exp_le_one_iff.mpr (by nlinarith [A.eig_pos 0])) (Real.exp_nonneg _)
      (Real.rpow_nonneg (A.eig_nonneg 0) _)).trans_eq (mul_one _)

private noncomputable def seqExpOnFrac (A : DiscretePositiveOperator H) (t : ℝ) : ℓ^∞(ℕ, ℝ) :=
  mkLp ∞ (fun k ↦ Real.exp (-A.eig k * max t 0)) (memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩; dsimp; rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (A.eig_nonneg k)) (le_max_right t 0)⟩)

private noncomputable def seqExpFromH (A : DiscretePositiveOperator H) (σ : ℝ) (t : ℝ) :
    ℓ^∞(ℕ, ℝ) :=
  if ht : 0 < t then
    mkLp ∞ (fun k ↦ (A.eig k) ^ σ * Real.exp (-A.eig k * t)) (by
      obtain ⟨C, _, hC⟩ := rpow_mul_exp_neg_le_const A σ ht
      exact memℓp_infty ⟨C, by
        rintro _ ⟨k, rfl⟩; simpa [Real.norm_eq_abs] using hC (A.eig_zero_le k)⟩)
  else 0

private noncomputable def seqExpLow (A : DiscretePositiveOperator H) (N : ℕ) (t : ℝ) : ℓ^∞(ℕ, ℝ) :=
  mkRangeLpInfty N (fun k ↦ Real.exp (-A.eig k * t))
private noncomputable def seqExpLowFromH (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (t : ℝ) : ℓ^∞(ℕ, ℝ) := mkRangeLpInfty N (fun k ↦ (A.eig k) ^ σ * Real.exp (-A.eig k * t))
private noncomputable def seqExpHigh (A : DiscretePositiveOperator H) (N : ℕ) (t : ℝ) : ℓ^∞(ℕ, ℝ) :=
  highMask N * seqExpOnFrac A t
private noncomputable def seqExpHighFromH (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (t : ℝ) : ℓ^∞(ℕ, ℝ) := highMask N * seqExpFromH A σ t

/-- Analytic semigroup $e^{-At}$ acting on $D(A^\sigma)$ (clamped at `t = 0` for `t < 0`). -/
noncomputable def expNegAOnFrac (A : DiscretePositiveOperator H) (σ : ℝ) (t : ℝ) :
    FractionalPowerSpace A σ →L[ℝ] FractionalPowerSpace A σ := liftDiagOnFrac A σ (seqExpOnFrac A t)
/-- Smoothing propagator $e^{-At} : H \to D(A^\sigma)$ for $t > 0$ (`0` for $t \le 0$). -/
noncomputable def expNegAFromH (A : DiscretePositiveOperator H) (σ : ℝ) (t : ℝ) :
    H →L[ℝ] FractionalPowerSpace A σ := liftDiagFromH A σ (seqExpFromH A σ t)
/-- Low-mode propagator $e^{-At} P_N$ on $D(A^\sigma)$, defined for all $t \in \mathbb{R}$. -/
noncomputable def expNegALow (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (t : ℝ) :
    FractionalPowerSpace A σ →L[ℝ] FractionalPowerSpace A σ := liftDiagOnFrac A σ (seqExpLow A N t)
/-- Low-mode propagator $e^{-At} P_N : H \to D(A^\sigma)$, defined for all $t \in \mathbb{R}$. -/
noncomputable def expNegALowFromH (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (t : ℝ) :
    H →L[ℝ] FractionalPowerSpace A σ := liftDiagFromH A σ (seqExpLowFromH A σ N t)
/-- High-mode propagator $e^{-At} Q_N$ on $D(A^\sigma)$ for $t \ge 0$. -/
noncomputable def expNegAHigh (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (t : ℝ) :
    FractionalPowerSpace A σ →L[ℝ] FractionalPowerSpace A σ := liftDiagOnFrac A σ (seqExpHigh A N t)
/-- High-mode smoothing propagator $e^{-At} Q_N : H \to D(A^\sigma)$ for $t > 0$. -/
noncomputable def expNegAHighFromH (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (t : ℝ) :
    H →L[ℝ] FractionalPowerSpace A σ := liftDiagFromH A σ (seqExpHighFromH A σ N t)

@[simp] theorem expNegAOnFrac_zero (A : DiscretePositiveOperator H) (σ : ℝ) :
    expNegAOnFrac A σ 0 = ContinuousLinearMap.id ℝ (FractionalPowerSpace A σ) := by
  ext u : 1; apply (fracPowerL2Iso A σ).injective; apply lp.ext; funext k
  simp [expNegAOnFrac, seqExpOnFrac]

theorem expNegAOnFrac_add (A : DiscretePositiveOperator H) (σ : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    expNegAOnFrac A σ (s + t) = (expNegAOnFrac A σ s).comp (expNegAOnFrac A σ t) := by
  rw [expNegAOnFrac, expNegAOnFrac, expNegAOnFrac, liftDiagOnFrac_comp]; congr 1
  apply lp.ext; funext k
  simp only [seqExpOnFrac, mul_linfty_apply, mkLp_coe, max_eq_left hs, max_eq_left ht,
    max_eq_left (add_nonneg hs ht)]
  rw [← Real.exp_add]; ring_nf

theorem norm_expNegAOnFrac_le (A : DiscretePositiveOperator H) (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖expNegAOnFrac A σ t‖ ≤ Real.exp (-A.eig 0 * t) := by
  refine norm_liftDiagOnFrac_le A σ _ (Real.exp_nonneg _) fun k ↦ ?_
  simp only [seqExpOnFrac, mkLp_coe, max_eq_left ht, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  nlinarith [A.eig_zero_le k]

theorem continuous_expNegAOnFrac_apply (A : DiscretePositiveOperator H) (σ : ℝ)
    (u : FractionalPowerSpace A σ) :
    Continuous (fun t : ℝ≥0 ↦ expNegAOnFrac A σ (t : ℝ) u) := by
  rw [continuous_iff_continuousAt]; intro t₀
  refine ((fracPowerL2Iso A σ).symm.continuous.tendsto _).comp
    (tendsto_diagonalCLM_apply (d := fun t : ℝ≥0 ↦ seqExpOnFrac A (t : ℝ))
      (d₀ := seqExpOnFrac A (t₀ : ℝ)) zero_le_one (Eventually.of_forall fun t k ↦ ?_)
      (fun k ↦ ?_) (fracPowerL2Iso A σ u))
  · simp only [seqExpOnFrac, mkLp_coe, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (A.eig_nonneg k)) (le_max_right _ _)
  · simp only [seqExpOnFrac, mkLp_coe]
    exact ((continuous_const.mul (NNReal.continuous_coe.max continuous_const)).rexp).continuousAt

/-- Eq. (3.4) (`\label{3-3.4}`):
$\|e^{-At}\|_{H \to D(A^\sigma)} \le 2 t^{-\sigma} e^{-(\lambda_0/2)t}$ for $0 \le \sigma < 1$ and
$t > 0$. -/
theorem norm_expNegAFromH_le (A : DiscretePositiveOperator H) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ < 1) {t : ℝ} (ht : 0 < t) :
    ‖expNegAFromH A σ t‖ ≤ 2 * t ^ (-σ) * Real.exp (-(A.eig 0 / 2) * t) := by
  refine norm_liftDiagFromH_le A σ _ (by positivity) fun k ↦ ?_
  simp only [seqExpFromH, ht, ↓reduceDIte, mkLp_coe]
  rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos (A.eig_pos k) _) (Real.exp_pos _))]
  let x : ℝ := A.eig k * t / 2
  have hx : 0 < x := div_pos (mul_pos (A.eig_pos k) ht) zero_lt_two
  have h_pow : (A.eig k) ^ σ = 2 ^ σ * x ^ σ * t ^ (-σ) := by
    rw [show A.eig k = 2 * x * t⁻¹ by simp only [x]; field_simp,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr ht.le), Real.mul_rpow zero_le_two hx.le,
      Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
  have h_exp : Real.exp (-A.eig k * t) ≤ Real.exp (-x) * Real.exp (-(A.eig 0 / 2) * t) := by
    rw [← Real.exp_add, Real.exp_le_exp]; dsimp [x]; nlinarith [A.eig_zero_le k]
  have hx_bound : x ^ σ * Real.exp (-x) ≤ 1 := by
    by_cases hx1 : x ≤ 1
    · exact (mul_le_mul (Real.rpow_le_one hx.le hx1 hσ0)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le))
        (Real.exp_nonneg _) zero_le_one).trans_eq (mul_one 1)
    · push Not at hx1
      have hexp1 : x * Real.exp (-x) ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right
          ((lt_add_one x).le.trans (by simpa [add_comm] using Real.add_one_le_exp x))
          (Real.exp_nonneg (-x))
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
      exact (mul_le_mul_of_nonneg_right
        (by simpa using Real.rpow_le_rpow_of_exponent_le hx1.le hσ1.le)
        (Real.exp_nonneg _)).trans hexp1
  have h2pow : (2 : ℝ) ^ σ ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hσ1.le
  calc (A.eig k) ^ σ * Real.exp (-A.eig k * t)
      ≤ (2 ^ σ * x ^ σ * t ^ (-σ)) * (Real.exp (-x) * Real.exp (-(A.eig 0 / 2) * t)) := by
        rw [h_pow]; exact mul_le_mul_of_nonneg_left h_exp (by positivity)
    _ = (2 ^ σ * (x ^ σ * Real.exp (-x))) * (t ^ (-σ) * Real.exp (-(A.eig 0 / 2) * t)) := by ring
    _ ≤ (2 * 1) * (t ^ (-σ) * Real.exp (-(A.eig 0 / 2) * t)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h2pow hx_bound (by positivity) zero_le_two)
          (by positivity)
    _ = 2 * t ^ (-σ) * Real.exp (-(A.eig 0 / 2) * t) := by ring

theorem continuousOn_expNegAFromH_apply (A : DiscretePositiveOperator H) (σ : ℝ) (y : H) :
    ContinuousOn (fun t : ℝ ↦ expNegAFromH A σ t y) (Set.Ioi 0) := by
  intro t₀ ht₀; refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨C, hC0, hC⟩ := rpow_mul_exp_neg_le_const A σ (half_pos ht₀)
  refine ((fracPowerL2Iso A σ).symm.continuous.tendsto _).comp
    (tendsto_diagonalCLM_apply (d := seqExpFromH A σ) (d₀ := seqExpFromH A σ t₀) hC0
      (Filter.Eventually.mono (Ioi_mem_nhds (half_lt_self ht₀)) fun t (ht : t₀ / 2 < t) k ↦ ?_)
      (fun k ↦ ?_) (A.basis.repr y))
  · have ht_pos : 0 < t := lt_trans (half_pos ht₀) ht
    simp only [seqExpFromH, ht_pos, ↓reduceDIte, mkLp_coe]
    refine le_trans ?_ (hC (A.eig_zero_le k))
    rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos (A.eig_pos k) _) (Real.exp_pos _)),
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos (A.eig_pos k) _) (Real.exp_pos _))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [A.eig_pos k]))
      (Real.rpow_nonneg (A.eig_nonneg k) _)
  · have h_ev : (fun a ↦ (seqExpFromH A σ a : ℕ → ℝ) k) =ᶠ[𝓝 t₀]
        fun a ↦ (A.eig k) ^ σ * Real.exp (-A.eig k * a) :=
      Filter.Eventually.mono (Ioi_mem_nhds ht₀) fun t (ht : 0 < t) ↦ by simp [seqExpFromH, ht]
    have ht₀' : 0 < t₀ := ht₀
    rw [show (seqExpFromH A σ t₀ : ℕ → ℝ) k = (A.eig k) ^ σ * Real.exp (-A.eig k * t₀) by
      simp [seqExpFromH, ht₀']]
    exact Tendsto.congr' h_ev.symm
      ((by fun_prop : Continuous fun a : ℝ ↦ (A.eig k) ^ σ * Real.exp (-A.eig k * a)).tendsto t₀)

theorem expNegAFromH_inclH (A : DiscretePositiveOperator H) {σ : ℝ} (hσ : 0 ≤ σ) {t : ℝ}
    (ht : 0 < t) (u : FractionalPowerSpace A σ) :
    expNegAFromH A σ t (inclH A hσ u) = expNegAOnFrac A σ t u := by
  apply (fracPowerL2Iso A σ).injective; apply lp.ext; funext k
  simp only [expNegAFromH, expNegAOnFrac, fracPowerL2Iso_liftDiagFromH,
    fracPowerL2Iso_liftDiagOnFrac, lp.diagonalCLM_apply, inclH_val, seqExpFromH, ht, ↓reduceDIte,
    seqExpOnFrac, mkLp_coe, max_eq_left ht.le, fracPowerL2Iso_apply, max_eq_left hσ]
  ring

theorem expNegAOnFrac_expNegAFromH (A : DiscretePositiveOperator H) (σ : ℝ) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 < s) (y : H) :
    expNegAOnFrac A σ r (expNegAFromH A σ s y) = expNegAFromH A σ (r + s) y := by
  have hrs : 0 < r + s := add_pos_of_nonneg_of_pos hr hs
  change (expNegAOnFrac A σ r).comp (expNegAFromH A σ s) y = _
  rw [expNegAOnFrac, expNegAFromH, expNegAFromH, liftDiagOnFrac_comp_fromH]; congr 2
  apply lp.ext; funext k
  simp only [mul_linfty_apply, seqExpOnFrac, seqExpFromH, hs, hrs, ↓reduceDIte, mkLp_coe,
    max_eq_left hr]
  rw [mul_left_comm, ← Real.exp_add]; ring_nf

/-- Eq. (2.2a) (`\label{3-2.2}`): $\|A^\sigma e^{-At} P_N\| \le \lambda_N^\sigma e^{\lambda_N |t|}$
for $N \ge 1$, $\sigma \ge 0$, and $t \in \mathbb{R}$. -/
theorem norm_expNegALowFromH_le (A : DiscretePositiveOperator H) {σ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hσ : 0 ≤ σ) (t : ℝ) :
    ‖expNegALowFromH A σ N t‖ ≤ (A.eig (N - 1)) ^ σ * Real.exp (A.eig (N - 1) * |t|) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
  rw [Nat.succ_sub_one]
  have hC : 0 ≤ (A.eig m) ^ σ * Real.exp (A.eig m * |t|) :=
    mul_nonneg (Real.rpow_nonneg (A.eig_nonneg _) _) (Real.exp_nonneg _)
  refine norm_liftDiagFromH_le A σ _ hC fun k ↦ ?_
  simp only [seqExpLowFromH, mkRangeLpInfty_apply]; split_ifs with hk
  · have hkm : k ≤ m := Nat.lt_succ_iff.mp hk
    rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos (A.eig_pos k) _) (Real.exp_pos _))]
    refine mul_le_mul (Real.rpow_le_rpow (A.eig_nonneg k) (A.eig_mono hkm) hσ)
      (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (Real.rpow_nonneg (A.eig_nonneg m) _)
    calc -A.eig k * t ≤ |-A.eig k * t| := le_abs_self _
      _ = A.eig k * |t| := by rw [abs_mul, abs_neg, abs_of_pos (A.eig_pos k)]
      _ ≤ A.eig m * |t| := mul_le_mul_of_nonneg_right (A.eig_mono hkm) (abs_nonneg t)
  · rw [abs_zero]; exact hC

theorem norm_expNegALowFromH_le_of_nonpos (A : DiscretePositiveOperator H) {σ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hσ : 0 ≤ σ) {t : ℝ} (ht : t ≤ 0) :
    ‖expNegALowFromH A σ N t‖ ≤ (A.eig (N - 1)) ^ σ * Real.exp (-A.eig (N - 1) * t) := by
  simpa [abs_of_nonpos ht, neg_mul] using norm_expNegALowFromH_le A hN hσ t

theorem norm_expNegALow_le_of_nonpos (A : DiscretePositiveOperator H) (σ : ℝ) {N : ℕ}
    (hN : 1 ≤ N) {t : ℝ} (ht : t ≤ 0) :
    ‖expNegALow A σ N t‖ ≤ Real.exp (-A.eig (N - 1) * t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
  rw [Nat.succ_sub_one]
  refine norm_liftDiagOnFrac_le A σ _ (Real.exp_nonneg _) fun k ↦ ?_
  simp only [seqExpLow, mkRangeLpInfty_apply]; split_ifs with hk
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    nlinarith [A.eig_mono (Nat.lt_succ_iff.mp hk)]
  · rw [abs_zero]; exact Real.exp_nonneg _

@[simp] theorem expNegALow_zero (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) :
    expNegALow A σ N 0 = projP A σ N := by
  rw [projP_eq_liftDiag, expNegALow]; congr 1; apply lp.ext; funext k; simp [seqExpLow, lowMask]

theorem expNegALow_add (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (t s : ℝ) :
    expNegALow A σ N (t + s) = (expNegALow A σ N t).comp (expNegALow A σ N s) := by
  rw [expNegALow, expNegALow, expNegALow, liftDiagOnFrac_comp]; congr 1; apply lp.ext; funext k
  simp only [seqExpLow, mul_linfty_apply, mkRangeLpInfty_apply]
  split_ifs <;> [rw [← Real.exp_add]; skip] <;> ring_nf

private lemma continuous_diagonalCLM_mkRange (N : ℕ) {f : ℝ → ℕ → ℝ}
    (hf : ∀ k, Continuous fun t ↦ f t k) (w : ℓ²(ℕ, ℝ)) :
    Continuous fun t ↦ lp.diagonalCLM (p := 2) (mkRangeLpInfty N (f t)) w := by
  have hd : Continuous fun t ↦ mkRangeLpInfty N (f t) := by
    induction N with
    | zero => simp [mkRangeLpInfty, continuous_const]
    | succ n ih =>
        simp only [mkRangeLpInfty, Finset.sum_range_succ]
        exact ih.add ((hf n).smul continuous_const)
  have h_lip : LipschitzWith ⟨‖w‖, norm_nonneg w⟩
      (fun d : ℓ^∞(ℕ, ℝ) ↦ lp.diagonalCLM (p := 2) d w) :=
    LipschitzWith.of_dist_le_mul fun d₁ d₂ ↦ by
      have hsub : lp.diagonalCLM (p := 2) d₁ w - lp.diagonalCLM (p := 2) d₂ w =
          lp.diagonalCLM (p := 2) (d₁ - d₂) w := by
        rw [show d₁ - d₂ = d₁ + (-1 : ℝ) • d₂ by simp [sub_eq_add_neg],
          lp.diagonalCLM_add, lp.diagonalCLM_smul]; simp [sub_eq_add_neg]
      simp only [dist_eq_norm, hsub]
      exact (ContinuousLinearMap.le_opNorm _ w).trans_eq
        (by rw [lp.norm_diagonalCLM, mul_comm]; rfl)
  exact h_lip.continuous.comp hd

theorem continuous_expNegALow_apply (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (u : FractionalPowerSpace A σ) : Continuous (fun t : ℝ ↦ expNegALow A σ N t u) :=
  (fracPowerL2Iso A σ).symm.continuous.comp <| continuous_diagonalCLM_mkRange N
    (fun _ ↦ (continuous_const.mul continuous_id).rexp) (fracPowerL2Iso A σ u)

theorem continuous_expNegALowFromH_apply (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (y : H) : Continuous (fun t : ℝ ↦ expNegALowFromH A σ N t y) :=
  (fracPowerL2Iso A σ).symm.continuous.comp <| continuous_diagonalCLM_mkRange N
    (fun _ ↦ continuous_const.mul ((continuous_const.mul continuous_id).rexp)) (A.basis.repr y)

/-- Eq. (2.2b) (`\label{3-2.2}`): $\|e^{-At} Q_N\| \le e^{-\lambda_{N+1} t}$ for $t \ge 0$. -/
theorem norm_expNegAHigh_le (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : ‖expNegAHigh A σ N t‖ ≤ Real.exp (-A.eig N * t) := by
  refine norm_liftDiagOnFrac_le A σ _ (Real.exp_nonneg _) fun k ↦ ?_
  simp only [seqExpHigh, mul_linfty_apply, highMask, seqExpOnFrac, mkLp_coe, max_eq_left ht]
  split_ifs with hk
  · rw [one_mul, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]; nlinarith [A.eig_mono hk]
  · rw [zero_mul, abs_zero]; exact Real.exp_nonneg _

/-- Eq. (2.2c) (`\label{3-2.2}`):
$\|A^\sigma e^{-At} Q_N\| \le ((\sigma / t)^\sigma + \lambda_{N+1}^\sigma) e^{-\lambda_{N+1} t}$
for $\sigma \ge 0$ and $t > 0$. -/
theorem norm_expNegAHighFromH_le (A : DiscretePositiveOperator H) {σ : ℝ} (N : ℕ) (hσ : 0 ≤ σ)
    {t : ℝ} (ht : 0 < t) :
    ‖expNegAHighFromH A σ N t‖ ≤ ((σ / t) ^ σ + (A.eig N) ^ σ) * Real.exp (-A.eig N * t) := by
  have hC : 0 ≤ ((σ / t) ^ σ + (A.eig N) ^ σ) * Real.exp (-A.eig N * t) :=
    mul_nonneg (add_nonneg (Real.rpow_nonneg (div_nonneg hσ ht.le) _)
      (Real.rpow_nonneg (A.eig_nonneg N) _)) (Real.exp_nonneg _)
  refine norm_liftDiagFromH_le A σ _ hC fun k ↦ ?_
  simp only [seqExpHighFromH, mul_linfty_apply, highMask, seqExpFromH, ht, ↓reduceDIte, mkLp_coe]
  split_ifs with hk
  · rw [one_mul, abs_of_pos (mul_pos (Real.rpow_pos_of_pos (A.eig_pos k) _) (Real.exp_pos _))]
    exact rpow_mul_exp_le_high hσ (A.eig_pos N) (A.eig_mono hk) ht
  · rw [zero_mul, abs_zero]; exact hC

@[simp] theorem expNegAHigh_zero (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) :
    expNegAHigh A σ N 0 = projQ A σ N := by
  rw [projQ_eq_liftDiag, expNegAHigh]; congr 1; apply lp.ext; funext k
  simp [seqExpHigh, seqExpOnFrac]

theorem expNegAHigh_add (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    expNegAHigh A σ N (s + t) = (expNegAHigh A σ N s).comp (expNegAHigh A σ N t) := by
  rw [expNegAHigh, expNegAHigh, expNegAHigh, liftDiagOnFrac_comp]; congr 1; apply lp.ext; funext k
  simp only [seqExpHigh, mul_linfty_apply, highMask, seqExpOnFrac, mkLp_coe,
    max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht)]
  split_ifs <;> [rw [one_mul, one_mul, one_mul, ← Real.exp_add]; skip] <;> ring_nf

theorem projP_expNegAOnFrac (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (u : FractionalPowerSpace A σ) :
    projP A σ N (expNegAOnFrac A σ t u) = expNegALow A σ N t u := by
  change (projP A σ N).comp (expNegAOnFrac A σ t) u = _
  rw [projP_eq_liftDiag, expNegAOnFrac, expNegALow, liftDiagOnFrac_comp]; congr 2
  apply lp.ext; funext k; simp [lowMask, seqExpOnFrac, seqExpLow, max_eq_left ht]

theorem expNegAOnFrac_projP (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (u : FractionalPowerSpace A σ) :
    expNegAOnFrac A σ t (projP A σ N u) = expNegALow A σ N t u := by
  change (expNegAOnFrac A σ t).comp (projP A σ N) u = _
  rw [projP_eq_liftDiag, expNegAOnFrac, expNegALow, liftDiagOnFrac_comp]; congr 2
  apply lp.ext; funext k; simp [lowMask, seqExpOnFrac, seqExpLow, max_eq_left ht]

theorem projQ_expNegAOnFrac (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (t : ℝ)
    (u : FractionalPowerSpace A σ) :
    projQ A σ N (expNegAOnFrac A σ t u) = expNegAHigh A σ N t u := by
  change (projQ A σ N).comp (expNegAOnFrac A σ t) u = _
  rw [projQ_eq_liftDiag, expNegAOnFrac, expNegAHigh, liftDiagOnFrac_comp]; rfl

theorem expNegAOnFrac_projQ (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (t : ℝ)
    (u : FractionalPowerSpace A σ) :
    expNegAOnFrac A σ t (projQ A σ N u) = expNegAHigh A σ N t u := by
  change (expNegAOnFrac A σ t).comp (projQ A σ N) u = _
  rw [projQ_eq_liftDiag, expNegAOnFrac, expNegAHigh, liftDiagOnFrac_comp, mul_comm]; rfl

theorem projP_expNegAFromH (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) {t : ℝ} (ht : 0 < t)
    (y : H) : projP A σ N (expNegAFromH A σ t y) = expNegALowFromH A σ N t y := by
  change (projP A σ N).comp (expNegAFromH A σ t) y = _
  rw [projP_eq_liftDiag, expNegAFromH, expNegALowFromH, liftDiagOnFrac_comp_fromH]; congr 2
  apply lp.ext; funext k; simp [lowMask, seqExpFromH, ht, seqExpLowFromH]

theorem projQ_expNegAFromH (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (t : ℝ) (y : H) :
    projQ A σ N (expNegAFromH A σ t y) = expNegAHighFromH A σ N t y := by
  change (projQ A σ N).comp (expNegAFromH A σ t) y = _
  rw [projQ_eq_liftDiag, expNegAFromH, expNegAHighFromH, liftDiagOnFrac_comp_fromH]; rfl

theorem expNegAFromH_eq_low_add_high (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) {t : ℝ}
    (ht : 0 < t) (y : H) :
    expNegAFromH A σ t y = expNegALowFromH A σ N t y + expNegAHighFromH A σ N t y := by
  rw [← projP_expNegAFromH A σ N ht, ← projQ_expNegAFromH, projP_add_projQ]

theorem expNegAOnFrac_eq_low_add_high (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (u : FractionalPowerSpace A σ) :
    expNegAOnFrac A σ t u = expNegALow A σ N t u + expNegAHigh A σ N t u := by
  rw [← projP_expNegAOnFrac A σ N ht, ← projQ_expNegAOnFrac, projP_add_projQ]

@[simp] theorem projP_expNegALow (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (t : ℝ)
    (u : FractionalPowerSpace A σ) : projP A σ N (expNegALow A σ N t u) = expNegALow A σ N t u := by
  change (projP A σ N).comp (expNegALow A σ N t) u = _
  rw [projP_eq_liftDiag, expNegALow, liftDiagOnFrac_comp]; congr 2
  apply lp.ext; funext k; simp only [mul_linfty_apply, lowMask, seqExpLow, mkRangeLpInfty_apply]
  split_ifs <;> ring

@[simp] theorem projQ_expNegALow (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (t : ℝ)
    (u : FractionalPowerSpace A σ) : projQ A σ N (expNegALow A σ N t u) = 0 := by
  rw [projQ, sub_apply, ContinuousLinearMap.id_apply, projP_expNegALow, sub_self]

@[simp] theorem projP_expNegALowFromH (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (t : ℝ)
    (y : H) : projP A σ N (expNegALowFromH A σ N t y) = expNegALowFromH A σ N t y := by
  change (projP A σ N).comp (expNegALowFromH A σ N t) y = _
  rw [projP_eq_liftDiag, expNegALowFromH, liftDiagOnFrac_comp_fromH]; congr 2
  apply lp.ext; funext k
  simp only [mul_linfty_apply, lowMask, seqExpLowFromH, mkRangeLpInfty_apply]; split_ifs <;> ring

@[simp] theorem projQ_expNegALowFromH (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (t : ℝ)
    (y : H) : projQ A σ N (expNegALowFromH A σ N t y) = 0 := by
  rw [projQ, sub_apply, ContinuousLinearMap.id_apply, projP_expNegALowFromH, sub_self]

@[simp] theorem projQ_expNegAHigh (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (t : ℝ)
    (u : FractionalPowerSpace A σ) :
    projQ A σ N (expNegAHigh A σ N t u) = expNegAHigh A σ N t u := by
  change (projQ A σ N).comp (expNegAHigh A σ N t) u = _
  rw [projQ_eq_liftDiag, expNegAHigh, liftDiagOnFrac_comp]; congr 2
  apply lp.ext; funext k; simp only [seqExpHigh, mul_linfty_apply, highMask, mkLp_coe]
  split_ifs <;> ring

@[simp] theorem projP_expNegAHigh (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (t : ℝ)
    (u : FractionalPowerSpace A σ) : projP A σ N (expNegAHigh A σ N t u) = 0 := by
  rw [← projQ_expNegAHigh, projP_projQ]
@[simp] theorem projQ_expNegAHighFromH (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (t : ℝ)
    (y : H) : projQ A σ N (expNegAHighFromH A σ N t y) = expNegAHighFromH A σ N t y := by
  rw [← projQ_expNegAFromH, projQ_idem]
@[simp] theorem projP_expNegAHighFromH (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (t : ℝ)
    (y : H) : projP A σ N (expNegAHighFromH A σ N t y) = 0 := by
  rw [← projQ_expNegAFromH, projP_projQ]

theorem expNegALow_expNegALowFromH (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) (t s : ℝ)
    (y : H) :
    expNegALow A σ N t (expNegALowFromH A σ N s y) = expNegALowFromH A σ N (t + s) y := by
  change (expNegALow A σ N t).comp (expNegALowFromH A σ N s) y = _
  rw [expNegALow, expNegALowFromH, expNegALowFromH, liftDiagOnFrac_comp_fromH]; congr 2
  apply lp.ext; funext k
  simp only [mul_linfty_apply, seqExpLow, seqExpLowFromH, mkRangeLpInfty_apply]
  split_ifs <;> [rw [mul_left_comm, ← Real.exp_add]; skip] <;> ring_nf

theorem expNegAHigh_expNegAHighFromH (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 < s) (y : H) :
    expNegAHigh A σ N r (expNegAHighFromH A σ N s y) = expNegAHighFromH A σ N (r + s) y := by
  rw [← projQ_expNegAFromH, ← expNegAOnFrac_projQ, projQ_idem, expNegAOnFrac_projQ,
    ← projQ_expNegAOnFrac, expNegAOnFrac_expNegAFromH A σ hr hs, projQ_expNegAFromH]

theorem continuous_expNegAHigh_apply (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (u : FractionalPowerSpace A σ) :
    Continuous (fun t : ℝ≥0 ↦ expNegAHigh A σ N (t : ℝ) u) := by
  simp_rw [← projQ_expNegAOnFrac]
  exact (projQ A σ N).continuous.comp (continuous_expNegAOnFrac_apply A σ u)

theorem continuousOn_expNegAHighFromH_apply (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (y : H) : ContinuousOn (fun t : ℝ ↦ expNegAHighFromH A σ N t y) (Set.Ioi 0) := by
  simp_rw [← projQ_expNegAFromH]
  exact (projQ A σ N).continuous.comp_continuousOn (continuousOn_expNegAFromH_apply A σ y)

end ProjectionsAndPropagators

/-! ### 4. Nonlinear Drift Hypothesis (Hypothesis 2.2) and Conjugated Nonlinearity $G$ -/

section NonlinearDrift

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Hypothesis 2.2 (`\label{hyp:2.2}`, `\label{3-2.1}`): global Lipschitz nonlinear drift
$F : D(A^\sigma) \to H$ with $0 \le \sigma < 1$, $L > 0$, and $F(0) = 0$. -/
structure IsNonlinearDrift (A : DiscretePositiveOperator H) (σ : ℝ)
    (F : FractionalPowerSpace A σ → H) (L : ℝ) : Prop where
  /-- Fractional exponent lower bound `0 ≤ σ`. -/
  σ_nonneg : 0 ≤ σ
  /-- Fractional exponent upper bound `σ < 1`. -/
  σ_lt_one : σ < 1
  /-- Strict positivity of Lipschitz constant `L > 0`. -/
  L_pos : 0 < L
  /-- Equilibrium condition `F 0 = 0`. -/
  map_zero : F 0 = 0
  /-- Global Lipschitz bound `‖F u₁ - F u₂‖ ≤ L * ‖u₁ - u₂‖`. -/
  lipschitz : ∀ u₁ u₂, ‖F u₁ - F u₂‖ ≤ L * ‖u₁ - u₂‖

theorem IsNonlinearDrift.norm_apply_le {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (u : FractionalPowerSpace A σ) : ‖F u‖ ≤ L * ‖u‖ := by
  simpa [hF.map_zero] using hF.lipschitz u 0

theorem IsNonlinearDrift.lipschitzWith {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) :
    LipschitzWith ⟨L, hF.L_pos.le⟩ F :=
  LipschitzWith.of_dist_le_mul fun _ _ ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hF.lipschitz _ _

theorem IsNonlinearDrift.continuous {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) : Continuous F :=
  hF.lipschitzWith.continuous

/-- Conjugated nonlinearity $G(\omega, u) = e^{-z(\omega)} F(e^{z(\omega)} u)$ (Section 3). -/
noncomputable def conjDrift {A : DiscretePositiveOperator H} {σ : ℝ}
    (z : Ω → ℝ) (F : FractionalPowerSpace A σ → H) (ω : Ω) (u : FractionalPowerSpace A σ) : H :=
  Real.exp (-z ω) • F (Real.exp (z ω) • u)

lemma conjDrift_def {A : DiscretePositiveOperator H} {σ : ℝ}
    (z : Ω → ℝ) (F : FractionalPowerSpace A σ → H) (ω : Ω) (u : FractionalPowerSpace A σ) :
    conjDrift z F ω u = Real.exp (-z ω) • F (Real.exp (z ω) • u) := by rfl

theorem IsNonlinearDrift.conjDrift {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (z : Ω → ℝ) (ω : Ω) :
    IsNonlinearDrift A σ (Papers.arxiv_2511_18461.conjDrift z F ω) L where
  σ_nonneg := hF.σ_nonneg
  σ_lt_one := hF.σ_lt_one
  L_pos := hF.L_pos
  map_zero := by simp [conjDrift_def, hF.map_zero]
  lipschitz u₁ u₂ := by
    simp only [conjDrift_def, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-z ω) * ‖F (Real.exp (z ω) • u₁) - F (Real.exp (z ω) • u₂)‖
        ≤ Real.exp (-z ω) * (L * ‖Real.exp (z ω) • u₁ - Real.exp (z ω) • u₂‖) :=
          mul_le_mul_of_nonneg_left (hF.lipschitz _ _) (Real.exp_nonneg _)
      _ = L * (Real.exp (-z ω + z ω) * ‖u₁ - u₂‖) := by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_add]
          ring
      _ = L * ‖u₁ - u₂‖ := by simp

/-- Difference bound on conjugated nonlinearities (Lemma 3.4, line 370 / Theorem 4.3). -/
theorem IsNonlinearDrift.norm_conjDrift_sub_le {Ω₁ Ω₂ : Type*} {A : DiscretePositiveOperator H}
    {σ L : ℝ} {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (z₁ : Ω₁ → ℝ) (z₂ : Ω₂ → ℝ) (ω₁ : Ω₁) (ω₂ : Ω₂) (u₁ u₂ : FractionalPowerSpace A σ) :
    ‖Papers.arxiv_2511_18461.conjDrift z₁ F ω₁ u₁ -
        Papers.arxiv_2511_18461.conjDrift z₂ F ω₂ u₂‖ ≤
      L * ‖u₁ - u₂‖ + 2 * L * (Real.exp |z₁ ω₁ - z₂ ω₂| - 1) * ‖u₂‖ := by
  let a := z₁ ω₁; let b := z₂ ω₂
  have h1 := (hF.conjDrift z₁ ω₁).lipschitz u₁ u₂
  have hsplit : Papers.arxiv_2511_18461.conjDrift z₁ F ω₁ u₂ -
      Papers.arxiv_2511_18461.conjDrift z₂ F ω₂ u₂ =
      Real.exp (-a) • (F (Real.exp a • u₂) - F (Real.exp b • u₂)) +
        (Real.exp (-a) - Real.exp (-b)) • F (Real.exp b • u₂) := by
    simp only [conjDrift_def, smul_sub, sub_smul]; abel
  have hA : ‖Real.exp (-a) • (F (Real.exp a • u₂) - F (Real.exp b • u₂))‖ ≤
      L * |Real.exp (b - a) - 1| * ‖u₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have heq : Real.exp (-a) * (Real.exp a - Real.exp b) = 1 - Real.exp (b - a) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring_nf
    calc Real.exp (-a) * ‖F (Real.exp a • u₂) - F (Real.exp b • u₂)‖
        ≤ Real.exp (-a) * (L * ‖(Real.exp a - Real.exp b) • u₂‖) := by
          rw [sub_smul]; exact mul_le_mul_of_nonneg_left (hF.lipschitz _ _) (Real.exp_nonneg _)
      _ = L * |Real.exp (-a) * (Real.exp a - Real.exp b)| * ‖u₂‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; ring
      _ = L * |Real.exp (b - a) - 1| * ‖u₂‖ := by rw [heq, abs_sub_comm]
  have hB : ‖(Real.exp (-a) - Real.exp (-b)) • F (Real.exp b • u₂)‖ ≤
      L * |Real.exp (b - a) - 1| * ‖u₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have heq : (Real.exp (-a) - Real.exp (-b)) * Real.exp b = Real.exp (b - a) - 1 := by
      rw [sub_mul, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring_nf
    calc |Real.exp (-a) - Real.exp (-b)| * ‖F (Real.exp b • u₂)‖
        ≤ |Real.exp (-a) - Real.exp (-b)| * (L * ‖Real.exp b • u₂‖) :=
          mul_le_mul_of_nonneg_left (hF.norm_apply_le _) (abs_nonneg _)
      _ = L * |(Real.exp (-a) - Real.exp (-b)) * Real.exp b| * ‖u₂‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; ring
      _ = L * |Real.exp (b - a) - 1| * ‖u₂‖ := by rw [heq]
  have habs : |Real.exp (b - a) - 1| ≤ Real.exp |a - b| - 1 := by
    rw [← abs_sub_comm b a]
    by_cases h : 0 ≤ b - a
    · rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp h))]
    · push Not at h
      rw [abs_of_neg h, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h.le)), neg_sub,
        show 1 - Real.exp (b - a) = Real.exp (b - a) * (Real.exp (-(b - a)) - 1) by
          rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr h.le)
        (sub_nonneg.mpr (Real.one_le_exp (neg_nonneg.mpr h.le)))).trans_eq (one_mul _)
  calc ‖Papers.arxiv_2511_18461.conjDrift z₁ F ω₁ u₁ -
        Papers.arxiv_2511_18461.conjDrift z₂ F ω₂ u₂‖
      ≤ ‖Papers.arxiv_2511_18461.conjDrift z₁ F ω₁ u₁ -
          Papers.arxiv_2511_18461.conjDrift z₁ F ω₁ u₂‖ +
        ‖Papers.arxiv_2511_18461.conjDrift z₁ F ω₁ u₂ -
          Papers.arxiv_2511_18461.conjDrift z₂ F ω₂ u₂‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L * ‖u₁ - u₂‖ + 2 * L * |Real.exp (b - a) - 1| * ‖u₂‖ := by
        refine add_le_add h1 ?_; rw [hsplit]
        exact (norm_add_le _ _).trans ((add_le_add hA hB).trans_eq (by ring))
    _ ≤ L * ‖u₁ - u₂‖ + 2 * L * (Real.exp |a - b| - 1) * ‖u₂‖ := by
        gcongr; exact mul_nonneg zero_le_two hF.L_pos.le

end NonlinearDrift

/-! ### 5. Càdlàg Space $D([0, T], E)$ with Uniform and Skorokhod $J_1$ Metrics -/

section CadlagAndSkorokhodJ1

/-- Strictly increasing continuous bijections $\lambda : [0, T] \to [0, T]$ forming $\Lambda$. -/
@[ext]
structure StrictTimeChangeIcc (T : ℝ) where
  /-- Underlying time-change map on `Set.Icc 0 T`. -/
  toFun : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T
  /-- Continuity of `toFun`. -/
  continuous : Continuous toFun
  /-- Strict monotonicity of `toFun`. -/
  strictMono : StrictMono toFun
  /-- Surjectivity of `toFun` onto `[0, T]`. -/
  surjective : Function.Surjective toFun

/-- Identity time change $\lambda(t) = t$ on $[0, T]$. -/
def StrictTimeChangeIcc.id (T : ℝ) : StrictTimeChangeIcc T :=
  ⟨_root_.id, continuous_id, strictMono_id, Function.surjective_id⟩

instance instInhabitedStrictTimeChangeIcc (T : ℝ) : Inhabited (StrictTimeChangeIcc T) := ⟨.id T⟩

theorem StrictTimeChangeIcc.div_sub_pos {T : ℝ} (lam : StrictTimeChangeIcc T)
    {s t : Set.Icc (0 : ℝ) T} (hst : s ≠ t) :
    0 < ((lam.toFun s : ℝ) - (lam.toFun t : ℝ)) / ((s : ℝ) - (t : ℝ)) := by
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (lam.strictMono hlt)) (sub_neg.mpr hlt)
  · exact div_pos (sub_pos.mpr (lam.strictMono hgt)) (sub_pos.mpr hgt)

/-- Càdlàg paths $D([0, T], E)$ on $[0, T]$ taking values in $E$. -/
@[ext]
structure CadlagPathIcc (T : ℝ) (E : Type*) [TopologicalSpace E] where
  /-- Underlying path `[0, T] → E`. -/
  toFun : Set.Icc (0 : ℝ) T → E
  /-- Right-continuity with left limits on `[0, T]`. -/
  isCadlag : IsCadlag toFun

/-- View a continuous path $f : [0, T] \to E$ as an element of $D([0, T], E)$. -/
def CadlagPathIcc.ofContinuous (T : ℝ) {E : Type*} [TopologicalSpace E]
    (f : Set.Icc (0 : ℝ) T → E) (hf : Continuous f) : CadlagPathIcc T E := ⟨f, hf.isCadlag⟩

private lemma bddAbove_range_dist_cadlag {T : ℝ} {E : Type*} [PseudoMetricSpace E]
    (φ₁ φ₂ : CadlagPathIcc T E) (g : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ) T ↦ dist (φ₁.toFun t) (φ₂.toFun (g t))) := by
  have _ : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp
    ((isBounded_image_of_isCadlag_of_isCompact φ₁.isCadlag isCompact_univ).union
      (isBounded_image_of_isCadlag_of_isCompact φ₂.isCadlag isCompact_univ))
  refine ⟨max C 0, ?_⟩; rintro _ ⟨t, rfl⟩
  exact (hC (Or.inl ⟨t, trivial, rfl⟩) (Or.inr ⟨g t, trivial, rfl⟩)).trans (le_max_left C 0)

/-- Uniform metric $d_U(\varphi_1, \varphi_2) = \sup_{t \in [0, T]} d(\varphi_1(t), \varphi_2(t))$
on $D([0, T], E)$. -/
noncomputable def uniformDistIcc {T : ℝ} {E : Type*} [PseudoMetricSpace E] (_hT : 0 < T)
    (φ₁ φ₂ : CadlagPathIcc T E) : ℝ :=
  sSup (Set.range fun t : Set.Icc (0 : ℝ) T ↦ dist (φ₁.toFun t) (φ₂.toFun t))

lemma uniformDistIcc_def {T : ℝ} {E : Type*} [PseudoMetricSpace E] (hT : 0 < T)
    (φ₁ φ₂ : CadlagPathIcc T E) : uniformDistIcc hT φ₁ φ₂ =
      sSup (Set.range fun t : Set.Icc (0 : ℝ) T ↦ dist (φ₁.toFun t) (φ₂.toFun t)) := by rfl

theorem dist_apply_le_uniformDistIcc {T : ℝ} {E : Type*} [PseudoMetricSpace E] (hT : 0 < T)
    (φ₁ φ₂ : CadlagPathIcc T E) (t : Set.Icc (0 : ℝ) T) :
    dist (φ₁.toFun t) (φ₂.toFun t) ≤ uniformDistIcc hT φ₁ φ₂ :=
  le_csSup (bddAbove_range_dist_cadlag φ₁ φ₂ _root_.id) ⟨t, rfl⟩

theorem uniformDistIcc_nonneg {T : ℝ} {E : Type*} [PseudoMetricSpace E] (hT : 0 < T)
    (φ₁ φ₂ : CadlagPathIcc T E) : 0 ≤ uniformDistIcc hT φ₁ φ₂ :=
  dist_nonneg.trans (dist_apply_le_uniformDistIcc hT φ₁ φ₂ ⟨0, left_mem_Icc.mpr hT.le⟩)

@[simp] theorem uniformDistIcc_self {T : ℝ} {E : Type*} [PseudoMetricSpace E] (hT : 0 < T)
    (φ : CadlagPathIcc T E) : uniformDistIcc hT φ φ = 0 := by
  refine le_antisymm
    (csSup_le ⟨_, ⟨0, left_mem_Icc.mpr hT.le⟩, rfl⟩ ?_) (uniformDistIcc_nonneg hT φ φ)
  rintro _ ⟨t, rfl⟩; simp

/-- Log-difference-quotient set $\{|\log\frac{\lambda(s) - \lambda(t)}{s - t}| : s \ne t\}$. -/
def timeChangeLogSet (T : ℝ) (lam : StrictTimeChangeIcc T) : Set ℝ :=
  {r : ℝ | ∃ s t : Set.Icc (0 : ℝ) T, s ≠ t ∧
    r = |Real.log (((lam.toFun s : ℝ) - (lam.toFun t : ℝ)) / ((s : ℝ) - (t : ℝ)))|}

private lemma nonempty_timeChangeLogSet {T : ℝ} (hT : 0 < T) (lam : StrictTimeChangeIcc T) :
    (timeChangeLogSet T lam).Nonempty :=
  ⟨_, ⟨0, left_mem_Icc.mpr hT.le⟩, ⟨T, right_mem_Icc.mpr hT.le⟩,
    fun h ↦ hT.ne (congrArg Subtype.val h), rfl⟩

private lemma bddAbove_timeChangeLogSet_id (T : ℝ) :
    BddAbove (timeChangeLogSet T (.id T)) := ⟨0, by
  rintro _ ⟨s, t, hst, rfl⟩
  simp [StrictTimeChangeIcc.id, div_self (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hst))]⟩

/-- Skorokhod $J_1$-metric $d_{J_1}(\varphi_1, \varphi_2)$ on $D([0, T], E)$ (line 224),
infimizing over $\lambda \in \Lambda$ with finite log-slope dilatation (`BddAbove`). -/
noncomputable def skorokhodJ1DistIcc {T : ℝ} {E : Type*} [PseudoMetricSpace E] (_hT : 0 < T)
    (φ₁ φ₂ : CadlagPathIcc T E) : ℝ :=
  sInf {c : ℝ | ∃ lam : StrictTimeChangeIcc T, BddAbove (timeChangeLogSet T lam) ∧
    c = sSup (Set.range fun t : Set.Icc (0 : ℝ) T ↦ dist (φ₁.toFun t) (φ₂.toFun (lam.toFun t))) +
      sSup (timeChangeLogSet T lam)}

private lemma skorokhodJ1Cost_nonneg {T : ℝ} {E : Type*} [PseudoMetricSpace E] (hT : 0 < T)
    (φ₁ φ₂ : CadlagPathIcc T E) {c : ℝ}
    (hc : c ∈ {c : ℝ | ∃ lam : StrictTimeChangeIcc T, BddAbove (timeChangeLogSet T lam) ∧
      c = sSup (Set.range fun t : Set.Icc (0 : ℝ) T ↦
        dist (φ₁.toFun t) (φ₂.toFun (lam.toFun t))) + sSup (timeChangeLogSet T lam)}) :
    0 ≤ c := by
  rcases hc with ⟨lam, hbdd, rfl⟩
  obtain ⟨r, hr⟩ := nonempty_timeChangeLogSet hT lam
  have hr0 : 0 ≤ r := by rcases hr with ⟨_, _, _, rfl⟩; exact abs_nonneg _
  exact add_nonneg
    (dist_nonneg.trans (le_csSup (bddAbove_range_dist_cadlag φ₁ φ₂ lam.toFun)
      ⟨⟨0, left_mem_Icc.mpr hT.le⟩, rfl⟩))
    (hr0.trans (le_csSup hbdd hr))

theorem skorokhodJ1DistIcc_nonneg {T : ℝ} {E : Type*} [PseudoMetricSpace E] (hT : 0 < T)
    (φ₁ φ₂ : CadlagPathIcc T E) : 0 ≤ skorokhodJ1DistIcc hT φ₁ φ₂ :=
  le_csInf ⟨_, .id T, bddAbove_timeChangeLogSet_id T, rfl⟩
    (fun _ hc ↦ skorokhodJ1Cost_nonneg hT φ₁ φ₂ hc)

theorem skorokhodJ1DistIcc_le_uniformDistIcc {T : ℝ} {E : Type*} [PseudoMetricSpace E]
    (hT : 0 < T) (φ₁ φ₂ : CadlagPathIcc T E) :
    skorokhodJ1DistIcc hT φ₁ φ₂ ≤ uniformDistIcc hT φ₁ φ₂ := by
  have hsSup_id : sSup (timeChangeLogSet T (.id T)) = 0 := by
    refine le_antisymm (csSup_le (nonempty_timeChangeLogSet hT _) ?_) ?_
    · rintro _ ⟨s, t, hst, rfl⟩
      simp [StrictTimeChangeIcc.id, div_self (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hst))]
    · obtain ⟨r, hr⟩ := nonempty_timeChangeLogSet hT (.id T)
      exact (by rcases hr with ⟨_, _, _, rfl⟩; exact abs_nonneg _ : 0 ≤ r).trans
        (le_csSup (bddAbove_timeChangeLogSet_id T) hr)
  calc skorokhodJ1DistIcc hT φ₁ φ₂
      ≤ sSup (Set.range fun t : Set.Icc (0 : ℝ) T ↦
          dist (φ₁.toFun t) (φ₂.toFun ((StrictTimeChangeIcc.id T).toFun t))) +
          sSup (timeChangeLogSet T (.id T)) :=
        csInf_le ⟨0, fun _ hc ↦ skorokhodJ1Cost_nonneg hT φ₁ φ₂ hc⟩
          ⟨.id T, bddAbove_timeChangeLogSet_id T, rfl⟩
    _ = uniformDistIcc hT φ₁ φ₂ := by rw [hsSup_id, add_zero]; rfl

@[simp] theorem skorokhodJ1DistIcc_self {T : ℝ} {E : Type*} [PseudoMetricSpace E] (hT : 0 < T)
    (φ : CadlagPathIcc T E) : skorokhodJ1DistIcc hT φ φ = 0 :=
  le_antisymm ((skorokhodJ1DistIcc_le_uniformDistIcc hT φ φ).trans_eq (uniformDistIcc_self hT φ))
    (skorokhodJ1DistIcc_nonneg hT φ φ)

end CadlagAndSkorokhodJ1

end Papers.arxiv_2511_18461
