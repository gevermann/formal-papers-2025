module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ghanem, "A Symmetric-Key Cryptosystem
   Based on the Burnside Ring of a Compact Lie Group", arXiv:2510.10901 (v1),
   https://arxiv.org/abs/2510.10901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_10901/README.md.
-/

public import Papers.arxiv_2510_10901.EquivariantDegreeO2
public import Papers.arxiv_2510_10901.RepDecompositionO2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2510_10901.Z2BrouwerParity

/-!
# Isotypic Subspaces and Irreducible Model Equivalences for $O(2)$

This module defines the isotypic subspaces (`trivialIsotypicComponent`, `detIsotypicComponent`,
`foldedIsotypicComponent`, `foldedIsotypicPlus`, `foldedIsotypicMinus`) of a finite-dimensional
continuous real orthogonal $O(2)$-representation $V$, proves via the ODE rotation identity on
$\ker(A^2 + \omega^2 \mathrm{id})$ that all nonzero eigenvalues of $-(A^2)$ are $m^2$ for
$m \in \mathbb{N}_+$, and constructs explicit $O(2)$-equivariant linear isometries from each
isotypic component onto `PiLp 2` copies of `TrivialRepSpace`, `DetRepSpace`, and
`FoldedRepSpace m`.
-/

public section

namespace Papers.arxiv_2510_10901

open Complex Metric Real
open scoped RealInnerProductSpace
open scoped Papers.arxiv_2510_10901

/-! ### 1. Isotypic subspaces and spectral decomposition of `(rotGenerator V) ^ 2` -/

/-- $SO(2)$-fixed subspace $V^{SO(2)}$ of an $O(2)$-representation $V$. -/
@[expose] def so2FixedSubspace (V : Type*) [AddCommMonoid V] [Module ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] : Submodule ℝ V :=
  Dynamics.fixedSubmodule ℝ SO2 V

/-- $O(2)$-fixed (trivial) isotypic component $V_0 = V^{O(2)}$. -/
@[expose] def trivialIsotypicComponent (V : Type*) [AddCommMonoid V] [Module ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] : Submodule ℝ V :=
  Dynamics.fixedSubmodule ℝ (⊤ : Subgroup O2) V

/-- Determinant isotypic component $V_- = V^{SO(2)} \cap \ker(\kappa + \mathrm{id})$. -/
@[expose] noncomputable def detIsotypicComponent (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] : Submodule ℝ V :=
  Dynamics.fixedSubmodule ℝ SO2 V ⊓ LinearMap.ker (kappaLM V + LinearMap.id)

/-- $m$-folded isotypic component $W_m = \ker(A^2 + m^2 \mathrm{id})$ for $m \in \mathbb{N}_+$. -/
@[expose] noncomputable def foldedIsotypicComponent (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    [ContinuousSMul O2 V] (m : ℕ+) : Submodule ℝ V :=
  Module.End.eigenspace (rotGenerator V ^ 2) (-((m : ℝ) ^ 2))

/-- Plus ($\kappa$-fixed) subspace $W_m^+ = W_m \cap \ker(\kappa - \mathrm{id})$ of the $m$-folded
isotypic component. -/
@[expose] noncomputable def foldedIsotypicPlus (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    [ContinuousSMul O2 V] (m : ℕ+) : Submodule ℝ V :=
  foldedIsotypicComponent V m ⊓ LinearMap.ker (kappaLM V - LinearMap.id)

/-- Minus ($\kappa$-anti-fixed) subspace $W_m^- = W_m \cap \ker(\kappa + \mathrm{id})$ of the
$m$-folded isotypic component. -/
@[expose] noncomputable def foldedIsotypicMinus (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    [ContinuousSMul O2 V] (m : ℕ+) : Submodule ℝ V :=
  foldedIsotypicComponent V m ⊓ LinearMap.ker (kappaLM V + LinearMap.id)

theorem mem_so2FixedSubspace_iff {V : Type*} [AddCommMonoid V] [Module ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] {v : V} :
    v ∈ so2FixedSubspace V ↔ ∀ g ∈ SO2, g • v = v :=
  Dynamics.mem_fixedSubmodule_iff

theorem mem_trivialIsotypicComponent_iff {V : Type*} [AddCommMonoid V] [Module ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] {v : V} :
    v ∈ trivialIsotypicComponent V ↔ ∀ g : O2, g • v = v := by
  rw [trivialIsotypicComponent, Dynamics.mem_fixedSubmodule_iff]
  exact ⟨fun h g ↦ h g (Subgroup.mem_top g), fun h g _ ↦ h g⟩

theorem mem_detIsotypicComponent_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] {v : V} :
    v ∈ detIsotypicComponent V ↔ (∀ g ∈ SO2, g • v = v) ∧ kappa • v = -v := by
  rw [detIsotypicComponent, Submodule.mem_inf, Dynamics.mem_fixedSubmodule_iff,
    LinearMap.mem_ker, LinearMap.add_apply, kappaLM_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]

section IsotypicDecompositionBase

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]

theorem mem_foldedIsotypicComponent_iff {m : ℕ+} {v : V} :
    v ∈ foldedIsotypicComponent V m ↔
      rotGenerator V (rotGenerator V v) = -((m : ℝ) ^ 2) • v := by
  rw [foldedIsotypicComponent, Module.End.mem_eigenspace_iff]
  rfl

theorem mem_foldedIsotypicPlus_iff {m : ℕ+} {v : V} :
    v ∈ foldedIsotypicPlus V m ↔
      v ∈ foldedIsotypicComponent V m ∧ kappa • v = v := by
  rw [foldedIsotypicPlus, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    kappaLM_apply, LinearMap.id_apply, sub_eq_zero]

theorem mem_foldedIsotypicMinus_iff {m : ℕ+} {v : V} :
    v ∈ foldedIsotypicMinus V m ↔
      v ∈ foldedIsotypicComponent V m ∧ kappa • v = -v := by
  rw [foldedIsotypicMinus, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.add_apply,
    kappaLM_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]

theorem inner_rotGenerator_sq_self (horth : IsOrthogonalO2Rep V) (v : V) :
    ⟪v, (rotGenerator V ^ 2) v⟫ = -‖rotGenerator V v‖ ^ 2 := by
  change ⟪v, rotGenerator V (rotGenerator V v)⟫ = -‖rotGenerator V v‖ ^ 2
  rw [real_inner_comm, rotGenerator_skew V horth (rotGenerator V v) v,
    real_inner_self_eq_norm_sq]

private lemma hasDerivAt_rotExp_comp (t : ℝ) {y : ℝ → V} {y' : ℝ → V}
    (hy : ∀ s : ℝ, HasDerivAt y (y' s) s) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ rotHom (Circle.exp (t - u)) • y u)
      (rotHom (Circle.exp (t - s)) • (y' s - rotGenerator V (y s))) s := by
  let b := stdOrthonormalBasis ℝ V
  have hrepr : (fun u : ℝ ↦ rotHom (Circle.exp (t - u)) • y u) =
      fun u : ℝ ↦ ∑ i, ⟪b i, y u⟫ • (rotHom (Circle.exp (t - u)) • b i) := by
    ext u
    have hsum : y u = ∑ i, ⟪b i, y u⟫ • b i := (b.sum_repr' (y u)).symm
    conv_lhs => rw [hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm]
  have hderiv_sum : HasDerivAt
      (fun u : ℝ ↦ ∑ i : Fin (Module.finrank ℝ V),
        ⟪b i, y u⟫ • (rotHom (Circle.exp (t - u)) • b i))
      (∑ i : Fin (Module.finrank ℝ V),
        (⟪b i, y s⟫ • (-(rotHom (Circle.exp (t - s)) • rotGenerator V (b i))) +
        ⟪b i, y' s⟫ • (rotHom (Circle.exp (t - s)) • b i))) s := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hc : HasDerivAt (fun u : ℝ ↦ ⟪b i, y u⟫) ⟪b i, y' s⟫ s :=
      (innerSL ℝ (b i)).hasFDerivAt.comp_hasDerivAt s (hy s)
    have hv : HasDerivAt (fun u : ℝ ↦ rotHom (Circle.exp (t - u)) • b i)
        (-(rotHom (Circle.exp (t - s)) • rotGenerator V (b i))) s := by
      have h1 : HasDerivAt ((fun u : ℝ ↦ rotHom (Circle.exp u) • b i) ∘ fun u : ℝ ↦ t - u)
          ((-1 : ℝ) • (rotHom (Circle.exp (t - s)) • rotGenerator V (b i))) s :=
        (hasDerivAt_rotExp_smul V (b i) (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
      rw [neg_one_smul] at h1
      exact h1
    exact hc.smul hv
  rw [hrepr]
  refine hderiv_sum.congr_deriv ?_
  have h1 : (∑ i, ⟪b i, y s⟫ • (-(rotHom (Circle.exp (t - s)) • rotGenerator V (b i)))) =
      -(rotHom (Circle.exp (t - s)) • rotGenerator V (y s)) := by
    have hsum_y : ∑ i, ⟪b i, y s⟫ • b i = y s := b.sum_repr' (y s)
    calc
      (∑ i, ⟪b i, y s⟫ • (-(rotHom (Circle.exp (t - s)) • rotGenerator V (b i))))
          = ∑ i, -(rotHom (Circle.exp (t - s)) • rotGenerator V (⟪b i, y s⟫ • b i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, smul_comm, smul_neg]
      _ = -(∑ i, rotHom (Circle.exp (t - s)) • rotGenerator V (⟪b i, y s⟫ • b i)) := by
            rw [Finset.sum_neg_distrib]
      _ = -(rotHom (Circle.exp (t - s)) • ∑ i, rotGenerator V (⟪b i, y s⟫ • b i)) := by
            rw [← Finset.smul_sum]
      _ = -(rotHom (Circle.exp (t - s)) • rotGenerator V (∑ i, ⟪b i, y s⟫ • b i)) := by
            rw [← map_sum]
      _ = -(rotHom (Circle.exp (t - s)) • rotGenerator V (y s)) := by rw [hsum_y]
  have h2 : (∑ i, ⟪b i, y' s⟫ • (rotHom (Circle.exp (t - s)) • b i)) =
      rotHom (Circle.exp (t - s)) • y' s := by
    have hsum_y' : ∑ i, ⟪b i, y' s⟫ • b i = y' s := b.sum_repr' (y' s)
    calc
      (∑ i, ⟪b i, y' s⟫ • (rotHom (Circle.exp (t - s)) • b i))
          = ∑ i, rotHom (Circle.exp (t - s)) • (⟪b i, y' s⟫ • b i) :=
            Finset.sum_congr rfl fun i _ ↦ (smul_comm _ _ _).symm
      _ = rotHom (Circle.exp (t - s)) • ∑ i, ⟪b i, y' s⟫ • b i := by
            rw [Finset.smul_sum]
      _ = rotHom (Circle.exp (t - s)) • y' s := by rw [hsum_y']
  rw [Finset.sum_add_distrib, h1, h2, smul_sub]
  abel

private lemma rotExp_smul_eq_cos_add_sin_of_sq {ω : ℝ} (hω : ω ≠ 0) {v : V}
    (hv : rotGenerator V (rotGenerator V v) = -(ω ^ 2) • v) (t : ℝ) :
    rotHom (Circle.exp t) • v =
      Real.cos (ω * t) • v + (ω⁻¹ * Real.sin (ω * t)) • rotGenerator V v := by
  let y : ℝ → V := fun s ↦
    Real.cos (ω * s) • v + (ω⁻¹ * Real.sin (ω * s)) • rotGenerator V v
  let y' : ℝ → V := fun s ↦
    (-(ω * Real.sin (ω * s))) • v + Real.cos (ω * s) • rotGenerator V v
  have hy_deriv : ∀ s : ℝ, HasDerivAt y (y' s) s := fun s ↦ by
    have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (ω * u)) (-(ω * Real.sin (ω * s))) s := by
      have h1 := (Real.hasDerivAt_cos (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)
      exact h1.congr_deriv (by ring)
    have hsin : HasDerivAt (fun u : ℝ ↦ ω⁻¹ * Real.sin (ω * u)) (Real.cos (ω * s)) s := by
      have h1 := ((Real.hasDerivAt_sin (ω * s)).comp s
        ((hasDerivAt_id s).const_mul ω)).const_mul ω⁻¹
      exact h1.congr_deriv (by field_simp [hω])
    exact (hcos.smul_const v).add (hsin.smul_const (rotGenerator V v))
  have hy_ode : ∀ s : ℝ, y' s = rotGenerator V (y s) := fun s ↦ by
    dsimp [y, y']
    rw [map_add, map_smul, map_smul, hv, smul_smul]
    have hcoeff : ω⁻¹ * Real.sin (ω * s) * -(ω ^ 2) = -(ω * Real.sin (ω * s)) := by
      field_simp [hω]
    rw [hcoeff, add_comm]
  let f : ℝ → V := fun s ↦ rotHom (Circle.exp (t - s)) • y s
  have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := fun s ↦ by
    have h1 := hasDerivAt_rotExp_comp (V := V) t hy_deriv s
    rwa [hy_ode s, sub_self, smul_zero] at h1
  have hf_const := is_const_of_deriv_eq_zero
    (fun s ↦ (hf_deriv s).differentiableAt) (fun s ↦ (hf_deriv s).deriv) 0 t
  have hf0 : f 0 = rotHom (Circle.exp t) • v := by
    simp [f, y]
  have hft : f t = y t := by
    simp [f]
  rw [← hf0, hf_const, hft]

/-- Every real eigenvalue $\mu$ of `(rotGenerator V) ^ 2` is either `0` or `-((m : ℝ) ^ 2)` for a
unique positive integer `m : ℕ+`. -/
theorem exists_pnat_of_eigenvector_rotGenerator_sq (horth : IsOrthogonalO2Rep V)
    {μ : ℝ} {v : V} (hv0 : v ≠ 0) (hv : (rotGenerator V ^ 2) v = μ • v) :
    μ = 0 ∨ ∃ m : ℕ+, μ = -((m : ℝ) ^ 2) := by
  have hv' : rotGenerator V (rotGenerator V v) = μ • v := hv
  have hinner : μ * ‖v‖ ^ 2 = -‖rotGenerator V v‖ ^ 2 := by
    have h1 : ⟪v, (rotGenerator V ^ 2) v⟫ = μ * ‖v‖ ^ 2 := by
      rw [hv, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith [inner_rotGenerator_sq_self horth v]
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hμ_nonpos : μ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hpos1 : 0 < μ * ‖v‖ ^ 2 := mul_pos hpos (sq_pos_of_pos hv_norm_pos)
    have hnonpos2 : -‖rotGenerator V v‖ ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
    linarith
  rcases eq_or_lt_of_le hμ_nonpos with rfl | hμ_neg
  · exact Or.inl rfl
  · right
    let ω : ℝ := Real.sqrt (-μ)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr (neg_pos.mpr hμ_neg)
    have hω_sq : ω ^ 2 = -μ := Real.sq_sqrt (neg_nonneg.mpr hμ_neg.le)
    have hv_sq : rotGenerator V (rotGenerator V v) = -(ω ^ 2) • v := by
      rw [hv', hω_sq, neg_neg]
    have h2pi := rotExp_smul_eq_cos_add_sin_of_sq hω_pos.ne' hv_sq (2 * π)
    rw [Circle.exp_two_pi, map_one, one_smul] at h2pi
    have horth_vA : ⟪v, rotGenerator V v⟫ = 0 := by
      have hskew := rotGenerator_skew V horth v v
      rw [real_inner_comm] at hskew
      linarith
    have hinner_v : ⟪v, v⟫ = ⟪v, Real.cos (ω * (2 * π)) • v +
        (ω⁻¹ * Real.sin (ω * (2 * π))) • rotGenerator V v⟫ := congrArg (⟪v, ·⟫) h2pi
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, horth_vA, mul_zero,
      add_zero, real_inner_self_eq_norm_sq] at hinner_v
    have hcos1 : Real.cos (ω * (2 * π)) = 1 :=
      mul_right_cancel₀ (sq_pos_of_pos hv_norm_pos).ne' (by linarith)
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (ω * (2 * π))).mp hcos1
    have h2pi_pos : 0 < 2 * π := by positivity
    have hn_eq : (n : ℝ) = ω := mul_right_cancel₀ h2pi_pos.ne' hn
    have hn_pos : 0 < n := by
      have : (0 : ℝ) < (n : ℝ) := hn_eq.symm ▸ hω_pos
      exact_mod_cast this
    let m : ℕ+ := ⟨n.toNat, by omega⟩
    have hm_cast : (m : ℝ) = ω := by
      have hm_int : ((m : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn_pos.le
      calc
        (m : ℝ) = (((m : ℕ) : ℤ) : ℝ) := by norm_cast
        _ = (n : ℝ) := by rw [hm_int]
        _ = ω := hn_eq
    refine ⟨m, ?_⟩
    rw [hm_cast, hω_sq, neg_neg]

/-! ### 2. $O(2)$-invariance and model linear isometries of the isotypic components -/

/-- The `O2`-action preserves `trivialIsotypicComponent V`. -/
theorem smul_mem_trivialIsotypicComponent {W : Type*} [AddCommMonoid W] [Module ℝ W]
    [DistribMulAction O2 W] [SMulCommClass O2 ℝ W] {v : W}
    (hv : v ∈ trivialIsotypicComponent W) (g : O2) :
    g • v ∈ trivialIsotypicComponent W := by
  rw [mem_trivialIsotypicComponent_iff] at hv ⊢
  intro h
  rw [hv g, hv h]

/-- The `O2`-action preserves `so2FixedSubspace V`. -/
theorem smul_mem_so2FixedSubspace {W : Type*} [AddCommMonoid W] [Module ℝ W]
    [DistribMulAction O2 W] [SMulCommClass O2 ℝ W] {v : W}
    (hv : v ∈ so2FixedSubspace W) (g : O2) :
    g • v ∈ so2FixedSubspace W := by
  rw [mem_so2FixedSubspace_iff] at hv ⊢
  intro h hh
  have hconj : g⁻¹ * h * g ∈ SO2 := by
    simpa [mul_assoc] using SO2_normal.conj_mem h hh g⁻¹
  calc
    h • (g • v) = g • ((g⁻¹ * h * g) • v) := by
      rw [mul_smul, mul_smul, ← mul_smul g g⁻¹, mul_inv_cancel, one_smul]
    _ = g • v := by rw [hv _ hconj]

/-- The `O2`-action preserves `detIsotypicComponent V`. -/
theorem smul_mem_detIsotypicComponent {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [DistribMulAction O2 W] [SMulCommClass O2 ℝ W] {v : W}
    (hv : v ∈ detIsotypicComponent W) (g : O2) :
    g • v ∈ detIsotypicComponent W := by
  rw [mem_detIsotypicComponent_iff] at hv ⊢
  refine ⟨fun h hh ↦ mem_so2FixedSubspace_iff.mp
    (smul_mem_so2FixedSubspace (mem_so2FixedSubspace_iff.mpr hv.1) g) h hh, ?_⟩
  rcases o2_eq_rotHom_or_rotHom_mul_kappa g with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · have hz_inv : rotHom z⁻¹ ∈ SO2 := rotHom_mem_SO2 z⁻¹
    calc
      kappa • (rotHom z • v) = (kappa * rotHom z) • v := (mul_smul _ _ _).symm
      _ = (rotHom z⁻¹ * kappa) • v := by rw [kappa_mul_rot]
      _ = rotHom z⁻¹ • (kappa • v) := mul_smul _ _ _
      _ = rotHom z⁻¹ • (-v) := by rw [hv.2]
      _ = -(rotHom z⁻¹ • v) := smul_neg _ _
      _ = -v := by rw [hv.1 _ hz_inv]
      _ = -(rotHom z • v) := by rw [hv.1 _ (rotHom_mem_SO2 z)]
  · have hz_rot : rotHom z ∈ SO2 := rotHom_mem_SO2 z
    have h1 : (rotHom z * kappa) • v = -v := by
      rw [mul_smul, hv.2, smul_neg, hv.1 _ hz_rot]
    rw [h1, smul_neg, hv.2, neg_neg]

/-- The `O2`-action preserves `foldedIsotypicComponent V m`. -/
theorem smul_mem_foldedIsotypicComponent {m : ℕ+} {v : V}
    (hv : v ∈ foldedIsotypicComponent V m) (g : O2) :
    g • v ∈ foldedIsotypicComponent V m := by
  rw [mem_foldedIsotypicComponent_iff] at hv ⊢
  rcases o2_eq_rotHom_or_rotHom_mul_kappa g with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [← rotExp_smul_comm_rotGenerator, ← rotExp_smul_comm_rotGenerator, hv,
      smul_comm (rotHom (Circle.exp t)) (-((m : ℝ) ^ 2)) v]
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [mul_smul]
    have hkapA : ∀ w : V, rotGenerator V (kappa • w) = -(kappa • rotGenerator V w) := fun w ↦ by
      have h1 := congrArg (-·) (kappa_smul_rotGenerator V w)
      simpa using h1.symm
    have hkapA2 : rotGenerator V (rotGenerator V (kappa • v)) =
        kappa • rotGenerator V (rotGenerator V v) := by
      rw [hkapA v, map_neg, hkapA (rotGenerator V v), neg_neg]
    rw [← rotExp_smul_comm_rotGenerator, ← rotExp_smul_comm_rotGenerator, hkapA2, hv,
      smul_comm kappa (-((m : ℝ) ^ 2)) v,
      smul_comm (rotHom (Circle.exp t)) (-((m : ℝ) ^ 2)) (kappa • v)]

/-- On `foldedIsotypicComponent V m`, `rotHom (Circle.exp t)` acts by
`cos (m * t) • v + ((m : ℝ)⁻¹ * sin (m * t)) • rotGenerator V v`. -/
theorem rotExp_smul_foldedIsotypicComponent {m : ℕ+} {v : V}
    (hv : v ∈ foldedIsotypicComponent V m) (t : ℝ) :
    rotHom (Circle.exp t) • v =
      Real.cos ((m : ℝ) * t) • v +
        ((m : ℝ)⁻¹ * Real.sin ((m : ℝ) * t)) • rotGenerator V v :=
  rotExp_smul_eq_cos_add_sin_of_sq (Nat.cast_ne_zero.mpr m.ne_zero)
    (mem_foldedIsotypicComponent_iff.mp hv) t

/-- Map `(m : ℝ)⁻¹ • rotGenerator V` sends `foldedIsotypicPlus V m` into
`foldedIsotypicMinus V m`. -/
theorem inv_m_smul_rotGenerator_mem_minus {m : ℕ+} {v : V}
    (hv : v ∈ foldedIsotypicPlus V m) :
    ((m : ℝ)⁻¹ • rotGenerator V v) ∈ foldedIsotypicMinus V m := by
  rw [mem_foldedIsotypicPlus_iff] at hv
  rw [mem_foldedIsotypicMinus_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_foldedIsotypicComponent_iff, map_smul, map_smul,
      mem_foldedIsotypicComponent_iff.mp hv.1, map_smul,
      smul_comm (m : ℝ)⁻¹ (-((m : ℝ) ^ 2)) (rotGenerator V v)]
  · rw [smul_comm, kappa_smul_rotGenerator, hv.2, smul_neg]

/-- Map `-(m : ℝ)⁻¹ • rotGenerator V` sends `foldedIsotypicMinus V m` into
`foldedIsotypicPlus V m`. -/
theorem neg_inv_m_smul_rotGenerator_mem_plus {m : ℕ+} {w : V}
    (hw : w ∈ foldedIsotypicMinus V m) :
    (-((m : ℝ)⁻¹ • rotGenerator V w)) ∈ foldedIsotypicPlus V m := by
  rw [mem_foldedIsotypicMinus_iff] at hw
  rw [mem_foldedIsotypicPlus_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_foldedIsotypicComponent_iff, map_neg, map_neg, map_smul, map_smul,
      mem_foldedIsotypicComponent_iff.mp hw.1, map_smul, smul_neg,
      smul_comm (m : ℝ)⁻¹ (-((m : ℝ) ^ 2)) (rotGenerator V w)]
  · rw [smul_neg, smul_comm, kappa_smul_rotGenerator, hw.2, map_neg, neg_neg]

private lemma norm_inv_m_smul_rotGenerator (horth : IsOrthogonalO2Rep V) {m : ℕ+} {v : V}
    (hv : v ∈ foldedIsotypicComponent V m) :
    ‖(m : ℝ)⁻¹ • rotGenerator V v‖ = ‖v‖ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr hm_pos.le), mul_pow]
  have hsq : ‖rotGenerator V v‖ ^ 2 = (m : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    have h1 := inner_rotGenerator_sq_self horth v
    have h2 : (rotGenerator V ^ 2) v = -((m : ℝ) ^ 2) • v :=
      mem_foldedIsotypicComponent_iff.mp hv
    rw [h2, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    linarith
  rw [hsq]
  field_simp [hm_pos.ne']

/-- Elements of `+1` and `-1` eigenspaces of `kappa` in an orthogonal representation are
orthogonal. -/
theorem inner_plus_minus_eq_zero {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [DistribMulAction O2 W] (horth : IsOrthogonalO2Rep W)
    {u w : W} (hu : kappa • u = u) (hw : kappa • w = -w) :
    ⟪u, w⟫ = 0 := by
  have h1 : ⟪kappa • u, kappa • w⟫ = ⟪u, w⟫ := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← smul_add, horth kappa (u + w), horth kappa u, horth kappa w]
  rw [hu, hw, inner_neg_right] at h1
  linarith

/-- `foldedIsotypicPlus V m` and `foldedIsotypicMinus V m` are orthogonal. -/
theorem foldedIsotypicPlus_isOrtho_minus (horth : IsOrthogonalO2Rep V) (m : ℕ+) :
    foldedIsotypicPlus V m ⟂ foldedIsotypicMinus V m := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu w hw
  exact inner_plus_minus_eq_zero horth
    (mem_foldedIsotypicPlus_iff.mp hu).2 (mem_foldedIsotypicMinus_iff.mp hw).2

/-- `foldedIsotypicPlus V m ⊔ foldedIsotypicMinus V m = foldedIsotypicComponent V m`. -/
theorem foldedIsotypicPlus_sup_minus_eq (m : ℕ+) :
    foldedIsotypicPlus V m ⊔ foldedIsotypicMinus V m = foldedIsotypicComponent V m := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) fun v hv ↦ ?_
  have hv_kap : kappa • v ∈ foldedIsotypicComponent V m :=
    smul_mem_foldedIsotypicComponent hv kappa
  have hplus : (1 / 2 : ℝ) • (v + kappa • v) ∈ foldedIsotypicPlus V m := by
    rw [mem_foldedIsotypicPlus_iff]
    refine ⟨(foldedIsotypicComponent V m).smul_mem _
      ((foldedIsotypicComponent V m).add_mem hv hv_kap), ?_⟩
    rw [smul_comm, smul_add, ← mul_smul, kappa_mul_self, one_smul, add_comm]
  have hminus : (1 / 2 : ℝ) • (v - kappa • v) ∈ foldedIsotypicMinus V m := by
    rw [mem_foldedIsotypicMinus_iff]
    refine ⟨(foldedIsotypicComponent V m).smul_mem _
      ((foldedIsotypicComponent V m).sub_mem hv hv_kap), ?_⟩
    rw [smul_comm, smul_sub, ← mul_smul, kappa_mul_self, one_smul, ← smul_neg, neg_sub]
  have hsum : (1 / 2 : ℝ) • (v + kappa • v) + (1 / 2 : ℝ) • (v - kappa • v) = v := by
    rw [smul_add, smul_sub, add_add_sub_cancel, ← add_smul]
    norm_num
  rw [← hsum]
  exact Submodule.add_mem (foldedIsotypicPlus V m ⊔ foldedIsotypicMinus V m)
    (Submodule.mem_sup_left hplus) (Submodule.mem_sup_right hminus)

/-- Orthonormal basis of `foldedIsotypicComponent V m` built from an orthonormal basis `b` of
`foldedIsotypicPlus V m` and its image `(m : ℝ)⁻¹ • rotGenerator V (b i)` in
`foldedIsotypicMinus V m`. -/
private noncomputable def foldedOrthonormalBasis (horth : IsOrthogonalO2Rep V) (m : ℕ+) :
    OrthonormalBasis (Fin (Module.finrank ℝ (foldedIsotypicPlus V m)) × Fin 2) ℝ
      (foldedIsotypicComponent V m) := by
  let r := Module.finrank ℝ (foldedIsotypicPlus V m)
  let b : OrthonormalBasis (Fin r) ℝ (foldedIsotypicPlus V m) :=
    stdOrthonormalBasis ℝ (foldedIsotypicPlus V m)
  let e : Fin r × Fin 2 → foldedIsotypicComponent V m := fun p ↦
    if p.2 = 0 then ⟨(b p.1 : V), (mem_foldedIsotypicPlus_iff.mp (b p.1).2).1⟩
    else ⟨(m : ℝ)⁻¹ • rotGenerator V (b p.1 : V),
      (mem_foldedIsotypicMinus_iff.mp (inv_m_smul_rotGenerator_mem_minus (b p.1).2)).1⟩
  have hon : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, j⟩ ⟨i', j'⟩
    fin_cases j <;> fin_cases j'
    · have he0 : ∀ k : Fin r, (e (k, (0 : Fin 2)) : V) = b k := fun _ ↦ rfl
      change ⟪(e (i, (0 : Fin 2)) : V), (e (i', (0 : Fin 2)) : V)⟫ = _
      rw [he0 i, he0 i']
      simpa using b.inner_eq_ite i i'
    · have he0 : (e (i, (0 : Fin 2)) : V) = b i := rfl
      have he1 : (e (i', (1 : Fin 2)) : V) = (m : ℝ)⁻¹ • rotGenerator V (b i' : V) := rfl
      change ⟪(e (i, (0 : Fin 2)) : V), (e (i', (1 : Fin 2)) : V)⟫ =
        if (i, (0 : Fin 2)) = (i', (1 : Fin 2)) then 1 else 0
      rw [he0, he1]
      have hne : ¬ ((i, (0 : Fin 2)) = (i', (1 : Fin 2))) := by
        intro h
        have h2 : (0 : Fin 2) = 1 := congrArg Prod.snd h
        exact absurd h2 (by decide)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
      exact inner_plus_minus_eq_zero horth
        (mem_foldedIsotypicPlus_iff.mp (b i).2).2
        (mem_foldedIsotypicMinus_iff.mp (inv_m_smul_rotGenerator_mem_minus (b i').2)).2
    · have he1 : (e (i, (1 : Fin 2)) : V) = (m : ℝ)⁻¹ • rotGenerator V (b i : V) := rfl
      have he0 : (e (i', (0 : Fin 2)) : V) = b i' := rfl
      change ⟪(e (i, (1 : Fin 2)) : V), (e (i', (0 : Fin 2)) : V)⟫ =
        if (i, (1 : Fin 2)) = (i', (0 : Fin 2)) then 1 else 0
      rw [he1, he0, real_inner_comm]
      have hne : ¬ ((i, (1 : Fin 2)) = (i', (0 : Fin 2))) := by
        intro h
        have h2 : (1 : Fin 2) = 0 := congrArg Prod.snd h
        exact absurd h2 (by decide)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
      exact inner_plus_minus_eq_zero horth
        (mem_foldedIsotypicPlus_iff.mp (b i').2).2
        (mem_foldedIsotypicMinus_iff.mp (inv_m_smul_rotGenerator_mem_minus (b i).2)).2
    · have he1 : ∀ k : Fin r, (e (k, (1 : Fin 2)) : V) =
          (m : ℝ)⁻¹ • rotGenerator V (b k : V) := fun _ ↦ rfl
      change ⟪(e (i, (1 : Fin 2)) : V), (e (i', (1 : Fin 2)) : V)⟫ = _
      rw [he1 i, he1 i']
      simp only [Prod.mk.injEq, and_true]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
      rw [real_inner_smul_left, real_inner_smul_right,
        rotGenerator_skew V horth (b i : V) (rotGenerator V (b i' : V)),
        mem_foldedIsotypicComponent_iff.mp (mem_foldedIsotypicPlus_iff.mp (b i').2).1,
        real_inner_smul_right]
      have hbi : ⟪(b i : V), (b i' : V)⟫ = if i = i' then 1 else 0 := by
        simpa using b.inner_eq_ite i i'
      rw [hbi]
      split_ifs with hii'
      · field_simp [hm_pos.ne']
      · simp
  refine OrthonormalBasis.mkOfOrthogonalEqBot hon ?_
  rw [Submodule.eq_bot_iff]
  rintro ⟨x, hx⟩ hxorth
  rw [Submodule.mem_orthogonal] at hxorth
  have hx_decomp : x ∈ foldedIsotypicPlus V m ⊔ foldedIsotypicMinus V m := by
    rw [foldedIsotypicPlus_sup_minus_eq]
    exact hx
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx_decomp
  have hu0 : u = 0 := by
    have hu_mem : (⟨u, hu⟩ : foldedIsotypicPlus V m) = 0 := by
      rw [← b.sum_repr' ⟨u, hu⟩]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi0 := hxorth (e (i, 0)) (Submodule.subset_span ⟨(i, 0), rfl⟩)
      have hi0' : ⟪(b i : V), u + w⟫ = 0 := by
        simpa [e] using hi0
      have hiw : ⟪(b i : V), w⟫ = 0 := inner_plus_minus_eq_zero horth
        (mem_foldedIsotypicPlus_iff.mp (b i).2).2 (mem_foldedIsotypicMinus_iff.mp hw).2
      rw [inner_add_right, hiw, add_zero] at hi0'
      have hcoord : ⟪b i, (⟨u, hu⟩ : foldedIsotypicPlus V m)⟫ = 0 := hi0'
      rw [hcoord, zero_smul]
    exact congrArg Subtype.val hu_mem
  have hw0 : w = 0 := by
    let u' : V := -((m : ℝ)⁻¹ • rotGenerator V w)
    have hu' : u' ∈ foldedIsotypicPlus V m := neg_inv_m_smul_rotGenerator_mem_plus hw
    have hu'_eq : u' = 0 := by
      have hu'_mem : (⟨u', hu'⟩ : foldedIsotypicPlus V m) = 0 := by
        rw [← b.sum_repr' ⟨u', hu'⟩]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi1 := hxorth (e (i, 1)) (Submodule.subset_span ⟨(i, 1), rfl⟩)
        have hi1' : ⟪(m : ℝ)⁻¹ • rotGenerator V (b i : V), u + w⟫ = 0 := by
          simpa [e] using hi1
        have hiu : ⟪(m : ℝ)⁻¹ • rotGenerator V (b i : V), u⟫ = 0 := by
          rw [real_inner_comm]
          exact inner_plus_minus_eq_zero horth (mem_foldedIsotypicPlus_iff.mp hu).2
            (mem_foldedIsotypicMinus_iff.mp (inv_m_smul_rotGenerator_mem_minus (b i).2)).2
        rw [inner_add_right, hiu, zero_add] at hi1'
        have hskew : ⟪(b i : V), u'⟫ = ⟪(m : ℝ)⁻¹ • rotGenerator V (b i : V), w⟫ := by
          dsimp [u']
          rw [inner_neg_right, real_inner_smul_right, real_inner_smul_left,
            rotGenerator_skew V horth (b i : V) w]
          ring
        have hcoord : ⟪b i, (⟨u', hu'⟩ : foldedIsotypicPlus V m)⟫ = 0 := by
          change ⟪(b i : V), u'⟫ = 0
          rw [hskew, hi1']
        rw [hcoord, zero_smul]
      exact congrArg Subtype.val hu'_mem
    have hnorm0 : ‖w‖ = 0 := by
      have hn := norm_inv_m_smul_rotGenerator horth (mem_foldedIsotypicMinus_iff.mp hw).1
      have hneg0 : (m : ℝ)⁻¹ • rotGenerator V w = 0 := by
        have : -((m : ℝ)⁻¹ • rotGenerator V w) = 0 := hu'_eq
        exact neg_eq_zero.mp this
      rw [hneg0, norm_zero] at hn
      exact hn.symm
    exact norm_eq_zero.mp hnorm0
  ext
  simp [hu0, hw0]

/-- $O(2)$-equivariant linear isometry equivalence between `foldedIsotypicComponent V m` and
`PiLp 2 (fun _ : Fin r ↦ FoldedRepSpace m)` where
`r = Module.finrank ℝ (foldedIsotypicPlus V m)`. -/
noncomputable def foldedIsotypicComponentEquivPiLp (horth : IsOrthogonalO2Rep V) (m : ℕ+) :
    { Φ : foldedIsotypicComponent V m ≃ₗᵢ[ℝ]
        PiLp 2 (fun _ : Fin (Module.finrank ℝ (foldedIsotypicPlus V m)) ↦ FoldedRepSpace m) //
      ∀ (g : O2) (x : foldedIsotypicComponent V m),
        Φ ⟨g • x.1, smul_mem_foldedIsotypicComponent x.2 g⟩ = g • Φ x } := by
  let r := Module.finrank ℝ (foldedIsotypicPlus V m)
  let b := stdOrthonormalBasis ℝ (foldedIsotypicPlus V m)
  let bf := foldedOrthonormalBasis horth m
  let toFunLM : foldedIsotypicComponent V m →ₗ[ℝ]
      PiLp 2 (fun _ : Fin r ↦ FoldedRepSpace m) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin r ↦
        FoldedRepSpace.ofComplex (⟪(b i : V), x.1⟫ +
          ⟪(m : ℝ)⁻¹ • rotGenerator V (b i : V), x.1⟫ * Complex.I)
      map_add' := fun x y ↦ by
        ext i
        change (⟪(b i : V), x.1 + y.1⟫ : ℂ) +
            (⟪(m : ℝ)⁻¹ • rotGenerator V (b i : V), x.1 + y.1⟫ : ℂ) * Complex.I =
          ((⟪(b i : V), x.1⟫ : ℂ) +
            (⟪(m : ℝ)⁻¹ • rotGenerator V (b i : V), x.1⟫ : ℂ) * Complex.I) +
          ((⟪(b i : V), y.1⟫ : ℂ) +
            (⟪(m : ℝ)⁻¹ • rotGenerator V (b i : V), y.1⟫ : ℂ) * Complex.I)
        rw [inner_add_right, inner_add_right]
        push_cast
        ring
      map_smul' := fun c x ↦ by
        ext i
        simp only [RingHom.id_apply, PiLp.smul_apply]
        change (⟪(b i : V), c • x.1⟫ +
            ⟪(m : ℝ)⁻¹ • rotGenerator V (b i : V), c • x.1⟫ * Complex.I) =
          c * (⟪(b i : V), x.1⟫ + ⟪(m : ℝ)⁻¹ • rotGenerator V (b i : V), x.1⟫ * Complex.I)
        rw [real_inner_smul_right, real_inner_smul_right]
        push_cast
        ring }
  have hnorm : ∀ x : foldedIsotypicComponent V m, ‖toFunLM x‖ = ‖x‖ := by
    intro x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    have hbf : ∑ p : Fin r × Fin 2, ⟪bf p, x⟫ ^ 2 = ‖x‖ ^ 2 := bf.sum_sq_inner_right x
    rw [Fintype.sum_prod_type] at hbf
    rw [← hbf]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_two]
    have hnorm_c : ‖(toFunLM x) i‖ ^ 2 =
        ⟪(b i : V), x.1⟫ ^ 2 + ⟪(m : ℝ)⁻¹ • rotGenerator V (b i : V), x.1⟫ ^ 2 := by
      change ‖(⟪(b i : V), x.1⟫ : ℂ) +
        (⟪(m : ℝ)⁻¹ • rotGenerator V (b i : V), x.1⟫ : ℂ) * Complex.I‖ ^ 2 = _
      rw [Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
    have hbf0 : ⟪bf (i, 0), x⟫ = ⟪(b i : V), x.1⟫ := by
      dsimp [bf, foldedOrthonormalBasis]
      rw [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
      rfl
    have hbf1 : ⟪bf (i, 1), x⟫ = ⟪(m : ℝ)⁻¹ • rotGenerator V (b i : V), x.1⟫ := by
      dsimp [bf, foldedOrthonormalBasis]
      rw [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
      rfl
    rw [hnorm_c, hbf0, hbf1]
  let li : foldedIsotypicComponent V m →ₗᵢ[ℝ]
      PiLp 2 (fun _ : Fin r ↦ FoldedRepSpace m) := ⟨toFunLM, hnorm⟩
  have hfin : Module.finrank ℝ (foldedIsotypicComponent V m) =
      Module.finrank ℝ (PiLp 2 (fun _ : Fin r ↦ FoldedRepSpace m)) := by
    rw [Module.finrank_eq_card_basis bf.toBasis, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    have hpi : Module.finrank ℝ (PiLp 2 (fun _ : Fin r ↦ FoldedRepSpace m)) =
        ∑ _i : Fin r, Module.finrank ℝ (FoldedRepSpace m) := by
      rw [(WithLp.linearEquiv 2 ℝ (Fin r → FoldedRepSpace m)).finrank_eq,
        Module.finrank_pi_fintype]
    have hfold : Module.finrank ℝ (FoldedRepSpace m) = 2 := by
      change Module.finrank ℝ ℂ = 2
      rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq, Module.finrank_prod,
        Module.finrank_self]
    rw [hpi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hfold]
  let Φ := li.toLinearIsometryEquiv hfin
  refine ⟨Φ, fun g x ↦ ?_⟩
  ext i
  change (⟪(b i : V), g • x.1⟫ +
      ⟪(m : ℝ)⁻¹ • rotGenerator V (b i : V), g • x.1⟫ * Complex.I) =
    foldedRepO2 m g (⟪(b i : V), x.1⟫ +
      ⟪(m : ℝ)⁻¹ • rotGenerator V (b i : V), x.1⟫ * Complex.I)
  have horth_inner : ∀ u v : V, ⟪g • u, g • v⟫ = ⟪u, v⟫ := fun u v ↦ by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← smul_add, horth g (u + v), horth g u, horth g v]
  have hadj : ∀ u : V, ⟪u, g • x.1⟫ = ⟪g⁻¹ • u, x.1⟫ := fun u ↦ by
    have h1 := horth_inner (g⁻¹ • u) x.1
    rw [← mul_smul, mul_inv_cancel, one_smul] at h1
    exact h1
  rw [hadj (b i : V), hadj ((m : ℝ)⁻¹ • rotGenerator V (b i : V))]
  let u₀ : V := (b i : V)
  let w₀ : V := (m : ℝ)⁻¹ • rotGenerator V (b i : V)
  change ⟪g⁻¹ • u₀, x.1⟫ + ⟪g⁻¹ • w₀, x.1⟫ * Complex.I =
    foldedRepO2 m g (⟪u₀, x.1⟫ + ⟪w₀, x.1⟫ * Complex.I)
  have hu₀_comp : u₀ ∈ foldedIsotypicComponent V m :=
    (mem_foldedIsotypicPlus_iff.mp (b i).2).1
  have hu₀_kap : kappa • u₀ = u₀ :=
    (mem_foldedIsotypicPlus_iff.mp (b i).2).2
  have hw₀_comp : w₀ ∈ foldedIsotypicComponent V m :=
    (mem_foldedIsotypicMinus_iff.mp (inv_m_smul_rotGenerator_mem_minus (b i).2)).1
  have hw₀_kap : kappa • w₀ = -w₀ :=
    (mem_foldedIsotypicMinus_iff.mp (inv_m_smul_rotGenerator_mem_minus (b i).2)).2
  have hAu₀ : ∀ θ : ℝ, ((m : ℝ)⁻¹ * Real.sin ((m : ℝ) * θ)) • rotGenerator V u₀ =
      Real.sin ((m : ℝ) * θ) • w₀ := fun θ ↦ by
    dsimp [w₀]
    rw [smul_smul, mul_comm]
  have hAw₀ : (m : ℝ)⁻¹ • rotGenerator V w₀ = -u₀ := by
    dsimp [w₀]
    rw [map_smul, mem_foldedIsotypicComponent_iff.mp hu₀_comp, smul_smul, smul_smul]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
    have hcoeff : (m : ℝ)⁻¹ * (m : ℝ)⁻¹ * -((m : ℝ) ^ 2) = -1 := by field_simp
    rw [hcoeff, neg_one_smul]
  rcases o2_eq_rotHom_or_rotHom_mul_kappa g with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have hginv : (rotHom (Circle.exp t))⁻¹ = rotHom (Circle.exp (-t)) := by
      rw [← map_inv, ← Circle.exp_neg]
    rw [hginv]
    have hrot_u : rotHom (Circle.exp (-t)) • u₀ =
        Real.cos ((m : ℝ) * t) • u₀ - Real.sin ((m : ℝ) * t) • w₀ := by
      have h1 := rotExp_smul_foldedIsotypicComponent hu₀_comp (-t)
      rw [mul_neg, Real.cos_neg, Real.sin_neg, mul_neg, neg_smul, hAu₀ t,
        ← sub_eq_add_neg] at h1
      exact h1
    have hrot_w : rotHom (Circle.exp (-t)) • w₀ =
        Real.cos ((m : ℝ) * t) • w₀ + Real.sin ((m : ℝ) * t) • u₀ := by
      have h1 := rotExp_smul_foldedIsotypicComponent hw₀_comp (-t)
      have hsin_w : ((m : ℝ)⁻¹ * Real.sin ((m : ℝ) * t)) • rotGenerator V w₀ =
          -(Real.sin ((m : ℝ) * t) • u₀) := by
        rw [mul_comm, ← smul_smul, hAw₀, smul_neg]
      rw [mul_neg, Real.cos_neg, Real.sin_neg, mul_neg, neg_smul, hsin_w,
        ← sub_eq_add_neg, sub_neg_eq_add] at h1
      exact h1
    rw [hrot_u, hrot_w, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      foldedRepO2_rotHom_exp]
    have hexp : Complex.exp (↑(m : ℕ) * ↑t * Complex.I) =
        ↑(Real.cos ((m : ℝ) * t)) + ↑(Real.sin ((m : ℝ) * t)) * Complex.I := by
      have harg : (↑(m : ℕ) : ℂ) * (t : ℂ) * Complex.I =
          (((m : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; rfl
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp]
    have hw_eq : (m : ℝ)⁻¹ * ⟪rotGenerator V (b i : V), x.1⟫ = ⟪w₀, x.1⟫ := by
      dsimp [w₀]
      rw [real_inner_smul_left]
    rw [hw_eq]
    have hsin_u : ⟪Real.sin ((m : ℝ) * t) • u₀, x.1⟫ =
        Real.sin ((m : ℝ) * t) * ⟪u₀, x.1⟫ := real_inner_smul_left _ _ _
    rw [hsin_u]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have hginv : (rotHom (Circle.exp t) * kappa)⁻¹ = kappa * rotHom (Circle.exp (-t)) := by
      rw [mul_inv_rev, kappa_inv, ← map_inv, ← Circle.exp_neg]
    rw [hginv, mul_smul, mul_smul]
    have hkap_rot_u : (kappa * rotHom (Circle.exp (-t))) • u₀ =
        Real.cos ((m : ℝ) * t) • u₀ + Real.sin ((m : ℝ) * t) • w₀ := by
      rw [kappa_mul_rot, ← Circle.exp_neg, neg_neg, mul_smul, hu₀_kap]
      have h1 := rotExp_smul_foldedIsotypicComponent hu₀_comp t
      rw [hAu₀ t] at h1
      exact h1
    have hkap_rot_w : (kappa * rotHom (Circle.exp (-t))) • w₀ =
        -(Real.cos ((m : ℝ) * t) • w₀) + Real.sin ((m : ℝ) * t) • u₀ := by
      rw [kappa_mul_rot, ← Circle.exp_neg, neg_neg, mul_smul, hw₀_kap, smul_neg]
      have h1 := rotExp_smul_foldedIsotypicComponent hw₀_comp t
      have hsin_w : ((m : ℝ)⁻¹ * Real.sin ((m : ℝ) * t)) • rotGenerator V w₀ =
          -(Real.sin ((m : ℝ) * t) • u₀) := by
        rw [mul_comm, ← smul_smul, hAw₀, smul_neg]
      rw [hsin_w] at h1
      rw [h1, neg_add, neg_neg]
    rw [← mul_smul, ← mul_smul, hkap_rot_u, hkap_rot_w, inner_add_left, inner_add_left,
      inner_neg_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, foldedRepO2_rotHom_mul_kappa, ← Circle.exp_natCast_mul,
      Circle.coe_exp]
    have hexp : Complex.exp (↑(((m : ℕ) : ℝ) * t) * Complex.I) =
        ↑(Real.cos ((m : ℝ) * t)) + ↑(Real.sin ((m : ℝ) * t)) * Complex.I := by
      have harg : (↑(((m : ℕ) : ℝ) * t) : ℂ) * Complex.I =
          (((m : ℝ) * t : ℝ) : ℂ) * Complex.I := rfl
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp]
    have hw_eq : (m : ℝ)⁻¹ * ⟪rotGenerator V (b i : V), x.1⟫ = ⟪w₀, x.1⟫ := by
      dsimp [w₀]
      rw [real_inner_smul_left]
    rw [hw_eq]
    have hsin_u : ⟪Real.sin ((m : ℝ) * t) • u₀, x.1⟫ =
        Real.sin ((m : ℝ) * t) * ⟪u₀, x.1⟫ := real_inner_smul_left _ _ _
    rw [hsin_u]
    have hconj : starRingEnd ℂ (↑⟪u₀, x.1⟫ + ↑⟪w₀, x.1⟫ * Complex.I) =
        ↑⟪u₀, x.1⟫ - ↑⟪w₀, x.1⟫ * Complex.I := by
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      rfl
    rw [hconj]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

/-- $O(2)$-equivariant linear isometry equivalence between `trivialIsotypicComponent V` and
`PiLp 2 (fun _ : Fin (Module.finrank ℝ (trivialIsotypicComponent V)) ↦ TrivialRepSpace)`. -/
noncomputable def trivialIsotypicComponentEquivPiLp (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction O2 W]
    [SMulCommClass O2 ℝ W] :
    { Φ : trivialIsotypicComponent W ≃ₗᵢ[ℝ]
        PiLp 2 (fun _ : Fin (Module.finrank ℝ (trivialIsotypicComponent W)) ↦
          TrivialRepSpace) //
      ∀ (g : O2) (x : trivialIsotypicComponent W),
        Φ ⟨g • x.1, smul_mem_trivialIsotypicComponent x.2 g⟩ = g • Φ x } := by
  let r := Module.finrank ℝ (trivialIsotypicComponent W)
  let b := stdOrthonormalBasis ℝ (trivialIsotypicComponent W)
  let Φ : trivialIsotypicComponent W ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin r ↦ TrivialRepSpace) :=
    b.repr
  refine ⟨Φ, fun g x ↦ ?_⟩
  ext i
  have hgx : g • x.1 = x.1 := (mem_trivialIsotypicComponent_iff.mp x.2) g
  have hsub : (⟨g • x.1, smul_mem_trivialIsotypicComponent x.2 g⟩ :
      trivialIsotypicComponent W) = x := Subtype.ext hgx
  rw [hsub]
  rfl

/-- $O(2)$-equivariant linear isometry equivalence between `detIsotypicComponent V` and
`PiLp 2 (fun _ : Fin (Module.finrank ℝ (detIsotypicComponent V)) ↦ DetRepSpace)`. -/
noncomputable def detIsotypicComponentEquivPiLp (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction O2 W]
    [SMulCommClass O2 ℝ W] :
    { Φ : detIsotypicComponent W ≃ₗᵢ[ℝ]
        PiLp 2 (fun _ : Fin (Module.finrank ℝ (detIsotypicComponent W)) ↦ DetRepSpace) //
      ∀ (g : O2) (x : detIsotypicComponent W),
        Φ ⟨g • x.1, smul_mem_detIsotypicComponent x.2 g⟩ = g • Φ x } := by
  let r := Module.finrank ℝ (detIsotypicComponent W)
  let b := stdOrthonormalBasis ℝ (detIsotypicComponent W)
  let Φ : detIsotypicComponent W ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin r ↦ DetRepSpace) :=
    b.repr
  refine ⟨Φ, fun g x ↦ ?_⟩
  ext i
  have h1 : ((Φ ⟨g • x.1, smul_mem_detIsotypicComponent x.2 g⟩) i : ℝ) =
      ⟪(b i : W), g • x.1⟫ := by
    change (b.repr ⟨g • x.1, smul_mem_detIsotypicComponent x.2 g⟩) i = _
    rw [b.repr_apply_apply]
    rfl
  have h2 : ((g • Φ x) i : ℝ) =
      (g : Matrix (Fin 2) (Fin 2) ℝ).det * ⟪(b i : W), x.1⟫ := by
    have hpi : (g • Φ x) i = g • ((Φ x) i) := rfl
    rw [hpi]
    change DetRepSpace.toReal (g • DetRepSpace.ofReal ((b.repr x) i)) = _
    rw [detRepSpace_smul_toReal, b.repr_apply_apply]
    rfl
  change ((Φ ⟨g • x.1, smul_mem_detIsotypicComponent x.2 g⟩) i : ℝ) =
    ((g • Φ x) i : ℝ)
  rw [h1, h2]
  rcases o2_eq_rotHom_or_rotHom_mul_kappa g with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · have hgx : rotHom z • x.1 = x.1 := (mem_detIsotypicComponent_iff.mp x.2).1 _ (rotHom_mem_SO2 z)
    rw [hgx, mem_SO2_iff.mp (rotHom_mem_SO2 z), one_mul]
  · have hgx : (rotHom z * kappa) • x.1 = -x.1 := by
      rw [mul_smul, (mem_detIsotypicComponent_iff.mp x.2).2, smul_neg,
        (mem_detIsotypicComponent_iff.mp x.2).1 _ (rotHom_mem_SO2 z)]
    have hdet : ((rotHom z * kappa : O2) : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
      rw [Matrix.UnitaryGroup.mul_val, Matrix.det_mul, mem_SO2_iff.mp (rotHom_mem_SO2 z),
        kappa_det, one_mul]
    rw [hgx, inner_neg_right, hdet, neg_one_mul]

end IsotypicDecompositionBase

end Papers.arxiv_2510_10901
