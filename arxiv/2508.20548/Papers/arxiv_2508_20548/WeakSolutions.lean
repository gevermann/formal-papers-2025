module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra V. Antoniouk, Anatoly N.
   Kochubei, "Non-Archimedean Neumann problem: weak and strong solutions", arXiv:2508.20548 (v1),
   https://arxiv.org/abs/2508.20548v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20548.IntegrationByParts

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak Solutions, Variational Formulation, and Maximum Principle

Formalization of Section 5 of Alexandra V.
Antoniouk and Anatoly N. Kochubei, *Non-Archimedean Neumann problem: weak and strong solutions*
(`arXiv:2508.20548v1`) under standard Lean axioms.

## Main declarations

* `IsWeakNeumannSol`, `IsWeakNeumannSolSpace`: weak solution predicates and linearity helpers.
* `weakFunctional`, `abs_weakFunctional_le`, `weakFunctional_add_smul`,
  `hasDerivAt_weakFunctional`, `prop2_critical_iff_isWeakNeumannSol`: variational functional
  $\mathbf{J}$ and critical-point characterization (Proposition 5.1).
* `prop3_eqOn_const_of_gagliardoEnergy_eq_zero`, `prop3_const_ae_of_isWeakNeumannSol`,
  `sub_const_ae_of_isWeakNeumannSol_mem`: maximum principle (Proposition 5.2) and uniqueness.
* `errata_weakFunctional_not_linear_bound`, `errata_prop3_exterior_l1_counterexample`: Section 5
  errata witnesses (L485 linear vs quadratic bound, L502 exterior $L^1$ domain).

## Source correspondence

* `Neumann_AK-10.tex` (`\label{sec5}`, L466–515):
  - Weak solution definition (L469–472): `IsWeakNeumannSol`, `IsWeakNeumannSolSpace`,
    `IsWeakNeumannSol.of_isStrongNeumannSol`.
  - Proposition 5.1 (`\label{prop2}`, L476–498): `weakFunctional`, `abs_weakFunctional_le`,
    `weakFunctional_add_smul`, `hasDerivAt_weakFunctional`, `prop2_critical_iff_isWeakNeumannSol`,
    `prop2_isWeakNeumannSol_of_critical`.
  - Proposition 5.2 (`\label{prop3}`, L501–515): `prop3_eqOn_const_of_gagliardoEnergy_eq_zero`,
    `prop3_const_ae_of_isWeakNeumannSol`, `sub_const_ae_of_isWeakNeumannSol_mem`.

## Formalization Notes

* L485 claims $\lvert \mathbf{J}[u] \rvert \le C \lVert u \rVert$ (linear bound); refuted by
  `errata_weakFunctional_not_linear_bound` and repaired by the quadratic-plus-linear bound
  `abs_weakFunctional_le`.
* L502 writes $g \in L^1(\Omega)$ instead of $g \in L^1(K^n \setminus \Omega)$; refuted by
  `errata_prop3_exterior_l1_counterexample` and repaired in `prop3_const_ae_of_isWeakNeumannSol`.
-/

public section

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel VladimirovTaibleson
open scoped ENNReal NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2508_20548

open FractionalSobolevSpace (rep rep_mem coe_mk_ae_eq rep_add_ae_eq rep_smul_ae_eq)

section GagliardoBilinearity

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

private lemma sq_rpow_half_eq_ws {x a : ℝ} (hx : 0 ≤ x) : (x ^ (a / 2)) ^ 2 = x ^ a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; push_cast; ring

/-- Integrability of the Gagliardo bilinear integrand on the off-complement domain. -/
theorem integrableOn_gagliardoIntegrand_of_memFractionalSobolev {n : ℕ} {α : ℝ} {N : ℤ}
    {ρ₁ ρ₂ u v : (Fin n → K) → ℝ} (hu : MemFractionalSobolev K n α N ρ₁ u)
    (hv : MemFractionalSobolev K n α N ρ₂ v) :
    IntegrableOn (fun p : (Fin n → K) × (Fin n → K) ↦ (u p.1 - u p.2) * (v p.1 - v p.2) /
        (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
      (offComplDomain n (localClosedBall K n N))
      ((localVecAddHaar K n).prod (localVecAddHaar K n)) := by
  refine (hu.memLp_offCompl.integrable_mul hv.memLp_offCompl).congr
    (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [div_mul_div_comm, ← sq, sq_rpow_half_eq_ws (localSupNorm_nonneg _)]

/-- Left additivity of `gagliardoEnergy` on fractional Sobolev functions. -/
theorem gagliardoEnergy_add_left {n : ℕ} {α : ℝ} {N : ℤ} {ρ₁ ρ₂ ρ₃ u₁ u₂ v : (Fin n → K) → ℝ}
    (hu₁ : MemFractionalSobolev K n α N ρ₁ u₁) (hu₂ : MemFractionalSobolev K n α N ρ₂ u₂)
    (hv : MemFractionalSobolev K n α N ρ₃ v) :
    gagliardoEnergy K n α (localClosedBall K n N) (u₁ + u₂) v =
      gagliardoEnergy K n α (localClosedBall K n N) u₁ v +
        gagliardoEnergy K n α (localClosedBall K n N) u₂ v := by
  rw [gagliardoEnergy_def, gagliardoEnergy_def, gagliardoEnergy_def]
  simp_rw [Pi.add_apply, add_sub_add_comm, add_mul, add_div]
  exact integral_add (integrableOn_gagliardoIntegrand_of_memFractionalSobolev hu₁ hv)
    (integrableOn_gagliardoIntegrand_of_memFractionalSobolev hu₂ hv)

/-- Right additivity of `gagliardoEnergy` on fractional Sobolev functions. -/
theorem gagliardoEnergy_add_right {n : ℕ} {α : ℝ} {N : ℤ} {ρ₁ ρ₂ ρ₃ u v₁ v₂ : (Fin n → K) → ℝ}
    (hu : MemFractionalSobolev K n α N ρ₁ u) (hv₁ : MemFractionalSobolev K n α N ρ₂ v₁)
    (hv₂ : MemFractionalSobolev K n α N ρ₃ v₂) :
    gagliardoEnergy K n α (localClosedBall K n N) u (v₁ + v₂) =
      gagliardoEnergy K n α (localClosedBall K n N) u v₁ +
        gagliardoEnergy K n α (localClosedBall K n N) u v₂ := by
  rw [gagliardoEnergy_symm, gagliardoEnergy_add_left hv₁ hv₂ hu,
    gagliardoEnergy_symm (u := u) (v := v₁), gagliardoEnergy_symm (u := u) (v := v₂)]

/-- Left scalar homogeneity of `gagliardoEnergy`. -/
theorem gagliardoEnergy_smul_left {n : ℕ} (α : ℝ) (Ω : Set (Fin n → K)) (c : ℝ)
    (u v : (Fin n → K) → ℝ) :
    gagliardoEnergy K n α Ω (c • u) v = c * gagliardoEnergy K n α Ω u v := by
  rw [gagliardoEnergy_def, gagliardoEnergy_def]
  simp_rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_assoc, mul_div_assoc]
  exact integral_const_mul c _

/-- Right scalar homogeneity of `gagliardoEnergy`. -/
theorem gagliardoEnergy_smul_right {n : ℕ} (α : ℝ) (Ω : Set (Fin n → K)) (c : ℝ)
    (u v : (Fin n → K) → ℝ) :
    gagliardoEnergy K n α Ω u (c • v) = c * gagliardoEnergy K n α Ω u v := by
  rw [gagliardoEnergy_symm, gagliardoEnergy_smul_left, gagliardoEnergy_symm]

/-- Left negation of `gagliardoEnergy`. -/
theorem gagliardoEnergy_neg_left {n : ℕ} (α : ℝ) (Ω : Set (Fin n → K)) (u v : (Fin n → K) → ℝ) :
    gagliardoEnergy K n α Ω (-u) v = -gagliardoEnergy K n α Ω u v := by
  simpa using gagliardoEnergy_smul_left (K := K) α Ω (-1 : ℝ) u v

/-- Left subtractivity of `gagliardoEnergy` on fractional Sobolev functions. -/
theorem gagliardoEnergy_sub_left {n : ℕ} {α : ℝ} {N : ℤ} {ρ₁ ρ₂ ρ₃ u₁ u₂ v : (Fin n → K) → ℝ}
    (hu₁ : MemFractionalSobolev K n α N ρ₁ u₁) (hu₂ : MemFractionalSobolev K n α N ρ₂ u₂)
    (hv : MemFractionalSobolev K n α N ρ₃ v) :
    gagliardoEnergy K n α (localClosedBall K n N) (u₁ - u₂) v =
      gagliardoEnergy K n α (localClosedBall K n N) u₁ v -
        gagliardoEnergy K n α (localClosedBall K n N) u₂ v := by
  rw [sub_eq_add_neg, gagliardoEnergy_add_left hu₁ hu₂.neg hv, gagliardoEnergy_neg_left,
    sub_eq_add_neg]

/-- Invariance of `gagliardoEnergy` under adding a constant on the left. -/
theorem gagliardoEnergy_add_const_left {n : ℕ} (α : ℝ) (Ω : Set (Fin n → K))
    (u v : (Fin n → K) → ℝ) (c : ℝ) :
    gagliardoEnergy K n α Ω (u + fun _ ↦ c) v = gagliardoEnergy K n α Ω u v := by
  rw [gagliardoEnergy_def, gagliardoEnergy_def]; congr 1 with p; simp only [Pi.add_apply]; ring

end GagliardoBilinearity

section WeakSolutions

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Weak solution predicate for the nonarchimedean Neumann problem on $H^\alpha_{B_N, 0}$
tested against $H^\alpha_{B_N, g}$. -/
def IsWeakNeumannSol (n : ℕ) (α : ℝ) (N : ℤ) (f g u : (Fin n → K) → ℝ) : Prop :=
  MemFractionalSobolev K n α N 0 u ∧
    ∀ v : (Fin n → K) → ℝ, MemFractionalSobolev K n α N g v →
      (vladimirovConst K n α / 2) * gagliardoEnergy K n α (localClosedBall K n N) u v =
        (∫ x in localClosedBall K n N, f x * v x ∂(localVecAddHaar K n)) +
          (∫ y in (localClosedBall K n N)ᶜ, g y * v y ∂(localVecAddHaar K n))

/-- Unfolding equation for `IsWeakNeumannSol`. -/
theorem isWeakNeumannSol_def (n : ℕ) (α : ℝ) (N : ℤ) (f g u : (Fin n → K) → ℝ) :
    IsWeakNeumannSol K n α N f g u = (MemFractionalSobolev K n α N 0 u ∧
      ∀ v : (Fin n → K) → ℝ, MemFractionalSobolev K n α N g v →
        (vladimirovConst K n α / 2) * gagliardoEnergy K n α (localClosedBall K n N) u v =
          (∫ x in localClosedBall K n N, f x * v x ∂(localVecAddHaar K n)) +
            (∫ y in (localClosedBall K n N)ᶜ, g y * v y ∂(localVecAddHaar K n))) := by rfl

/-- Quotient-space weak solution predicate for $u \in H^\alpha_{B_N(K^n), 0}$. -/
def IsWeakNeumannSolSpace (n : ℕ) (α : ℝ) (N : ℤ) (f g : (Fin n → K) → ℝ)
    (u : FractionalSobolevSpace K n α N 0) : Prop :=
  ∀ v : FractionalSobolevSpace K n α N g,
    (vladimirovConst K n α / 2) *
        gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep v) =
      (∫ x in localClosedBall K n N, f x * rep v x ∂(localVecAddHaar K n)) +
        (∫ y in (localClosedBall K n N)ᶜ, g y * rep v y ∂(localVecAddHaar K n))

/-- Unfolding equation for `IsWeakNeumannSolSpace`. -/
theorem isWeakNeumannSolSpace_def (n : ℕ) (α : ℝ) (N : ℤ) (f g : (Fin n → K) → ℝ)
    (u : FractionalSobolevSpace K n α N 0) :
    IsWeakNeumannSolSpace K n α N f g u = ∀ v : FractionalSobolevSpace K n α N g,
      (vladimirovConst K n α / 2) *
          gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep v) =
        (∫ x in localClosedBall K n N, f x * rep v x ∂(localVecAddHaar K n)) +
          (∫ y in (localClosedBall K n N)ᶜ, g y * rep v y ∂(localVecAddHaar K n)) := by rfl

variable {K}

/-- Characterization of `IsWeakNeumannSol`. -/
@[simp, grind =] theorem isWeakNeumannSol_iff {n : ℕ} {α : ℝ} {N : ℤ} {f g u : (Fin n → K) → ℝ} :
    IsWeakNeumannSol K n α N f g u ↔ MemFractionalSobolev K n α N 0 u ∧
      ∀ v : (Fin n → K) → ℝ, MemFractionalSobolev K n α N g v →
        (vladimirovConst K n α / 2) * gagliardoEnergy K n α (localClosedBall K n N) u v =
          (∫ x in localClosedBall K n N, f x * v x ∂(localVecAddHaar K n)) +
            (∫ y in (localClosedBall K n N)ᶜ, g y * v y ∂(localVecAddHaar K n)) := by rfl

/-- Invariance of `IsWeakNeumannSol` under `localVecAddHaar K n`-almost-everywhere equality. -/
theorem IsWeakNeumannSol.congr_ae {n : ℕ} {α : ℝ} {N : ℤ} {f g u u' : (Fin n → K) → ℝ}
    (hsol : IsWeakNeumannSol K n α N f g u) (hu : u =ᵐ[localVecAddHaar K n] u') :
    IsWeakNeumannSol K n α N f g u' := by
  refine ⟨hsol.1.congr_ae hu, fun v hv ↦ ?_⟩
  rw [gagliardoEnergy_congr_ae α (localClosedBall K n N) hu.symm EventuallyEq.rfl]
  exact hsol.2 v hv

private lemma setIntegral_mul_congr_ae_ws {n : ℕ} {s : Set (Fin n → K)}
    {h u₁ u₂ : (Fin n → K) → ℝ} (hu : u₁ =ᵐ[localVecAddHaar K n] u₂) :
    ∫ x in s, h x * u₁ x ∂(localVecAddHaar K n) =
      ∫ x in s, h x * u₂ x ∂(localVecAddHaar K n) :=
  integral_congr_ae ((ae_restrict_of_ae hu).mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Equivalence between `IsWeakNeumannSolSpace` and `IsWeakNeumannSol` on `rep u`. -/
theorem IsWeakNeumannSolSpace_iff_rep {n : ℕ} {α : ℝ} {N : ℤ} {f g : (Fin n → K) → ℝ}
    {u : FractionalSobolevSpace K n α N 0} :
    IsWeakNeumannSolSpace K n α N f g u ↔ IsWeakNeumannSol K n α N f g (rep u) := by
  rw [isWeakNeumannSolSpace_def, isWeakNeumannSol_iff]
  refine ⟨fun h ↦ ⟨rep_mem u, fun v hv ↦ ?_⟩, fun h v ↦ h.2 (rep v) (rep_mem v)⟩
  have hae := coe_mk_ae_eq hv
  simpa only [gagliardoEnergy_congr_ae (K := K) α (localClosedBall K n N)
      (u₁ := rep u) (u₂ := rep u) EventuallyEq.rfl hae,
    setIntegral_mul_congr_ae_ws (s := localClosedBall K n N) (h := f) hae,
    setIntegral_mul_congr_ae_ws (s := (localClosedBall K n N)ᶜ) (h := g) hae] using
    h (FractionalSobolevSpace.mk v hv)

/-- Characterization of `IsWeakNeumannSolSpace` on a quotient constructor `mk u hu`. -/
theorem isWeakNeumannSolSpace_mk_iff {n : ℕ} {α : ℝ} {N : ℤ} {f g u : (Fin n → K) → ℝ}
    (hu : MemFractionalSobolev K n α N 0 u) :
    IsWeakNeumannSolSpace K n α N f g (FractionalSobolevSpace.mk u hu) ↔
      IsWeakNeumannSol K n α N f g u := by
  rw [IsWeakNeumannSolSpace_iff_rep]
  exact ⟨fun h ↦ h.congr_ae (coe_mk_ae_eq hu), fun h ↦ h.congr_ae (coe_mk_ae_eq hu).symm⟩

/-- Every bounded locally constant strong solution ($\alpha > 0$) is a weak solution. -/
theorem IsWeakNeumannSol.of_isStrongNeumannSol {n : ℕ} {α : ℝ} (hα : 0 < α) {N : ℤ}
    {f g u : (Fin n → K) → ℝ} (hu : IsLocallyConstant u)
    (hu_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |u x| ≤ C)
    (hsol : IsStrongNeumannSol K n α (localClosedBall K n N) f g u) :
    IsWeakNeumannSol K n α N f g u :=
  ⟨memFractionalSobolev_zero_of_isLocallyConstant_bounded hα N hu hu_bdd,
    fun _ hv ↦ section4_green_identity_of_isStrongNeumannSol hα hu hu_bdd hsol hv⟩

/-- Adding a constant to a weak solution preserves the weak solution property. -/
theorem IsWeakNeumannSol.add_const {n : ℕ} {α : ℝ} {N : ℤ} {f g u : (Fin n → K) → ℝ}
    (hsol : IsWeakNeumannSol K n α N f g u) (c : ℝ) :
    IsWeakNeumannSol K n α N f g (u + fun _ ↦ c) :=
  ⟨hsol.1.add (memFractionalSobolev_zero_const α N c), fun v hv ↦ by
    rw [gagliardoEnergy_add_const_left]; exact hsol.2 v hv⟩

/-- The difference of two weak solutions with the same `(f, g)` belongs to
$H^\alpha_{B_N(K^n), 0}$ and is energy-orthogonal to every $v \in H^\alpha_{B_N, g}$. -/
theorem IsWeakNeumannSol.sub_testing {n : ℕ} {α : ℝ} {N : ℤ} {f g u₁ u₂ : (Fin n → K) → ℝ}
    (h₁ : IsWeakNeumannSol K n α N f g u₁) (h₂ : IsWeakNeumannSol K n α N f g u₂) :
    MemFractionalSobolev K n α N 0 (u₁ - u₂) ∧
      ∀ v : (Fin n → K) → ℝ, MemFractionalSobolev K n α N g v →
        (vladimirovConst K n α / 2) *
          gagliardoEnergy K n α (localClosedBall K n N) (u₁ - u₂) v = 0 := by
  refine ⟨h₁.1.sub h₂.1, fun v hv ↦ ?_⟩
  rw [gagliardoEnergy_sub_left h₁.1 h₂.1 hv, mul_sub, h₁.2 v hv, h₂.2 v hv, sub_self]

/-- The difference of two weak solutions with $g = 0$ solves the homogeneous problem `(0, 0)`. -/
theorem IsWeakNeumannSol.sub_of_zero {n : ℕ} {α : ℝ} {N : ℤ} {f u₁ u₂ : (Fin n → K) → ℝ}
    (h₁ : IsWeakNeumannSol K n α N f 0 u₁) (h₂ : IsWeakNeumannSol K n α N f 0 u₂) :
    IsWeakNeumannSol K n α N 0 0 (u₁ - u₂) := by
  obtain ⟨hmem, horth⟩ := h₁.sub_testing h₂; exact ⟨hmem, fun v hv ↦ by simpa using horth v hv⟩

/-- Linearity in the interior datum when $H^\alpha_{B_N, 0} \subseteq H^\alpha_{B_N, g}$. -/
theorem IsWeakNeumannSol.sub_of_same_compl {n : ℕ} {α : ℝ} {N : ℤ}
    {f₁ f₂ g u₁ u₂ : (Fin n → K) → ℝ}
    (hf₁ : MemLp f₁ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    (hf₂ : MemLp f₂ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    (hge : ∀ v : (Fin n → K) → ℝ,
      MemFractionalSobolev K n α N 0 v → MemFractionalSobolev K n α N g v)
    (h₁ : IsWeakNeumannSol K n α N f₁ g u₁) (h₂ : IsWeakNeumannSol K n α N f₂ g u₂) :
    IsWeakNeumannSol K n α N (f₁ - f₂) 0 (u₁ - u₂) := by
  refine ⟨h₁.1.sub h₂.1, fun v hv ↦ ?_⟩
  have hvg := hge v hv
  have hsub := integral_sub (hf₁.integrable_mul hv.memLp_ball) (hf₂.integrable_mul hv.memLp_ball)
  simp_rw [Pi.mul_apply, ← sub_mul, ← Pi.sub_apply] at hsub
  rw [gagliardoEnergy_sub_left h₁.1 h₂.1 hvg, mul_sub, h₁.2 v hvg, h₂.2 v hvg]
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero]; linarith

end WeakSolutions

/-! ### Variational Energy Functional and Critical-Point Characterization -/

section VariationalFormulation

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Variational energy functional $\mathbf{J}[u] = \frac{c_{n, \alpha}}{4}
\mathcal{E}_{B_N}(u, u) - \int_{B_N} f u - \int_{B_N^c} g u$ on $H^\alpha_{B_N(K^n), g}$. -/
noncomputable def weakFunctional {n : ℕ} {α : ℝ} {N : ℤ}
    (f g : (Fin n → K) → ℝ) (u : FractionalSobolevSpace K n α N g) : ℝ :=
  (vladimirovConst K n α / 4) * gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep u) -
    (∫ x in localClosedBall K n N, f x * rep u x ∂(localVecAddHaar K n)) -
    (∫ y in (localClosedBall K n N)ᶜ, g y * rep u y ∂(localVecAddHaar K n))

/-- Unfolding equation for `weakFunctional`. -/
theorem weakFunctional_def {n : ℕ} {α : ℝ} {N : ℤ}
    (f g : (Fin n → K) → ℝ) (u : FractionalSobolevSpace K n α N g) :
    weakFunctional f g u =
      (vladimirovConst K n α / 4) *
          gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep u) -
        (∫ x in localClosedBall K n N, f x * rep u x ∂(localVecAddHaar K n)) -
        (∫ y in (localClosedBall K n N)ᶜ, g y * rep u y ∂(localVecAddHaar K n)) := by rfl

/-- Evaluation of `weakFunctional` on a quotient constructor `mk u hu`. -/
theorem weakFunctional_mk {n : ℕ} {α : ℝ} {N : ℤ} (f g : (Fin n → K) → ℝ)
    {u : (Fin n → K) → ℝ} (hu : MemFractionalSobolev K n α N g u) :
    weakFunctional f g (FractionalSobolevSpace.mk u hu) =
      (vladimirovConst K n α / 4) * gagliardoEnergy K n α (localClosedBall K n N) u u -
        (∫ x in localClosedBall K n N, f x * u x ∂(localVecAddHaar K n)) -
        (∫ y in (localClosedBall K n N)ᶜ, g y * u y ∂(localVecAddHaar K n)) := by
  have hae := coe_mk_ae_eq hu
  rw [weakFunctional_def, gagliardoEnergy_congr_ae α (localClosedBall K n N) hae hae,
    setIntegral_mul_congr_ae_ws (s := localClosedBall K n N) (h := f) hae,
    setIntegral_mul_congr_ae_ws (s := (localClosedBall K n N)ᶜ) (h := g) hae]

/-- **Quadratic-plus-linear growth bound for `weakFunctional`** for $\alpha > 0$,
$f \in L^2(B_N(K^n))$, and $g \in L^1(B_N(K^n)^c)$. -/
theorem abs_weakFunctional_le {n : ℕ} {α : ℝ} (hα : 0 < α) {N : ℤ} {f g : (Fin n → K) → ℝ}
    (hf : MemLp f 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    (hg : IntegrableOn g (localClosedBall K n N)ᶜ (localVecAddHaar K n))
    (u : FractionalSobolevSpace K n α N g) :
    |weakFunctional f g u| ≤ (vladimirovConst K n α / 4) * ‖u‖ ^ 2 +
      (‖hf.toLp f‖ +
        Real.sqrt (∫ y in (localClosedBall K n N)ᶜ, |g y| ∂(localVecAddHaar K n))) * ‖u‖ := by
  set E := gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep u)
  set If := ∫ x in localClosedBall K n N, f x * rep u x ∂(localVecAddHaar K n)
  set Ig := ∫ y in (localClosedBall K n N)ᶜ, g y * rep u y ∂(localVecAddHaar K n)
  have hc : 0 ≤ vladimirovConst K n α / 4 :=
    div_nonneg (vladimirovConst_pos K n hα).le (by norm_num)
  have hterm1 : |(vladimirovConst K n α / 4) * E| ≤ (vladimirovConst K n α / 4) * ‖u‖ ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg hc (gagliardoEnergy_nonneg n α _ _))]
    exact mul_le_mul_of_nonneg_left
      (FractionalSobolevSpace.gagliardoEnergy_rep_le_norm_sq u) hc
  have hterm2 : |If| ≤ ‖hf.toLp f‖ * ‖u‖ := by
    have hin : ⟪hf.toLp f, FractionalSobolevSpace.toL2Ball u⟫_ℝ = If := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hf, FractionalSobolevSpace.toL2Ball_apply_ae_eq u]
        with x hx hu
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx, hu, mul_comm]
    rw [← hin]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (FractionalSobolevSpace.norm_toL2Ball_le u) (norm_nonneg _))
  rw [weakFunctional_def]
  linarith [abs_sub ((vladimirovConst K n α / 4) * E - If) Ig,
    abs_sub ((vladimirovConst K n α / 4) * E) If, hterm1, hterm2,
    abs_setIntegral_mul_le_of_memFractionalSobolev hg u]

private lemma setIntegral_mul_rep_add_smul_ws {n : ℕ} {α : ℝ} {N : ℤ} {g w : (Fin n → K) → ℝ}
    {s : Set (Fin n → K)} (u v : FractionalSobolevSpace K n α N g) (ε : ℝ)
    (hu : IntegrableOn (fun x ↦ w x * rep u x) s (localVecAddHaar K n))
    (hv : IntegrableOn (fun x ↦ w x * rep v x) s (localVecAddHaar K n)) :
    ∫ x in s, w x * rep (u + ε • v) x ∂(localVecAddHaar K n) =
      (∫ x in s, w x * rep u x ∂(localVecAddHaar K n)) +
        ε * ∫ x in s, w x * rep v x ∂(localVecAddHaar K n) := by
  have hae : (fun x ↦ w x * rep (u + ε • v) x) =ᵐ[(localVecAddHaar K n).restrict s]
      fun x ↦ w x * rep u x + ε * (w x * rep v x) :=
    (ae_restrict_of_ae ((rep_add_ae_eq u (ε • v)).trans
        (EventuallyEq.rfl.add (rep_smul_ae_eq ε v)))).mono fun _ hx ↦ by
      dsimp only; rw [hx]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae hae, integral_add hu (hv.const_mul ε), integral_const_mul]

/-- **Exact quadratic expansion of `weakFunctional`** along perturbations
$u + \varepsilon v$. -/
theorem weakFunctional_add_smul {n : ℕ} {α : ℝ} {N : ℤ} {f g : (Fin n → K) → ℝ}
    (hf : MemLp f 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    (hg : IntegrableOn g (localClosedBall K n N)ᶜ (localVecAddHaar K n))
    (u v : FractionalSobolevSpace K n α N g) (ε : ℝ) :
    weakFunctional f g (u + ε • v) = weakFunctional f g u +
      ε * ((vladimirovConst K n α / 2) *
          gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep v) -
        (∫ x in localClosedBall K n N, f x * rep v x ∂(localVecAddHaar K n)) -
        (∫ y in (localClosedBall K n N)ᶜ, g y * rep v y ∂(localVecAddHaar K n))) +
      ε ^ 2 * ((vladimirovConst K n α / 4) *
        gagliardoEnergy K n α (localClosedBall K n N) (rep v) (rep v)) := by
  have hu_mem := rep_mem u; have hv_mem := rep_mem v
  have hrep := (rep_add_ae_eq u (ε • v)).trans (EventuallyEq.rfl.add (rep_smul_ae_eq ε v))
  have hE : gagliardoEnergy K n α (localClosedBall K n N) (rep (u + ε • v)) (rep (u + ε • v)) =
      gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep u) +
        2 * ε * gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep v) +
        ε ^ 2 * gagliardoEnergy K n α (localClosedBall K n N) (rep v) (rep v) := by
    rw [gagliardoEnergy_congr_ae α (localClosedBall K n N) hrep hrep,
      gagliardoEnergy_add_left hu_mem (hv_mem.smul ε) (hu_mem.add (hv_mem.smul ε)),
      gagliardoEnergy_add_right hu_mem hu_mem (hv_mem.smul ε),
      gagliardoEnergy_add_right (hv_mem.smul ε) hu_mem (hv_mem.smul ε)]
    simp only [gagliardoEnergy_smul_left, gagliardoEnergy_smul_right]
    rw [gagliardoEnergy_symm (u := rep v) (v := rep u)]; ring
  rw [weakFunctional_def, weakFunctional_def, hE,
    setIntegral_mul_rep_add_smul_ws u v ε (hf.integrable_mul hu_mem.memLp_ball)
      (hf.integrable_mul hv_mem.memLp_ball),
    setIntegral_mul_rep_add_smul_ws u v ε (integrableOn_mul_of_memFractionalSobolev hg hu_mem)
      (integrableOn_mul_of_memFractionalSobolev hg hv_mem)]
  ring

/-- Directional difference quotient limit for `weakFunctional` as `ε → 0`. -/
theorem tendsto_weakFunctional_sub_div {n : ℕ} {α : ℝ} {N : ℤ} {f g : (Fin n → K) → ℝ}
    (hf : MemLp f 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    (hg : IntegrableOn g (localClosedBall K n N)ᶜ (localVecAddHaar K n))
    (u v : FractionalSobolevSpace K n α N g) :
    Tendsto (fun ε : ℝ ↦ (weakFunctional f g (u + ε • v) - weakFunctional f g u) / ε) (𝓝[≠] 0)
      (𝓝 ((vladimirovConst K n α / 2) *
          gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep v) -
        (∫ x in localClosedBall K n N, f x * rep v x ∂(localVecAddHaar K n)) -
        (∫ y in (localClosedBall K n N)ᶜ, g y * rep v y ∂(localVecAddHaar K n)))) := by
  let L : ℝ := (vladimirovConst K n α / 2) *
      gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep v) -
    (∫ x in localClosedBall K n N, f x * rep v x ∂(localVecAddHaar K n)) -
    (∫ y in (localClosedBall K n N)ᶜ, g y * rep v y ∂(localVecAddHaar K n))
  let Q : ℝ := (vladimirovConst K n α / 4) *
    gagliardoEnergy K n α (localClosedBall K n N) (rep v) (rep v)
  have h0 : Tendsto (fun ε : ℝ ↦ L + ε * Q) (𝓝 0) (𝓝 (L + 0 * Q)) :=
    tendsto_const_nhds.add (tendsto_id.mul_const Q)
  refine ((by simpa using h0.mono_left nhdsWithin_le_nhds :
    Tendsto (fun ε : ℝ ↦ L + ε * Q) (𝓝[≠] 0) (𝓝 L))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  rw [weakFunctional_add_smul hf hg u v ε]; field_simp [hε]; ring

/-- Gateaux derivative of `weakFunctional` along `v` at `ε = 0`. -/
theorem hasDerivAt_weakFunctional {n : ℕ} {α : ℝ} {N : ℤ} {f g : (Fin n → K) → ℝ}
    (hf : MemLp f 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    (hg : IntegrableOn g (localClosedBall K n N)ᶜ (localVecAddHaar K n))
    (u v : FractionalSobolevSpace K n α N g) :
    HasDerivAt (fun ε : ℝ ↦ weakFunctional f g (u + ε • v))
      ((vladimirovConst K n α / 2) *
          gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep v) -
        (∫ x in localClosedBall K n N, f x * rep v x ∂(localVecAddHaar K n)) -
        (∫ y in (localClosedBall K n N)ᶜ, g y * rep v y ∂(localVecAddHaar K n))) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  exact (tendsto_weakFunctional_sub_div hf hg u v).congr fun ε ↦ by simp [div_eq_inv_mul]

/-- **Critical points and weak solutions:** for $f \in L^2(B_N)$ and $g \in L^1(B_N^c)$,
$u \in H^\alpha_{B_N, g}$ is a critical point of $\mathbf{J}$ iff its representative is a weak
solution of the nonarchimedean Neumann problem. -/
theorem prop2_critical_iff_isWeakNeumannSol {n : ℕ} {α : ℝ} {N : ℤ} {f g : (Fin n → K) → ℝ}
    (hf : MemLp f 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    (hg : IntegrableOn g (localClosedBall K n N)ᶜ (localVecAddHaar K n))
    (u : FractionalSobolevSpace K n α N g) :
    (∀ v : FractionalSobolevSpace K n α N g,
      Tendsto (fun ε : ℝ ↦ (weakFunctional f g (u + ε • v) - weakFunctional f g u) / ε)
        (𝓝[≠] 0) (𝓝 0)) ↔ IsWeakNeumannSol K n α N f g (rep u) := by
  refine ⟨fun hcrit ↦ ⟨(rep_mem u).toZero, fun v hv ↦ ?_⟩, fun hsol v ↦ ?_⟩
  · have hL0 := tendsto_nhds_unique
      (tendsto_weakFunctional_sub_div hf hg u (FractionalSobolevSpace.mk v hv)) (hcrit _)
    have hae := coe_mk_ae_eq hv
    rw [gagliardoEnergy_congr_ae (K := K) α (localClosedBall K n N)
        (u₁ := rep u) (u₂ := rep u) EventuallyEq.rfl hae,
      setIntegral_mul_congr_ae_ws (s := localClosedBall K n N) (h := f) hae,
      setIntegral_mul_congr_ae_ws (s := (localClosedBall K n N)ᶜ) (h := g) hae] at hL0
    linarith
  · simpa only [sub_sub, hsol.2 (rep v) (rep_mem v), sub_self] using
      tendsto_weakFunctional_sub_div hf hg u v

/-- Critical points of `weakFunctional` in $H^\alpha_{B_N(K^n), g}$ yield weak solutions. -/
theorem prop2_isWeakNeumannSol_of_critical {n : ℕ} {α : ℝ} {N : ℤ} {f g : (Fin n → K) → ℝ}
    (hf : MemLp f 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    (hg : IntegrableOn g (localClosedBall K n N)ᶜ (localVecAddHaar K n))
    {u : FractionalSobolevSpace K n α N g}
    (hcrit : ∀ v : FractionalSobolevSpace K n α N g,
      Tendsto (fun ε : ℝ ↦ (weakFunctional f g (u + ε • v) - weakFunctional f g u) / ε)
        (𝓝[≠] 0) (𝓝 0)) :
    IsWeakNeumannSol K n α N f g (rep u) :=
  (prop2_critical_iff_isWeakNeumannSol hf hg u).mp hcrit

end VariationalFormulation

/-! ### Maximum and Constancy Principle -/

section MaximumPrinciple

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

private lemma restrict_localClosedBall_ne_zero_ws {n : ℕ} {N : ℤ} :
    (localVecAddHaar K n).restrict (localClosedBall K n N) ≠ 0 := by
  intro h0
  have hreal : (localVecAddHaar K n).real (localClosedBall K n N) = 0 := by
    simpa [measureReal_def, Measure.restrict_apply_univ] using
      congrArg (fun ν : Measure (Fin n → K) ↦ ν.real univ) h0
  rw [measureReal_localVecAddHaar_localClosedBall] at hreal
  exact (zpow_pos (Nat.cast_pos.mpr Nat.card_pos) ((n : ℤ) * N)).ne' hreal

/-- Any function $u \in H^\alpha_{B_N(K^n), 0}$ with vanishing Gagliardo energy is
$\mu_{K^n}$-almost everywhere constant on $K^n$. -/
theorem prop3_eqOn_const_of_gagliardoEnergy_eq_zero {n : ℕ} {α : ℝ} {N : ℤ}
    {u : (Fin n → K) → ℝ} (hu : MemFractionalSobolev K n α N 0 u)
    (hE : gagliardoEnergy K n α (localClosedBall K n N) u u = 0) :
    ∃ c : ℝ, u =ᵐ[localVecAddHaar K n] fun _ ↦ c := by
  set B := localClosedBall K n N; set μ := localVecAddHaar K n
  let w : (Fin n → K) → ℝ := hu.aestronglyMeasurable.mk u
  have hw_meas : Measurable w := hu.aestronglyMeasurable.measurable_mk
  have hwu : w =ᵐ[μ] u := hu.aestronglyMeasurable.ae_eq_mk.symm
  have hker_int : IntegrableOn (fun p : (Fin n → K) × (Fin n → K) ↦ (w p.1 - w p.2) ^ 2 /
        (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)) (offComplDomain n B) (μ.prod μ) := by
    refine (hu.congr_ae hwu.symm).memLp_offCompl.integrable_sq.congr
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [div_pow, sq_rpow_half_eq_ws (localSupNorm_nonneg _)]
  have hker0 := (integral_eq_zero_iff_of_nonneg
    (fun _ ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (localSupNorm_nonneg _) _))
    hker_int).mp (by
      simpa [gagliardoEnergy_def, sq] using (gagliardoEnergy_congr_ae α B hwu hwu).trans hE)
  have hae_sub := ae_restrict_of_ae_restrict_of_subset
    (prod_subset_offComplDomain_left (S := univ)) hker0
  have hae_prod : ∀ᵐ p ∂((μ.restrict B).prod μ), w p.1 = w p.2 := by
    rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict B univ, Measure.restrict_univ]
    filter_upwards [hae_sub] with p hp
    by_cases heq : p.1 = p.2
    · exact congrArg w heq
    · have hden : 0 < (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α) :=
        Real.rpow_pos_of_pos (localSupNorm_pos_iff.mpr (sub_ne_zero.mpr heq)) _
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hp).resolve_right hden.ne'))
  have hmeas_eq : MeasurableSet {p : (Fin n → K) × (Fin n → K) | w p.1 = w p.2} :=
    measurableSet_eq_fun (hw_meas.comp measurable_fst) (hw_meas.comp measurable_snd)
  have hne : NeBot (ae (μ.restrict B)) := ae_neBot.mpr restrict_localClosedBall_ne_zero_ws
  obtain ⟨x₀, hx₀⟩ := ((Measure.ae_prod_iff_ae_ae hmeas_eq).mp hae_prod).exists
  exact ⟨w x₀, hwu.symm.trans (hx₀.mono fun _ hy ↦ hy.symm)⟩

/-- **Maximum / constancy principle for weak Neumann solutions:** if $\alpha > 0$,
$f \in L^2(B_N)$ and $g \in L^1(B_N^c)$ are a.e. nonnegative, and $u$ is a weak solution, then
$u$ is a.e. constant, $f = 0$ a.e. on $B_N$, and $g = 0$ a.e. on $B_N^c$. -/
theorem prop3_const_ae_of_isWeakNeumannSol {n : ℕ} {α : ℝ} (hα : 0 < α) {N : ℤ}
    {f g u : (Fin n → K) → ℝ}
    (hf_L2 : MemLp f 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    (hf_nonneg : ∀ᵐ x ∂((localVecAddHaar K n).restrict (localClosedBall K n N)), 0 ≤ f x)
    (hg_L1 : IntegrableOn g (localClosedBall K n N)ᶜ (localVecAddHaar K n))
    (hg_nonneg : ∀ᵐ y ∂((localVecAddHaar K n).restrict (localClosedBall K n N)ᶜ), 0 ≤ g y)
    (hsol : IsWeakNeumannSol K n α N f g u) :
    (∃ c : ℝ, u =ᵐ[localVecAddHaar K n] fun _ ↦ c) ∧
      (f =ᵐ[(localVecAddHaar K n).restrict (localClosedBall K n N)] 0) ∧
      (g =ᵐ[(localVecAddHaar K n).restrict (localClosedBall K n N)ᶜ] 0) := by
  set B := localClosedBall K n N; set μ := localVecAddHaar K n
  have : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_localClosedBall n N).measure_lt_top⟩
  have htest1 := hsol.2 (fun _ ↦ 1) (memFractionalSobolev_const α hg_L1 1)
  simp only [gagliardoEnergy_const_right, mul_zero, mul_one] at htest1
  have hf_ae_zero : f =ᵐ[μ.restrict B] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hf_nonneg (hf_L2.integrable one_le_two)).mp
      (by linarith [integral_nonneg_of_ae hf_nonneg, integral_nonneg_of_ae hg_nonneg])
  have hg_ae_zero : g =ᵐ[μ.restrict Bᶜ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_L1).mp
      (by linarith [integral_nonneg_of_ae hf_nonneg, integral_nonneg_of_ae hg_nonneg])
  have htest_u := hsol.2 u ⟨hsol.1.aestronglyMeasurable, hsol.1.memLp_ball,
    (MemLp.zero : MemLp (0 : (Fin n → K) → ℝ) 2 (μ.restrict Bᶜ)).ae_eq
      (hg_ae_zero.mono fun _ hy ↦ by dsimp only; simp [hy]), hsol.1.memLp_offCompl⟩
  have hfu_hae : (fun x ↦ f x * u x) =ᵐ[μ.restrict B] 0 :=
    hf_ae_zero.mono fun x (hx : f x = 0) ↦ by simp [hx]
  have hgu_hae : (fun y ↦ g y * u y) =ᵐ[μ.restrict Bᶜ] 0 :=
    hg_ae_zero.mono fun y (hy : g y = 0) ↦ by simp [hy]
  rw [integral_congr_ae hfu_hae, integral_congr_ae hgu_hae] at htest_u
  simp only [Pi.zero_apply, integral_zero, add_zero] at htest_u
  exact ⟨prop3_eqOn_const_of_gagliardoEnergy_eq_zero hsol.1
      ((mul_eq_zero.mp htest_u).resolve_left (half_pos (vladimirovConst_pos K n hα)).ne'),
    hf_ae_zero, hg_ae_zero⟩

/-- **Uniqueness up to an additive constant:** for $\alpha > 0$, any two weak solutions of the
same problem belonging to $H^\alpha_{B_N(K^n), g}$ differ almost everywhere by a constant. -/
theorem sub_const_ae_of_isWeakNeumannSol_mem {n : ℕ} {α : ℝ} (hα : 0 < α) {N : ℤ}
    {f g u₁ u₂ : (Fin n → K) → ℝ}
    (hu₁ : MemFractionalSobolev K n α N g u₁) (hu₂ : MemFractionalSobolev K n α N g u₂)
    (h₁ : IsWeakNeumannSol K n α N f g u₁) (h₂ : IsWeakNeumannSol K n α N f g u₂) :
    ∃ c : ℝ, u₁ - u₂ =ᵐ[localVecAddHaar K n] fun _ ↦ c := by
  obtain ⟨hmem, horth⟩ := h₁.sub_testing h₂
  exact prop3_eqOn_const_of_gagliardoEnergy_eq_zero hmem
    ((mul_eq_zero.mp (horth (u₁ - u₂) (hu₁.sub hu₂))).resolve_left
      (half_pos (vladimirovConst_pos K n hα)).ne')

end MaximumPrinciple

section SectionFiveErrata

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- **Counterexample to the linear bound claimed for the variational functional:** over every
local field $K$, with $n = 1$, $N = 0$, $\alpha = 1$, and $f = g = 0$, there is no
$C \in \mathbb{R}$ satisfying $\lvert \mathbf{J}[u] \rvert \le C \lVert u \rVert$ for all
$u \in H^1_{B_0(K^1), 0}$. -/
theorem errata_weakFunctional_not_linear_bound :
    ¬ ∃ C : ℝ, ∀ u : FractionalSobolevSpace K 1 1 0 0,
      |weakFunctional (0 : (Fin 1 → K) → ℝ) (0 : (Fin 1 → K) → ℝ) u| ≤ C * ‖u‖ := by
  rintro ⟨C, hC⟩
  set B := localClosedBall K 1 0; set μ := localVecAddHaar K 1
  let u₀ : (Fin 1 → K) → ℝ := B.indicator fun _ ↦ (1 : ℝ)
  have hu₀_loc : IsLocallyConstant u₀ := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x; by_cases hx : x ∈ B
    · exact Eventually.mono ((isOpen_localClosedBall 1 0).mem_nhds hx) fun _ hy ↦ by
        dsimp only [u₀]; rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
    · exact Eventually.mono ((isClosed_localClosedBall 1 0).isOpen_compl.mem_nhds hx)
        fun _ hy ↦ by dsimp only [u₀]; rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
  have hu₀_mem := memFractionalSobolev_zero_of_isLocallyConstant_bounded
    zero_lt_one 0 hu₀_loc ⟨1, fun x ↦ by dsimp only [u₀]; by_cases hx : x ∈ B <;> simp [B, hx]⟩
  have hE_pos : 0 < gagliardoEnergy K 1 1 B u₀ u₀ := by
    refine lt_of_le_of_ne (gagliardoEnergy_nonneg 1 1 B u₀) fun h0 ↦ ?_
    obtain ⟨c, hc⟩ := prop3_eqOn_const_of_gagliardoEnergy_eq_zero hu₀_mem h0.symm
    have : NeBot (ae (μ.restrict B)) := ae_neBot.mpr restrict_localClosedBall_ne_zero_ws
    obtain ⟨x, hxB, hxc⟩ := ((ae_restrict_mem (measurableSet_localClosedBall 1 0)).and
      (ae_restrict_of_ae hc)).exists
    have hc1 : c = 1 := by
      dsimp only [u₀] at hxc; rw [Set.indicator_of_mem hxB] at hxc; exact hxc.symm
    have hS_ne : μ.restrict (localSphere K 1 1) ≠ 0 := fun h0s ↦ by
      have hreal : μ.real (localSphere K 1 1) = 0 := by
        simpa [measureReal_def, Measure.restrict_apply_univ] using
          congrArg (fun ν : Measure (Fin 1 → K) ↦ ν.real univ) h0s
      exact (measureReal_localVecAddHaar_localSphere_pos (K := K) (by decide) 1).ne' hreal
    have : NeBot (ae (μ.restrict (localSphere K 1 1))) := ae_neBot.mpr hS_ne
    obtain ⟨y, hyS, hyc⟩ := ((ae_restrict_mem (measurableSet_localSphere 1 1)).and
      (ae_restrict_of_ae hc)).exists
    have hyB : y ∉ B := by
      rw [mem_localClosedBall_iff, mem_localSphere_iff.mp hyS]; push Not
      simpa using zpow_lt_zpow_right₀
        ((Nat.one_lt_cast (α := ℝ)).mpr (Finite.one_lt_card : 1 < Nat.card 𝓀[K]))
        (show (0 : ℤ) < 1 by omega)
    have hc0 : c = 0 := by
      dsimp only [u₀] at hyc; rw [Set.indicator_of_notMem hyB] at hyc; exact hyc.symm
    linarith
  let U₀ : FractionalSobolevSpace K 1 1 0 0 := FractionalSobolevSpace.mk u₀ hu₀_mem
  let A : ℝ := (vladimirovConst K 1 1 / 4) * gagliardoEnergy K 1 1 B u₀ u₀
  have hA_pos : 0 < A :=
    mul_pos (div_pos (vladimirovConst_pos K 1 zero_lt_one) (by norm_num)) hE_pos
  let t : ℝ := max 1 ((|C| * ‖U₀‖ + 1) / A)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound_t := hC (t • U₀)
  have hJ_t :
      weakFunctional (0 : (Fin 1 → K) → ℝ) (0 : (Fin 1 → K) → ℝ) (t • U₀) = t ^ 2 * A := by
    rw [← FractionalSobolevSpace.mk_smul t hu₀_mem, weakFunctional_mk,
      gagliardoEnergy_smul_left, gagliardoEnergy_smul_right]
    simp only [Pi.zero_apply, zero_mul, integral_zero, sub_zero, A]; ring
  rw [hJ_t, abs_of_pos (mul_pos (sq_pos_of_pos ht_pos) hA_pos), norm_smul,
    Real.norm_of_nonneg ht_pos.le] at hbound_t
  have hdiv : t * A ≤ C * ‖U₀‖ := le_of_mul_le_mul_left (by nlinarith) ht_pos
  have hlarge : |C| * ‖U₀‖ + 1 ≤ t * A := (div_le_iff₀ hA_pos).mp (le_max_right _ _)
  linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg U₀)]

/-- **Counterexample to the exterior integrability domain typo:** over every local field $K$,
the constant function $g \equiv 1$ on $K^1$ is nonnegative and integrable on $B_0(K^1)$, yet
$g \notin L^1(B_0(K^1)^c)$ and $1 \notin H^\alpha_{B_0(K^1), g}$ for all $\alpha$. -/
theorem errata_prop3_exterior_l1_counterexample :
    let g : (Fin 1 → K) → ℝ := fun _ ↦ (1 : ℝ)
    IntegrableOn g (localClosedBall K 1 0) (localVecAddHaar K 1) ∧
      (∀ y : Fin 1 → K, 0 ≤ g y) ∧
      ¬ IntegrableOn g (localClosedBall K 1 0)ᶜ (localVecAddHaar K 1) ∧
      ∀ α : ℝ, ¬ MemFractionalSobolev K 1 α 0 g (fun _ ↦ (1 : ℝ)) := by
  intro g; set B := localClosedBall K 1 0; set μ := localVecAddHaar K 1
  have hB_int : IntegrableOn g B μ :=
    integrableOn_const (hs := (isCompact_localClosedBall 1 0).measure_lt_top.ne)
  have hnot : ¬ IntegrableOn g Bᶜ μ := by
    intro hInt
    have hfin : μ Bᶜ < ⊤ := by simpa [g] using hInt
    have hsum_fin : μ B + μ Bᶜ < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨(isCompact_localClosedBall 1 0).measure_lt_top, hfin⟩
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (μ B + μ Bᶜ).toReal
      ((Nat.one_lt_cast (α := ℝ)).mpr (Finite.one_lt_card : 1 < Nat.card 𝓀[K]))
    have hBk_le : μ (localClosedBall K 1 k) ≤ μ B + μ Bᶜ :=
      (measure_mono (by rw [Set.union_compl_self]; exact Set.subset_univ _ :
        localClosedBall K 1 k ⊆ B ∪ Bᶜ)).trans (measure_union_le _ _)
    have hlt_enn : μ B + μ Bᶜ < μ (localClosedBall K 1 k) := by
      rw [localVecAddHaar_localClosedBall 1 (k : ℤ), pow_one, zpow_natCast,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg (Nat.card 𝓀[K])),
        ← ENNReal.ofReal_toReal hsum_fin.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hk)).mpr hk
    exact hlt_enn.not_ge hBk_le
  refine ⟨hB_int, fun _ ↦ zero_le_one, hnot, fun α hmem ↦ hnot ?_⟩
  exact hmem.memLp_compl.integrable_sq.congr (Filter.Eventually.of_forall fun y ↦ by simp [g])

end SectionFiveErrata

end Papers.arxiv_2508_20548
