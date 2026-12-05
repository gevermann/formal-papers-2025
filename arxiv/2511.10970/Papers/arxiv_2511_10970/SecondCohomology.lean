module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyan Ren, Liming Tang, "Second
   cohomology groups and left-symmetric algebraic structures of the generalized loop
   Heisenberg-Virasoro algebra", arXiv:2511.10970, https://arxiv.org/abs/2511.10970v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_10970/README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import PaperLib.Algebra.Lie.CentralExtension.Extension
public import Papers.arxiv_2511_10970.Defs

import Mathlib.Tactic.LinearCombination

/-!
# Second Cohomology of the Generalized Loop Heisenberg-Virasoro Algebra

This module determines the second Chevalley-Eilenberg cohomology group
$H^2(\mathcal{L}(\Gamma), \mathbb{C})$ with trivial $\mathbb{C}$-coefficients of the generalized
loop Heisenberg-Virasoro algebra $\mathcal{L}(\Gamma)$ over $\mathbb{C}$ associated to an additive
subgroup $\Gamma \le \mathbb{C}$ containing $1$, under standard Lean axioms.

## Main declarations

- **Trivial-coefficient cohomology & coboundary bridge**:
  - `TrivialCoeff`, `OneCochain`, `TwoCochain`, `TwoCocycle`, `TwoCoboundary`, `SecondCohomology`,
    `oneCochainEquivLinear`, `twoCocycleEval`: canonical cohomology abbreviations and
    $\mathbb{C}$-valued evaluation bridges via `TrivialLieModule.equiv`.
  - `IsPaperTwoCocycle`, `mkTwoCocycle`, `mem_twoCocycle_iff_skew_and_jacobi`: equivalence between
    `TwoCocycle Γ` and skew-symmetric bilinear forms satisfying
    $\psi(x, [y, z]) + \psi(y, [z, x]) + \psi(z, [x, y]) = 0$.
  - `paperCoboundary`, `twoCocycleEval_paperCoboundary`, `range_paperCoboundary`: the coboundary
    operator $\psi_f(x, y) = f([x, y])$ defined as `d₁₂Cocycle (-f)`.
- **Normalization $1$-cochains & Erratum 1 counterexample**:
  - `IsNormalizedTwoCocycle`: the four normalization identities on $(L_{0,0}, L_{\alpha,i})$,
    $(L_{1,0}, L_{-1,i})$, $(L_{0,0}, H_{\alpha,i})$, and $(L_{1,0}, H_{-1,i})$.
  - `printedNormCochain`, `erratumOneTestCochain`, `erratumOneTestCocycle`,
    `printedNormCochain_counterexample`: printed $1$-cochain and coboundary counterexample on
    $\Gamma = \mathbb{Z}$ evaluating to $2 \neq 0$ on $(L_{1,0}, H_{-1,0})$.
  - `normCochain`, `normalizedCocycle`, `secondCohomologyMk_normalizedCocycle`,
    `isNormalizedTwoCocycle_normalizedCocycle`: repaired normalization $1$-cochain and class
    preservation.
- **Sector reduction & main classification**:
  - `coeffA`, `diagA`, `coeffB`, `diagB`, `coeffC`, `diagC`, `diagA_add_swap`, `diagA_zero`,
    `diagA_eq_zero_sum`, `coeffA_eq`, `diagB_add_swap`, `diagB_zero`, `diagB_eq_zero_sum`,
    `coeffB_eq`, `diagC_add_swap`, `diagC_zero`, `diagC_eq_zero_sum`, `coeffC_eq`: full sector
    reductions.
  - `prodToTwoCocycle`, `virTwoCocycle`, `mixedTwoCocycle`, `heisTwoCocycle`, `basisTwoCocycle`,
    `basisCohomologyClass`, `hasFiniteSupport_basisTwoCocycle_apply`,
    `prodToTwoCocycle_apply_eq_finsum`, `secondCohomologyEquivProd`,
    `linearIndependent_basisCohomologyClass`: basis cocycles, locally-finite sum identity, and
    canonical isomorphism $H^2(\mathcal{L}(\Gamma), \mathbb{C}) \simeq_{\mathbb{C}}
    (\mathbb{Z} \times \mathrm{Fin}\,3 \to \mathbb{C})$.

## Source correspondence

- `renqingyan1105.tex` (`arXiv:2511.10970v1`), Section 2:
  - Lines 143–160: `IsPaperTwoCocycle`, `mkTwoCocycle`, `mem_twoCocycle_iff_skew_and_jacobi`,
    `paperCoboundary`, `twoCocycleEval_paperCoboundary`, `range_paperCoboundary`.
  - Lines 162–191: `IsNormalizedTwoCocycle`, `printedNormCochain`,
    `printedNormCochain_counterexample`, `normCochain`, `normalizedCocycle`,
    `secondCohomologyMk_normalizedCocycle`, `isNormalizedTwoCocycle_normalizedCocycle`.
  - Lines 196–206, 413–422 (Theorem 1): `virTwoCocycle`, `mixedTwoCocycle`, `heisTwoCocycle`,
    `basisTwoCocycle`, `basisCohomologyClass`, `prodToTwoCocycle`,
    `prodToTwoCocycle_apply_eq_finsum`, `secondCohomologyEquivProd`,
    `linearIndependent_basisCohomologyClass`.
  - Lines 209–411 (Lemmas 2–10): `coeffA`–`diagC`, `diagA_add_swap`–`coeffC_eq`.

## Formalization Notes

- `renqingyan1105.tex` (`arXiv:2511.10970v1`), Section 2, line 170 vs. equation (2.5) on line 190:
  the printed normalization $1$-cochain sets $f(H_{0,i}) = -\psi(L_{1,0}, H_{-1,i})$ for
  $\alpha = 0$. Since $[L_{1,0}, H_{-1,i}] = H_{0,i}$, this gives
  $\phi(L_{1,0}, H_{-1,i}) = 2\psi(L_{1,0}, H_{-1,i})$ (`printedNormCochain_counterexample`).
  Setting $f(H_{0,i}) = \psi(L_{1,0}, H_{-1,i})$ (`normCochain`) restores equation (2.5).
- `renqingyan1105.tex` (`arXiv:2511.10970v1`), Section 2.1, Lemma 10 (lines 391 and 409): the
  display $C_{\alpha,\beta,i,j} = \delta_{\alpha+\beta,0}\alpha C_{1,i+j+k}$ retains an unbound
  index $k$ from line 407; the intended index is $C_{1,i+j}$ (`coeffC_eq`).
-/

public section

namespace Papers.arxiv_2511_10970

/-! ### 1. Trivial-Coefficient Cohomology Setup and Paper Coboundary Bridge -/

noncomputable section CohomologyBridge

/-- Trivial $\mathbb{C}$-module over `GenLoopHeisenbergVirasoro Γ`. -/
abbrev TrivialCoeff (Γ : AddSubgroup ℂ) : Type :=
  TrivialLieModule ℂ (GenLoopHeisenbergVirasoro Γ) ℂ
/-- Trivial-coefficient $1$-cochains on `GenLoopHeisenbergVirasoro Γ`. -/
abbrev OneCochain (Γ : AddSubgroup ℂ) : Type :=
  LieModule.Cohomology.oneCochain ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ)
/-- Trivial-coefficient $2$-cochains on `GenLoopHeisenbergVirasoro Γ`. -/
abbrev TwoCochain (Γ : AddSubgroup ℂ) : Type :=
  LieModule.Cohomology.twoCochain ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ)
/-- Trivial-coefficient $2$-cocycles on `GenLoopHeisenbergVirasoro Γ`. -/
abbrev TwoCocycle (Γ : AddSubgroup ℂ) : Type :=
  LieModule.Cohomology.twoCocycle ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ)
/-- Submodule of trivial-coefficient $2$-coboundaries on `GenLoopHeisenbergVirasoro Γ`. -/
abbrev TwoCoboundary (Γ : AddSubgroup ℂ) : Submodule ℂ (TwoCocycle Γ) :=
  LieModule.Cohomology.twoCoboundary ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ)
/-- Second Chevalley-Eilenberg cohomology group $H^2(\mathcal{L}(\Gamma), \mathbb{C})$. -/
abbrev SecondCohomology (Γ : AddSubgroup ℂ) : Type :=
  LieModule.Cohomology.secondCohomology ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ)

/-- Canonical $\mathbb{C}$-linear equivalence between `OneCochain Γ` and linear functionals on
`GenLoopHeisenbergVirasoro Γ`. -/
def oneCochainEquivLinear (Γ : AddSubgroup ℂ) :
    OneCochain Γ ≃ₗ[ℂ] (GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ) where
  toFun f := (TrivialLieModule.equiv ℂ (GenLoopHeisenbergVirasoro Γ) ℂ).toLinearMap.comp f
  invFun g := (TrivialLieModule.equiv ℂ (GenLoopHeisenbergVirasoro Γ) ℂ).symm.toLinearMap.comp g
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

/-- Explicit `TrivialLieModule.equiv` formula for `oneCochainEquivLinear`. -/
theorem oneCochainEquivLinear_def (Γ : AddSubgroup ℂ) (f : OneCochain Γ)
    (x : GenLoopHeisenbergVirasoro Γ) :
    oneCochainEquivLinear Γ f x =
      TrivialLieModule.equiv ℂ (GenLoopHeisenbergVirasoro Γ) ℂ (f x) := by rfl

@[simp, grind =]
theorem oneCochainEquivLinear_symm_apply (Γ : AddSubgroup ℂ)
    (g : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ) (x : GenLoopHeisenbergVirasoro Γ) :
    (oneCochainEquivLinear Γ).symm g x =
      (TrivialLieModule.equiv ℂ (GenLoopHeisenbergVirasoro Γ) ℂ).symm (g x) := by rfl

/-- Canonical $\mathbb{C}$-linear evaluation of a `TwoCocycle Γ` as a $\mathbb{C}$-bilinear form. -/
def twoCocycleEval {Γ : AddSubgroup ℂ} :
    TwoCocycle Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ where
  toFun ψ := ψ.1.1.compr₂ (TrivialLieModule.equiv ℂ (GenLoopHeisenbergVirasoro Γ) ℂ).toLinearMap
  map_add' _ _ := by ext x y; rfl
  map_smul' _ _ := by ext x y; rfl

/-- Explicit `TrivialLieModule.equiv` formula for `twoCocycleEval`. -/
theorem twoCocycleEval_def {Γ : AddSubgroup ℂ} (ψ : TwoCocycle Γ)
    (x y : GenLoopHeisenbergVirasoro Γ) :
    twoCocycleEval ψ x y =
      TrivialLieModule.equiv ℂ (GenLoopHeisenbergVirasoro Γ) ℂ ((ψ : TwoCochain Γ) x y) := by rfl

/-- Conversion from `twoCocycleEval` back to `TrivialCoeff Γ`. -/
theorem coe_twoCocycle_apply_eq {Γ : AddSubgroup ℂ} (ψ : TwoCocycle Γ)
    (x y : GenLoopHeisenbergVirasoro Γ) :
    (ψ : TwoCochain Γ) x y =
      (TrivialLieModule.equiv ℂ (GenLoopHeisenbergVirasoro Γ) ℂ).symm (twoCocycleEval ψ x y) := by
  rw [twoCocycleEval_def, LinearEquiv.symm_apply_apply]

@[simp, grind =]
theorem twoCocycleEval_self {Γ : AddSubgroup ℂ} (ψ : TwoCocycle Γ)
    (x : GenLoopHeisenbergVirasoro Γ) : twoCocycleEval ψ x x = 0 := by
  rw [twoCocycleEval_def, LieModule.Cohomology.twoCochain_alt, map_zero]

/-- Skew-symmetry $\psi(x, y) = -\psi(y, x)$ of `twoCocycleEval`. -/
theorem twoCocycleEval_skew {Γ : AddSubgroup ℂ} (ψ : TwoCocycle Γ)
    (x y : GenLoopHeisenbergVirasoro Γ) : twoCocycleEval ψ x y = -twoCocycleEval ψ y x := by
  rw [twoCocycleEval_def, twoCocycleEval_def, ← LieModule.Cohomology.twoCochain_skew, map_neg]

/-- Derivation-form cocycle identity $\psi(x, [y, z]) = \psi([x, y], z) + \psi(y, [x, z])$. -/
theorem twoCocycleEval_apply_lie {Γ : AddSubgroup ℂ} (ψ : TwoCocycle Γ)
    (x y z : GenLoopHeisenbergVirasoro Γ) :
    twoCocycleEval ψ x ⁅y, z⁆ = twoCocycleEval ψ ⁅x, y⁆ z + twoCocycleEval ψ y ⁅x, z⁆ := by
  have h := (LieModule.Cohomology.mem_twoCocycle_iff_of_trivial ℂ
    (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ) ψ.1).mp ψ.2 x y z
  simpa only [twoCocycleEval_def, map_add] using
    congr_arg (TrivialLieModule.equiv ℂ (GenLoopHeisenbergVirasoro Γ) ℂ) h

/-- Cyclic cocycle identity $\psi(x, [y, z]) + \psi(y, [z, x]) + \psi(z, [x, y]) = 0$. -/
theorem twoCocycleEval_jacobi {Γ : AddSubgroup ℂ} (ψ : TwoCocycle Γ)
    (x y z : GenLoopHeisenbergVirasoro Γ) :
    twoCocycleEval ψ x ⁅y, z⁆ + twoCocycleEval ψ y ⁅z, x⁆ + twoCocycleEval ψ z ⁅x, y⁆ = 0 := by
  rw [twoCocycleEval_apply_lie ψ x y z, ← lie_skew x z, map_neg, twoCocycleEval_skew ψ z ⁅x, y⁆]
  ring

/-- Left-bracket cyclic cocycle identity $\psi([x,y], z) + \psi([y,z], x) + \psi([z,x], y) = 0$. -/
theorem twoCocycleEval_lie_jacobi {Γ : AddSubgroup ℂ} (ψ : TwoCocycle Γ)
    (x y z : GenLoopHeisenbergVirasoro Γ) :
    twoCocycleEval ψ ⁅x, y⁆ z + twoCocycleEval ψ ⁅y, z⁆ x + twoCocycleEval ψ ⁅z, x⁆ y = 0 := by
  rw [twoCocycleEval_skew ψ ⁅x, y⁆ z, twoCocycleEval_skew ψ ⁅y, z⁆ x,
    twoCocycleEval_skew ψ ⁅z, x⁆ y]
  linear_combination -(twoCocycleEval_jacobi ψ y z x)

/-- Two $2$-cocycles are equal when their $\mathbb{C}$-bilinear evaluations coincide. -/
theorem twoCocycle_ext {Γ : AddSubgroup ℂ} {ψ₁ ψ₂ : TwoCocycle Γ}
    (h : twoCocycleEval ψ₁ = twoCocycleEval ψ₂) : ψ₁ = ψ₂ := by
  refine Subtype.ext (DFunLike.ext _ _ fun x ↦ LinearMap.ext fun y ↦ ?_)
  rw [coe_twoCocycle_apply_eq, coe_twoCocycle_apply_eq, h]

/-- Two $2$-cocycles coincide whenever they agree on $(L, L)$, $(L, H)$, and $(H, H)$. -/
theorem twoCocycle_ext_sectors {Γ : AddSubgroup ℂ} {ψ₁ ψ₂ : TwoCocycle Γ}
    (hLL : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ),
      twoCocycleEval ψ₁ (virGen α i) (virGen β j) = twoCocycleEval ψ₂ (virGen α i) (virGen β j))
    (hLH : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ),
      twoCocycleEval ψ₁ (virGen α i) (heisGen β j) = twoCocycleEval ψ₂ (virGen α i) (heisGen β j))
    (hHH : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ),
      twoCocycleEval ψ₁ (heisGen α i) (heisGen β j) =
        twoCocycleEval ψ₂ (heisGen α i) (heisGen β j)) : ψ₁ = ψ₂ := by
  refine twoCocycle_ext (bilin_ext hLL hLH (fun α i β j ↦ ?_) hHH)
  rw [twoCocycleEval_skew ψ₁, twoCocycleEval_skew ψ₂, hLH β j α i]

/-- Predicate characterizing a $\mathbb{C}$-bilinear form as a second cocycle. -/
def IsPaperTwoCocycle {Γ : AddSubgroup ℂ}
    (B : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ) : Prop :=
  (∀ x y, B x y = -B y x) ∧ ∀ x y z, B x ⁅y, z⁆ + B y ⁅z, x⁆ + B z ⁅x, y⁆ = 0

/-- Definitional unfolding of `IsPaperTwoCocycle`. -/
theorem isPaperTwoCocycle_def {Γ : AddSubgroup ℂ}
    (B : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ) :
    IsPaperTwoCocycle B =
      ((∀ x y, B x y = -B y x) ∧ ∀ x y z, B x ⁅y, z⁆ + B y ⁅z, x⁆ + B z ⁅x, y⁆ = 0) := by rfl

@[simp, grind =]
theorem isPaperTwoCocycle_iff {Γ : AddSubgroup ℂ}
    {B : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ} :
    IsPaperTwoCocycle B ↔
      (∀ x y, B x y = -B y x) ∧ ∀ x y z, B x ⁅y, z⁆ + B y ⁅z, x⁆ + B z ⁅x, y⁆ = 0 := by rfl

/-- Every `TwoCocycle Γ` evaluates to a bilinear form satisfying `IsPaperTwoCocycle`. -/
theorem isPaperTwoCocycle_twoCocycleEval {Γ : AddSubgroup ℂ} (ψ : TwoCocycle Γ) :
    IsPaperTwoCocycle (twoCocycleEval ψ) := ⟨twoCocycleEval_skew ψ, twoCocycleEval_jacobi ψ⟩

private theorem self_eq_zero_of_skew {Γ : AddSubgroup ℂ}
    {B : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ}
    (hskew : ∀ x y : GenLoopHeisenbergVirasoro Γ, B x y = -B y x)
    (x : GenLoopHeisenbergVirasoro Γ) : B x x = 0 := by
  have htwo : (2 : ℂ) * B x x = 0 := by linear_combination hskew x x
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Equivalence between Chevalley-Eilenberg $2$-cocycle membership for a $\mathbb{C}$-bilinear form
pushed into `TrivialCoeff Γ` and skew-symmetry plus the cyclic Jacobi cocycle identity. -/
theorem mem_twoCocycle_iff_skew_and_jacobi {Γ : AddSubgroup ℂ}
    (B : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ) :
    (∃ halt : B.compr₂ (TrivialLieModule.equiv ℂ (GenLoopHeisenbergVirasoro Γ) ℂ).symm.toLinearMap ∈
        LieModule.Cohomology.twoCochain ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ),
      (⟨_, halt⟩ : TwoCochain Γ) ∈
        LieModule.Cohomology.twoCocycle ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ)) ↔
      (∀ x y : GenLoopHeisenbergVirasoro Γ, B x y = -B y x) ∧
        ∀ x y z : GenLoopHeisenbergVirasoro Γ, B x ⁅y, z⁆ + B y ⁅z, x⁆ + B z ⁅x, y⁆ = 0 := by
  constructor
  · rintro ⟨halt, hcoc⟩
    let ψ : TwoCocycle Γ := ⟨⟨_, halt⟩, hcoc⟩
    have hB : twoCocycleEval ψ = B := by
      ext x y
      change TrivialLieModule.equiv ℂ (GenLoopHeisenbergVirasoro Γ) ℂ
        ((TrivialLieModule.equiv ℂ (GenLoopHeisenbergVirasoro Γ) ℂ).symm (B x y)) = B x y
      simp
    exact hB ▸ isPaperTwoCocycle_twoCocycleEval ψ
  · rintro ⟨hskew, hjac⟩
    have halt :
        B.compr₂ (TrivialLieModule.equiv ℂ (GenLoopHeisenbergVirasoro Γ) ℂ).symm.toLinearMap ∈
          LieModule.Cohomology.twoCochain ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ) :=
      fun x ↦ by simp [self_eq_zero_of_skew hskew x]
    let c : TwoCochain Γ := ⟨_, halt⟩
    refine ⟨halt, (LieModule.Cohomology.mem_twoCocycle_iff_of_trivial ℂ
      (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ) c).mpr fun x y z ↦ ?_⟩
    apply (TrivialLieModule.equiv ℂ (GenLoopHeisenbergVirasoro Γ) ℂ).injective
    change TrivialLieModule.equiv ℂ (GenLoopHeisenbergVirasoro Γ) ℂ (c x ⁅y, z⁆) =
      TrivialLieModule.equiv ℂ (GenLoopHeisenbergVirasoro Γ) ℂ (c ⁅x, y⁆ z + c y ⁅x, z⁆)
    rw [map_add]
    change B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆
    have hj := hjac x y z
    rw [← lie_skew z x, map_neg, hskew z ⁅x, y⁆] at hj
    linear_combination hj

/-- Construct a `TwoCocycle Γ` from a $\mathbb{C}$-bilinear form satisfying skew-symmetry and the
cyclic Jacobi cocycle identity. -/
def mkTwoCocycle {Γ : AddSubgroup ℂ}
    (B : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ)
    (hskew : ∀ x y : GenLoopHeisenbergVirasoro Γ, B x y = -B y x)
    (hjac : ∀ x y z : GenLoopHeisenbergVirasoro Γ, B x ⁅y, z⁆ + B y ⁅z, x⁆ + B z ⁅x, y⁆ = 0) :
    TwoCocycle Γ :=
  let h := (mem_twoCocycle_iff_skew_and_jacobi B).mpr ⟨hskew, hjac⟩
  ⟨⟨_, h.choose⟩, h.choose_spec⟩

@[simp, grind =]
theorem twoCocycleEval_mkTwoCocycle {Γ : AddSubgroup ℂ}
    (B : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ)
    (hskew : ∀ x y : GenLoopHeisenbergVirasoro Γ, B x y = -B y x)
    (hjac : ∀ x y z : GenLoopHeisenbergVirasoro Γ, B x ⁅y, z⁆ + B y ⁅z, x⁆ + B z ⁅x, y⁆ = 0) :
    twoCocycleEval (mkTwoCocycle B hskew hjac) = B := by
  ext x y
  change TrivialLieModule.equiv ℂ (GenLoopHeisenbergVirasoro Γ) ℂ
    ((TrivialLieModule.equiv ℂ (GenLoopHeisenbergVirasoro Γ) ℂ).symm (B x y)) = B x y
  simp

private def mkTwoCocycleOfBasis {Γ : AddSubgroup ℂ} (F : BasisTag Γ → BasisTag Γ → ℂ)
    (hskew : ∀ s t : BasisTag Γ, F s t = -F t s)
    (hjac : ∀ r s t : BasisTag Γ,
      mkBilin F (basisGen r) ⁅basisGen s, basisGen t⁆ +
        mkBilin F (basisGen s) ⁅basisGen t, basisGen r⁆ +
        mkBilin F (basisGen t) ⁅basisGen r, basisGen s⁆ = 0) : TwoCocycle Γ :=
  mkTwoCocycle (mkBilin F)
    (fun x y ↦ by
      have hflip : (mkBilin F).flip = -mkBilin F :=
        bilin_ext_basisGen fun s t ↦ by simp [hskew t s]
      simpa using LinearMap.congr_fun (LinearMap.congr_fun hflip y) x)
    (fun x y z ↦ by
      let B := mkBilin F
      let L := LieAlgebra.lieBracket ℂ (GenLoopHeisenbergVirasoro Γ)
      let T : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ]
          GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ :=
        { toFun u :=
            { toFun v := (B u).comp (L v) + (B v).comp (L.flip u) + B.flip (L u v)
              map_add' _ _ := by ext; simp; ring
              map_smul' _ _ := by ext; simp }
          map_add' _ _ := by ext; simp; ring
          map_smul' _ _ := by ext; simp }
      have hT : T = 0 := trilin_ext_basisGen fun r s t ↦ hjac r s t
      exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hT x) y) z)

@[simp]
private theorem twoCocycleEval_mkTwoCocycleOfBasis {Γ : AddSubgroup ℂ}
    (F : BasisTag Γ → BasisTag Γ → ℂ) (hskew : ∀ s t : BasisTag Γ, F s t = -F t s)
    (hjac : ∀ r s t : BasisTag Γ,
      mkBilin F (basisGen r) ⁅basisGen s, basisGen t⁆ +
        mkBilin F (basisGen s) ⁅basisGen t, basisGen r⁆ +
        mkBilin F (basisGen t) ⁅basisGen r, basisGen s⁆ = 0) :
    twoCocycleEval (mkTwoCocycleOfBasis F hskew hjac) = mkBilin F :=
  twoCocycleEval_mkTwoCocycle _ _ _

/-- Coboundary operator $\psi_f(x, y) = f([x, y])$ defined as
`LieModule.Cohomology.d₁₂Cocycle ... (-f)`. -/
def paperCoboundary {Γ : AddSubgroup ℂ} : OneCochain Γ →ₗ[ℂ] TwoCocycle Γ where
  toFun f := LieModule.Cohomology.d₁₂Cocycle ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ) (-f)
  map_add' f₁ f₂ := by rw [neg_add, map_add]
  map_smul' c f := by rw [← smul_neg, map_smul]; rfl

/-- Definitional unfolding of `paperCoboundary` as `d₁₂Cocycle (-f)`. -/
theorem paperCoboundary_def {Γ : AddSubgroup ℂ} (f : OneCochain Γ) :
    paperCoboundary f =
      LieModule.Cohomology.d₁₂Cocycle ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ) (-f) := by
  rfl

@[simp, grind =]
theorem coe_paperCoboundary_apply {Γ : AddSubgroup ℂ} (f : OneCochain Γ)
    (x y : GenLoopHeisenbergVirasoro Γ) : (paperCoboundary f : TwoCochain Γ) x y = f ⁅x, y⁆ := by
  rw [paperCoboundary_def, LieModule.Cohomology.coe_d₁₂Cocycle,
    LieModule.Cohomology.d₁₂_apply_apply_ofTrivial, LinearMap.neg_apply, neg_neg]

@[simp, grind =]
theorem twoCocycleEval_paperCoboundary {Γ : AddSubgroup ℂ} (f : OneCochain Γ)
    (x y : GenLoopHeisenbergVirasoro Γ) :
    twoCocycleEval (paperCoboundary f) x y = oneCochainEquivLinear Γ f ⁅x, y⁆ := by
  rw [twoCocycleEval_def, coe_paperCoboundary_apply, oneCochainEquivLinear_def]

@[simp, grind =]
theorem range_paperCoboundary (Γ : AddSubgroup ℂ) :
    LinearMap.range (paperCoboundary (Γ := Γ)) = TwoCoboundary Γ := by
  ext ψ
  rw [LinearMap.mem_range, LieModule.Cohomology.mem_twoCoboundary_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨-f, hf⟩, fun ⟨f, hf⟩ ↦ ⟨-f, by simpa [paperCoboundary_def] using hf⟩⟩

/-- A $2$-cocycle lies in `TwoCoboundary Γ` if and only if it equals `paperCoboundary f` for some
$f$. -/
theorem mem_twoCoboundary_iff_exists_paperCoboundary {Γ : AddSubgroup ℂ} {ψ : TwoCocycle Γ} :
    ψ ∈ TwoCoboundary Γ ↔ ∃ f : OneCochain Γ, paperCoboundary f = ψ := by
  rw [← range_paperCoboundary, LinearMap.mem_range]

@[simp, grind =]
theorem secondCohomologyMk_paperCoboundary {Γ : AddSubgroup ℂ} (f : OneCochain Γ) :
    LieModule.Cohomology.secondCohomologyMk ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ)
        (paperCoboundary f) = 0 := by
  rw [paperCoboundary_def, LieModule.Cohomology.secondCohomologyMk_d₁₂Cocycle]

end CohomologyBridge

/-! ### 2. Normalization `1`-Cochain, Equations (2.2)–(2.5), and Erratum 1 Counterexample -/

noncomputable section Normalization

/-- Normalization condition on a $2$-cocycle $\phi$ of $\mathcal{L}(\Gamma)$ (with $1 \in \Gamma$),
requiring $\phi(L_{0,0}, L_{\alpha,i}) = 0$ ($\alpha \neq 0$), $\phi(L_{1,0}, L_{-1,i}) = 0$,
$\phi(L_{0,0}, H_{\alpha,i}) = 0$ ($\alpha \neq 0$), and $\phi(L_{1,0}, H_{-1,i}) = 0$. -/
def IsNormalizedTwoCocycle {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (φ : TwoCocycle Γ) : Prop :=
  (∀ (α : Γ) (i : ℤ), α ≠ 0 → twoCocycleEval φ (virGen 0 0) (virGen α i) = 0) ∧
    (∀ i : ℤ, twoCocycleEval φ (virGen (intMem h1 1) 0) (virGen (intMem h1 (-1)) i) = 0) ∧
    (∀ (α : Γ) (i : ℤ), α ≠ 0 → twoCocycleEval φ (virGen 0 0) (heisGen α i) = 0) ∧
    (∀ i : ℤ, twoCocycleEval φ (virGen (intMem h1 1) 0) (heisGen (intMem h1 (-1)) i) = 0)

/-- Definitional unfolding of `IsNormalizedTwoCocycle`. -/
theorem isNormalizedTwoCocycle_def {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (φ : TwoCocycle Γ) :
    IsNormalizedTwoCocycle h1 φ =
      ((∀ (α : Γ) (i : ℤ), α ≠ 0 → twoCocycleEval φ (virGen 0 0) (virGen α i) = 0) ∧
        (∀ i : ℤ, twoCocycleEval φ (virGen (intMem h1 1) 0) (virGen (intMem h1 (-1)) i) = 0) ∧
        (∀ (α : Γ) (i : ℤ), α ≠ 0 → twoCocycleEval φ (virGen 0 0) (heisGen α i) = 0) ∧
        (∀ i : ℤ, twoCocycleEval φ (virGen (intMem h1 1) 0) (heisGen (intMem h1 (-1)) i) = 0)) :=
  by rfl

@[simp, grind =]
theorem isNormalizedTwoCocycle_iff {Γ : AddSubgroup ℂ} {h1 : (1 : ℂ) ∈ Γ} {φ : TwoCocycle Γ} :
    IsNormalizedTwoCocycle h1 φ ↔
      (∀ (α : Γ) (i : ℤ), α ≠ 0 → twoCocycleEval φ (virGen 0 0) (virGen α i) = 0) ∧
        (∀ i : ℤ, twoCocycleEval φ (virGen (intMem h1 1) 0) (virGen (intMem h1 (-1)) i) = 0) ∧
        (∀ (α : Γ) (i : ℤ), α ≠ 0 → twoCocycleEval φ (virGen 0 0) (heisGen α i) = 0) ∧
        (∀ i : ℤ, twoCocycleEval φ (virGen (intMem h1 1) 0) (heisGen (intMem h1 (-1)) i) = 0) :=
  by rfl

/-- First normalization identity $\phi(L_{0,0}, L_{\alpha,i}) = 0$ for $\alpha \neq 0$. -/
theorem IsNormalizedTwoCocycle.vir_zero {Γ : AddSubgroup ℂ} {h1 : (1 : ℂ) ∈ Γ} {φ : TwoCocycle Γ}
    (hφ : IsNormalizedTwoCocycle h1 φ) {α : Γ} (hα : α ≠ 0) (i : ℤ) :
    twoCocycleEval φ (virGen 0 0) (virGen α i) = 0 := hφ.1 α i hα

/-- Second normalization identity $\phi(L_{1,0}, L_{-1,i}) = 0$. -/
theorem IsNormalizedTwoCocycle.vir_one {Γ : AddSubgroup ℂ} {h1 : (1 : ℂ) ∈ Γ} {φ : TwoCocycle Γ}
    (hφ : IsNormalizedTwoCocycle h1 φ) (i : ℤ) :
    twoCocycleEval φ (virGen (intMem h1 1) 0) (virGen (intMem h1 (-1)) i) = 0 := hφ.2.1 i

/-- Third normalization identity $\phi(L_{0,0}, H_{\alpha,i}) = 0$ for $\alpha \neq 0$. -/
theorem IsNormalizedTwoCocycle.heis_zero {Γ : AddSubgroup ℂ} {h1 : (1 : ℂ) ∈ Γ} {φ : TwoCocycle Γ}
    (hφ : IsNormalizedTwoCocycle h1 φ) {α : Γ} (hα : α ≠ 0) (i : ℤ) :
    twoCocycleEval φ (virGen 0 0) (heisGen α i) = 0 := hφ.2.2.1 α i hα

/-- Fourth normalization identity $\phi(L_{1,0}, H_{-1,i}) = 0$. -/
theorem IsNormalizedTwoCocycle.heis_one {Γ : AddSubgroup ℂ} {h1 : (1 : ℂ) ∈ Γ} {φ : TwoCocycle Γ}
    (hφ : IsNormalizedTwoCocycle h1 φ) (i : ℤ) :
    twoCocycleEval φ (virGen (intMem h1 1) 0) (heisGen (intMem h1 (-1)) i) = 0 := hφ.2.2.2 i

private def normCochainAux {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (s : ℂ) :
    TwoCocycle Γ →ₗ[ℂ] OneCochain Γ where
  toFun ψ := (oneCochainEquivLinear Γ).symm <| mkLinear fun
    | .vir α i =>
      if α = 0 then
        (1 / 2 : ℂ) * twoCocycleEval ψ (virGen (intMem h1 1) 0) (virGen (intMem h1 (-1)) i)
      else -((α : ℂ)⁻¹) * twoCocycleEval ψ (virGen 0 0) (virGen α i)
    | .heis α i =>
      if α = 0 then
        s * twoCocycleEval ψ (virGen (intMem h1 1) 0) (heisGen (intMem h1 (-1)) i)
      else -((α : ℂ)⁻¹) * twoCocycleEval ψ (virGen 0 0) (heisGen α i)
  map_add' _ _ := by
    apply (oneCochainEquivLinear Γ).injective
    refine linearMap_ext (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) <;>
      · simp only [map_add, LinearEquiv.apply_symm_apply, LinearMap.add_apply, mkLinear_virGen,
          mkLinear_heisGen]
        split_ifs <;> ring
  map_smul' _ _ := by
    apply (oneCochainEquivLinear Γ).injective
    refine linearMap_ext (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) <;>
      · simp only [map_smul, LinearEquiv.apply_symm_apply, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, mkLinear_virGen, mkLinear_heisGen]
        split_ifs <;> ring

/-- Literally printed normalization $1$-cochain from the source paper, carrying the minus sign
$f(H_{0,i}) = -\psi(L_{1,0}, H_{-1,i})$ on weight-zero Heisenberg generators. -/
def printedNormCochain {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) : TwoCocycle Γ →ₗ[ℂ] OneCochain Γ :=
  normCochainAux h1 (-1)

@[simp, grind =]
theorem oneCochainEquivLinear_printedNormCochain_virGen {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    (ψ : TwoCocycle Γ) (α : Γ) (i : ℤ) :
    oneCochainEquivLinear Γ (printedNormCochain h1 ψ) (virGen α i) =
      if α = 0 then
        (1 / 2 : ℂ) * twoCocycleEval ψ (virGen (intMem h1 1) 0) (virGen (intMem h1 (-1)) i)
      else -((α : ℂ)⁻¹) * twoCocycleEval ψ (virGen 0 0) (virGen α i) := by
  simp [printedNormCochain, normCochainAux]

@[simp, grind =]
theorem oneCochainEquivLinear_printedNormCochain_heisGen {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    (ψ : TwoCocycle Γ) (α : Γ) (i : ℤ) :
    oneCochainEquivLinear Γ (printedNormCochain h1 ψ) (heisGen α i) =
      if α = 0 then
        -twoCocycleEval ψ (virGen (intMem h1 1) 0) (heisGen (intMem h1 (-1)) i)
      else -((α : ℂ)⁻¹) * twoCocycleEval ψ (virGen 0 0) (heisGen α i) := by
  simp [printedNormCochain, normCochainAux]

/-- Concrete $1$-cochain $g = H_{0,0}^*$ on $\mathcal{L}(\mathbb{Z})$ for the sign test. -/
def erratumOneTestCochain : OneCochain intAddSubgroup :=
  (oneCochainEquivLinear intAddSubgroup).symm (heisCoord 0 0)
/-- Genuine $2$-cocycle (coboundary $\psi_g$) built from `erratumOneTestCochain`. -/
def erratumOneTestCocycle : TwoCocycle intAddSubgroup := paperCoboundary erratumOneTestCochain

/-- Counterexample on $\Gamma = \mathbb{Z}$ showing that subtracting the coboundary of
`printedNormCochain` from `erratumOneTestCocycle` evaluates to $2 \neq 0$ on $(L_{1,0}, H_{-1,0})$,
refuting `IsNormalizedTwoCocycle` under the printed sign on $H_{0,i}$. -/
theorem printedNormCochain_counterexample :
    let ψ := erratumOneTestCocycle
    let φ_printed := ψ - paperCoboundary (printedNormCochain one_mem_intAddSubgroup ψ)
    twoCocycleEval φ_printed (virGen (intMem one_mem_intAddSubgroup 1) 0)
        (heisGen (intMem one_mem_intAddSubgroup (-1)) 0) = 2 ∧
      ¬ IsNormalizedTwoCocycle one_mem_intAddSubgroup φ_printed := by
  intro ψ φ_printed
  have hbr : ⁅virGen (intMem one_mem_intAddSubgroup 1) 0,
      heisGen (intMem one_mem_intAddSubgroup (-1)) 0⁆ = heisGen (0 : intAddSubgroup) 0 := by
    rw [lie_virGen_heisGen, coe_intMem, Int.cast_neg, Int.cast_one, neg_neg, one_smul,
      ← intMem_add, show (1 : ℤ) + (-1) = 0 by omega, intMem_zero, zero_add]
  have hψ : twoCocycleEval ψ (virGen (intMem one_mem_intAddSubgroup 1) 0)
      (heisGen (intMem one_mem_intAddSubgroup (-1)) 0) = 1 := by
    change twoCocycleEval (paperCoboundary erratumOneTestCochain) _ _ = 1
    rw [twoCocycleEval_paperCoboundary, hbr]; simp [erratumOneTestCochain]
  have hval : twoCocycleEval φ_printed (virGen (intMem one_mem_intAddSubgroup 1) 0)
      (heisGen (intMem one_mem_intAddSubgroup (-1)) 0) = 2 := by
    simp only [φ_printed, map_sub, LinearMap.sub_apply, twoCocycleEval_paperCoboundary, hbr,
      oneCochainEquivLinear_printedNormCochain_heisGen, ↓reduceIte, hψ]
    norm_num
  refine ⟨hval, fun hnorm ↦ ?_⟩
  have hzero := hnorm.heis_one 0; rw [hval] at hzero; exact two_ne_zero hzero

/-- Repaired normalization $1$-cochain on $\mathcal{L}(\Gamma)$ (when $1 \in \Gamma$), setting
$f(H_{0,i}) = +\psi(L_{1,0}, H_{-1,i})$ for $\alpha = 0$. -/
def normCochain {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) : TwoCocycle Γ →ₗ[ℂ] OneCochain Γ :=
  normCochainAux h1 1

@[simp, grind =]
theorem oneCochainEquivLinear_normCochain_virGen {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    (ψ : TwoCocycle Γ) (α : Γ) (i : ℤ) :
    oneCochainEquivLinear Γ (normCochain h1 ψ) (virGen α i) =
      if α = 0 then
        (1 / 2 : ℂ) * twoCocycleEval ψ (virGen (intMem h1 1) 0) (virGen (intMem h1 (-1)) i)
      else -((α : ℂ)⁻¹) * twoCocycleEval ψ (virGen 0 0) (virGen α i) := by
  simp [normCochain, normCochainAux]

@[simp, grind =]
theorem oneCochainEquivLinear_normCochain_heisGen {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    (ψ : TwoCocycle Γ) (α : Γ) (i : ℤ) :
    oneCochainEquivLinear Γ (normCochain h1 ψ) (heisGen α i) =
      if α = 0 then twoCocycleEval ψ (virGen (intMem h1 1) 0) (heisGen (intMem h1 (-1)) i)
      else -((α : ℂ)⁻¹) * twoCocycleEval ψ (virGen 0 0) (heisGen α i) := by
  simp [normCochain, normCochainAux]

/-- Normalized cohomologous $2$-cocycle $\phi = \psi - \psi_f$ associated to $\psi$. -/
def normalizedCocycle {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) : TwoCocycle Γ →ₗ[ℂ] TwoCocycle Γ where
  toFun ψ := ψ - paperCoboundary (normCochain h1 ψ)
  map_add' _ _ := by simp only [map_add]; abel
  map_smul' _ _ := by simp only [map_smul, RingHom.id_apply, smul_sub]

/-- Definitional unfolding of `normalizedCocycle`. -/
theorem normalizedCocycle_def {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (ψ : TwoCocycle Γ) :
    normalizedCocycle h1 ψ = ψ - paperCoboundary (normCochain h1 ψ) := by rfl

@[simp, grind =]
theorem secondCohomologyMk_normalizedCocycle {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    (ψ : TwoCocycle Γ) :
    LieModule.Cohomology.secondCohomologyMk ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ)
        (normalizedCocycle h1 ψ) =
      LieModule.Cohomology.secondCohomologyMk ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ) ψ :=
  by rw [normalizedCocycle_def, map_sub, secondCohomologyMk_paperCoboundary, sub_zero]

/-- For every $2$-cocycle $\psi$ on $\mathcal{L}(\Gamma)$ (with $1 \in \Gamma$),
`normalizedCocycle h1 ψ` satisfies all four normalization identities. -/
theorem isNormalizedTwoCocycle_normalizedCocycle {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    (ψ : TwoCocycle Γ) : IsNormalizedTwoCocycle h1 (normalizedCocycle h1 ψ) := by
  have hsum : intMem h1 1 + intMem h1 (-1) = 0 := by
    rw [← intMem_add, show (1 : ℤ) + (-1) = 0 by omega, intMem_zero]
  refine ⟨fun α i hα ↦ ?_, fun i ↦ ?_, fun α i hα ↦ ?_, fun i ↦ ?_⟩
  · have hαC : (α : ℂ) ≠ 0 := fun hc ↦ hα (Subtype.ext hc)
    simp only [normalizedCocycle_def, map_sub, LinearMap.sub_apply, twoCocycleEval_paperCoboundary,
      lie_virGen_virGen, ZeroMemClass.coe_zero, zero_sub, zero_add, map_smul, smul_eq_mul,
      oneCochainEquivLinear_normCochain_virGen, ite_eq_right_iff.mpr fun h ↦ (hα h).elim]
    rw [show -(α : ℂ) * (-((α : ℂ)⁻¹) * twoCocycleEval ψ (virGen 0 0) (virGen α i)) =
      ((α : ℂ) * (α : ℂ)⁻¹) * twoCocycleEval ψ (virGen 0 0) (virGen α i) by ring,
      mul_inv_cancel₀ hαC, one_mul, sub_self]
  · simp only [normalizedCocycle_def, map_sub, LinearMap.sub_apply, twoCocycleEval_paperCoboundary,
      lie_virGen_virGen, coe_intMem, Int.cast_one, Int.cast_neg, hsum, zero_add, map_smul,
      smul_eq_mul, oneCochainEquivLinear_normCochain_virGen, ↓reduceIte]; ring
  · have hαC : (α : ℂ) ≠ 0 := fun hc ↦ hα (Subtype.ext hc)
    simp only [normalizedCocycle_def, map_sub, LinearMap.sub_apply, twoCocycleEval_paperCoboundary,
      lie_virGen_heisGen, zero_add, map_smul, smul_eq_mul,
      oneCochainEquivLinear_normCochain_heisGen, ite_eq_right_iff.mpr fun h ↦ (hα h).elim]
    rw [show -(α : ℂ) * (-((α : ℂ)⁻¹) * twoCocycleEval ψ (virGen 0 0) (heisGen α i)) =
      ((α : ℂ) * (α : ℂ)⁻¹) * twoCocycleEval ψ (virGen 0 0) (heisGen α i) by ring,
      mul_inv_cancel₀ hαC, one_mul, sub_self]
  · simp only [normalizedCocycle_def, map_sub, LinearMap.sub_apply, twoCocycleEval_paperCoboundary,
      lie_virGen_heisGen, coe_intMem, Int.cast_neg, Int.cast_one, neg_neg, one_smul, hsum,
      zero_add, oneCochainEquivLinear_normCochain_heisGen, ↓reduceIte, sub_self]

/-- `normCochain h1 φ` vanishes whenever `φ` is already normalized. -/
theorem normCochain_eq_zero_of_isNormalized {Γ : AddSubgroup ℂ} {h1 : (1 : ℂ) ∈ Γ}
    {φ : TwoCocycle Γ} (hφ : IsNormalizedTwoCocycle h1 φ) : normCochain h1 φ = 0 := by
  apply (oneCochainEquivLinear Γ).injective; rw [map_zero]
  refine linearMap_ext (fun α i ↦ ?_) (fun α i ↦ ?_)
  · rw [oneCochainEquivLinear_normCochain_virGen, LinearMap.zero_apply]
    split_ifs with hα <;> [rw [hφ.vir_one i, mul_zero]; rw [hφ.vir_zero hα i, mul_zero]]
  · rw [oneCochainEquivLinear_normCochain_heisGen, LinearMap.zero_apply]
    split_ifs with hα <;> [exact hφ.heis_one i; rw [hφ.heis_zero hα i, mul_zero]]

/-- `normalizedCocycle h1` fixes every already-normalized $2$-cocycle. -/
theorem normalizedCocycle_eq_self_of_isNormalized {Γ : AddSubgroup ℂ} {h1 : (1 : ℂ) ∈ Γ}
    {φ : TwoCocycle Γ} (hφ : IsNormalizedTwoCocycle h1 φ) : normalizedCocycle h1 φ = φ := by
  rw [normalizedCocycle_def, normCochain_eq_zero_of_isNormalized hφ, map_zero, sub_zero]

end Normalization

/-! ### 3. Sector Coefficients `A`, `B`, `C` and Reduction Lemmas -/

noncomputable section SectorReduction

/-- Virasoro-sector evaluation $A_{\alpha,\beta,i,j} = \phi(L_{\alpha,i}, L_{\beta,j})$. -/
def coeffA {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) (α β : Γ) (i j : ℤ) : ℂ :=
  twoCocycleEval φ (virGen α i) (virGen β j)
/-- Anti-diagonal Virasoro evaluation $A_{\alpha,i,j} = \phi(L_{\alpha,i}, L_{-\alpha,j})$. -/
def diagA {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) (α : Γ) (i j : ℤ) : ℂ :=
  twoCocycleEval φ (virGen α i) (virGen (-α) j)
/-- Mixed-sector evaluation $B_{\alpha,\beta,i,j} = \phi(L_{\alpha,i}, H_{\beta,j})$. -/
def coeffB {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) (α β : Γ) (i j : ℤ) : ℂ :=
  twoCocycleEval φ (virGen α i) (heisGen β j)
/-- Anti-diagonal mixed evaluation $B_{\alpha,i,j} = \phi(L_{\alpha,i}, H_{-\alpha,j})$. -/
def diagB {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) (α : Γ) (i j : ℤ) : ℂ :=
  twoCocycleEval φ (virGen α i) (heisGen (-α) j)
/-- Heisenberg-sector evaluation $C_{\alpha,\beta,i,j} = \phi(H_{\alpha,i}, H_{\beta,j})$. -/
def coeffC {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) (α β : Γ) (i j : ℤ) : ℂ :=
  twoCocycleEval φ (heisGen α i) (heisGen β j)
/-- Anti-diagonal Heisenberg evaluation $C_{\alpha,i,j} = \phi(H_{\alpha,i}, H_{-\alpha,j})$. -/
def diagC {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) (α : Γ) (i j : ℤ) : ℂ :=
  twoCocycleEval φ (heisGen α i) (heisGen (-α) j)

/-- Definitional unfolding of `coeffA`. -/
theorem coeffA_def {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) (α β : Γ) (i j : ℤ) :
    coeffA φ α β i j = twoCocycleEval φ (virGen α i) (virGen β j) := by rfl
/-- Definitional unfolding of `diagA`. -/
theorem diagA_def {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) (α : Γ) (i j : ℤ) :
    diagA φ α i j = twoCocycleEval φ (virGen α i) (virGen (-α) j) := by rfl
/-- Definitional unfolding of `coeffB`. -/
theorem coeffB_def {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) (α β : Γ) (i j : ℤ) :
    coeffB φ α β i j = twoCocycleEval φ (virGen α i) (heisGen β j) := by rfl
/-- Definitional unfolding of `diagB`. -/
theorem diagB_def {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) (α : Γ) (i j : ℤ) :
    diagB φ α i j = twoCocycleEval φ (virGen α i) (heisGen (-α) j) := by rfl
/-- Definitional unfolding of `coeffC`. -/
theorem coeffC_def {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) (α β : Γ) (i j : ℤ) :
    coeffC φ α β i j = twoCocycleEval φ (heisGen α i) (heisGen β j) := by rfl
/-- Definitional unfolding of `diagC`. -/
theorem diagC_def {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) (α : Γ) (i j : ℤ) :
    diagC φ α i j = twoCocycleEval φ (heisGen α i) (heisGen (-α) j) := by rfl

private theorem diagA_recurrence {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) (α β : Γ) (i j k : ℤ) :
    ((α : ℂ) - (β : ℂ)) * diagA φ (α + β) (i + j) k -
        ((α : ℂ) + 2 * (β : ℂ)) * diagA φ α i (j + k) +
        (2 * (α : ℂ) + (β : ℂ)) * diagA φ β j (i + k) = 0 := by
  have hj := twoCocycleEval_lie_jacobi φ (virGen α i) (virGen β j) (virGen (-(α + β)) k)
  rw [lie_virGen_virGen, lie_virGen_virGen, lie_virGen_virGen,
    show β + -(α + β) = -α by abel, show -(α + β) + α = -β by abel, add_comm k i] at hj
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, AddSubgroup.coe_neg,
    AddSubgroup.coe_add] at hj
  rw [twoCocycleEval_skew φ (virGen (-α) (j + k)) (virGen α i),
    twoCocycleEval_skew φ (virGen (-β) (i + k)) (virGen β j)] at hj
  simp only [diagA_def]; linear_combination hj

/-- Loop-index swap symmetry $A_{\alpha,i,j+k} = A_{\alpha,j,i+k}$ for $\alpha \neq 0$. -/
theorem diagA_add_swap {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) {α : Γ} (hα : α ≠ 0)
    (i j k : ℤ) : diagA φ α i (j + k) = diagA φ α j (i + k) := by
  have hαC : (α : ℂ) ≠ 0 := fun hc ↦ hα (Subtype.ext hc)
  have hmul : (3 : ℂ) * (α : ℂ) * (diagA φ α j (i + k) - diagA φ α i (j + k)) = 0 := by
    linear_combination diagA_recurrence φ α α i j k
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hαC)) |>.symm

/-- Vanishing of the zero-weight Virasoro sector $A_{0,i,j} = 0$ when $1 \in \Gamma$. -/
theorem diagA_zero {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (φ : TwoCocycle Γ) (i j : ℤ) :
    diagA φ 0 i j = 0 := by
  have hj :=
    twoCocycleEval_apply_lie φ (virGen 0 i) (virGen (intMem h1 1) 0) (virGen (intMem h1 (-1)) j)
  have hsum : intMem h1 1 + intMem h1 (-1) = 0 := by
    rw [← intMem_add, show (1 : ℤ) + (-1) = 0 by omega, intMem_zero]
  rw [lie_virGen_virGen, lie_virGen_virGen, lie_virGen_virGen, hsum, intMem_neg] at hj
  simp only [zero_add, add_zero, coe_intMem, ZeroMemClass.coe_zero, AddSubgroup.coe_neg,
    Int.cast_one, map_smul, LinearMap.smul_apply, smul_eq_mul] at hj
  have hswap := diagA_add_swap φ (α := intMem h1 1) (by simp) i 0 j
  rw [zero_add] at hswap; simp only [diagA_def, neg_zero] at hswap ⊢
  linear_combination (hj - hswap) / 2

/-- Loop-sum reduction $A_{\alpha,i,j} = A_{\alpha,0,i+j}$ for all $\alpha \in \Gamma$ when
$1 \in \Gamma$. -/
theorem diagA_eq_zero_sum {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (φ : TwoCocycle Γ) (α : Γ)
    (i j : ℤ) : diagA φ α i j = diagA φ α 0 (i + j) := by
  rcases eq_or_ne α 0 with rfl | hα <;>
    [rw [diagA_zero h1, diagA_zero h1]; simpa using diagA_add_swap φ hα i 0 j]

/-- Complete classification of the Virasoro cocycle coefficients
$A_{\alpha,\beta,i,j} = \delta_{\alpha+\beta,0}\frac{\alpha^3 - \alpha}{6} A_{2,0,i+j}$ for a
normalized $2$-cocycle $\phi$ when $1 \in \Gamma$. -/
theorem coeffA_eq {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (φ : TwoCocycle Γ)
    (hφ : IsNormalizedTwoCocycle h1 φ) (α β : Γ) (i j : ℤ) :
    coeffA φ α β i j =
      if α + β = 0 then (((α : ℂ) ^ 3 - (α : ℂ)) / 6) * diagA φ (intMem h1 2) 0 (i + j) else 0 :=
  by
  split_ifs with hab
  · rw [eq_neg_of_add_eq_zero_right hab, coeffA_def, ← diagA_def, diagA_eq_zero_sum h1]
    let a : Γ → ℂ := fun γ ↦ diagA φ γ 0 (i + j)
    have hrec : ∀ γ δ : Γ, ((γ : ℂ) - (δ : ℂ)) * a (γ + δ) -
        ((γ : ℂ) + 2 * (δ : ℂ)) * a γ + (2 * (γ : ℂ) + (δ : ℂ)) * a δ = 0 :=
      fun γ δ ↦ by simpa [a] using diagA_recurrence φ γ δ 0 0 (i + j)
    have hone_zero : a (intMem h1 1) = 0 := by
      change twoCocycleEval φ (virGen (intMem h1 1) 0) (virGen (-intMem h1 1) (i + j)) = 0
      rw [← intMem_neg]; exact hφ.vir_one (i + j)
    have h_plus : ∀ γ : Γ, ((γ : ℂ) - 1) * a (γ + intMem h1 1) - ((γ : ℂ) + 2) * a γ = 0 :=
      fun γ ↦ by
        have h := hrec γ (intMem h1 1)
        simp only [coe_intMem, Int.cast_one, hone_zero, mul_zero, add_zero] at h
        linear_combination h
    have h_minus : ((α : ℂ) - 2) * a α - ((α : ℂ) + 1) * a (α - intMem h1 1) = 0 := by
      have h := h_plus (α - intMem h1 1); rw [sub_add_cancel] at h
      simp only [AddSubgroup.coe_sub, coe_intMem, Int.cast_one] at h; linear_combination h
    have h_step2 : ((α : ℂ) - 3) * a (α + intMem h1 1) - ((α : ℂ) + 3) * a (α - intMem h1 1) +
        2 * (α : ℂ) * a (intMem h1 2) = 0 := by
      have h := hrec (α - intMem h1 1) (intMem h1 2)
      rw [show α - intMem h1 1 + intMem h1 2 = α + intMem h1 1 by
        rw [sub_eq_add_neg, add_assoc, ← intMem_neg, ← intMem_add,
          show (-1 : ℤ) + 2 = 1 by omega]] at h
      simp only [AddSubgroup.coe_sub, coe_intMem, Int.cast_one, Int.cast_ofNat] at h
      linear_combination h
    have hp := h_plus α
    change a α = (((α : ℂ) ^ 3 - (α : ℂ)) / 6) * a (intMem h1 2)
    linear_combination (((α : ℂ) - 3) * ((α : ℂ) + 1) * hp +
      ((α : ℂ) + 3) * ((α : ℂ) - 1) * h_minus - ((α : ℂ) - 1) * ((α : ℂ) + 1) * h_step2) / 12
  · have hj := twoCocycleEval_apply_lie φ (virGen α i) (virGen 0 0) (virGen β j)
    rw [lie_virGen_virGen, lie_virGen_virGen, lie_virGen_virGen] at hj
    simp only [zero_add, add_zero, ZeroMemClass.coe_zero, zero_sub, sub_zero, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hφ.vir_zero hab (i + j), mul_zero, ← coeffA_def] at hj
    have hsumC : (α : ℂ) + (β : ℂ) ≠ 0 := fun hc ↦ hab (Subtype.ext (by simpa using hc))
    exact (mul_eq_zero.mp (by linear_combination -hj :
      ((α : ℂ) + (β : ℂ)) * coeffA φ α β i j = 0)).resolve_left hsumC

private theorem diagB_recurrence {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) (α β : Γ) (i j k : ℤ) :
    ((α : ℂ) - (β : ℂ)) * diagB φ (α + β) (i + j) k -
        ((α : ℂ) + (β : ℂ)) * diagB φ α i (j + k) +
        ((α : ℂ) + (β : ℂ)) * diagB φ β j (i + k) = 0 := by
  have hj := twoCocycleEval_lie_jacobi φ (virGen α i) (virGen β j) (heisGen (-(α + β)) k)
  rw [lie_virGen_virGen, lie_virGen_heisGen, lie_heisGen_virGen,
    show β + -(α + β) = -α by abel, show -(α + β) + α = -β by abel, add_comm k i] at hj
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, AddSubgroup.coe_neg,
    AddSubgroup.coe_add] at hj
  rw [twoCocycleEval_skew φ (heisGen (-α) (j + k)) (virGen α i),
    twoCocycleEval_skew φ (heisGen (-β) (i + k)) (virGen β j)] at hj
  simp only [diagB_def]; linear_combination hj

/-- Loop-index swap symmetry $B_{\alpha,i,j+k} = B_{\alpha,j,i+k}$ for $\alpha \neq 0$. -/
theorem diagB_add_swap {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) {α : Γ} (hα : α ≠ 0)
    (i j k : ℤ) : diagB φ α i (j + k) = diagB φ α j (i + k) := by
  have hαC : (α : ℂ) ≠ 0 := fun hc ↦ hα (Subtype.ext hc)
  have hmul : (2 : ℂ) * (α : ℂ) * (diagB φ α j (i + k) - diagB φ α i (j + k)) = 0 := by
    linear_combination diagB_recurrence φ α α i j k
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hαC)) |>.symm

/-- Vanishing of the zero-weight mixed sector $B_{0,i,j} = 0$ when $1 \in \Gamma$. -/
theorem diagB_zero {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (φ : TwoCocycle Γ) (i j : ℤ) :
    diagB φ 0 i j = 0 := by
  have hj :=
    twoCocycleEval_apply_lie φ (virGen 0 i) (virGen (intMem h1 1) 0) (heisGen (intMem h1 (-1)) j)
  have hsum : intMem h1 1 + intMem h1 (-1) = 0 := by
    rw [← intMem_add, show (1 : ℤ) + (-1) = 0 by omega, intMem_zero]
  rw [lie_virGen_heisGen, lie_virGen_virGen, lie_virGen_heisGen, hsum, intMem_neg] at hj
  simp only [zero_add, add_zero, coe_intMem, ZeroMemClass.coe_zero, AddSubgroup.coe_neg,
    Int.cast_one, neg_neg, one_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at hj
  have hswap := diagB_add_swap φ (α := intMem h1 1) (by simp) i 0 j
  rw [zero_add] at hswap; simp only [diagB_def, neg_zero] at hswap ⊢
  linear_combination hj - hswap

/-- Loop-sum reduction $B_{\alpha,i,j} = B_{\alpha,0,i+j}$ for all $\alpha \in \Gamma$ when
$1 \in \Gamma$. -/
theorem diagB_eq_zero_sum {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (φ : TwoCocycle Γ) (α : Γ)
    (i j : ℤ) : diagB φ α i j = diagB φ α 0 (i + j) := by
  rcases eq_or_ne α 0 with rfl | hα <;>
    [rw [diagB_zero h1, diagB_zero h1]; simpa using diagB_add_swap φ hα i 0 j]

/-- Complete classification of the mixed Virasoro-Heisenberg cocycle coefficients
$B_{\alpha,\beta,i,j} = \delta_{\alpha+\beta,0}\frac{\alpha^2 - \alpha}{2} B_{2,0,i+j}$ for a
normalized $2$-cocycle $\phi$ when $1 \in \Gamma$. -/
theorem coeffB_eq {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (φ : TwoCocycle Γ)
    (hφ : IsNormalizedTwoCocycle h1 φ) (α β : Γ) (i j : ℤ) :
    coeffB φ α β i j =
      if α + β = 0 then (((α : ℂ) ^ 2 - (α : ℂ)) / 2) * diagB φ (intMem h1 2) 0 (i + j) else 0 :=
  by
  split_ifs with hab
  · rw [eq_neg_of_add_eq_zero_right hab, coeffB_def, ← diagB_def, diagB_eq_zero_sum h1]
    let b : Γ → ℂ := fun γ ↦ diagB φ γ 0 (i + j)
    have hrec : ∀ γ δ : Γ, ((γ : ℂ) - (δ : ℂ)) * b (γ + δ) -
        ((γ : ℂ) + (δ : ℂ)) * b γ + ((γ : ℂ) + (δ : ℂ)) * b δ = 0 :=
      fun γ δ ↦ by simpa [b] using diagB_recurrence φ γ δ 0 0 (i + j)
    have hone_zero : b (intMem h1 1) = 0 := by
      change twoCocycleEval φ (virGen (intMem h1 1) 0) (heisGen (-intMem h1 1) (i + j)) = 0
      rw [← intMem_neg]; exact hφ.heis_one (i + j)
    rcases eq_or_ne α (intMem h1 (-1)) with rfl | hα_ne
    · have h := hrec (intMem h1 2) (intMem h1 (-1))
      rw [show intMem h1 2 + intMem h1 (-1) = intMem h1 1 by rw [← intMem_add]; congr 1,
        hone_zero] at h
      simp only [coe_intMem, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at h
      change b (intMem h1 (-1)) =
        (((intMem h1 (-1) : ℂ) ^ 2 - (intMem h1 (-1) : ℂ)) / 2) * b (intMem h1 2)
      rw [show b (intMem h1 (-1)) = b (intMem h1 2) by linear_combination h,
        coe_intMem, Int.cast_neg, Int.cast_one]; ring
    · have hα1 : (α : ℂ) + 1 ≠ 0 := fun hc ↦ hα_ne <| Subtype.ext <| by
        rw [coe_intMem, Int.cast_neg, Int.cast_one]; linear_combination hc
      have h_plus : ∀ γ : Γ, ((γ : ℂ) - 1) * b (γ + intMem h1 1) - ((γ : ℂ) + 1) * b γ = 0 :=
        fun γ ↦ by
          have h := hrec γ (intMem h1 1)
          simp only [coe_intMem, Int.cast_one, hone_zero, mul_zero, add_zero] at h
          linear_combination h
      have h_minus : ((α : ℂ) - 2) * b α - (α : ℂ) * b (α - intMem h1 1) = 0 := by
        have h := h_plus (α - intMem h1 1); rw [sub_add_cancel] at h
        simp only [AddSubgroup.coe_sub, coe_intMem, Int.cast_one] at h; linear_combination h
      have h_step2 : ((α : ℂ) - 3) * b (α + intMem h1 1) - ((α : ℂ) + 1) * b (α - intMem h1 1) +
          ((α : ℂ) + 1) * b (intMem h1 2) = 0 := by
        have h := hrec (α - intMem h1 1) (intMem h1 2)
        rw [show α - intMem h1 1 + intMem h1 2 = α + intMem h1 1 by
          rw [sub_eq_add_neg, add_assoc, ← intMem_neg, ← intMem_add,
            show (-1 : ℤ) + 2 = 1 by omega]] at h
        simp only [AddSubgroup.coe_sub, coe_intMem, Int.cast_one, Int.cast_ofNat] at h
        linear_combination h
      have hp := h_plus α
      have hprod :
          ((α : ℂ) + 1) * (2 * b α - ((α : ℂ) ^ 2 - (α : ℂ)) * b (intMem h1 2)) = 0 := by
        linear_combination ((α : ℂ) - 3) * (α : ℂ) * hp +
          ((α : ℂ) + 1) * ((α : ℂ) - 1) * h_minus - (α : ℂ) * ((α : ℂ) - 1) * h_step2
      have hlin := (mul_eq_zero.mp hprod).resolve_left hα1
      change b α = (((α : ℂ) ^ 2 - (α : ℂ)) / 2) * b (intMem h1 2)
      linear_combination hlin / 2
  · have hj := twoCocycleEval_apply_lie φ (virGen α i) (virGen 0 0) (heisGen β j)
    rw [lie_virGen_heisGen, lie_virGen_virGen, lie_virGen_heisGen] at hj
    simp only [zero_add, add_zero, ZeroMemClass.coe_zero, sub_zero, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hφ.heis_zero hab (i + j), mul_zero, ← coeffB_def] at hj
    have hsumC : (α : ℂ) + (β : ℂ) ≠ 0 := fun hc ↦ hab (Subtype.ext (by simpa using hc))
    exact (mul_eq_zero.mp (by linear_combination -hj :
      ((α : ℂ) + (β : ℂ)) * coeffB φ α β i j = 0)).resolve_left hsumC

private theorem diagC_recurrence {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) (α β : Γ) (i j k : ℤ) :
    (α : ℂ) * diagC φ (α + β) (i + j) k = ((α : ℂ) + (β : ℂ)) * diagC φ α j (i + k) := by
  have hj := twoCocycleEval_lie_jacobi φ (virGen β i) (heisGen α j) (heisGen (-(α + β)) k)
  rw [lie_virGen_heisGen, lie_heisGen_heisGen, lie_heisGen_virGen, add_comm β α,
    show -(α + β) + β = -α by abel, add_comm k i] at hj
  simp only [map_zero, LinearMap.zero_apply, add_zero, map_smul, LinearMap.smul_apply, smul_eq_mul,
    AddSubgroup.coe_neg, AddSubgroup.coe_add] at hj
  rw [twoCocycleEval_skew φ (heisGen (-α) (i + k)) (heisGen α j)] at hj
  simp only [diagC_def]; linear_combination -hj

/-- Loop-index swap symmetry $C_{\alpha,i,j+k} = C_{\alpha,j,i+k}$ for $\alpha \neq 0$. -/
theorem diagC_add_swap {Γ : AddSubgroup ℂ} (φ : TwoCocycle Γ) {α : Γ} (hα : α ≠ 0)
    (i j k : ℤ) : diagC φ α i (j + k) = diagC φ α j (i + k) := by
  have hαC : (α : ℂ) ≠ 0 := fun hc ↦ hα (Subtype.ext hc)
  have h0 : ∀ p q : ℤ, diagC φ α (p + q) k = diagC φ α q (p + k) := fun p q ↦ by
    have hr := diagC_recurrence φ α 0 p q k
    simp only [add_zero, ZeroMemClass.coe_zero] at hr; exact mul_left_cancel₀ hαC hr
  rw [← h0 j i, add_comm j i, h0 i j]

/-- Vanishing of the zero-weight Heisenberg sector $C_{0,i,j} = 0$ when $1 \in \Gamma$. -/
theorem diagC_zero {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (φ : TwoCocycle Γ) (i j : ℤ) :
    diagC φ 0 i j = 0 := by
  have hj :=
    twoCocycleEval_apply_lie φ (heisGen 0 i) (virGen (intMem h1 1) 0) (heisGen (intMem h1 (-1)) j)
  have hsum : intMem h1 1 + intMem h1 (-1) = 0 := by
    rw [← intMem_add, show (1 : ℤ) + (-1) = 0 by omega, intMem_zero]
  rw [lie_virGen_heisGen, lie_heisGen_virGen, lie_heisGen_heisGen, hsum, zero_add] at hj
  simp only [coe_intMem, ZeroMemClass.coe_zero, Int.cast_neg, Int.cast_one, neg_neg, one_smul,
    zero_smul, map_zero, LinearMap.zero_apply, add_zero] at hj
  simpa [diagC_def] using hj

/-- Loop-sum reduction $C_{\alpha,i,j} = C_{\alpha,0,i+j}$ for all $\alpha \in \Gamma$ when
$1 \in \Gamma$. -/
theorem diagC_eq_zero_sum {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (φ : TwoCocycle Γ) (α : Γ)
    (i j : ℤ) : diagC φ α i j = diagC φ α 0 (i + j) := by
  rcases eq_or_ne α 0 with rfl | hα <;>
    [rw [diagC_zero h1, diagC_zero h1]; simpa using diagC_add_swap φ hα i 0 j]

/-- Complete classification of the Heisenberg cocycle coefficients
$C_{\alpha,\beta,i,j} = \delta_{\alpha+\beta,0}\alpha C_{1,0,i+j}$ for any $2$-cocycle $\phi$ when
$1 \in \Gamma$. -/
theorem coeffC_eq {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (φ : TwoCocycle Γ) (α β : Γ)
    (i j : ℤ) :
    coeffC φ α β i j =
      if α + β = 0 then (α : ℂ) * diagC φ (intMem h1 1) 0 (i + j) else 0 := by
  split_ifs with hab
  · rw [eq_neg_of_add_eq_zero_right hab, coeffC_def, ← diagC_def, diagC_eq_zero_sum h1]
    have hr := diagC_recurrence φ (intMem h1 1) (α - intMem h1 1) 0 0 (i + j)
    rw [add_sub_cancel] at hr
    simp only [coe_intMem, Int.cast_one, AddSubgroup.coe_sub, one_mul, zero_add] at hr
    linear_combination hr
  · have hj := twoCocycleEval_apply_lie φ (heisGen α i) (virGen 0 0) (heisGen β j)
    rw [lie_virGen_heisGen, lie_heisGen_virGen, lie_heisGen_heisGen] at hj
    simp only [zero_add, add_zero, map_zero, map_smul, LinearMap.smul_apply, smul_eq_mul,
      ← coeffC_def] at hj
    have hsumC : (α : ℂ) + (β : ℂ) ≠ 0 := fun hc ↦ hab (Subtype.ext (by simpa using hc))
    exact (mul_eq_zero.mp (by linear_combination -hj :
      ((α : ℂ) + (β : ℂ)) * coeffC φ α β i j = 0)).resolve_left hsumC

end SectorReduction

/-! ### 4. Basis Cocycles, Direct-Product Synthesis, and Classification of `H²(L(Γ), ℂ)` -/

noncomputable section MainClassification

private def basisPairIndex {Γ : AddSubgroup ℂ} : BasisTag Γ → BasisTag Γ → ℤ × Fin 3
  | .vir _ i, .vir _ j => (i + j, 0)
  | .vir _ i, .heis _ j => (i + j, 1)
  | .heis _ i, .vir _ j => (i + j, 1)
  | .heis _ i, .heis _ j => (i + j, 2)

private def basisPairWeight {Γ : AddSubgroup ℂ} : BasisTag Γ → BasisTag Γ → ℂ
  | .vir α _, .vir β _ => if α + β = 0 then ((α : ℂ) ^ 3 - (α : ℂ)) / 12 else 0
  | .vir α _, .heis β _ => if α + β = 0 then (α : ℂ) ^ 2 - (α : ℂ) else 0
  | .heis α _, .vir β _ => if α + β = 0 then -((β : ℂ) ^ 2 - (β : ℂ)) else 0
  | .heis α _, .heis β _ => if α + β = 0 then (α : ℂ) else 0

private def cocycleSynthesisOnBasis {Γ : AddSubgroup ℂ} (c : ℤ × Fin 3 → ℂ)
    (s t : BasisTag Γ) : ℂ :=
  c (basisPairIndex s t) * basisPairWeight s t

private theorem cocycleSynthesisOnBasis_skew {Γ : AddSubgroup ℂ} (c : ℤ × Fin 3 → ℂ)
    (s t : BasisTag Γ) : cocycleSynthesisOnBasis c s t = -cocycleSynthesisOnBasis c t s := by
  have hidx : basisPairIndex t s = basisPairIndex s t := by
    cases s <;> cases t <;> simp [basisPairIndex, add_comm]
  have hw : basisPairWeight s t = -basisPairWeight t s := by
    cases s with
    | vir α i =>
      cases t with
      | vir β j =>
        simp only [basisPairWeight, add_comm β α]; split_ifs with hab
        · have hc : (α : ℂ) + (β : ℂ) = 0 := by simpa using congr_arg Subtype.val hab
          rw [show (β : ℂ) = -(α : ℂ) by linear_combination hc]; ring
        · ring
      | heis β j => simp only [basisPairWeight, add_comm β α]; split_ifs <;> ring
    | heis α i =>
      cases t with
      | vir β j => simp only [basisPairWeight, add_comm β α]; split_ifs <;> ring
      | heis β j =>
        simp only [basisPairWeight, add_comm β α]; split_ifs with hab
        · have hc : (α : ℂ) + (β : ℂ) = 0 := by simpa using congr_arg Subtype.val hab
          rw [show (β : ℂ) = -(α : ℂ) by linear_combination hc]; ring
        · ring
  simp only [cocycleSynthesisOnBasis, hidx, hw]; ring

private theorem cocycleSynthesisOnBasis_jacobi {Γ : AddSubgroup ℂ} (c : ℤ × Fin 3 → ℂ)
    (r s t : BasisTag Γ) :
    mkBilin (cocycleSynthesisOnBasis c) (basisGen r) ⁅basisGen s, basisGen t⁆ +
      mkBilin (cocycleSynthesisOnBasis c) (basisGen s) ⁅basisGen t, basisGen r⁆ +
      mkBilin (cocycleSynthesisOnBasis c) (basisGen t) ⁅basisGen r, basisGen s⁆ = 0 := by
  let J := fun u v w : BasisTag Γ ↦
    mkBilin (cocycleSynthesisOnBasis c) (basisGen u) ⁅basisGen v, basisGen w⁆ +
      mkBilin (cocycleSynthesisOnBasis c) (basisGen v) ⁅basisGen w, basisGen u⁆ +
      mkBilin (cocycleSynthesisOnBasis c) (basisGen w) ⁅basisGen u, basisGen v⁆
  have hcyc : ∀ u v w, J u v w = 0 → J v w u = 0 := fun u v w h ↦ by
    dsimp only [J] at h ⊢; linear_combination h
  have hΓ : ∀ α β γ : Γ,
      (β + (γ + α) = 0 ↔ α + (β + γ) = 0) ∧ (γ + (α + β) = 0 ↔ α + (β + γ) = 0) :=
    fun α β γ ↦ ⟨by rw [show β + (γ + α) = α + (β + γ) by abel],
      by rw [show γ + (α + β) = α + (β + γ) by abel]⟩
  have hZ : ∀ i j k : ℤ, j + (k + i) = i + (j + k) ∧ k + (i + j) = i + (j + k) :=
    fun _ _ _ ↦ ⟨by omega, by omega⟩
  have hVVH : ∀ (α β γ : Γ) (i j k : ℤ), J (.vir α i) (.vir β j) (.heis γ k) = 0 := by
    intro α β γ i j k; dsimp only [J]
    simp only [basisGen_vir, basisGen_heis, lie_virGen_heisGen, lie_heisGen_virGen,
      lie_virGen_virGen, map_smul, mkBilin_virGen_heisGen, mkBilin_heisGen_virGen,
      cocycleSynthesisOnBasis, basisPairIndex, basisPairWeight, smul_eq_mul, (hΓ α β γ).1,
      (hΓ α β γ).2, (hZ i j k).1, (hZ i j k).2, AddSubgroup.coe_add]
    split_ifs with habc
    · have hc : (α : ℂ) + ((β : ℂ) + (γ : ℂ)) = 0 := by simpa using congr_arg Subtype.val habc
      rw [show (γ : ℂ) = -((α : ℂ) + (β : ℂ)) by linear_combination hc]; ring
    · ring
  have hVHH : ∀ (α β γ : Γ) (i j k : ℤ), J (.vir α i) (.heis β j) (.heis γ k) = 0 := by
    intro α β γ i j k; dsimp only [J]
    simp only [basisGen_vir, basisGen_heis, lie_heisGen_heisGen, lie_heisGen_virGen,
      lie_virGen_heisGen, map_zero, map_smul, mkBilin_heisGen_heisGen, cocycleSynthesisOnBasis,
      basisPairIndex, basisPairWeight, smul_eq_mul, (hΓ α β γ).1, (hΓ α β γ).2, (hZ i j k).1,
      (hZ i j k).2]
    split_ifs <;> ring
  change J r s t = 0
  cases r with
  | vir α i =>
    cases s with
    | vir β j =>
      cases t with
      | vir γ k =>
        dsimp only [J]
        simp only [basisGen_vir, lie_virGen_virGen, map_smul, mkBilin_virGen_virGen,
          cocycleSynthesisOnBasis, basisPairIndex, basisPairWeight, smul_eq_mul, (hΓ α β γ).1,
          (hΓ α β γ).2, (hZ i j k).1, (hZ i j k).2]
        split_ifs with habc
        · have hc : (α : ℂ) + ((β : ℂ) + (γ : ℂ)) = 0 := by simpa using congr_arg Subtype.val habc
          rw [show (γ : ℂ) = -((α : ℂ) + (β : ℂ)) by linear_combination hc]; ring
        · ring
      | heis γ k => exact hVVH α β γ i j k
    | heis β j =>
      cases t with
      | vir γ k => exact hcyc _ _ _ (hVVH γ α β k i j)
      | heis γ k => exact hVHH α β γ i j k
  | heis α i =>
    cases s with
    | vir β j =>
      cases t with
      | vir γ k => exact hcyc _ _ _ (hcyc _ _ _ (hVVH β γ α j k i))
      | heis γ k => exact hcyc _ _ _ (hcyc _ _ _ (hVHH β γ α j k i))
    | heis β j =>
      cases t with
      | vir γ k => exact hcyc _ _ _ (hVHH γ α β k i j)
      | heis γ k => simp [J, lie_heisGen_heisGen]

/-- Direct-product synthesis $\mathbb{C}$-linear map sending a family of scalars
$c : \mathbb{Z} \times \mathrm{Fin}\,3 \to \mathbb{C}$ to the corresponding $2$-cocycle on
$\mathcal{L}(\Gamma)$. -/
def prodToTwoCocycle (Γ : AddSubgroup ℂ) : (ℤ × Fin 3 → ℂ) →ₗ[ℂ] TwoCocycle Γ where
  toFun c := mkTwoCocycleOfBasis (cocycleSynthesisOnBasis c)
    (cocycleSynthesisOnBasis_skew c) (cocycleSynthesisOnBasis_jacobi c)
  map_add' _ _ := twoCocycle_ext <| bilin_ext_basisGen fun _ _ ↦ by
    simp [cocycleSynthesisOnBasis, add_mul]
  map_smul' _ _ := twoCocycle_ext <| bilin_ext_basisGen fun _ _ ↦ by
    simp [cocycleSynthesisOnBasis, mul_assoc]

private theorem twoCocycleEval_prodToTwoCocycle_basisGen (Γ : AddSubgroup ℂ) (c : ℤ × Fin 3 → ℂ)
    (s t : BasisTag Γ) :
    twoCocycleEval (prodToTwoCocycle Γ c) (basisGen s) (basisGen t) =
      c (basisPairIndex s t) * basisPairWeight s t := by
  simp [prodToTwoCocycle, cocycleSynthesisOnBasis]

@[simp, grind =]
theorem twoCocycleEval_prodToTwoCocycle_vir_vir (Γ : AddSubgroup ℂ) (c : ℤ × Fin 3 → ℂ)
    (α β : Γ) (i j : ℤ) :
    twoCocycleEval (prodToTwoCocycle Γ c) (virGen α i) (virGen β j) =
      if α + β = 0 then c (i + j, 0) * (((α : ℂ) ^ 3 - (α : ℂ)) / 12) else 0 := by
  rw [← basisGen_vir, ← basisGen_vir, twoCocycleEval_prodToTwoCocycle_basisGen]
  simp only [basisPairIndex, basisPairWeight]; split_ifs <;> ring

@[simp, grind =]
theorem twoCocycleEval_prodToTwoCocycle_vir_heis (Γ : AddSubgroup ℂ) (c : ℤ × Fin 3 → ℂ)
    (α β : Γ) (i j : ℤ) :
    twoCocycleEval (prodToTwoCocycle Γ c) (virGen α i) (heisGen β j) =
      if α + β = 0 then c (i + j, 1) * ((α : ℂ) ^ 2 - (α : ℂ)) else 0 := by
  rw [← basisGen_vir, ← basisGen_heis, twoCocycleEval_prodToTwoCocycle_basisGen]
  simp only [basisPairIndex, basisPairWeight]; split_ifs <;> ring

@[simp, grind =]
theorem twoCocycleEval_prodToTwoCocycle_heis_vir (Γ : AddSubgroup ℂ) (c : ℤ × Fin 3 → ℂ)
    (α β : Γ) (i j : ℤ) :
    twoCocycleEval (prodToTwoCocycle Γ c) (heisGen α i) (virGen β j) =
      if α + β = 0 then -(c (i + j, 1) * ((β : ℂ) ^ 2 - (β : ℂ))) else 0 := by
  rw [← basisGen_heis, ← basisGen_vir, twoCocycleEval_prodToTwoCocycle_basisGen]
  simp only [basisPairIndex, basisPairWeight]; split_ifs <;> ring

@[simp, grind =]
theorem twoCocycleEval_prodToTwoCocycle_heis_heis (Γ : AddSubgroup ℂ) (c : ℤ × Fin 3 → ℂ)
    (α β : Γ) (i j : ℤ) :
    twoCocycleEval (prodToTwoCocycle Γ c) (heisGen α i) (heisGen β j) =
      if α + β = 0 then c (i + j, 2) * (α : ℂ) else 0 := by
  rw [← basisGen_heis, ← basisGen_heis, twoCocycleEval_prodToTwoCocycle_basisGen]
  simp only [basisPairIndex, basisPairWeight]; split_ifs <;> ring

/-- Every synthesized $2$-cocycle `prodToTwoCocycle Γ c` is normalized when $1 \in \Gamma$. -/
theorem isNormalizedTwoCocycle_prodToTwoCocycle {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    (c : ℤ × Fin 3 → ℂ) : IsNormalizedTwoCocycle h1 (prodToTwoCocycle Γ c) := by
  refine ⟨fun α i hα ↦ by simp [hα], fun i ↦ ?_, fun α i hα ↦ by simp [hα], fun i ↦ ?_⟩
  · simp only [twoCocycleEval_prodToTwoCocycle_vir_vir, coe_intMem, Int.cast_one]
    split_ifs <;> ring
  · simp only [twoCocycleEval_prodToTwoCocycle_vir_heis, coe_intMem, Int.cast_one]
    split_ifs <;> ring

/-- Virasoro basis $2$-cocycle $\phi_{k,1}$. -/
def virTwoCocycle (Γ : AddSubgroup ℂ) (k : ℤ) : TwoCocycle Γ :=
  prodToTwoCocycle Γ (Pi.single (k, 0) 1)
/-- Definitional unfolding of `virTwoCocycle`. -/
theorem virTwoCocycle_def (Γ : AddSubgroup ℂ) (k : ℤ) :
    virTwoCocycle Γ k = prodToTwoCocycle Γ (Pi.single (k, 0) 1) := by rfl

@[simp, grind =]
theorem twoCocycleEval_virTwoCocycle_vir_vir (Γ : AddSubgroup ℂ) (k : ℤ) (α β : Γ) (i j : ℤ) :
    twoCocycleEval (virTwoCocycle Γ k) (virGen α i) (virGen β j) =
      if α + β = 0 ∧ i + j = k then ((α : ℂ) ^ 3 - (α : ℂ)) / 12 else 0 := by
  rw [virTwoCocycle_def, twoCocycleEval_prodToTwoCocycle_vir_vir]
  by_cases hik : i + j = k
  · subst hik; simp
  · rw [Pi.single_eq_of_ne fun h ↦ hik (Prod.mk.inj h).1]; simp [hik]

@[simp, grind =]
theorem twoCocycleEval_virTwoCocycle_vir_heis (Γ : AddSubgroup ℂ) (k : ℤ) (α β : Γ) (i j : ℤ) :
    twoCocycleEval (virTwoCocycle Γ k) (virGen α i) (heisGen β j) = 0 := by
  simp [virTwoCocycle_def]

@[simp, grind =]
theorem twoCocycleEval_virTwoCocycle_heis_vir (Γ : AddSubgroup ℂ) (k : ℤ) (α β : Γ) (i j : ℤ) :
    twoCocycleEval (virTwoCocycle Γ k) (heisGen α i) (virGen β j) = 0 := by
  simp [virTwoCocycle_def]

@[simp, grind =]
theorem twoCocycleEval_virTwoCocycle_heis_heis (Γ : AddSubgroup ℂ) (k : ℤ) (α β : Γ) (i j : ℤ) :
    twoCocycleEval (virTwoCocycle Γ k) (heisGen α i) (heisGen β j) = 0 := by
  simp [virTwoCocycle_def]

/-- Mixed Virasoro-Heisenberg basis $2$-cocycle $\phi_{k,2}$. -/
def mixedTwoCocycle (Γ : AddSubgroup ℂ) (k : ℤ) : TwoCocycle Γ :=
  prodToTwoCocycle Γ (Pi.single (k, 1) 1)
/-- Definitional unfolding of `mixedTwoCocycle`. -/
theorem mixedTwoCocycle_def (Γ : AddSubgroup ℂ) (k : ℤ) :
    mixedTwoCocycle Γ k = prodToTwoCocycle Γ (Pi.single (k, 1) 1) := by rfl

@[simp, grind =]
theorem twoCocycleEval_mixedTwoCocycle_vir_vir (Γ : AddSubgroup ℂ) (k : ℤ) (α β : Γ) (i j : ℤ) :
    twoCocycleEval (mixedTwoCocycle Γ k) (virGen α i) (virGen β j) = 0 := by
  simp [mixedTwoCocycle_def]

@[simp, grind =]
theorem twoCocycleEval_mixedTwoCocycle_vir_heis (Γ : AddSubgroup ℂ) (k : ℤ) (α β : Γ) (i j : ℤ) :
    twoCocycleEval (mixedTwoCocycle Γ k) (virGen α i) (heisGen β j) =
      if α + β = 0 ∧ i + j = k then (α : ℂ) ^ 2 - (α : ℂ) else 0 := by
  rw [mixedTwoCocycle_def, twoCocycleEval_prodToTwoCocycle_vir_heis]
  by_cases hik : i + j = k
  · subst hik; simp
  · rw [Pi.single_eq_of_ne fun h ↦ hik (Prod.mk.inj h).1]; simp [hik]

@[simp, grind =]
theorem twoCocycleEval_mixedTwoCocycle_heis_vir (Γ : AddSubgroup ℂ) (k : ℤ) (α β : Γ) (i j : ℤ) :
    twoCocycleEval (mixedTwoCocycle Γ k) (heisGen α i) (virGen β j) =
      if α + β = 0 ∧ i + j = k then -((β : ℂ) ^ 2 - (β : ℂ)) else 0 := by
  rw [mixedTwoCocycle_def, twoCocycleEval_prodToTwoCocycle_heis_vir]
  by_cases hik : i + j = k
  · subst hik; simp
  · rw [Pi.single_eq_of_ne fun h ↦ hik (Prod.mk.inj h).1]; simp [hik]

@[simp, grind =]
theorem twoCocycleEval_mixedTwoCocycle_heis_heis (Γ : AddSubgroup ℂ) (k : ℤ) (α β : Γ) (i j : ℤ) :
    twoCocycleEval (mixedTwoCocycle Γ k) (heisGen α i) (heisGen β j) = 0 := by
  simp [mixedTwoCocycle_def]

/-- Heisenberg basis $2$-cocycle $\phi_{k,3}$. -/
def heisTwoCocycle (Γ : AddSubgroup ℂ) (k : ℤ) : TwoCocycle Γ :=
  prodToTwoCocycle Γ (Pi.single (k, 2) 1)
/-- Definitional unfolding of `heisTwoCocycle`. -/
theorem heisTwoCocycle_def (Γ : AddSubgroup ℂ) (k : ℤ) :
    heisTwoCocycle Γ k = prodToTwoCocycle Γ (Pi.single (k, 2) 1) := by rfl

@[simp, grind =]
theorem twoCocycleEval_heisTwoCocycle_vir_vir (Γ : AddSubgroup ℂ) (k : ℤ) (α β : Γ) (i j : ℤ) :
    twoCocycleEval (heisTwoCocycle Γ k) (virGen α i) (virGen β j) = 0 := by
  simp [heisTwoCocycle_def]

@[simp, grind =]
theorem twoCocycleEval_heisTwoCocycle_vir_heis (Γ : AddSubgroup ℂ) (k : ℤ) (α β : Γ) (i j : ℤ) :
    twoCocycleEval (heisTwoCocycle Γ k) (virGen α i) (heisGen β j) = 0 := by
  simp [heisTwoCocycle_def]

@[simp, grind =]
theorem twoCocycleEval_heisTwoCocycle_heis_vir (Γ : AddSubgroup ℂ) (k : ℤ) (α β : Γ) (i j : ℤ) :
    twoCocycleEval (heisTwoCocycle Γ k) (heisGen α i) (virGen β j) = 0 := by
  simp [heisTwoCocycle_def]

@[simp, grind =]
theorem twoCocycleEval_heisTwoCocycle_heis_heis (Γ : AddSubgroup ℂ) (k : ℤ) (α β : Γ) (i j : ℤ) :
    twoCocycleEval (heisTwoCocycle Γ k) (heisGen α i) (heisGen β j) =
      if α + β = 0 ∧ i + j = k then (α : ℂ) else 0 := by
  rw [heisTwoCocycle_def, twoCocycleEval_prodToTwoCocycle_heis_heis]
  by_cases hik : i + j = k
  · subst hik; simp
  · rw [Pi.single_eq_of_ne fun h ↦ hik (Prod.mk.inj h).1]; simp [hik]

/-- Indexed family of basis $2$-cocycles $\phi_{k,x}$ for $(k, x) \in \mathbb{Z} \times
\mathrm{Fin}\,3$. -/
def basisTwoCocycle (Γ : AddSubgroup ℂ) : ℤ × Fin 3 → TwoCocycle Γ
  | (k, ⟨0, _⟩) => virTwoCocycle Γ k
  | (k, ⟨1, _⟩) => mixedTwoCocycle Γ k
  | (k, ⟨2, _⟩) => heisTwoCocycle Γ k

@[simp, grind =]
theorem basisTwoCocycle_zero (Γ : AddSubgroup ℂ) (k : ℤ) :
    basisTwoCocycle Γ (k, 0) = virTwoCocycle Γ k := by rfl
@[simp, grind =]
theorem basisTwoCocycle_one (Γ : AddSubgroup ℂ) (k : ℤ) :
    basisTwoCocycle Γ (k, 1) = mixedTwoCocycle Γ k := by rfl
@[simp, grind =]
theorem basisTwoCocycle_two (Γ : AddSubgroup ℂ) (k : ℤ) :
    basisTwoCocycle Γ (k, 2) = heisTwoCocycle Γ k := by rfl

/-- Identification of `basisTwoCocycle Γ p` with `prodToTwoCocycle Γ (Pi.single p 1)`. -/
theorem basisTwoCocycle_eq_prodToTwoCocycle_single (Γ : AddSubgroup ℂ) (p : ℤ × Fin 3) :
    basisTwoCocycle Γ p = prodToTwoCocycle Γ (Pi.single p 1) := by
  rcases p with ⟨k, ⟨_ | _ | _ | _, hn⟩⟩ <;> try rfl
  omega

/-- Cohomology class $\overline{\phi}_{k,x} \in H^2(\mathcal{L}(\Gamma), \mathbb{C})$ of
`basisTwoCocycle Γ p`. -/
def basisCohomologyClass (Γ : AddSubgroup ℂ) (p : ℤ × Fin 3) : SecondCohomology Γ :=
  LieModule.Cohomology.secondCohomologyMk ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ)
    (basisTwoCocycle Γ p)

/-- Definitional unfolding of `basisCohomologyClass`. -/
theorem basisCohomologyClass_def (Γ : AddSubgroup ℂ) (p : ℤ × Fin 3) :
    basisCohomologyClass Γ p =
      LieModule.Cohomology.secondCohomologyMk ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ)
        (basisTwoCocycle Γ p) := by rfl

private theorem linearMap_eq_finsum_of_basisGen {Γ : AddSubgroup ℂ} (c : ℤ × Fin 3 → ℂ)
    (F : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ)
    (G : ℤ × Fin 3 → GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ)
    (hbase : ∀ t : BasisTag Γ,
      Function.HasFiniteSupport (fun p ↦ G p (basisGen t)) ∧
        F (basisGen t) = ∑ᶠ p : ℤ × Fin 3, c p * G p (basisGen t))
    (z : GenLoopHeisenbergVirasoro Γ) :
    Function.HasFiniteSupport (fun p ↦ G p z) ∧ F z = ∑ᶠ p : ℤ × Fin 3, c p * G p z := by
  have hz : z ∈ Submodule.span ℂ (Set.range (basisGen (Γ := Γ))) := by
    have h := (canonicalBasis Γ).span_eq ▸ Submodule.mem_top (x := z)
    rwa [show Set.range (canonicalBasis Γ) = Set.range (basisGen (Γ := Γ)) from
      Set.ext fun _ ↦ exists_congr fun t ↦ by rw [canonicalBasis_eq_basisGen]] at h
  induction hz using Submodule.span_induction with
  | mem _ hu => rcases hu with ⟨t, rfl⟩; exact hbase t
  | zero =>
    simp only [map_zero, mul_zero, finsum_zero, and_true]
    exact Set.finite_empty.subset fun p hp ↦ hp rfl
  | add u v _ _ ihu ihv =>
    refine ⟨(ihu.1.union ihv.1).subset fun p hp ↦ ?_, ?_⟩
    · simp only [Function.mem_support, map_add] at hp; by_contra hnot
      simp only [Set.mem_union, Function.mem_support, not_or, Classical.not_not] at hnot
      exact hp (by rw [hnot.1, hnot.2, add_zero])
    · have hfu : Function.HasFiniteSupport (fun p ↦ c p * G p u) :=
        ihu.1.subset fun p hp h0 ↦ hp (by simp [h0])
      have hfv : Function.HasFiniteSupport (fun p ↦ c p * G p v) :=
        ihv.1.subset fun p hp h0 ↦ hp (by simp [h0])
      simp only [map_add, mul_add]; rw [finsum_add_distrib hfu hfv, ihu.2, ihv.2]
  | smul r u _ ihu =>
    refine ⟨ihu.1.subset fun p hp h0 ↦ hp (by simp [h0]), ?_⟩
    simp only [map_smul, smul_eq_mul]
    have hcomm : ∀ p, c p * (r * G p u) = r • (c p * G p u) := fun _ ↦ by
      simp only [smul_eq_mul]; ring
    simp_rw [hcomm, ← smul_finsum, smul_eq_mul, ihu.2]

private theorem basisTwoCocycle_basisGen_step {Γ : AddSubgroup ℂ} (c : ℤ × Fin 3 → ℂ)
    (s t : BasisTag Γ) :
    Function.HasFiniteSupport (fun p : ℤ × Fin 3 ↦
      twoCocycleEval (basisTwoCocycle Γ p) (basisGen s) (basisGen t)) ∧
      twoCocycleEval (prodToTwoCocycle Γ c) (basisGen s) (basisGen t) =
        ∑ᶠ p : ℤ × Fin 3, c p * twoCocycleEval (basisTwoCocycle Γ p) (basisGen s) (basisGen t) :=
  by
  let p₀ := basisPairIndex s t
  have hvan : ∀ p, p ≠ p₀ → twoCocycleEval (basisTwoCocycle Γ p) (basisGen s) (basisGen t) = 0 :=
    fun p hp ↦ by
      rw [basisTwoCocycle_eq_prodToTwoCocycle_single, twoCocycleEval_prodToTwoCocycle_basisGen,
        Pi.single_eq_of_ne hp.symm, zero_mul]
  refine ⟨(Set.finite_singleton p₀).subset fun p hp ↦ ?_, ?_⟩
  · by_contra hne; exact hp (hvan p hne)
  · rw [finsum_eq_single _ p₀ fun p hp ↦ by simp [hvan p hp],
      basisTwoCocycle_eq_prodToTwoCocycle_single, twoCocycleEval_prodToTwoCocycle_basisGen,
      twoCocycleEval_prodToTwoCocycle_basisGen, Pi.single_eq_same, one_mul]

private theorem basisTwoCocycle_finsum_aux (Γ : AddSubgroup ℂ) (c : ℤ × Fin 3 → ℂ)
    (x y : GenLoopHeisenbergVirasoro Γ) :
    Function.HasFiniteSupport (fun p : ℤ × Fin 3 ↦ twoCocycleEval (basisTwoCocycle Γ p) x y) ∧
      twoCocycleEval (prodToTwoCocycle Γ c) x y =
        ∑ᶠ p : ℤ × Fin 3, c p * twoCocycleEval (basisTwoCocycle Γ p) x y :=
  linearMap_eq_finsum_of_basisGen c (twoCocycleEval (prodToTwoCocycle Γ c) x)
    (fun p ↦ twoCocycleEval (basisTwoCocycle Γ p) x)
    (fun t ↦ linearMap_eq_finsum_of_basisGen c
      ((twoCocycleEval (prodToTwoCocycle Γ c)).flip (basisGen t))
      (fun p ↦ (twoCocycleEval (basisTwoCocycle Γ p)).flip (basisGen t))
      (fun s ↦ basisTwoCocycle_basisGen_step c s t) x) y

/-- Pointwise local finiteness of the basis $2$-cocycle family: for every $x, y \in
\mathcal{L}(\Gamma)$, only finitely many $p \in \mathbb{Z} \times \mathrm{Fin}\,3$ satisfy
$\phi_p(x, y) \neq 0$. -/
theorem hasFiniteSupport_basisTwoCocycle_apply (Γ : AddSubgroup ℂ)
    (x y : GenLoopHeisenbergVirasoro Γ) :
    Function.HasFiniteSupport (fun p : ℤ × Fin 3 ↦ (basisTwoCocycle Γ p : TwoCochain Γ) x y) :=
  (basisTwoCocycle_finsum_aux Γ 0 x y).1.subset fun p hp h0 ↦ hp <| by
    change (basisTwoCocycle Γ p : TwoCochain Γ) x y = 0
    have h0' : twoCocycleEval (basisTwoCocycle Γ p) x y = 0 := h0
    rw [coe_twoCocycle_apply_eq, h0', map_zero]

/-- Pointwise locally-finite sum identity in $\mathbb{C}$ for `prodToTwoCocycle Γ c`. -/
theorem twoCocycleEval_prodToTwoCocycle_eq_finsum (Γ : AddSubgroup ℂ) (c : ℤ × Fin 3 → ℂ)
    (x y : GenLoopHeisenbergVirasoro Γ) :
    twoCocycleEval (prodToTwoCocycle Γ c) x y =
      ∑ᶠ p : ℤ × Fin 3, c p * twoCocycleEval (basisTwoCocycle Γ p) x y :=
  (basisTwoCocycle_finsum_aux Γ c x y).2

/-- Pointwise locally-finite sum identity: `prodToTwoCocycle Γ c` evaluates at $(x, y)$ as
$\sum_{p \in \mathbb{Z} \times \mathrm{Fin}\,3} c_p \cdot \phi_p(x, y)$. -/
theorem prodToTwoCocycle_apply_eq_finsum (Γ : AddSubgroup ℂ) (c : ℤ × Fin 3 → ℂ)
    (x y : GenLoopHeisenbergVirasoro Γ) :
    (prodToTwoCocycle Γ c : TwoCochain Γ) x y =
      ∑ᶠ p : ℤ × Fin 3, c p • (basisTwoCocycle Γ p : TwoCochain Γ) x y := by
  rw [coe_twoCocycle_apply_eq, twoCocycleEval_prodToTwoCocycle_eq_finsum,
    AddEquivClass.map_finsum]
  exact finsum_congr fun p ↦ by rw [coe_twoCocycle_apply_eq, ← map_smul, smul_eq_mul]

/-- Coordinate extraction $\mathbb{C}$-linear map sending any $2$-cocycle $\psi$ on
$\mathcal{L}(\Gamma)$ (with $1 \in \Gamma$) to its direct-product coordinates in
$\mathbb{Z} \times \mathrm{Fin}\,3 \to \mathbb{C}$ via `normalizedCocycle h1 ψ`. -/
def cocycleCoordMap (Γ : AddSubgroup ℂ) (h1 : (1 : ℂ) ∈ Γ) :
    TwoCocycle Γ →ₗ[ℂ] (ℤ × Fin 3 → ℂ) where
  toFun ψ p := match p.2 with
    | ⟨0, _⟩ => 2 * diagA (normalizedCocycle h1 ψ) (intMem h1 2) 0 p.1
    | ⟨1, _⟩ => (1 / 2 : ℂ) * diagB (normalizedCocycle h1 ψ) (intMem h1 2) 0 p.1
    | ⟨2, _⟩ => diagC (normalizedCocycle h1 ψ) (intMem h1 1) 0 p.1
  map_add' _ _ := by
    ext ⟨_, ⟨_ | _ | _ | _, hn⟩⟩
    · simp only [Pi.add_apply, diagA_def, map_add, LinearMap.add_apply]; ring
    · simp only [Pi.add_apply, diagB_def, map_add, LinearMap.add_apply]; ring
    · simp only [Pi.add_apply, diagC_def, map_add, LinearMap.add_apply]
    · omega
  map_smul' _ _ := by
    ext ⟨_, ⟨_ | _ | _ | _, hn⟩⟩
    · simp only [Pi.smul_apply, diagA_def, map_smul, LinearMap.smul_apply, smul_eq_mul,
        RingHom.id_apply]; ring
    · simp only [Pi.smul_apply, diagB_def, map_smul, LinearMap.smul_apply, smul_eq_mul,
        RingHom.id_apply]; ring
    · simp only [Pi.smul_apply, diagC_def, map_smul, LinearMap.smul_apply, smul_eq_mul,
        RingHom.id_apply]
    · omega

@[simp, grind =]
theorem cocycleCoordMap_zero (Γ : AddSubgroup ℂ) (h1 : (1 : ℂ) ∈ Γ) (ψ : TwoCocycle Γ) (k : ℤ) :
    cocycleCoordMap Γ h1 ψ (k, 0) = 2 * diagA (normalizedCocycle h1 ψ) (intMem h1 2) 0 k := by rfl
@[simp, grind =]
theorem cocycleCoordMap_one (Γ : AddSubgroup ℂ) (h1 : (1 : ℂ) ∈ Γ) (ψ : TwoCocycle Γ) (k : ℤ) :
    cocycleCoordMap Γ h1 ψ (k, 1) =
      (1 / 2 : ℂ) * diagB (normalizedCocycle h1 ψ) (intMem h1 2) 0 k := by rfl
@[simp, grind =]
theorem cocycleCoordMap_two (Γ : AddSubgroup ℂ) (h1 : (1 : ℂ) ∈ Γ) (ψ : TwoCocycle Γ) (k : ℤ) :
    cocycleCoordMap Γ h1 ψ (k, 2) = diagC (normalizedCocycle h1 ψ) (intMem h1 1) 0 k := by rfl

/-- Canonical synthesis reconstruction: `prodToTwoCocycle Γ (cocycleCoordMap Γ h1 ψ)` equals
`normalizedCocycle h1 ψ` for every $2$-cocycle $\psi$. -/
theorem prodToTwoCocycle_cocycleCoordMap (Γ : AddSubgroup ℂ) (h1 : (1 : ℂ) ∈ Γ)
    (ψ : TwoCocycle Γ) : prodToTwoCocycle Γ (cocycleCoordMap Γ h1 ψ) = normalizedCocycle h1 ψ := by
  have hnorm := isNormalizedTwoCocycle_normalizedCocycle h1 ψ
  refine twoCocycle_ext_sectors (fun α i β j ↦ ?_) (fun α i β j ↦ ?_) (fun α i β j ↦ ?_)
  · rw [twoCocycleEval_prodToTwoCocycle_vir_vir, ← coeffA_def,
      coeffA_eq h1 (normalizedCocycle h1 ψ) hnorm, cocycleCoordMap_zero]; split_ifs <;> ring
  · rw [twoCocycleEval_prodToTwoCocycle_vir_heis, ← coeffB_def,
      coeffB_eq h1 (normalizedCocycle h1 ψ) hnorm, cocycleCoordMap_one]; split_ifs <;> ring
  · rw [twoCocycleEval_prodToTwoCocycle_heis_heis, ← coeffC_def,
      coeffC_eq h1 (normalizedCocycle h1 ψ), cocycleCoordMap_two]; split_ifs <;> ring

/-- Right-inverse identity `cocycleCoordMap Γ h1 (prodToTwoCocycle Γ c) = c`. -/
@[simp, grind =]
theorem cocycleCoordMap_prodToTwoCocycle (Γ : AddSubgroup ℂ) (h1 : (1 : ℂ) ∈ Γ)
    (c : ℤ × Fin 3 → ℂ) : cocycleCoordMap Γ h1 (prodToTwoCocycle Γ c) = c := by
  have hnorm :=
    normalizedCocycle_eq_self_of_isNormalized (isNormalizedTwoCocycle_prodToTwoCocycle h1 c)
  ext ⟨k, ⟨_ | _ | _ | _, hn⟩⟩
  · change 2 * diagA (normalizedCocycle h1 (prodToTwoCocycle Γ c)) (intMem h1 2) 0 k = c (k, 0)
    rw [hnorm, diagA_def, twoCocycleEval_prodToTwoCocycle_vir_vir,
      ite_eq_left_iff.mpr fun h ↦ (h (add_neg_cancel _)).elim, zero_add, coe_intMem,
      Int.cast_ofNat]; ring
  · change (1 / 2 : ℂ) * diagB (normalizedCocycle h1 (prodToTwoCocycle Γ c)) (intMem h1 2) 0 k =
      c (k, 1)
    rw [hnorm, diagB_def, twoCocycleEval_prodToTwoCocycle_vir_heis,
      ite_eq_left_iff.mpr fun h ↦ (h (add_neg_cancel _)).elim, zero_add, coe_intMem,
      Int.cast_ofNat]; ring
  · change diagC (normalizedCocycle h1 (prodToTwoCocycle Γ c)) (intMem h1 1) 0 k = c (k, 2)
    rw [hnorm, diagC_def, twoCocycleEval_prodToTwoCocycle_heis_heis,
      ite_eq_left_iff.mpr fun h ↦ (h (add_neg_cancel _)).elim, zero_add, coe_intMem, Int.cast_one,
      mul_one]
  · omega

/-- Every Chevalley-Eilenberg $2$-coboundary is annihilated by `cocycleCoordMap Γ h1`. -/
@[simp, grind =]
theorem cocycleCoordMap_d₁₂Cocycle (Γ : AddSubgroup ℂ) (h1 : (1 : ℂ) ∈ Γ) (f : OneCochain Γ) :
    cocycleCoordMap Γ h1
      (LieModule.Cohomology.d₁₂Cocycle ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ) f) = 0 :=
  by
  let ψ := LieModule.Cohomology.d₁₂Cocycle ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ) f
  let g := -f - normCochain h1 ψ
  have hφ : normalizedCocycle h1 ψ = paperCoboundary g := by
    simp only [normalizedCocycle_def, ψ, g, map_sub, paperCoboundary_def, neg_neg]
  have hnorm := isNormalizedTwoCocycle_normalizedCocycle h1 ψ
  have hsum : intMem h1 1 + intMem h1 (-1) = 0 := by
    rw [← intMem_add, show (1 : ℤ) + (-1) = 0 by omega, intMem_zero]
  ext ⟨k, ⟨_ | _ | _ | _, hn⟩⟩
  · change 2 * diagA (normalizedCocycle h1 ψ) (intMem h1 2) 0 k = 0
    have hv1 := hnorm.vir_one k
    rw [hφ, twoCocycleEval_paperCoboundary, lie_virGen_virGen, hsum, zero_add, coe_intMem,
      coe_intMem, Int.cast_one, Int.cast_neg, map_smul, smul_eq_mul] at hv1
    rw [diagA_def, hφ, twoCocycleEval_paperCoboundary, lie_virGen_virGen, add_neg_cancel, zero_add,
      AddSubgroup.coe_neg, coe_intMem, Int.cast_ofNat, map_smul, smul_eq_mul]
    linear_combination 4 * hv1
  · change (1 / 2 : ℂ) * diagB (normalizedCocycle h1 ψ) (intMem h1 2) 0 k = 0
    have hh1 := hnorm.heis_one k
    rw [hφ, twoCocycleEval_paperCoboundary, lie_virGen_heisGen, hsum, zero_add, coe_intMem,
      Int.cast_neg, Int.cast_one, neg_neg, one_smul] at hh1
    rw [diagB_def, hφ, twoCocycleEval_paperCoboundary, lie_virGen_heisGen, add_neg_cancel, zero_add,
      AddSubgroup.coe_neg, coe_intMem, Int.cast_ofNat, neg_neg, map_smul, smul_eq_mul, hh1]; ring
  · change diagC (normalizedCocycle h1 ψ) (intMem h1 1) 0 k = 0
    rw [diagC_def, hφ, twoCocycleEval_paperCoboundary, lie_heisGen_heisGen, map_zero]
  · omega

/-- Canonical $\mathbb{C}$-linear isomorphism between the second Chevalley-Eilenberg cohomology
group $H^2(\mathcal{L}(\Gamma), \mathbb{C})$ and the direct product
$\mathbb{Z} \times \mathrm{Fin}\,3 \to \mathbb{C}$ when $1 \in \Gamma$. -/
noncomputable def secondCohomologyEquivProd (Γ : AddSubgroup ℂ) (h1 : (1 : ℂ) ∈ Γ) :
    LieModule.Cohomology.secondCohomology ℂ (GenLoopHeisenbergVirasoro Γ)
        (TrivialLieModule ℂ (GenLoopHeisenbergVirasoro Γ) ℂ) ≃ₗ[ℂ]
      (ℤ × Fin 3 → ℂ) :=
  LinearEquiv.ofLinearMap
    (LieModule.Cohomology.secondCohomologyLift ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ)
      (cocycleCoordMap Γ h1) (cocycleCoordMap_d₁₂Cocycle Γ h1))
    ((LieModule.Cohomology.secondCohomologyMk ℂ (GenLoopHeisenbergVirasoro Γ)
        (TrivialCoeff Γ)).comp (prodToTwoCocycle Γ))
    (LinearMap.ext fun c ↦ by
      simp [LieModule.Cohomology.secondCohomologyLift_mk, cocycleCoordMap_prodToTwoCocycle])
    (LieModule.Cohomology.secondCohomology_hom_ext fun ψ ↦ by
      simp [LieModule.Cohomology.secondCohomologyLift_mk, prodToTwoCocycle_cocycleCoordMap])

@[simp, grind =]
theorem secondCohomologyEquivProd_mk (Γ : AddSubgroup ℂ) (h1 : (1 : ℂ) ∈ Γ) (ψ : TwoCocycle Γ) :
    secondCohomologyEquivProd Γ h1
        (LieModule.Cohomology.secondCohomologyMk ℂ (GenLoopHeisenbergVirasoro Γ)
          (TrivialLieModule ℂ (GenLoopHeisenbergVirasoro Γ) ℂ) ψ) =
      cocycleCoordMap Γ h1 ψ :=
  LieModule.Cohomology.secondCohomologyLift_mk ℂ (GenLoopHeisenbergVirasoro Γ) (TrivialCoeff Γ)
    (cocycleCoordMap Γ h1) (cocycleCoordMap_d₁₂Cocycle Γ h1) ψ

@[simp, grind =]
theorem secondCohomologyEquivProd_symm_apply (Γ : AddSubgroup ℂ) (h1 : (1 : ℂ) ∈ Γ)
    (c : ℤ × Fin 3 → ℂ) :
    (secondCohomologyEquivProd Γ h1).symm c =
      LieModule.Cohomology.secondCohomologyMk ℂ (GenLoopHeisenbergVirasoro Γ)
        (TrivialLieModule ℂ (GenLoopHeisenbergVirasoro Γ) ℂ) (prodToTwoCocycle Γ c) := by rfl

@[simp, grind =]
theorem secondCohomologyEquivProd_basisCohomologyClass (Γ : AddSubgroup ℂ) (h1 : (1 : ℂ) ∈ Γ)
    (p : ℤ × Fin 3) :
    secondCohomologyEquivProd Γ h1 (basisCohomologyClass Γ p) = Pi.single p 1 := by
  rw [basisCohomologyClass_def, basisTwoCocycle_eq_prodToTwoCocycle_single,
    secondCohomologyEquivProd_mk, cocycleCoordMap_prodToTwoCocycle]

/-- Injectivity of `prodToTwoCocycle Γ` when $1 \in \Gamma$. -/
theorem prodToTwoCocycle_injective {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) :
    Function.Injective (prodToTwoCocycle Γ) :=
  Function.LeftInverse.injective (cocycleCoordMap_prodToTwoCocycle Γ h1)

/-- Internal direct-sum complement decomposition
$\mathrm{Z}^2(\mathcal{L}(\Gamma), \mathbb{C}) = \mathrm{B}^2(\mathcal{L}(\Gamma), \mathbb{C})
\oplus \mathrm{im}(\mathrm{prodToTwoCocycle}\,\Gamma)$ when $1 \in \Gamma$. -/
theorem isCompl_twoCoboundary_range_prodToTwoCocycle (Γ : AddSubgroup ℂ) (h1 : (1 : ℂ) ∈ Γ) :
    IsCompl (TwoCoboundary Γ) (LinearMap.range (prodToTwoCocycle Γ)) := by
  refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · rintro ψ ⟨hB, c, rfl⟩
    obtain ⟨f, hf⟩ := LieModule.Cohomology.mem_twoCoboundary_iff.mp hB
    have hc : c = 0 := by
      rw [← cocycleCoordMap_prodToTwoCocycle Γ h1 c, ← hf, cocycleCoordMap_d₁₂Cocycle]
    simp [hc]
  · intro ψ _
    have hdecomp : ψ =
        paperCoboundary (normCochain h1 ψ) + prodToTwoCocycle Γ (cocycleCoordMap Γ h1 ψ) := by
      rw [prodToTwoCocycle_cocycleCoordMap, normalizedCocycle_def]; abel
    rw [hdecomp]
    exact Submodule.add_mem_sup
      (mem_twoCoboundary_iff_exists_paperCoboundary.mpr ⟨normCochain h1 ψ, rfl⟩) ⟨_, rfl⟩

/-- The cohomology classes $\{\overline{\phi}_{k,x}\}_{(k,x) \in \mathbb{Z} \times \mathrm{Fin}\,3}$
are $\mathbb{C}$-linearly independent in $H^2(\mathcal{L}(\Gamma), \mathbb{C})$ when
$1 \in \Gamma$. -/
theorem linearIndependent_basisCohomologyClass {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) :
    LinearIndependent ℂ (basisCohomologyClass Γ) := by
  have hsingle : LinearIndependent ℂ (fun p : ℤ × Fin 3 ↦ Pi.single p (1 : ℂ)) := by
    rw [linearIndependent_iff]
    intro l hl
    ext p
    have hp := congr_fun hl p
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.zero_apply] at hp
    simpa [Pi.single_apply, Finset.sum_ite_eq'] using hp
  have hcomp :
      (secondCohomologyEquivProd Γ h1).toLinearMap ∘ basisCohomologyClass Γ =
        fun p : ℤ × Fin 3 ↦ Pi.single p (1 : ℂ) :=
    funext (secondCohomologyEquivProd_basisCohomologyClass Γ h1)
  exact LinearIndependent.of_comp (secondCohomologyEquivProd Γ h1).toLinearMap (hcomp ▸ hsingle)

/-- Concrete specialization of `secondCohomologyEquivProd` to $\mathcal{L}(\mathbb{Z})$. -/
noncomputable def secondCohomologyEquivProd_intAddSubgroup :
    LieModule.Cohomology.secondCohomology ℂ (GenLoopHeisenbergVirasoro intAddSubgroup)
        (TrivialLieModule ℂ (GenLoopHeisenbergVirasoro intAddSubgroup) ℂ) ≃ₗ[ℂ]
      (ℤ × Fin 3 → ℂ) :=
  secondCohomologyEquivProd intAddSubgroup one_mem_intAddSubgroup

/-- Linear independence of the basis cohomology classes on $\mathcal{L}(\mathbb{Z})$. -/
theorem linearIndependent_basisCohomologyClass_intAddSubgroup :
    LinearIndependent ℂ (basisCohomologyClass intAddSubgroup) :=
  linearIndependent_basisCohomologyClass one_mem_intAddSubgroup

/-- Concrete specialization of `secondCohomologyEquivProd` to $\mathcal{L}(\mathbb{Z}[i])$. -/
noncomputable def secondCohomologyEquivProd_gaussianIntAddSubgroup :
    LieModule.Cohomology.secondCohomology ℂ (GenLoopHeisenbergVirasoro gaussianIntAddSubgroup)
        (TrivialLieModule ℂ (GenLoopHeisenbergVirasoro gaussianIntAddSubgroup) ℂ) ≃ₗ[ℂ]
      (ℤ × Fin 3 → ℂ) :=
  secondCohomologyEquivProd gaussianIntAddSubgroup one_mem_gaussianIntAddSubgroup

/-- Linear independence of the basis cohomology classes on $\mathcal{L}(\mathbb{Z}[i])$. -/
theorem linearIndependent_basisCohomologyClass_gaussianIntAddSubgroup :
    LinearIndependent ℂ (basisCohomologyClass gaussianIntAddSubgroup) :=
  linearIndependent_basisCohomologyClass one_mem_gaussianIntAddSubgroup

end MainClassification

end Papers.arxiv_2511_10970
