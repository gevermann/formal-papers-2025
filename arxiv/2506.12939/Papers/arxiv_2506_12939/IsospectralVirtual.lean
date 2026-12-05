module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, "Multi-parameter isospectral
   Fokker-Planck equations", arXiv:2506.12939 (v1), https://arxiv.org/abs/2506.12939. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import Papers.arxiv_2506_12939.FokkerPlanckSchrodinger
public import Papers.arxiv_2506_12939.DarbouxCrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Isospectral Virtual States and Reverse Darboux Operators

Formalizes the core definitions and single-parameter virtual-state theory of Section IV
(`\ref{1-para}`–`\ref{n-para}`, lines 208–335) of Choon-Lin Ho,
"Multi-parameter isospectral Fokker-Planck equations" (`arXiv:2506.12939v1`):

- cumulative squared-norm functions `cumulativeSqFinite` and `cumulativeSqUniv`, single-step
  virtual eigenstates `virtualStateSingle`, reverse Darboux operators `reverseDarbouxOp` ($B_s$)
  and `reverseDarbouxAdjoint` ($B_s^\dagger$), and multi-parameter virtual states
  `isoVirtualState` ($\Phi_s(\lambda_s, \dots, \lambda_{n-1})$);
- backward-inductive intermediate potentials `isoIntermPotential` and eigenstates
  `isoIntermEigenstate`, isospectral potential `isoPotential`, eigenstates `isoEigenstate`,
  intertwiner `isoIntertwiner`, drift `isoDrift`, and FPE solution `isoFPESolution`;
- single-parameter virtual-state differential equations (`darbouxStepAdjoint_virtualStateSingle`,
  `darbouxStepOperator_comp_darbouxStepAdjoint_virtualStateSingle`,
  `schrodingerOp_virtualStateSingle`), nonvanishing on `[c₁, c₂]` and `ℝ`
  (`virtualStateSingle_ne_zero_of_notMem_Icc`, `virtualStateSingle_ne_zero_of_notMem_Icc_univ`),
  and exact $L^2$ squared norm (`inv_virtualStateSingle_sq_integral`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2506_12939

private lemma contDiffAt_of_le_nat {m n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (h : m ≤ n) : ContDiffAt ℝ m f x :=
  hf.of_le (by exact_mod_cast h)

private lemma eventually_contDiffAt_of_nat {m : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ m f x) : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ m f t :=
  hf.eventually (fun h ↦ ENat.natCast_ne_top m (WithTop.coe_injective h))

private lemma hasDerivAt_of_one {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 1 f x) :
    HasDerivAt f (deriv f x) x :=
  (hf.differentiableAt (by simp)).hasDerivAt

private lemma hasDerivAt_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt f (deriv f x) x :=
  (hf.differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_deriv_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt

private lemma snoc_crumPrefix' (φ : ℕ → ℝ → ℝ) (n : ℕ) :
    Fin.snoc (α := fun _ ↦ ℝ → ℝ) (crumPrefix φ n) (φ n) = crumPrefix φ (n + 1) := by
  ext i y
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last, crumPrefix_apply]
    rfl
  · rw [Fin.snoc_castSucc, crumPrefix_apply, crumPrefix_apply]
    rfl

/-! ### 1. Cumulative Squared Norms, Virtual States, and Reverse Darboux Operators -/

/-- Finite-endpoint cumulative squared norm `I_s(x) = ∫ y in c₁..x, (f y)^2`. -/
noncomputable def cumulativeSqFinite (f : ℝ → ℝ) (c₁ x : ℝ) : ℝ :=
  ∫ y in c₁..x, (f y) ^ 2

/-- Definitional formula for `cumulativeSqFinite`. -/
theorem cumulativeSqFinite_def (f : ℝ → ℝ) (c₁ x : ℝ) :
    cumulativeSqFinite f c₁ x = ∫ y in c₁..x, (f y) ^ 2 := rfl

/-- Pointwise evaluation of `cumulativeSqFinite`. -/
@[simp, grind =]
theorem cumulativeSqFinite_apply (f : ℝ → ℝ) (c₁ x : ℝ) :
    cumulativeSqFinite f c₁ x = ∫ y in c₁..x, (f y) ^ 2 := rfl

/-- Fundamental theorem of calculus for `cumulativeSqFinite` when `f` is continuous. -/
theorem hasDerivAt_cumulativeSqFinite {f : ℝ → ℝ} (hf : Continuous f) (c₁ x : ℝ) :
    HasDerivAt (cumulativeSqFinite f c₁) ((f x) ^ 2) x := by
  rw [show cumulativeSqFinite f c₁ = fun y ↦ ∫ z in c₁..y, (f z) ^ 2 from
    funext (cumulativeSqFinite_def f c₁)]
  have hcont : Continuous (fun y ↦ (f y) ^ 2) := hf.pow 2
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable c₁ x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt

/-- Half-line / full-line cumulative squared norm `I_s(x) = ∫ y in Set.Iic x, (f y)^2`. -/
noncomputable def cumulativeSqUniv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Iic x, (f y) ^ 2

/-- Definitional formula for `cumulativeSqUniv`. -/
theorem cumulativeSqUniv_def (f : ℝ → ℝ) (x : ℝ) :
    cumulativeSqUniv f x = ∫ y in Set.Iic x, (f y) ^ 2 := rfl

/-- Pointwise evaluation of `cumulativeSqUniv`. -/
@[simp, grind =]
theorem cumulativeSqUniv_apply (f : ℝ → ℝ) (x : ℝ) :
    cumulativeSqUniv f x = ∫ y in Set.Iic x, (f y) ^ 2 := rfl

/-- Fundamental theorem of calculus for `cumulativeSqUniv` when `f` is continuous and `f^2` is
integrable on `ℝ`. -/
theorem hasDerivAt_cumulativeSqUniv {f : ℝ → ℝ} (hf : Continuous f)
    (hint : MeasureTheory.Integrable (fun y ↦ (f y) ^ 2)) (x : ℝ) :
    HasDerivAt (cumulativeSqUniv f) ((f x) ^ 2) x := by
  have hfn : cumulativeSqUniv f = fun y ↦ (∫ z in Set.Iic 0, (f z) ^ 2) +
      ∫ z in (0 : ℝ)..y, (f z) ^ 2 := by
    ext y
    rw [cumulativeSqUniv_def]
    linarith [intervalIntegral.integral_Iic_sub_Iic (μ := volume) hint.integrableOn
      hint.integrableOn (a := (0 : ℝ)) (b := y)]
  rw [hfn]
  simpa using (hasDerivAt_cumulativeSqFinite hf 0 x).const_add (∫ z in Set.Iic 0, (f z) ^ 2)

/-- Single-parameter virtual eigenstate `Φ_s(x; λ_s) = (I_s(x) + λ_s) / φ_s^(s)(x)`. -/
noncomputable def virtualStateSingle (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (s : ℕ) (x : ℝ) : ℝ :=
  (I s x + lam s) / darbouxEigenstate φ s s x

/-- Definitional formula for `virtualStateSingle`. -/
theorem virtualStateSingle_def (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (s : ℕ) (x : ℝ) :
    virtualStateSingle φ I lam s x = (I s x + lam s) / darbouxEigenstate φ s s x := rfl

/-- Pointwise evaluation of `virtualStateSingle`. -/
@[simp, grind =]
theorem virtualStateSingle_apply (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (s : ℕ) (x : ℝ) :
    virtualStateSingle φ I lam s x = (I s x + lam s) / darbouxEigenstate φ s s x := rfl

/-- Reverse Darboux lowering operator `B f(x) = (∂_x - (log |ψ⁻¹|)') f(x)`. -/
noncomputable def reverseDarbouxOp (ψ f : ℝ → ℝ) (x : ℝ) : ℝ :=
  logDarbouxLower (fun y ↦ (ψ y)⁻¹) f x

/-- Definitional formula for `reverseDarbouxOp`. -/
theorem reverseDarbouxOp_def (ψ f : ℝ → ℝ) (x : ℝ) :
    reverseDarbouxOp ψ f x = logDarbouxLower (fun y ↦ (ψ y)⁻¹) f x := rfl

/-- Pointwise evaluation of `reverseDarbouxOp`. -/
@[simp, grind =]
theorem reverseDarbouxOp_apply (ψ f : ℝ → ℝ) (x : ℝ) :
    reverseDarbouxOp ψ f x = logDarbouxLower (fun y ↦ (ψ y)⁻¹) f x := rfl

/-- Reverse Darboux raising operator `B† f(x) = (-∂_x - (log |ψ⁻¹|)') f(x)`. -/
noncomputable def reverseDarbouxAdjoint (ψ f : ℝ → ℝ) (x : ℝ) : ℝ :=
  logDarbouxRaise (fun y ↦ (ψ y)⁻¹) f x

/-- Definitional formula for `reverseDarbouxAdjoint`. -/
theorem reverseDarbouxAdjoint_def (ψ f : ℝ → ℝ) (x : ℝ) :
    reverseDarbouxAdjoint ψ f x = logDarbouxRaise (fun y ↦ (ψ y)⁻¹) f x := rfl

/-- Pointwise evaluation of `reverseDarbouxAdjoint`. -/
@[simp, grind =]
theorem reverseDarbouxAdjoint_apply (ψ f : ℝ → ℝ) (x : ℝ) :
    reverseDarbouxAdjoint ψ f x = logDarbouxRaise (fun y ↦ (ψ y)⁻¹) f x := rfl

/-- Iterated forward Darboux operator `A^(s + r - 1) ⋯ A^(s)` starting from level `s`. -/
noncomputable def forwardDarbouxFrom (φ : ℕ → ℝ → ℝ) (s : ℕ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | r + 1, f =>
      logDarbouxLower (darbouxEigenstate φ (s + r) (s + r)) (forwardDarbouxFrom φ s r f)

/-- Definitional formula for `forwardDarbouxFrom`. -/
theorem forwardDarbouxFrom_def (φ : ℕ → ℝ → ℝ) (s r : ℕ) (f : ℝ → ℝ) :
    forwardDarbouxFrom φ s r f = match r with
      | 0 => f
      | r + 1 =>
          logDarbouxLower (darbouxEigenstate φ (s + r) (s + r)) (forwardDarbouxFrom φ s r f) := by
  cases r <;> rfl

/-- Base case `r = 0` for `forwardDarbouxFrom`. -/
@[simp, grind =]
theorem forwardDarbouxFrom_zero (φ : ℕ → ℝ → ℝ) (s : ℕ) (f : ℝ → ℝ) :
    forwardDarbouxFrom φ s 0 f = f := rfl

/-- Inductive step `r + 1` for `forwardDarbouxFrom`. -/
@[simp, grind =]
theorem forwardDarbouxFrom_succ (φ : ℕ → ℝ → ℝ) (s r : ℕ) (f : ℝ → ℝ) :
    forwardDarbouxFrom φ s (r + 1) f =
      logDarbouxLower (darbouxEigenstate φ (s + r) (s + r)) (forwardDarbouxFrom φ s r f) := rfl

/-- Multi-parameter virtual state `Φ_s(x; λ_s, …, λ_{s+r})`. -/
noncomputable def isoVirtualState (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (s r : ℕ) (x : ℝ) : ℝ :=
  match r with
  | 0 => virtualStateSingle φ I lam s x
  | m + 1 =>
      Fin.foldl (m + 1)
        (fun g j ↦ reverseDarbouxAdjoint (isoVirtualState φ I lam (s + m + 1 - j.val) j.val) g)
        (forwardDarbouxFrom φ (s + 1) (m + 1) (virtualStateSingle φ I lam s)) x
termination_by r
decreasing_by exact j.isLt

/-- Definitional formula for `isoVirtualState`. -/
theorem isoVirtualState_def (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (s r : ℕ) (x : ℝ) :
    isoVirtualState φ I lam s r x = match r with
      | 0 => virtualStateSingle φ I lam s x
      | m + 1 =>
          Fin.foldl (m + 1)
            (fun g j ↦
              reverseDarbouxAdjoint (isoVirtualState φ I lam (s + m + 1 - j.val) j.val) g)
            (forwardDarbouxFrom φ (s + 1) (m + 1) (virtualStateSingle φ I lam s)) x := by
  cases r <;> rw [isoVirtualState]

/-- Base case `r = 0` for `isoVirtualState`. -/
@[simp, grind =]
theorem isoVirtualState_zero (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (s : ℕ) (x : ℝ) :
    isoVirtualState φ I lam s 0 x = virtualStateSingle φ I lam s x := by
  rw [isoVirtualState_def]

/-- Inductive step `r = m + 1` for `isoVirtualState`. -/
@[simp, grind =]
theorem isoVirtualState_succ (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (s m : ℕ) (x : ℝ) :
    isoVirtualState φ I lam s (m + 1) x =
      Fin.foldl (m + 1)
        (fun g j ↦ reverseDarbouxAdjoint (isoVirtualState φ I lam (s + m + 1 - j.val) j.val) g)
        (forwardDarbouxFrom φ (s + 1) (m + 1) (virtualStateSingle φ I lam s)) x := by
  rw [isoVirtualState_def]

/-- Backward-inductive intermediate potential at step `m` (`0 ≤ m ≤ n`, level `n - m`). -/
noncomputable def isoIntermPotential (U : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ)
    (I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ) : ℕ → ℝ → ℝ
  | 0 => crumShiftedPotential U φ ε n
  | m + 1 =>
      ODE.darbouxPotential
        (fun y ↦ isoIntermPotential U φ ε I lam n m y + (ε (n - m) - ε (n - (m + 1))))
        (isoVirtualState φ I lam (n - (m + 1)) m)

/-- Definitional formula for `isoIntermPotential`. -/
theorem isoIntermPotential_def (U : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ)
    (I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n m : ℕ) :
    isoIntermPotential U φ ε I lam n m = match m with
      | 0 => crumShiftedPotential U φ ε n
      | m + 1 =>
          ODE.darbouxPotential
            (fun y ↦ isoIntermPotential U φ ε I lam n m y + (ε (n - m) - ε (n - (m + 1))))
            (isoVirtualState φ I lam (n - (m + 1)) m) := by
  cases m <;> rfl

/-- Base case `m = 0` for `isoIntermPotential`. -/
@[simp, grind =]
theorem isoIntermPotential_zero (U : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ)
    (I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ) :
    isoIntermPotential U φ ε I lam n 0 = crumShiftedPotential U φ ε n := rfl

/-- Inductive step `m + 1` for `isoIntermPotential`. -/
@[simp, grind =]
theorem isoIntermPotential_succ (U : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ)
    (I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n m : ℕ) :
    isoIntermPotential U φ ε I lam n (m + 1) =
      ODE.darbouxPotential
        (fun y ↦ isoIntermPotential U φ ε I lam n m y + (ε (n - m) - ε (n - (m + 1))))
        (isoVirtualState φ I lam (n - (m + 1)) m) := rfl

/-- Backward-inductive intermediate eigenstate `k` at step `m` (`0 ≤ m ≤ n`, level `n - m`). -/
noncomputable def isoIntermEigenstate (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ) : ℕ → ℕ → ℝ → ℝ
  | 0, k => darbouxEigenstate φ n k
  | m + 1, k => fun y ↦
      if k = n - (m + 1) then (isoVirtualState φ I lam (n - (m + 1)) m y)⁻¹
      else reverseDarbouxAdjoint (isoVirtualState φ I lam (n - (m + 1)) m)
        (isoIntermEigenstate φ I lam n m k) y

/-- Definitional formula for `isoIntermEigenstate`. -/
theorem isoIntermEigenstate_def (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n m k : ℕ) :
    isoIntermEigenstate φ I lam n m k = match m with
      | 0 => darbouxEigenstate φ n k
      | m + 1 => fun y ↦
          if k = n - (m + 1) then (isoVirtualState φ I lam (n - (m + 1)) m y)⁻¹
          else reverseDarbouxAdjoint (isoVirtualState φ I lam (n - (m + 1)) m)
            (isoIntermEigenstate φ I lam n m k) y := by
  cases m <;> rfl

/-- Base case `m = 0` for `isoIntermEigenstate`. -/
@[simp, grind =]
theorem isoIntermEigenstate_zero (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n k : ℕ) :
    isoIntermEigenstate φ I lam n 0 k = darbouxEigenstate φ n k := rfl

/-- Inductive step `m + 1` for `isoIntermEigenstate`. -/
@[simp, grind =]
theorem isoIntermEigenstate_succ (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n m k : ℕ) (y : ℝ) :
    isoIntermEigenstate φ I lam n (m + 1) k y =
      if k = n - (m + 1) then (isoVirtualState φ I lam (n - (m + 1)) m y)⁻¹
      else reverseDarbouxAdjoint (isoVirtualState φ I lam (n - (m + 1)) m)
        (isoIntermEigenstate φ I lam n m k) y := rfl

/-- The `n`-parameter isospectral Schrödinger potential `\hat{U}^{(0)}`. -/
noncomputable def isoPotential (U : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ)
    (I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ) : ℝ → ℝ :=
  isoIntermPotential U φ ε I lam n n

/-- Definitional formula for `isoPotential`. -/
theorem isoPotential_def (U : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ)
    (I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ) :
    isoPotential U φ ε I lam n = isoIntermPotential U φ ε I lam n n := rfl

/-- Pointwise evaluation of `isoPotential`. -/
@[simp, grind =]
theorem isoPotential_apply (U : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ)
    (I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    isoPotential U φ ε I lam n x = isoIntermPotential U φ ε I lam n n x := rfl

/-- The `k`-th eigenstate `\hat{φ}_k^{(0)}` of the `n`-parameter isospectral Hamiltonian. -/
noncomputable def isoEigenstate (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n k : ℕ) : ℝ → ℝ :=
  isoIntermEigenstate φ I lam n n k

/-- Definitional formula for `isoEigenstate`. -/
theorem isoEigenstate_def (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n k : ℕ) :
    isoEigenstate φ I lam n k = isoIntermEigenstate φ I lam n n k := rfl

/-- Pointwise evaluation of `isoEigenstate`. -/
@[simp, grind =]
theorem isoEigenstate_apply (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n k : ℕ) (x : ℝ) :
    isoEigenstate φ I lam n k x = isoIntermEigenstate φ I lam n n k x := rfl

/-- The `n`-parameter intertwining operator
`\mathcal{L}_n f = B_0^\dagger ⋯ B_{n-1}^\dagger A^(n-1) ⋯ A^(0) f`. -/
noncomputable def isoIntertwiner (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  Fin.foldl n
    (fun g j ↦ reverseDarbouxAdjoint (isoVirtualState φ I lam (n - 1 - j.val) j.val) g)
    (iteratedDarboux φ n f)

/-- Definitional formula for `isoIntertwiner`. -/
theorem isoIntertwiner_def (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ) (f : ℝ → ℝ) :
    isoIntertwiner φ I lam n f = Fin.foldl n
      (fun g j ↦ reverseDarbouxAdjoint (isoVirtualState φ I lam (n - 1 - j.val) j.val) g)
      (iteratedDarboux φ n f) := rfl

/-- Pointwise evaluation of `isoIntertwiner`. -/
@[simp, grind =]
theorem isoIntertwiner_apply (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    isoIntertwiner φ I lam n f x = Fin.foldl n
      (fun g j ↦ reverseDarbouxAdjoint (isoVirtualState φ I lam (n - 1 - j.val) j.val) g)
      (iteratedDarboux φ n f) x := rfl

/-- The `n`-parameter isospectral Fokker–Planck drift coefficient
`D^(n)(x) = 2 (log |\hat{φ}_0^(0)|)'(x)`. -/
noncomputable def isoDrift (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  2 * deriv (fun y ↦ Real.log |isoEigenstate φ I lam n 0 y|) x

/-- Definitional formula for `isoDrift`. -/
theorem isoDrift_def (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    isoDrift φ I lam n x =
      2 * deriv (fun y ↦ Real.log |isoEigenstate φ I lam n 0 y|) x := rfl

/-- Pointwise evaluation of `isoDrift`. -/
@[simp, grind =]
theorem isoDrift_apply (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    isoDrift φ I lam n x =
      2 * deriv (fun y ↦ Real.log |isoEigenstate φ I lam n 0 y|) x := rfl

/-- Finite superposition solution `\hat{P}^(n)(x, t)` of the `n`-parameter isospectral
Fokker–Planck equation. -/
noncomputable def isoFPESolution (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (I : ℕ → ℝ → ℝ)
    (lam c : ℕ → ℝ) (n N : ℕ) (x t : ℝ) : ℝ :=
  isoEigenstate φ I lam n 0 x *
    (∑ s ∈ Finset.range (min n N),
      c s * isoEigenstate φ I lam n s x * Real.exp (-ε s * t) +
    isoIntertwiner φ I lam n
      (fun y ↦ ∑ k ∈ Finset.Ico n N, c k * φ k y * Real.exp (-ε k * t)) x)

/-- Definitional formula for `isoFPESolution`. -/
theorem isoFPESolution_def (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (I : ℕ → ℝ → ℝ)
    (lam c : ℕ → ℝ) (n N : ℕ) (x t : ℝ) :
    isoFPESolution φ ε I lam c n N x t =
      isoEigenstate φ I lam n 0 x *
        (∑ s ∈ Finset.range (min n N),
          c s * isoEigenstate φ I lam n s x * Real.exp (-ε s * t) +
        isoIntertwiner φ I lam n
          (fun y ↦ ∑ k ∈ Finset.Ico n N, c k * φ k y * Real.exp (-ε k * t)) x) := rfl

/-- Pointwise evaluation of `isoFPESolution`. -/
@[simp, grind =]
theorem isoFPESolution_apply (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (I : ℕ → ℝ → ℝ)
    (lam c : ℕ → ℝ) (n N : ℕ) (x t : ℝ) :
    isoFPESolution φ ε I lam c n N x t =
      isoEigenstate φ I lam n 0 x *
        (∑ s ∈ Finset.range (min n N),
          c s * isoEigenstate φ I lam n s x * Real.exp (-ε s * t) +
        isoIntertwiner φ I lam n
          (fun y ↦ ∑ k ∈ Finset.Ico n N, c k * φ k y * Real.exp (-ε k * t)) x) := rfl

/-! ### 2. Virtual State Differential Equations, Nonvanishing, and L^2 Normalizability -/

/-- Action of `A^(s)†` on the single-parameter virtual eigenstate `Φ_s(λ_s)`:
`A^(s)† Φ_s(λ_s)(x) = -φ_s^(s)(x)`. -/
theorem darbouxStepAdjoint_virtualStateSingle {φ I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ} {s : ℕ} {x : ℝ}
    (hψ : ContDiffAt ℝ 1 (darbouxEigenstate φ s s) x)
    (hψx : darbouxEigenstate φ s s x ≠ 0)
    (hI : HasDerivAt (I s) ((darbouxEigenstate φ s s x) ^ 2) x) :
    darbouxStepAdjoint φ s (virtualStateSingle φ I lam s) x = -darbouxEigenstate φ s s x := by
  let ψ : ℝ → ℝ := darbouxEigenstate φ s s
  have hψne : ψ x ≠ 0 := hψx
  have hd : HasDerivAt (virtualStateSingle φ I lam s)
      (((ψ x) ^ 2 * ψ x - (I s x + lam s) * deriv ψ x) / (ψ x) ^ 2) x := by
    rw [show virtualStateSingle φ I lam s = fun y ↦ (I s y + lam s) / ψ y from
      funext (virtualStateSingle_def φ I lam s)]
    exact (hI.add_const (lam s)).div (hasDerivAt_of_one hψ) hψx
  rw [darbouxStepAdjoint_def, logDarbouxRaise_def, hd.deriv, virtualStateSingle_def]
  change -(((ψ x) ^ 2 * ψ x - (I s x + lam s) * deriv ψ x) / (ψ x) ^ 2) -
    (deriv ψ x / ψ x) * ((I s x + lam s) / ψ x) = -ψ x
  field_simp [hψne]
  ring

/-- Annihilation `A^(s) A^(s)† Φ_s(λ_s)(x) = 0` for the single-parameter virtual state. -/
theorem darbouxStepOperator_comp_darbouxStepAdjoint_virtualStateSingle
    {φ I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ} {s : ℕ} {x : ℝ}
    (hψ : ContDiffAt ℝ 1 (darbouxEigenstate φ s s) x)
    (hψx : darbouxEigenstate φ s s x ≠ 0)
    (hI : ∀ᶠ y in 𝓝 x, HasDerivAt (I s) ((darbouxEigenstate φ s s y) ^ 2) y) :
    darbouxStepOperator φ s (darbouxStepAdjoint φ s (virtualStateSingle φ I lam s)) x = 0 := by
  let ψ : ℝ → ℝ := darbouxEigenstate φ s s
  have hψne : ψ x ≠ 0 := hψx
  have hev : darbouxStepAdjoint φ s (virtualStateSingle φ I lam s) =ᶠ[𝓝 x] fun y ↦ -ψ y := by
    filter_upwards [eventually_contDiffAt_of_nat hψ, hψ.continuousAt.eventually_ne hψx, hI]
      with y hy hyn hyI
    exact darbouxStepAdjoint_virtualStateSingle hy hyn hyI
  have hneg : deriv (fun y ↦ -ψ y) x = -deriv ψ x := by
    rw [show (fun y ↦ -ψ y) = fun y ↦ (-1 : ℝ) * ψ y from funext fun _ ↦ by ring,
      deriv_const_mul_field]
    ring
  rw [darbouxStepOperator_def, logDarbouxLower_def, hev.deriv_eq, hev.eq_of_nhds, hneg]
  change -deriv ψ x - (deriv ψ x / ψ x) * (-ψ x) = 0
  field_simp [hψne]
  ring

private lemma contDiffAt_of_hasDerivAt {r : ℕ} {f f' : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, HasDerivAt f (f' y) y) (hf' : ContDiffAt ℝ r f' x) :
    ContDiffAt ℝ (r + 1 : ℕ) f x := by
  rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun y ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (f' y),
    eventually_iff_exists_mem.mp (hf.mono fun y hy ↦ hy.hasFDerivAt), ?_⟩
  exact (contDiffAt_const (c := ContinuousLinearMap.id ℝ ℝ)).smulRight hf'

/-- Stationary Schrödinger eigenvalue equation for `virtualStateSingle φ I lam s` under
`H_{s+1} = ODE.schrodingerOp (crumShiftedPotential U φ ε (s + 1))` with energy `ε s - ε (s + 1)`. -/
theorem schrodingerOp_virtualStateSingle {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
    {ε : ℕ → ℝ} {I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ} {s : ℕ} {x : ℝ}
    (hφ : ∀ j : Fin (s + 1), ContDiffAt ℝ (s + 3 : ℕ) (φ j.val) x)
    (heig : ∀ j : Fin (s + 1),
      ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 x] fun y ↦ ε j.val * φ j.val y)
    (hW : ∀ m ≤ s + 1, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0)
    (hI : ∀ᶠ y in 𝓝 x, HasDerivAt (I s) ((darbouxEigenstate φ s s y) ^ 2) y) :
    ODE.schrodingerOp (crumShiftedPotential U φ ε (s + 1))
        (virtualStateSingle φ I lam s) x =
      (ε s - ε (s + 1)) * virtualStateSingle φ I lam s x := by
  have hφ_s : ∀ j : Fin s, ContDiffAt ℝ (s + 2 : ℕ) (φ j.val) x :=
    fun j ↦ contDiffAt_of_le_nat (hφ j.castSucc) (by omega)
  have hφs : ContDiffAt ℝ (s + 2 : ℕ) (φ s) x :=
    contDiffAt_of_le_nat (hφ (Fin.last s)) (by omega)
  have hW_s : ∀ m ≤ s, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0 :=
    fun m hm ↦ hW m (Nat.le_succ_of_le hm)
  have hψ_cd : ContDiffAt ℝ 2 (darbouxEigenstate φ s s) x :=
    contDiffAt_darbouxEigenstate (r := 2) (by norm_num) hφ_s hφs hW_s
  have hψx : darbouxEigenstate φ s s x ≠ 0 := by
    rw [darbouxEigenstate_eq_crumTransform
      (fun j ↦ contDiffAt_of_le_nat (hφ_s j) (by omega))
      (contDiffAt_of_le_nat hφs (by omega)) hW_s,
      ODE.crumTransform_def, snoc_crumPrefix']
    exact div_ne_zero (hW (s + 1) le_rfl) (hW s (Nat.le_succ s))
  have hI_cd : ContDiffAt ℝ 2 (I s) x :=
    contDiffAt_of_hasDerivAt hI ((hψ_cd.of_le (by norm_num)).pow 2)
  have hvs_cd : ContDiffAt ℝ 2 (virtualStateSingle φ I lam s) x := by
    rw [show virtualStateSingle φ I lam s =
      fun y ↦ (I s y + lam s) / darbouxEigenstate φ s s y from
      funext (virtualStateSingle_def φ I lam s)]
    exact (hI_cd.add contDiffAt_const).div hψ_cd hψx
  have hcomp := darbouxStepOperator_comp_darbouxStepAdjoint hvs_cd hφ heig hW
  have hzero := darbouxStepOperator_comp_darbouxStepAdjoint_virtualStateSingle (lam := lam)
    (hψ_cd.of_le (by norm_num)) hψx hI
  linarith

private lemma cumulativeSqFinite_add_lam_ne_zero {f : ℝ → ℝ} {lam c₁ c₂ x : ℝ}
    (hcx : c₁ ≤ x) (hxc : x ≤ c₂)
    (hcont : ContinuousOn f (Set.Icc c₁ c₂))
    (hlam : lam ∉ Set.Icc (-cumulativeSqFinite f c₁ c₂) 0) :
    cumulativeSqFinite f c₁ x + lam ≠ 0 := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((hcont.pow 2).mono (Set.Icc_subset_Icc_right hxc) |>.intervalIntegrable_of_Icc
      (μ := volume) hcx)
    ((hcont.pow 2).mono (Set.Icc_subset_Icc_left hcx) |>.intervalIntegrable_of_Icc
      (μ := volume) hxc)
  simp only [Pi.pow_apply] at hadd
  have hnn1 : 0 ≤ cumulativeSqFinite f c₁ x :=
    intervalIntegral.integral_nonneg hcx fun y _ ↦ sq_nonneg (f y)
  have hnn2 : 0 ≤ ∫ y in x..c₂, f y ^ 2 :=
    intervalIntegral.integral_nonneg hxc fun y _ ↦ sq_nonneg (f y)
  have hle : cumulativeSqFinite f c₁ x ≤ cumulativeSqFinite f c₁ c₂ := by
    rw [cumulativeSqFinite_def, cumulativeSqFinite_def]
    linarith
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hlam
  rcases hlam with hlt | hgt <;> linarith

/-- Nonvanishing of `virtualStateSingle φ I lam s` on `[c₁, c₂]` whenever
`lam s ∉ [-I_s(c₂), 0]`. -/
theorem virtualStateSingle_ne_zero_of_notMem_Icc {φ I : ℕ → ℝ → ℝ}
    {lam : ℕ → ℝ} {s : ℕ} {c₁ c₂ : ℝ}
    (hcont : ContinuousOn (darbouxEigenstate φ s s) (Set.Icc c₁ c₂))
    (hne : ∀ y ∈ Set.Icc c₁ c₂, darbouxEigenstate φ s s y ≠ 0)
    (hI : I s = cumulativeSqFinite (darbouxEigenstate φ s s) c₁)
    (hlam : lam s ∉ Set.Icc (-cumulativeSqFinite (darbouxEigenstate φ s s) c₁ c₂) 0) :
    ∀ x ∈ Set.Icc c₁ c₂, virtualStateSingle φ I lam s x ≠ 0 := by
  intro x hx
  rw [virtualStateSingle_def, hI]
  exact div_ne_zero (cumulativeSqFinite_add_lam_ne_zero hx.1 hx.2 hcont hlam) (hne x hx)

/-- Nonvanishing of `virtualStateSingle φ I lam s` on `ℝ` whenever
`lam s ∉ [-∫ y, (φ_s^(s) y)^2, 0]`. -/
theorem virtualStateSingle_ne_zero_of_notMem_Icc_univ {φ I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ} {s : ℕ}
    (hne : ∀ y : ℝ, darbouxEigenstate φ s s y ≠ 0)
    (hint : MeasureTheory.Integrable (fun y ↦ (darbouxEigenstate φ s s y) ^ 2))
    (hI : I s = cumulativeSqUniv (darbouxEigenstate φ s s))
    (hlam : lam s ∉ Set.Icc (-∫ y : ℝ, (darbouxEigenstate φ s s y) ^ 2) 0) :
    ∀ x : ℝ, virtualStateSingle φ I lam s x ≠ 0 := by
  intro x
  let ψ : ℝ → ℝ := darbouxEigenstate φ s s
  rw [virtualStateSingle_def, hI, cumulativeSqUniv_def]
  refine div_ne_zero ?_ (hne x)
  have hnn : 0 ≤ ∫ y in Set.Iic x, ψ y ^ 2 :=
    MeasureTheory.setIntegral_nonneg measurableSet_Iic fun y _ ↦ sq_nonneg (ψ y)
  have hle : (∫ y in Set.Iic x, ψ y ^ 2) ≤ ∫ y : ℝ, ψ y ^ 2 := by
    simpa using MeasureTheory.setIntegral_mono_set hint.integrableOn
      (Eventually.of_forall fun y ↦ sq_nonneg (ψ y)) (Eventually.of_forall (Set.subset_univ _))
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hlam
  rcases hlam with hlt | hgt <;> linarith

/-- Exact `L^2` squared norm of the reinstated ground state `Φ_s(λ_s)⁻¹` on `[c₁, c₂]`:
`∫ x in c₁..c₂, Φ_s(x; λ_s)⁻¹ ^ 2 = I_s(c₂) / (λ_s * (I_s(c₂) + λ_s))`. -/
theorem inv_virtualStateSingle_sq_integral {φ I : ℕ → ℝ → ℝ}
    {lam : ℕ → ℝ} {s : ℕ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (hcont : ContinuousOn (darbouxEigenstate φ s s) (Set.Icc c₁ c₂))
    (hne : ∀ y ∈ Set.Icc c₁ c₂, darbouxEigenstate φ s s y ≠ 0)
    (hI : I s = cumulativeSqFinite (darbouxEigenstate φ s s) c₁)
    (hlam : lam s ∉ Set.Icc (-cumulativeSqFinite (darbouxEigenstate φ s s) c₁ c₂) 0) :
    (∫ x in c₁..c₂, (virtualStateSingle φ I lam s x)⁻¹ ^ 2) =
      cumulativeSqFinite (darbouxEigenstate φ s s) c₁ c₂ /
        (lam s * (cumulativeSqFinite (darbouxEigenstate φ s s) c₁ c₂ + lam s)) := by
  let ψ : ℝ → ℝ := darbouxEigenstate φ s s
  let J : ℝ → ℝ := fun y ↦ ∫ z in c₁..y, ψ z ^ 2
  have hJ_eq : J = cumulativeSqFinite ψ c₁ := funext fun y ↦ (cumulativeSqFinite_def ψ c₁ y).symm
  have hJ_ne : ∀ x ∈ Set.Icc c₁ c₂, J x + lam s ≠ 0 := fun x hx ↦ by
    rw [hJ_eq]
    exact cumulativeSqFinite_add_lam_ne_zero hx.1 hx.2 hcont hlam
  have hint_sq : IntervalIntegrable (fun y ↦ ψ y ^ 2) volume c₁ c₂ :=
    (hcont.pow 2).intervalIntegrable_of_Icc (μ := volume) hc
  have hJ_cont : ContinuousOn J (Set.Icc c₁ c₂) :=
    (Set.uIcc_of_le hc) ▸
      (intervalIntegral.continuousOn_primitive_interval' hint_sq Set.left_mem_uIcc)
  have hJ_deriv : ∀ x ∈ Set.Ioo c₁ c₂, HasDerivAt J (ψ x ^ 2) x := fun x hx ↦ by
    have hxu : x ∈ Set.uIcc c₁ c₂ := (Set.uIcc_of_le hc).symm ▸ Set.Ioo_subset_Icc_self hx
    have hsm : StronglyMeasurableAtFilter (fun y ↦ ψ y ^ 2) (𝓝 x) := by
      have h1 : StronglyMeasurableAtFilter (fun y ↦ ψ y ^ 2) (𝓝[Set.Icc c₁ c₂] x) :=
        (hcont.pow 2).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
      rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hx.1 hx.2)] at h1
    exact intervalIntegral.integral_hasDerivAt_right
      (hint_sq.mono_set (Set.uIcc_subset_uIcc_left hxu))
      hsm ((hcont.pow 2) x (Set.Ioo_subset_Icc_self hx) |>.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hF_cont : ContinuousOn (fun y ↦ -(1 / (J y + lam s))) (Set.Icc c₁ c₂) :=
    (continuousOn_const.div (hJ_cont.add continuousOn_const) hJ_ne).neg
  have hF_deriv : ∀ x ∈ Set.Ioo c₁ c₂,
      HasDerivAt (fun y ↦ -(1 / (J y + lam s))) (ψ x ^ 2 / (J x + lam s) ^ 2) x := fun x hx ↦ by
    have hne_x : J x + lam s ≠ 0 := hJ_ne x (Set.Ioo_subset_Icc_self hx)
    exact (((hasDerivAt_const x (1 : ℝ)).div ((hJ_deriv x hx).add_const (lam s))
      hne_x).neg).congr_deriv (by ring)
  have hint_integrand : IntervalIntegrable (fun x ↦ ψ x ^ 2 / (J x + lam s) ^ 2)
      volume c₁ c₂ :=
    ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hc
      ((hcont.pow 2).div ((hJ_cont.add continuousOn_const).pow 2)
        fun x hx ↦ pow_ne_zero 2 (hJ_ne x hx))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc hF_cont hF_deriv
    hint_integrand
  have hcongr : (∫ x in c₁..c₂, (virtualStateSingle φ I lam s x)⁻¹ ^ 2) =
      ∫ x in c₁..c₂, ψ x ^ 2 / (J x + lam s) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hc] at hx
    have hψ_ne : ψ x ≠ 0 := hne x hx
    have hJx_ne : J x + lam s ≠ 0 := hJ_ne x hx
    calc (virtualStateSingle φ I lam s x)⁻¹ ^ 2
        = ((J x + lam s) / ψ x)⁻¹ ^ 2 := by rw [virtualStateSingle_def, hI, hJ_eq]
      _ = (ψ x / (J x + lam s)) ^ 2 := by
          congr 1
          rw [eq_div_iff hJx_ne, inv_mul_eq_iff_eq_mul₀ (div_ne_zero hJx_ne hψ_ne),
            div_mul_cancel₀ _ hψ_ne]
      _ = ψ x ^ 2 / (J x + lam s) ^ 2 := div_pow _ _ 2
  rw [hcongr, hftc]
  have hJc₁ : J c₁ = 0 := intervalIntegral.integral_same
  have hlam0 : lam s ≠ 0 := by simpa [hJc₁] using hJ_ne c₁ ⟨le_rfl, hc⟩
  have hJc₂ : J c₂ + lam s ≠ 0 := hJ_ne c₂ ⟨hc, le_rfl⟩
  rw [hJc₁, ← hJ_eq]
  field_simp [hlam0, hJc₂]
  ring

end Papers.arxiv_2506_12939
