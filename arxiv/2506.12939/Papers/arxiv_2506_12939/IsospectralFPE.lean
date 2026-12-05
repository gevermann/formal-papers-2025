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

public import Papers.arxiv_2506_12939.IsospectralSpectrum
public import Papers.arxiv_2506_12939.IsospectralTwoParam
public import Papers.arxiv_2506_12939.IsospectralVirtual

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Parameter Isospectral Fokker–Planck Equations

Formalizes the multi-parameter intertwiner, Fokker–Planck drift and solution transport, and
Ornstein–Uhlenbeck benchmark verification of Section IV (`\ref{n-para}`, `\eqref{An}`,
`\eqref{P_Iso}`, lines 318–335) of Choon-Lin Ho, "Multi-parameter isospectral Fokker-Planck
equations" (`arXiv:2506.12939v1`):

- multi-parameter intertwiner `isoIntertwiner` ($\mathcal{L}_n$): local congruence, scalar
  homogeneity, local additivity, finite-sum linearity (`isoIntertwiner_congr`,
  `isoIntertwiner_smul`, `isoIntertwiner_add`, `isoIntertwiner_finset_sum`), annihilation of
  the lowest $n$ modes (`isoIntertwiner_eq_zero_of_lt`), and identification with
  `isoEigenstate` for $k \ge n$ (`isoEigenstate_ge_eq_isoIntertwiner`, `\eqref{An}`);
- isospectral Fokker–Planck drift `isoDrift` and solution transport `isoFPESolution`
  (`\eqref{P_Iso}`), proved in `isoFPESolution_eq_eigenExpansion` and
  `isoFPESolution_solves_fpe`;
- unconditional domain-authentic multi-parameter Ornstein–Uhlenbeck benchmark verification
  (`ornsteinUhlenbeck_isospectral_witness`) and compiling Ornstein–Uhlenbeck counterexamples
  for the Section IV source discrepancies
  (`darbouxStepAdjoint_virtualStateSingle_ou_counterexample`,
  `darbouxStepOperator_comp_darbouxStepAdjoint_ou_counterexample`,
  `isoFPESolution_prefactor_ou_counterexample`).

## Formalization Notes

- Section IV.A (lines 225–228): states `A^(0)† Φ₀(x; λ₀) = 0` for
  `Φ₀(x; λ₀) = (I₀ + λ₀) / φ₀`; in fact `A^(0)† Φ₀(x; λ₀) = -φ₀(x)`
  (`darbouxStepAdjoint_virtualStateSingle`, counterexample
  `darbouxStepAdjoint_virtualStateSingle_ou_counterexample`), while
  `A^(0) A^(0)† Φ₀ = 0` (`darbouxStepOperator_comp_darbouxStepAdjoint_virtualStateSingle`).
- Section IV.B (line 255): writes `H^(2) = A^(1) A^(1)† = A^(2)† A^(2) + ε₂`, omitting
  `-ε₁` (`darbouxStepOperator_comp_darbouxStepAdjoint`, counterexample
  `darbouxStepOperator_comp_darbouxStepAdjoint_ou_counterexample`).
- Section IV.C (`\eqref{P_Iso}`, line 329): writes outer prefactor `Φ₀` instead of the
  isospectral ground state `Φ₀⁻¹ = \hat{φ}_0^(0)` (`isoFPESolution_solves_fpe`,
  counterexample `isoFPESolution_prefactor_ou_counterexample`).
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

private lemma fin_foldl_nat_succ {α : Type*} (step : α → ℕ → α) (m : ℕ) (x : α) :
    Fin.foldl (m + 1) (fun a j ↦ step a j.val) x =
      step (Fin.foldl m (fun a j ↦ step a j.val) x) m :=
  Fin.foldl_succ_last (fun a j ↦ step a j.val) x

private lemma eventually_crumPrefix_wronskian_ne_zero {φ : ℕ → ℝ → ℝ} {k n : ℕ} {x : ℝ}
    (hkn : k ≤ n) (hφ : ∀ j : Fin n, ContDiffAt ℝ (n + 1 : ℕ) (φ j.val) x)
    (hW : ∀ m ≤ k, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ m ≤ k, ODE.analyticWronskian (crumPrefix φ m) y ≠ 0 := by
  have hall : ∀ m : Fin (k + 1),
      ∀ᶠ y in 𝓝 x, ODE.analyticWronskian (crumPrefix φ m.val) y ≠ 0 := by
    intro m
    have hm : m.val ≤ n := Nat.le_trans (Nat.lt_succ_iff.mp m.isLt) hkn
    have hcd : ContDiffAt ℝ 0 (ODE.analyticWronskian (crumPrefix φ m.val)) x :=
      ODE.contDiffAt_analyticWronskian (n := 0) fun j ↦ by
        rw [crumPrefix_apply]
        exact contDiffAt_of_le_nat
          (hφ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) (by omega)
    exact hcd.continuousAt.eventually_ne (hW m.val (Nat.lt_succ_iff.mp m.isLt))
  filter_upwards [Filter.eventually_all.mpr hall] with y hy m hm
  exact hy ⟨m, Nat.lt_succ_of_le hm⟩

private lemma contDiffAt_reverseDarbouxAdjoint {r : ℕ} {ψ f : ℝ → ℝ} {x : ℝ}
    (hψ : ContDiffAt ℝ (r + 1 : ℕ) ψ x) (hf : ContDiffAt ℝ (r + 1 : ℕ) f x)
    (hψx : ψ x ≠ 0) :
    ContDiffAt ℝ r (reverseDarbouxAdjoint ψ f) x := by
  let g : ℝ → ℝ := fun y ↦ (ψ y)⁻¹
  have hg : ContDiffAt ℝ (r + 1 : ℕ) g x := hψ.inv hψx
  have hgx : g x ≠ 0 := inv_ne_zero hψx
  have hfn : reverseDarbouxAdjoint ψ f = fun y ↦ -deriv f y - (deriv g y / g y) * f y :=
    funext fun y ↦ by rw [reverseDarbouxAdjoint_def, logDarbouxRaise_def]
  rw [hfn]
  exact (hf.derivWithin (m := r) (by simp)).neg.sub
    (((hg.derivWithin (m := r) (by simp)).div
      (contDiffAt_of_le_nat hg (Nat.le_succ r)) hgx).mul
      (contDiffAt_of_le_nat hf (Nat.le_succ r)))

private lemma contDiffAt_two_deriv_log_abs {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hx : f x ≠ 0) :
    ContDiffAt ℝ 1 (fun y ↦ 2 * deriv (fun z ↦ Real.log |f z|) y) x := by
  have hlog : (fun z ↦ Real.log |f z|) = fun z ↦ (1 / 2 : ℝ) * Real.log (f z ^ 2) :=
    funext fun z ↦ by rw [Real.log_abs, Real.log_pow]; push_cast; ring
  have hcd2 : ContDiffAt ℝ 2 (fun z ↦ Real.log |f z|) x := by
    rw [hlog]
    exact contDiffAt_const.mul ((hf.pow 2).log (pow_ne_zero 2 hx))
  exact contDiffAt_const.mul (hcd2.derivWithin (m := 1) (by norm_num))

private lemma reverseDarbouxAdjoint_congr {ψ₁ ψ₂ f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (hψ : ψ₁ =ᶠ[𝓝 x] ψ₂) (hf : f₁ =ᶠ[𝓝 x] f₂) :
    reverseDarbouxAdjoint ψ₁ f₁ =ᶠ[𝓝 x] reverseDarbouxAdjoint ψ₂ f₂ := by
  have hinv : (fun y ↦ (ψ₁ y)⁻¹) =ᶠ[𝓝 x] fun y ↦ (ψ₂ y)⁻¹ :=
    hψ.mono fun _ hy ↦ congrArg Inv.inv hy
  filter_upwards [hinv.eventuallyEq_nhds, hf.eventuallyEq_nhds] with y hyψ hyf
  rw [reverseDarbouxAdjoint_def, reverseDarbouxAdjoint_def, logDarbouxRaise_def,
    logDarbouxRaise_def, hyψ.eq_of_nhds, hyψ.deriv_eq, hyf.eq_of_nhds, hyf.deriv_eq]

private lemma reverseDarbouxAdjoint_eventuallyEq_zero {ψ f : ℝ → ℝ} {x : ℝ}
    (hf : f =ᶠ[𝓝 x] 0) :
    reverseDarbouxAdjoint ψ f =ᶠ[𝓝 x] 0 := by
  filter_upwards [hf.eventuallyEq_nhds] with y hy
  rw [reverseDarbouxAdjoint_def, logDarbouxRaise_def, hy.deriv_eq, hy.eq_of_nhds]
  simp

private lemma reverseDarbouxAdjoint_smul (ψ : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    reverseDarbouxAdjoint ψ (fun y ↦ c * f y) x = c * reverseDarbouxAdjoint ψ f x := by
  rw [reverseDarbouxAdjoint_def, reverseDarbouxAdjoint_def, logDarbouxRaise_def,
    logDarbouxRaise_def, deriv_const_mul_field]
  ring

private lemma reverseDarbouxAdjoint_add {ψ f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    reverseDarbouxAdjoint ψ (fun y ↦ f y + g y) x =
      reverseDarbouxAdjoint ψ f x + reverseDarbouxAdjoint ψ g x := by
  rw [reverseDarbouxAdjoint_def, reverseDarbouxAdjoint_def, reverseDarbouxAdjoint_def,
    logDarbouxRaise_def, logDarbouxRaise_def, logDarbouxRaise_def, deriv_fun_add hf hg]
  ring

/-! ### 1. Multi-Parameter Intertwiner `\mathcal{L}_n` and Annihilation of Lowest Modes -/

private noncomputable def isoIntertwinerPrefix (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n m : ℕ)
    (f : ℝ → ℝ) : ℝ → ℝ :=
  Fin.foldl m
    (fun g j ↦ reverseDarbouxAdjoint (isoVirtualState φ I lam (n - 1 - j.val) j.val) g)
    (iteratedDarboux φ n f)

private lemma isoIntertwinerPrefix_zero (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ)
    (f : ℝ → ℝ) :
    isoIntertwinerPrefix φ I lam n 0 f = iteratedDarboux φ n f := rfl

private lemma isoIntertwinerPrefix_succ (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n m : ℕ)
    (f : ℝ → ℝ) :
    isoIntertwinerPrefix φ I lam n (m + 1) f =
      reverseDarbouxAdjoint (isoVirtualState φ I lam (n - 1 - m) m)
        (isoIntertwinerPrefix φ I lam n m f) :=
  fin_foldl_nat_succ
    (fun g q ↦ reverseDarbouxAdjoint (isoVirtualState φ I lam (n - 1 - q) q) g) m
    (iteratedDarboux φ n f)

/-- Local congruence of `isoIntertwiner` under neighborhood equality `f =ᶠ[𝓝 x] g`. -/
theorem isoIntertwiner_congr (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ)
    {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    isoIntertwiner φ I lam n f =ᶠ[𝓝 x] isoIntertwiner φ I lam n g := by
  have hprefix : ∀ m, isoIntertwinerPrefix φ I lam n m f =ᶠ[𝓝 x]
      isoIntertwinerPrefix φ I lam n m g := by
    intro m
    induction m with
    | zero => exact iteratedDarboux_congr φ h
    | succ m ihm =>
      rw [isoIntertwinerPrefix_succ, isoIntertwinerPrefix_succ]
      exact reverseDarbouxAdjoint_congr EventuallyEq.rfl ihm
  exact hprefix n

/-- Scalar homogeneity of `isoIntertwiner`: `\mathcal{L}_n (c f)(x) = c \mathcal{L}_n f(x)`. -/
theorem isoIntertwiner_smul (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ)
    (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    isoIntertwiner φ I lam n (fun y ↦ c * f y) x = c * isoIntertwiner φ I lam n f x := by
  have hprefix : ∀ m y, isoIntertwinerPrefix φ I lam n m (fun z ↦ c * f z) y =
      c * isoIntertwinerPrefix φ I lam n m f y := by
    intro m
    induction m with
    | zero => exact iteratedDarboux_smul φ n c f
    | succ m ihm =>
      intro y
      rw [isoIntertwinerPrefix_succ, isoIntertwinerPrefix_succ,
        show isoIntertwinerPrefix φ I lam n m (fun z ↦ c * f z) =
          fun z ↦ c * isoIntertwinerPrefix φ I lam n m f z from funext ihm,
        reverseDarbouxAdjoint_smul]
  exact hprefix n x

private lemma contDiffAt_isoIntertwinerPrefix {φ I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ}
    {n m : ℕ} {f : ℝ → ℝ} {x : ℝ} (hmn : m ≤ n)
    (hφ : ∀ j : Fin n, ContDiffAt ℝ (2 * n + 2 : ℕ) (φ j.val) x)
    (hf : ContDiffAt ℝ (2 * n + 1 : ℕ) f x)
    (hW : ∀ m' ≤ n, ODE.analyticWronskian (crumPrefix φ m') x ≠ 0)
    (hI : ∀ s : Fin n, ∀ᶠ y in 𝓝 x,
      HasDerivAt (I s.val) ((darbouxEigenstate φ s.val s.val y) ^ 2) y)
    (hΦ : ∀ s r, s + r < n → isoVirtualState φ I lam s r x ≠ 0) :
    ContDiffAt ℝ (n + 1 - m : ℕ) (isoIntertwinerPrefix φ I lam n m f) x := by
  induction m with
  | zero =>
    rw [isoIntertwinerPrefix_zero]
    exact contDiffAt_iteratedDarboux
      (fun j ↦ contDiffAt_of_le_nat (hφ j) (by omega))
      (contDiffAt_of_le_nat hf (by omega)) hW
  | succ m ihm =>
    have hcd_m := ihm (by omega)
    obtain ⟨s, hs_add⟩ : ∃ s : ℕ, s + m + 1 = n := ⟨n - 1 - m, by omega⟩
    have hs_eq : n - 1 - m = s := by omega
    have hψ_cd : ContDiffAt ℝ (s + 3 : ℕ) (isoVirtualState φ I lam s m) x :=
      contDiffAt_isoVirtualState (φ := φ) (I := I) (lam := lam) (s := s) (r := m) (x := x)
        (fun j ↦ contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
        (fun m' hm' ↦ hW m' (by omega))
        (fun q hq ↦ hI ⟨q, by omega⟩)
        (fun s' r' hlt ↦ hΦ s' r' (by
          rcases hlt with h1 | ⟨h1, _⟩ <;> omega))
    have hψ_ne : isoVirtualState φ I lam s m x ≠ 0 := hΦ s m (by omega)
    rw [isoIntertwinerPrefix_succ, hs_eq]
    exact contDiffAt_reverseDarbouxAdjoint
      (contDiffAt_of_le_nat hψ_cd (by omega))
      (contDiffAt_of_le_nat hcd_m (by omega)) hψ_ne

/-- Local additivity of `isoIntertwiner` on `C^(2n + 1)` functions at `x`. -/
theorem isoIntertwiner_add {φ I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ} {n : ℕ}
    {f g : ℝ → ℝ} {x : ℝ}
    (hφ : ∀ j : Fin n, ContDiffAt ℝ (2 * n + 2 : ℕ) (φ j.val) x)
    (hf : ContDiffAt ℝ (2 * n + 1 : ℕ) f x)
    (hg : ContDiffAt ℝ (2 * n + 1 : ℕ) g x)
    (hW : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0)
    (hI : ∀ s : Fin n, ∀ᶠ y in 𝓝 x,
      HasDerivAt (I s.val) ((darbouxEigenstate φ s.val s.val y) ^ 2) y)
    (hΦ : ∀ s r, s + r < n → isoVirtualState φ I lam s r x ≠ 0) :
    isoIntertwiner φ I lam n (fun y ↦ f y + g y) =ᶠ[𝓝 x]
      fun y ↦ isoIntertwiner φ I lam n f y + isoIntertwiner φ I lam n g y := by
  have hprefix : ∀ m ≤ n,
      isoIntertwinerPrefix φ I lam n m (fun y ↦ f y + g y) =ᶠ[𝓝 x]
        fun y ↦ isoIntertwinerPrefix φ I lam n m f y + isoIntertwinerPrefix φ I lam n m g y := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [isoIntertwinerPrefix_zero, isoIntertwinerPrefix_zero, isoIntertwinerPrefix_zero]
      exact iteratedDarboux_add
        (fun j ↦ contDiffAt_of_le_nat (hφ j) (by omega))
        (contDiffAt_of_le_nat hf (by omega))
        (contDiffAt_of_le_nat hg (by omega)) hW
    | succ m ihm =>
      intro hm
      have hih := ihm (by omega)
      have hcd_f : ContDiffAt ℝ 1 (isoIntertwinerPrefix φ I lam n m f) x :=
        contDiffAt_of_le_nat (contDiffAt_isoIntertwinerPrefix (by omega) hφ hf hW hI hΦ) (by omega)
      have hcd_g : ContDiffAt ℝ 1 (isoIntertwinerPrefix φ I lam n m g) x :=
        contDiffAt_of_le_nat (contDiffAt_isoIntertwinerPrefix (by omega) hφ hg hW hI hΦ) (by omega)
      rw [isoIntertwinerPrefix_succ, isoIntertwinerPrefix_succ, isoIntertwinerPrefix_succ]
      refine (reverseDarbouxAdjoint_congr EventuallyEq.rfl hih).trans ?_
      filter_upwards [eventually_contDiffAt_of_nat hcd_f, eventually_contDiffAt_of_nat hcd_g]
        with y hyf hyg
      exact reverseDarbouxAdjoint_add
        (hyf.differentiableAt (by simp)) (hyg.differentiableAt (by simp))
  exact hprefix n le_rfl

/-- Finite-sum linearity of `isoIntertwiner` on `C^(2n + 1)` summands at `x`. -/
theorem isoIntertwiner_finset_sum {ι : Type*} (s : Finset ι) {φ I : ℕ → ℝ → ℝ}
    {lam : ℕ → ℝ} {f : ι → ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hφ : ∀ j : Fin n, ContDiffAt ℝ (2 * n + 2 : ℕ) (φ j.val) x)
    (hW : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0)
    (hI : ∀ s' : Fin n, ∀ᶠ y in 𝓝 x,
      HasDerivAt (I s'.val) ((darbouxEigenstate φ s'.val s'.val y) ^ 2) y)
    (hΦ : ∀ s' r, s' + r < n → isoVirtualState φ I lam s' r x ≠ 0)
    (hf : ∀ k ∈ s, ContDiffAt ℝ (2 * n + 1 : ℕ) (f k) x) :
    isoIntertwiner φ I lam n (fun y ↦ ∑ k ∈ s, f k y) x =
      ∑ k ∈ s, isoIntertwiner φ I lam n (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isoIntertwiner_smul φ I lam n 0 (fun _ ↦ 0) x
  | @insert a s ha ih =>
    have hsum_cd : ContDiffAt ℝ (2 * n + 1 : ℕ) (fun y ↦ ∑ k ∈ s, f k y) x :=
      ContDiffAt.sum fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert ha]
    rw [(isoIntertwiner_add hφ (hf a (Finset.mem_insert_self a s)) hsum_cd hW hI hΦ).eq_of_nhds,
      ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))]

/-- Annihilation `\mathcal{L}_n \phi_k(x) = 0` of the lowest `n` eigenstates `k < n`. -/
theorem isoIntertwiner_eq_zero_of_lt {φ I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ} {k n : ℕ} {x : ℝ}
    (hkn : k < n)
    (hφ : ∀ j : Fin n, ContDiffAt ℝ (n + 1 : ℕ) (φ j.val) x)
    (hW : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) :
    isoIntertwiner φ I lam n (φ k) x = 0 := by
  have hev0 : iteratedDarboux φ n (φ k) =ᶠ[𝓝 x] 0 := by
    have hφ_ev : ∀ᶠ y in 𝓝 x, ∀ j : Fin n, ContDiffAt ℝ (n + 1 : ℕ) (φ j.val) y :=
      Filter.eventually_all.mpr fun j ↦ eventually_contDiffAt_of_nat (hφ j)
    have hW_ev := eventually_crumPrefix_wronskian_ne_zero le_rfl hφ hW
    filter_upwards [hφ_ev, hW_ev] with y hyφ hyW
    exact iteratedDarboux_eq_zero_of_lt hkn
      (fun j ↦ contDiffAt_of_le_nat (hyφ ⟨j.val, by omega⟩) (by omega))
      (fun m hm ↦ hyW m (by omega))
  have hprefix : ∀ m, isoIntertwinerPrefix φ I lam n m (φ k) =ᶠ[𝓝 x] 0 := by
    intro m
    induction m with
    | zero => exact hev0
    | succ m ihm =>
      rw [isoIntertwinerPrefix_succ]
      exact reverseDarbouxAdjoint_eventuallyEq_zero ihm
  exact (hprefix n).eq_of_nhds

/-- Identification `\hat{\phi}_k^{(0)}(x) = \mathcal{L}_n \phi_k(x)` for `k ≥ n` (`\eqref{An}`). -/
theorem isoEigenstate_ge_eq_isoIntertwiner {φ I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ}
    {n k : ℕ} {x : ℝ} (hnk : n ≤ k) :
    isoEigenstate φ I lam n k x = isoIntertwiner φ I lam n (φ k) x := by
  have hprefix : ∀ m ≤ n, isoIntermEigenstate φ I lam n m k =
      isoIntertwinerPrefix φ I lam n m (φ k) := by
    intro m
    induction m with
    | zero =>
      intro _
      ext y
      rw [isoIntermEigenstate_zero, isoIntertwinerPrefix_zero, iteratedDarboux_eigenstate]
    | succ m ihm =>
      intro hm
      have hne : k ≠ n - (m + 1) := by omega
      have hidx : n - (m + 1) = n - 1 - m := by omega
      ext y
      rw [isoIntermEigenstate_succ]
      split_ifs with h
      · exact absurd h hne
      · rw [isoIntertwinerPrefix_succ, hidx, ihm (by omega)]
  exact congrFun (hprefix n le_rfl) x

/-! ### 2. Isospectral Fokker–Planck Drift and Solution Transport (`\eqref{P_Iso}`) -/

/-- Eigenfunction-expansion form of the `n`-parameter isospectral FPE solution `\eqref{P_Iso}`:
`\hat{P}^{(n)}(x, t) = \hat{\phi}_0^{(0)}(x)
  \sum_{k = 0}^{N - 1} c_k \hat{\phi}_k^{(0)}(x) \exp(-\epsilon_k t)`. -/
theorem isoFPESolution_eq_eigenExpansion {φ : ℕ → ℝ → ℝ} {ε : ℕ → ℝ} {I : ℕ → ℝ → ℝ}
    {lam c : ℕ → ℝ} {n N : ℕ} {x t : ℝ}
    (hφ : ∀ j : Fin n, ContDiffAt ℝ (2 * n + 2 : ℕ) (φ j.val) x)
    (hφ_ico : ∀ k ∈ Finset.Ico n N, ContDiffAt ℝ (2 * n + 1 : ℕ) (φ k) x)
    (hW : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0)
    (hI : ∀ s : Fin n, ∀ᶠ y in 𝓝 x,
      HasDerivAt (I s.val) ((darbouxEigenstate φ s.val s.val y) ^ 2) y)
    (hΦ : ∀ s r, s + r < n → isoVirtualState φ I lam s r x ≠ 0) :
    isoFPESolution φ ε I lam c n N x t =
      isoEigenstate φ I lam n 0 x *
        ∑ k ∈ Finset.range N, c k * isoEigenstate φ I lam n k x * Real.exp (-ε k * t) := by
  rw [isoFPESolution_def]
  have hsum_eq :
      isoIntertwiner φ I lam n
          (fun y ↦ ∑ k ∈ Finset.Ico n N, c k * φ k y * Real.exp (-ε k * t)) x =
        ∑ k ∈ Finset.Ico n N, c k * isoEigenstate φ I lam n k x * Real.exp (-ε k * t) := by
    have hfn : (fun y ↦ ∑ k ∈ Finset.Ico n N, c k * φ k y * Real.exp (-ε k * t)) =
        fun y ↦ ∑ k ∈ Finset.Ico n N, (c k * Real.exp (-ε k * t)) * φ k y :=
      funext fun y ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfn, isoIntertwiner_finset_sum (Finset.Ico n N) hφ hW hI hΦ
      (fun k hk ↦ contDiffAt_const.mul (hφ_ico k hk))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hnk : n ≤ k := (Finset.mem_Ico.mp hk).1
    rw [isoIntertwiner_smul, isoEigenstate_ge_eq_isoIntertwiner hnk]
    ring
  rw [hsum_eq]
  congr 1
  rcases le_or_gt n N with hnN | hNlt
  · rw [min_eq_left hnN, Finset.sum_range_add_sum_Ico _ hnN]
  · have hmin : min n N = N := min_eq_right hNlt.le
    have hico : Finset.Ico n N = ∅ := Finset.Ico_eq_empty_of_le hNlt.le
    rw [hmin, hico, Finset.sum_empty, add_zero]

/-- Forward Fokker–Planck PDE verification for `\hat{P}^{(n)}(x, t)` (`\eqref{P_Iso}`):
`\partial_t \hat{P}^{(n)}(x, t) = [-\partial_x D^{(n)}(x) + \partial_x^2] \hat{P}^{(n)}(x, t)`
with `D^{(n)}(x) = 2 (\log |\hat{\phi}_0^{(0)}|)'(x)`. -/
theorem isoFPESolution_solves_fpe {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
    {ε : ℕ → ℝ} {I : ℕ → ℝ → ℝ} {lam c : ℕ → ℝ} {n N : ℕ} {x t : ℝ}
    (hε₀ : ε 0 = 0)
    (hφ : ∀ j : Fin n, ContDiffAt ℝ (2 * n + 2 : ℕ) (φ j.val) x)
    (hφ_range : ∀ k ∈ Finset.range N, ContDiffAt ℝ (2 * n + 2 : ℕ) (φ k) x)
    (heig : ∀ j : Fin n,
      ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 x] fun y ↦ ε j.val * φ j.val y)
    (heig_range : ∀ k ∈ Finset.range N,
      ODE.schrodingerOp U (φ k) =ᶠ[𝓝 x] fun y ↦ ε k * φ k y)
    (hW : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0)
    (hI : ∀ s : Fin n, ∀ᶠ y in 𝓝 x,
      HasDerivAt (I s.val) ((darbouxEigenstate φ s.val s.val y) ^ 2) y)
    (hΦ : ∀ s r, s + r < n → isoVirtualState φ I lam s r x ≠ 0)
    (h0_ne : isoEigenstate φ I lam n 0 x ≠ 0) :
    deriv (fun s ↦ isoFPESolution φ ε I lam c n N x s) t =
      fpeOp (isoDrift φ I lam n) (fun y ↦ isoFPESolution φ ε I lam c n N y t) x := by
  have hφ' : ∀ j : Fin n, ContDiffAt ℝ (2 * n + 1 : ℕ) (φ j.val) x :=
    fun j ↦ contDiffAt_of_le_nat (hφ j) (by omega)
  have hφ_ico : ∀ k ∈ Finset.Ico n N, ContDiffAt ℝ (2 * n + 1 : ℕ) (φ k) x :=
    fun k hk ↦ contDiffAt_of_le_nat (hφ_range k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2))
      (by omega)
  have hLHS : deriv (fun s ↦ isoFPESolution φ ε I lam c n N x s) t =
      ∑ k ∈ Finset.range N, c k * (-ε k *
        (isoEigenstate φ I lam n 0 x * isoEigenstate φ I lam n k x)) * Real.exp (-ε k * t) := by
    have hfn : (fun s ↦ isoFPESolution φ ε I lam c n N x s) =
        fun s ↦ ∑ k ∈ Finset.range N,
          (c k * (isoEigenstate φ I lam n 0 x * isoEigenstate φ I lam n k x)) *
            Real.exp (-ε k * s) := funext fun s ↦ by
      rw [isoFPESolution_eq_eigenExpansion hφ hφ_ico hW hI hΦ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hd : HasDerivAt
        (fun s ↦ ∑ k ∈ Finset.range N,
          (c k * (isoEigenstate φ I lam n 0 x * isoEigenstate φ I lam n k x)) *
            Real.exp (-ε k * s))
        (∑ k ∈ Finset.range N,
          (c k * (isoEigenstate φ I lam n 0 x * isoEigenstate φ I lam n k x)) *
            (Real.exp (-ε k * t) * (-ε k))) t :=
      HasDerivAt.fun_sum fun k _ ↦
        (((Real.hasDerivAt_exp (-ε k * t)).comp t ((hasDerivAt_id t).const_mul (-ε k))).congr_deriv
          (by ring)).const_mul _
    rw [hfn, hd.deriv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hΦ_ev : ∀ᶠ y in 𝓝 x, ∀ s r, s + r < n → isoVirtualState φ I lam s r y ≠ 0 := by
    have hpair : ∀ p : Fin n × Fin n,
        ∀ᶠ y in 𝓝 x, p.1.val + p.2.val < n → isoVirtualState φ I lam p.1.val p.2.val y ≠ 0 := by
      rintro ⟨⟨s, hs⟩, ⟨r, hr⟩⟩
      by_cases hlt : s + r < n
      · have hcd := contDiffAt_isoVirtualState (φ := φ) (I := I) (lam := lam)
          (s := s) (r := r) (x := x)
          (fun j ↦ contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
          (fun m' hm' ↦ hW m' (by omega))
          (fun q hq ↦ hI ⟨q, by omega⟩)
          (fun s' r' h'' ↦ hΦ s' r' (by
            rcases h'' with h1 | ⟨h1, _⟩ <;> omega))
        exact (hcd.continuousAt.eventually_ne (hΦ s r hlt)).mono fun y hy _ ↦ hy
      · exact Eventually.of_forall fun _ hbad ↦ absurd hbad hlt
    filter_upwards [Filter.eventually_all.mpr hpair] with y hy s r hlt
    exact hy (⟨s, by omega⟩, ⟨r, by omega⟩) hlt
  have hev_P : (fun y ↦ isoFPESolution φ ε I lam c n N y t) =ᶠ[𝓝 x]
      fun y ↦ ∑ k ∈ Finset.range N,
        (c k * Real.exp (-ε k * t)) *
          (isoEigenstate φ I lam n 0 y * isoEigenstate φ I lam n k y) := by
    have hφ_ev : ∀ᶠ y in 𝓝 x, ∀ j : Fin n, ContDiffAt ℝ (2 * n + 2 : ℕ) (φ j.val) y :=
      Filter.eventually_all.mpr fun j ↦ eventually_contDiffAt_of_nat (hφ j)
    have hico_ev : ∀ᶠ y in 𝓝 x,
        ∀ k ∈ Finset.Ico n N, ContDiffAt ℝ (2 * n + 1 : ℕ) (φ k) y :=
      (Filter.eventually_all_finset (Finset.Ico n N)).mpr fun k hk ↦
        eventually_contDiffAt_of_nat (hφ_ico k hk)
    have hW_ev := eventually_crumPrefix_wronskian_ne_zero le_rfl
      (fun j ↦ contDiffAt_of_le_nat (m := n + 1) (hφ j) (by omega)) hW
    have hI_ev : ∀ᶠ y in 𝓝 x, ∀ s : Fin n,
        ∀ᶠ z in 𝓝 y, HasDerivAt (I s.val) ((darbouxEigenstate φ s.val s.val z) ^ 2) z := by
      have hfin : ∀ s : Fin n,
          ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y,
            HasDerivAt (I s.val) ((darbouxEigenstate φ s.val s.val z) ^ 2) z :=
        fun s ↦ (hI s).eventually_nhds
      filter_upwards [Filter.eventually_all.mpr hfin] with y hy s
      exact hy s
    filter_upwards [hφ_ev, hico_ev, hW_ev, hI_ev, hΦ_ev] with y hyφ hyico hyW hyI hyΦ
    rw [isoFPESolution_eq_eigenExpansion hyφ hyico hyW hyI hyΦ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  by_cases hN0 : N = 0
  · subst hN0
    have hzero_fn : ∀ y s, isoFPESolution φ ε I lam c n 0 y s = 0 := fun y s ↦ by
      rw [isoFPESolution_def, min_zero, Finset.range_zero, Finset.sum_empty,
        Finset.Ico_eq_empty_of_le (Nat.zero_le n)]
      have h0 : (fun z : ℝ ↦ ∑ k ∈ (∅ : Finset ℕ), c k * φ k z * Real.exp (-ε k * s)) =
          fun _ ↦ 0 := funext fun _ ↦ Finset.sum_empty
      rw [h0]
      have him : isoIntertwiner φ I lam n (fun _ : ℝ ↦ 0) y = 0 := by
        simpa using isoIntertwiner_smul φ I lam n 0 (fun _ ↦ 0) y
      rw [him, add_zero, mul_zero]
    have h0t : (fun s ↦ isoFPESolution φ ε I lam c n 0 x s) = fun _ ↦ 0 :=
      funext fun s ↦ hzero_fn x s
    have h0x : (fun y ↦ isoFPESolution φ ε I lam c n 0 y t) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Eventually.of_forall fun y ↦ hzero_fn y t
    rw [h0t, deriv_const, fpeOp_congr EventuallyEq.rfl h0x]
    simp
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hφ0_cd : ContDiffAt ℝ (2 * n + 2 : ℕ) (φ 0) x :=
      hφ_range 0 (Finset.mem_range.mpr hNpos)
    have heig0_orig : ODE.schrodingerOp U (φ 0) =ᶠ[𝓝 x] fun y ↦ ε 0 * φ 0 y :=
      heig_range 0 (Finset.mem_range.mpr hNpos)
    have h0_cd : ContDiffAt ℝ 2 (isoEigenstate φ I lam n 0) x :=
      contDiffAt_of_le_nat (m := 2)
        (contDiffAt_isoIntermEigenstate le_rfl hφ hφ0_cd hW hI hΦ) (by omega)
    have hD_cd : ContDiffAt ℝ 1 (isoDrift φ I lam n) x := by
      rw [show isoDrift φ I lam n =
        fun y ↦ 2 * deriv (fun z ↦ Real.log |isoEigenstate φ I lam n 0 z|) y from
        funext (isoDrift_def φ I lam n)]
      exact contDiffAt_two_deriv_log_abs h0_cd h0_ne
    have hmode_cd : ∀ k ∈ Finset.range N,
        ContDiffAt ℝ 2 (fun y ↦ (c k * Real.exp (-ε k * t)) *
          (isoEigenstate φ I lam n 0 y * isoEigenstate φ I lam n k y)) x := fun k hk ↦ by
      have hk_cd : ContDiffAt ℝ 2 (isoEigenstate φ I lam n k) x :=
        contDiffAt_of_le_nat (m := 2)
          (contDiffAt_isoIntermEigenstate le_rfl hφ (hφ_range k hk) hW hI hΦ) (by omega)
      exact contDiffAt_const.mul (h0_cd.mul hk_cd)
    have heig0 : ODE.schrodingerOp (isoPotential U φ ε I lam n) (isoEigenstate φ I lam n 0) x =
        0 * isoEigenstate φ I lam n 0 x := by
      have h := schrodingerOp_isoPotential_eigen hφ hφ0_cd heig heig0_orig hW hI hΦ
      simpa [hε₀] using h
    have hD : isoDrift φ I lam n =
        fun y ↦ 2 * deriv (fun z ↦ Real.log |isoEigenstate φ I lam n 0 z|) y :=
      funext (isoDrift_def φ I lam n)
    rw [hLHS, fpeOp_congr EventuallyEq.rfl hev_P,
      fpeOp_finset_sum (Finset.range N) hD_cd hmode_cd]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_cd : ContDiffAt ℝ 2 (isoEigenstate φ I lam n k) x :=
      contDiffAt_of_le_nat (m := 2)
        (contDiffAt_isoIntermEigenstate le_rfl hφ (hφ_range k hk) hW hI hΦ) (by omega)
    have heigk : ODE.schrodingerOp (isoPotential U φ ε I lam n) (isoEigenstate φ I lam n k) x =
        ε k * isoEigenstate φ I lam n k x := by
      have h := schrodingerOp_isoPotential_eigen hφ (hφ_range k hk) heig (heig_range k hk) hW hI hΦ
      simpa [hε₀] using h
    rw [fpeOp_smul, hD, fpeOp_two_deriv_log_abs_mul_eigen h0_cd hk_cd h0_ne heig0 heigk]
    ring

/-! ### 3. Domain-Authentic Multi-Parameter Ornstein–Uhlenbeck Benchmark Witness -/

private lemma hasDerivAt_gauss_half_sq' (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.exp (-(z ^ 2 / 2)))
      (-y * Real.exp (-(y ^ 2 / 2))) y := by
  have hg : HasDerivAt (fun z : ℝ ↦ -(z ^ 2 / 2)) (-y) y :=
    (((hasDerivAt_pow 2 y).div_const 2).neg :
      HasDerivAt (fun z : ℝ ↦ -(z ^ 2 / 2)) _ y).congr_deriv (by ring)
  have hd := (Real.hasDerivAt_exp (-(y ^ 2 / 2))).comp y hg
  rw [mul_comm] at hd
  exact hd

private lemma deriv_gauss_half_sq' :
    deriv (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) =
      fun y ↦ -y * Real.exp (-(y ^ 2 / 2)) :=
  funext fun y ↦ (hasDerivAt_gauss_half_sq' y).deriv

private lemma deriv_poly_mul_gauss' (p : ℝ → ℝ) (hp : Differentiable ℝ p) :
    deriv (fun y ↦ p y * Real.exp (-(y ^ 2 / 2))) =
      fun y ↦ (deriv p y - y * p y) * Real.exp (-(y ^ 2 / 2)) := by
  ext y
  exact ((hp y).hasDerivAt.fun_mul (hasDerivAt_gauss_half_sq' y)).deriv.trans (by ring)

/-- Benchmark Ornstein–Uhlenbeck Hermite–Gaussian eigenfunctions `φ_k`. -/
noncomputable def ouBasis (k : ℕ) (y : ℝ) : ℝ :=
  match k with
  | 0 => Real.exp (-(y ^ 2 / 2))
  | 1 => y * Real.exp (-(y ^ 2 / 2))
  | _ => (2 * y ^ 2 - 1) * Real.exp (-(y ^ 2 / 2))

/-- Definitional formula for `ouBasis`. -/
theorem ouBasis_def (k : ℕ) (y : ℝ) :
    ouBasis k y = match k with
      | 0 => Real.exp (-(y ^ 2 / 2))
      | 1 => y * Real.exp (-(y ^ 2 / 2))
      | _ => (2 * y ^ 2 - 1) * Real.exp (-(y ^ 2 / 2)) := rfl

/-- Pointwise evaluation of `ouBasis`. -/
@[simp, grind =]
theorem ouBasis_apply (k : ℕ) (y : ℝ) :
    ouBasis k y = match k with
      | 0 => Real.exp (-(y ^ 2 / 2))
      | 1 => y * Real.exp (-(y ^ 2 / 2))
      | _ => (2 * y ^ 2 - 1) * Real.exp (-(y ^ 2 / 2)) := rfl

/-- Benchmark Ornstein–Uhlenbeck eigenvalues `ε_k = 2k` (`k ≤ 2`). -/
def ouEigenval (k : ℕ) : ℝ :=
  match k with
  | 0 => 0
  | 1 => 2
  | _ => 4

/-- Definitional formula for `ouEigenval`. -/
theorem ouEigenval_def (k : ℕ) :
    ouEigenval k = match k with
      | 0 => 0
      | 1 => 2
      | _ => 4 := rfl

/-- Pointwise evaluation of `ouEigenval`. -/
@[simp, grind =]
theorem ouEigenval_apply (k : ℕ) :
    ouEigenval k = match k with
      | 0 => 0
      | 1 => 2
      | _ => 4 := rfl

/-- `C^8` smoothness of the Ornstein–Uhlenbeck basis functions `ouBasis k`. -/
theorem contDiff_ouBasis (k : ℕ) : ContDiff ℝ 8 (ouBasis k) := by
  have hg : ContDiff ℝ 8 (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) :=
    ((contDiff_id.pow 2).div_const 2).neg.exp
  rcases k with _ | _ | k
  · exact hg
  · exact contDiff_id.mul hg
  · exact ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const).mul hg

/-- Stationary Schrödinger eigenvalue equation `(-∂_y^2 + y^2 - 1) (ouBasis k) y = 2k (ouBasis k) y`
for `k ≤ 2`. -/
theorem schrodingerOp_ouBasis (k : ℕ) (y : ℝ) :
    ODE.schrodingerOp (fun z : ℝ ↦ z ^ 2 - 1) (ouBasis k) y =
      ouEigenval k * ouBasis k y := by
  let g : ℝ → ℝ := fun z ↦ Real.exp (-(z ^ 2 / 2))
  rcases k with _ | _ | k
  · have hdd0 : deriv (deriv g) y = (y ^ 2 - 1) * g y := by
      rw [deriv_gauss_half_sq']
      have h1 : HasDerivAt (fun z : ℝ ↦ -z) (-1) y := (hasDerivAt_id y).neg.congr_deriv rfl
      exact (h1.fun_mul (hasDerivAt_gauss_half_sq' y)).deriv.trans (by ring)
    rw [ODE.schrodingerOp_def]
    change -deriv (deriv g) y + (y ^ 2 - 1) * g y = 0 * g y
    rw [hdd0]
    ring
  · have hd1 : deriv (ouBasis 1) = fun z ↦ (1 - z ^ 2) * g z := funext fun z ↦ by
      have h := (hasDerivAt_id z).fun_mul (hasDerivAt_gauss_half_sq' z)
      change HasDerivAt (ouBasis 1) (1 * g z + z * (-z * g z)) z at h
      exact h.deriv.trans (by ring)
    have hp1b : Differentiable ℝ (fun z : ℝ ↦ 1 - z ^ 2) :=
      (differentiable_const 1).sub (differentiable_id.pow 2)
    have hp1b' : deriv (fun z : ℝ ↦ 1 - z ^ 2) = fun z ↦ -2 * z := funext fun z ↦
      (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z)).congr_deriv (by ring)).deriv
    have hdd1 : deriv (deriv (ouBasis 1)) = fun z ↦ (z ^ 3 - 3 * z) * g z := by
      rw [hd1, deriv_poly_mul_gauss' _ hp1b, hp1b']
      ext z; ring
    rw [ODE.schrodingerOp_def, hdd1]
    change -((y ^ 3 - 3 * y) * g y) + (y ^ 2 - 1) * (y * g y) = 2 * (y * g y)
    ring
  · have hpk : ouBasis (k + 2) = fun z ↦ (2 * z ^ 2 - 1) * g z := rfl
    have hp2 : Differentiable ℝ (fun z : ℝ ↦ 2 * z ^ 2 - 1) :=
      ((differentiable_const 2).mul (differentiable_id.pow 2)).sub (differentiable_const 1)
    have hp2' : deriv (fun z : ℝ ↦ 2 * z ^ 2 - 1) = fun z ↦ 4 * z := funext fun z ↦
      ((((hasDerivAt_pow 2 z).const_mul 2).sub
        (hasDerivAt_const z (1 : ℝ))).congr_deriv (by ring)).deriv
    have hd2 : deriv (ouBasis (k + 2)) = fun z ↦ (-2 * z ^ 3 + 5 * z) * g z := by
      rw [hpk, deriv_poly_mul_gauss' _ hp2, hp2']
      ext z; ring
    have hp2b : Differentiable ℝ (fun z : ℝ ↦ -2 * z ^ 3 + 5 * z) :=
      ((differentiable_const (-2)).mul (differentiable_id.pow 3)).add
        ((differentiable_const 5).mul differentiable_id)
    have hp2b' : deriv (fun z : ℝ ↦ -2 * z ^ 3 + 5 * z) = fun z ↦ -6 * z ^ 2 + 5 :=
      funext fun z ↦
        ((((hasDerivAt_pow 3 z).const_mul (-2)).add
          ((hasDerivAt_id z).const_mul 5)).congr_deriv (by ring)).deriv
    have hdd2 : deriv (deriv (ouBasis (k + 2))) =
        fun z ↦ (2 * z ^ 4 - 11 * z ^ 2 + 5) * g z := by
      rw [hd2, deriv_poly_mul_gauss' _ hp2b, hp2b']
      ext z; ring
    rw [ODE.schrodingerOp_def, hdd2]
    change -((2 * y ^ 4 - 11 * y ^ 2 + 5) * g y) + (y ^ 2 - 1) * ((2 * y ^ 2 - 1) * g y) =
      4 * ((2 * y ^ 2 - 1) * g y)
    ring

/-- Shape-invariance identity `φ_1^(1) = φ_0` for `ouBasis`. -/
theorem ouBasis_darboux_one_one :
    darbouxEigenstate ouBasis 1 1 = ouBasis 0 := by
  ext y
  rw [show (1 : ℕ) = 0 + 1 from rfl, funext (darbouxEigenstate_succ ouBasis 0 1),
    funext (darbouxEigenstate_zero ouBasis 1), logDarbouxLower_def]
  have hd1 : deriv (ouBasis 1) y = (1 - y ^ 2) * ouBasis 0 y := by
    have h := (hasDerivAt_id y).fun_mul (hasDerivAt_gauss_half_sq' y)
    change HasDerivAt (ouBasis 1) (1 * ouBasis 0 y + y * (-y * ouBasis 0 y)) y at h
    exact h.deriv.trans (by ring)
  have hd0 : deriv (ouBasis 0) y = -y * ouBasis 0 y := (hasDerivAt_gauss_half_sq' y).deriv
  rw [show darbouxEigenstate ouBasis 0 0 = ouBasis 0 from
    funext (darbouxEigenstate_zero ouBasis 0), hd1, hd0]
  have hg_ne : ouBasis 0 y ≠ 0 := (Real.exp_pos _).ne'
  change (1 - y ^ 2) * ouBasis 0 y -
    (-y * ouBasis 0 y / ouBasis 0 y) * (y * ouBasis 0 y) = ouBasis 0 y
  field_simp [hg_ne]
  ring

/-- Nonvanishing of the prefix Wronskians `W_0, W_1, W_2` for `ouBasis`. -/
theorem ouBasis_wronskian_ne_zero (m : ℕ) (hm : m ≤ 2) (y : ℝ) :
    ODE.analyticWronskian (crumPrefix ouBasis m) y ≠ 0 := by
  rcases m with _ | _ | _ | m
  · rw [ODE.analyticWronskian_zero]; exact one_ne_zero
  · rw [ODE.analyticWronskian_one, crumPrefix_apply]; exact (Real.exp_pos _).ne'
  · rw [ODE.analyticWronskian_two, crumPrefix_apply, crumPrefix_apply]
    have hd0 : deriv (ouBasis 0) y = -y * ouBasis 0 y := (hasDerivAt_gauss_half_sq' y).deriv
    have hd1 : deriv (ouBasis 1) y = (1 - y ^ 2) * ouBasis 0 y := by
      have h := (hasDerivAt_id y).fun_mul (hasDerivAt_gauss_half_sq' y)
      change HasDerivAt (ouBasis 1) (1 * ouBasis 0 y + y * (-y * ouBasis 0 y)) y at h
      exact h.deriv.trans (by ring)
    change ouBasis 0 y * deriv (ouBasis 1) y - deriv (ouBasis 0) y * ouBasis 1 y ≠ 0
    rw [hd0, hd1]
    have hval : ouBasis 0 y * ((1 - y ^ 2) * ouBasis 0 y) -
        -y * ouBasis 0 y * (y * ouBasis 0 y) = ouBasis 0 y ^ 2 := by ring
    change ouBasis 0 y * ((1 - y ^ 2) * ouBasis 0 y) -
      -y * ouBasis 0 y * (y * ouBasis 0 y) ≠ 0
    rw [hval]
    exact pow_ne_zero 2 (Real.exp_pos _).ne'
  · omega

/-- Global `L^2` integrability of the Gaussian ground state `exp (-y^2 / 2)`. -/
theorem integrable_ou_gauss_sq :
    MeasureTheory.Integrable (fun y : ℝ ↦ (Real.exp (-(y ^ 2 / 2))) ^ 2) := by
  have h : (fun y : ℝ ↦ (Real.exp (-(y ^ 2 / 2))) ^ 2) = fun y : ℝ ↦ Real.exp (-1 * y ^ 2) := by
    ext y
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [h]
  exact integrable_exp_neg_mul_sq zero_lt_one

private lemma integrable_ou_mul_gauss_sq :
    MeasureTheory.Integrable (fun y : ℝ ↦ (y * Real.exp (-(y ^ 2 / 2))) ^ 2) := by
  have hdom : MeasureTheory.Integrable (fun y : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
  have hcont : Continuous (fun y : ℝ ↦ (y * Real.exp (-(y ^ 2 / 2))) ^ 2) :=
    (continuous_id.mul (Real.continuous_exp.comp ((continuous_id.pow 2).div_const 2).neg)).pow 2
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hexp : y ^ 2 ≤ 2 * Real.exp (y ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (y ^ 2 / 2)]
  calc (y * Real.exp (-(y ^ 2 / 2))) ^ 2
      = y ^ 2 * (Real.exp (-(y ^ 2 / 2))) ^ 2 := by ring
    _ ≤ (2 * Real.exp (y ^ 2 / 2)) * (Real.exp (-(y ^ 2 / 2))) ^ 2 :=
        mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
    _ = 2 * (Real.exp (y ^ 2 / 2) * Real.exp ((2 : ℕ) * -(y ^ 2 / 2))) := by
        rw [← Real.exp_nat_mul]; ring
    _ = 2 * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
        rw [← Real.exp_add]; ring_nf

private lemma integrable_ou_id_mul_gauss_sq :
    MeasureTheory.Integrable (fun y : ℝ ↦ y * (Real.exp (-(y ^ 2 / 2))) ^ 2) := by
  have hdom : MeasureTheory.Integrable
      (fun y : ℝ ↦ (Real.exp (-(y ^ 2 / 2))) ^ 2 + (y * Real.exp (-(y ^ 2 / 2))) ^ 2) :=
    integrable_ou_gauss_sq.add integrable_ou_mul_gauss_sq
  have hcont : Continuous (fun y : ℝ ↦ y * (Real.exp (-(y ^ 2 / 2))) ^ 2) :=
    continuous_id.mul ((Real.continuous_exp.comp ((continuous_id.pow 2).div_const 2).neg).pow 2)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsq : 0 ≤ (1 - |y|) ^ 2 := sq_nonneg (1 - |y|)
  have habs : |y| ≤ 1 + y ^ 2 := by
    have : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith
  calc |y * Real.exp (-(y ^ 2 / 2)) ^ 2|
      = |y| * Real.exp (-(y ^ 2 / 2)) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.exp _))]
    _ ≤ (1 + y ^ 2) * Real.exp (-(y ^ 2 / 2)) ^ 2 :=
        mul_le_mul_of_nonneg_right habs (sq_nonneg _)
    _ = Real.exp (-(y ^ 2 / 2)) ^ 2 + (y * Real.exp (-(y ^ 2 / 2))) ^ 2 := by ring

private lemma tendsto_exp_neg_sq_atBot :
    Filter.Tendsto (fun a : ℝ ↦ Real.exp (-a ^ 2)) Filter.atBot (𝓝 0) := by
  have h1 : Filter.Tendsto (fun a : ℝ ↦ |a|) Filter.atBot Filter.atTop := tendsto_abs_atBot_atTop
  have h2 : Filter.Tendsto (fun a : ℝ ↦ -(|a| ^ 2)) Filter.atBot Filter.atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num) |>.comp h1)
  have h3 : (fun a : ℝ ↦ Real.exp (-a ^ 2)) = fun a : ℝ ↦ Real.exp (-(|a| ^ 2)) := by
    ext a; rw [sq_abs]
  rw [h3]
  exact Real.tendsto_exp_atBot.comp h2

private lemma tendsto_id_mul_exp_neg_sq_atBot :
    Filter.Tendsto (fun a : ℝ ↦ a * Real.exp (-a ^ 2)) Filter.atBot (𝓝 0) := by
  have hbound : ∀ᶠ a : ℝ in Filter.atBot,
      |a * Real.exp (-a ^ 2)| ≤ Real.exp (-(1 / 2 : ℝ) * a ^ 2) := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with a ha
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_of_nonpos ha]
    have h1 : -a ≤ Real.exp (a ^ 2 / 2) := by
      have hsq : 0 ≤ (a + 1) ^ 2 := sq_nonneg (a + 1)
      have hle : -a ≤ a ^ 2 / 2 + 1 := by linarith
      exact hle.trans (Real.add_one_le_exp (a ^ 2 / 2))
    calc (-a) * Real.exp (-a ^ 2)
        ≤ Real.exp (a ^ 2 / 2) * Real.exp (-a ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-(1 / 2 : ℝ) * a ^ 2) := by
          rw [← Real.exp_add]; ring_nf
  have h0 : Filter.Tendsto (fun a : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * a ^ 2)) Filter.atBot (𝓝 0) := by
    have h1 : Filter.Tendsto (fun a : ℝ ↦ |a|) Filter.atBot Filter.atTop := tendsto_abs_atBot_atTop
    have h2 : Filter.Tendsto (fun a : ℝ ↦ -(1 / 2 : ℝ) * (|a| ^ 2)) Filter.atBot Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num)
        (tendsto_pow_atTop (by norm_num) |>.comp h1)
    have h3 : (fun a : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * a ^ 2)) =
        fun a : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (|a| ^ 2)) := by
      ext a; rw [sq_abs]
    rw [h3]
    exact Real.tendsto_exp_atBot.comp h2
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun a ↦ norm_nonneg _) hbound)

private lemma cumulativeSqUniv_gauss_pos (y : ℝ) :
    0 < cumulativeSqUniv (fun z : ℝ ↦ Real.exp (-(z ^ 2 / 2))) y := by
  let g : ℝ → ℝ := fun z ↦ Real.exp (-(z ^ 2 / 2))
  change 0 < cumulativeSqUniv g y
  rw [cumulativeSqUniv_def, MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun z ↦ sq_nonneg (g z)) integrable_ou_gauss_sq.integrableOn]
  have hsupp : Function.support (fun z ↦ g z ^ 2) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun z ↦ Function.mem_support.mpr (pow_ne_zero 2 (Real.exp_pos _).ne')
  rw [hsupp, Set.univ_inter, Real.volume_Iic]
  exact ENNReal.zero_lt_top

/-- Global negativity of the 2-parameter Ornstein–Uhlenbeck virtual state
`Φ₀(x; λ₀, λ₁) < 0` for all `x : ℝ` when `λ₀ > 0` and `λ₁ > 0`. -/
theorem ou_isoVirtualState_zero_one_neg (lam : ℕ → ℝ)
    (hlam0 : 0 < lam 0) (hlam1 : 0 < lam 1) (x : ℝ) :
    let I_ou : ℕ → ℝ → ℝ := fun s ↦ cumulativeSqUniv (darbouxEigenstate ouBasis s s)
    isoVirtualState ouBasis I_ou lam 0 1 x < 0 := by
  intro I_ou
  let g : ℝ → ℝ := fun y ↦ Real.exp (-(y ^ 2 / 2))
  let J : ℝ → ℝ := cumulativeSqUniv g
  have hg_cont : Continuous g :=
    Real.continuous_exp.comp ((continuous_id.pow 2).div_const 2).neg
  have hJ_deriv : ∀ y : ℝ, HasDerivAt J (g y ^ 2) y :=
    hasDerivAt_cumulativeSqUniv hg_cont integrable_ou_gauss_sq
  have hJ_pos : ∀ y : ℝ, 0 < J y := cumulativeSqUniv_gauss_pos
  have hI0_eq : I_ou 0 = J := by
    ext y
    change cumulativeSqUniv (darbouxEigenstate ouBasis 0 0) y = cumulativeSqUniv g y
    rw [cumulativeSqUniv_def, cumulativeSqUniv_def]
    congr 1
  have hI1_eq : I_ou 1 = J := by
    ext y
    change cumulativeSqUniv (darbouxEigenstate ouBasis 1 1) y = cumulativeSqUniv g y
    rw [cumulativeSqUniv_def, cumulativeSqUniv_def, ouBasis_darboux_one_one]
    rfl
  have hvs_deriv : ∀ c y : ℝ,
      HasDerivAt (fun z ↦ (J z + c) / g z) (g y + y * ((J y + c) / g y)) y := by
    intro c y
    have hg_ne : g y ≠ 0 := (Real.exp_pos _).ne'
    refine ((hJ_deriv y).add_const c |>.div (hasDerivAt_gauss_half_sq' y) hg_ne).congr_deriv ?_
    field_simp [hg_ne]
    ring
  have hh_eq : logDarbouxLower (darbouxEigenstate ouBasis 1 1)
      (virtualStateSingle ouBasis I_ou lam 0) =
      fun y ↦ g y + 2 * y * ((J y + lam 0) / g y) := by
    ext y
    rw [logDarbouxLower_def, ouBasis_darboux_one_one]
    have hvs0 : virtualStateSingle ouBasis I_ou lam 0 = fun z ↦ (J z + lam 0) / g z := by
      ext z
      rw [virtualStateSingle_def, hI0_eq, darbouxEigenstate_zero]
      rfl
    have hd0 : deriv (ouBasis 0) y = -y * g y := (hasDerivAt_gauss_half_sq' y).deriv
    rw [hvs0, (hvs_deriv (lam 0) y).deriv, hd0]
    have hg_ne : g y ≠ 0 := (Real.exp_pos _).ne'
    change (g y + y * ((J y + lam 0) / g y)) -
        (-y * g y / g y) * ((J y + lam 0) / g y) =
      g y + 2 * y * ((J y + lam 0) / g y)
    field_simp [hg_ne]
    ring
  have hh_deriv : HasDerivAt (fun y ↦ g y + 2 * y * ((J y + lam 0) / g y))
      (x * g x + (2 + 2 * x ^ 2) * ((J x + lam 0) / g x)) x := by
    have h2y : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x :=
      ((hasDerivAt_id x).const_mul 2).congr_deriv (by ring)
    refine ((hasDerivAt_gauss_half_sq' x).add (h2y.fun_mul (hvs_deriv (lam 0) x))).congr_deriv ?_
    ring
  have hpsi_inv_eq : (fun y ↦ (virtualStateSingle ouBasis I_ou lam 1 y)⁻¹) =
      fun y ↦ g y / (J y + lam 1) := by
    ext y
    rw [virtualStateSingle_def, hI1_eq, ouBasis_darboux_one_one, inv_div]
    rfl
  have hJ1_ne : J x + lam 1 ≠ 0 := (add_pos (hJ_pos x) hlam1).ne'
  have hpsi_inv_deriv : HasDerivAt (fun y ↦ g y / (J y + lam 1))
      ((-x * g x * (J x + lam 1) - g x * g x ^ 2) / (J x + lam 1) ^ 2) x :=
    (hasDerivAt_gauss_half_sq' x).div ((hJ_deriv x).add_const (lam 1)) hJ1_ne
  have hiso_formula : isoVirtualState ouBasis I_ou lam 0 1 x =
      (g x ^ 4 - 2 * (J x + lam 0) * (J x - x * g x ^ 2 + lam 1)) /
        (g x * (J x + lam 1)) := by
    have hiso_eq : isoVirtualState ouBasis I_ou lam 0 1 x =
        reverseDarbouxAdjoint (virtualStateSingle ouBasis I_ou lam 1)
          (logDarbouxLower (darbouxEigenstate ouBasis 1 1)
            (virtualStateSingle ouBasis I_ou lam 0)) x := by
      rw [isoVirtualState_succ]
      simp [Fin.foldl_succ, forwardDarbouxFrom_succ, forwardDarbouxFrom_zero]
    have hpsi_x : (virtualStateSingle ouBasis I_ou lam 1 x)⁻¹ = g x / (J x + lam 1) :=
      congrFun hpsi_inv_eq x
    rw [hiso_eq, reverseDarbouxAdjoint_def, logDarbouxRaise_def, hh_eq, hh_deriv.deriv,
      hpsi_inv_eq, hpsi_inv_deriv.deriv, hpsi_x]
    have hg_ne : g x ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hg_ne, hJ1_ne]
    ring
  have hint_id_g : (∫ y in Set.Iic x, y * g y ^ 2) = -(1 / 2 : ℝ) * g x ^ 2 := by
    have hF : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-z ^ 2))
        (y * g y ^ 2) y := by
      intro y
      have hd1 : HasDerivAt (fun z : ℝ ↦ -z ^ 2) (-2 * y) y :=
        ((hasDerivAt_pow 2 y).neg).congr_deriv (by ring)
      have hd2 := ((Real.hasDerivAt_exp (-y ^ 2)).comp y hd1).const_mul (-(1 / 2 : ℝ))
      refine hd2.congr_deriv ?_
      change -(1 / 2 : ℝ) * (Real.exp (-y ^ 2) * (-2 * y)) = y * Real.exp (-(y ^ 2 / 2)) ^ 2
      rw [← Real.exp_nat_mul]
      ring_nf
    have h_ev : ∀ᶠ a : ℝ in Filter.atBot,
        (∫ y in a..x, y * g y ^ 2) =
          -(1 / 2 : ℝ) * Real.exp (-x ^ 2) - -(1 / 2 : ℝ) * Real.exp (-a ^ 2) := by
      filter_upwards [eventually_le_atBot x] with a _
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hF y)
        (integrable_ou_id_mul_gauss_sq.intervalIntegrable (a := a) (b := x))
    have hL := MeasureTheory.intervalIntegral_tendsto_integral_Iic (μ := volume) x
      integrable_ou_id_mul_gauss_sq.integrableOn tendsto_id
    have hR : Filter.Tendsto
        (fun a : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-x ^ 2) - -(1 / 2 : ℝ) * Real.exp (-a ^ 2))
        Filter.atBot (𝓝 (-(1 / 2 : ℝ) * Real.exp (-x ^ 2) - -(1 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_exp_neg_sq_atBot)
    have huniq := tendsto_nhds_unique (hL.congr' h_ev) hR
    have hgx : Real.exp (-x ^ 2) = g x ^ 2 := by
      change Real.exp (-x ^ 2) = Real.exp (-(x ^ 2 / 2)) ^ 2
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hgx] at huniq
    linarith
  obtain ⟨jx, hjx⟩ : ∃ jx : ℝ, jx = J x := ⟨_, rfl⟩
  have hint_yg : (∫ y in Set.Iic x, (y * g y) ^ 2) =
      (1 / 2 : ℝ) * jx - (1 / 2 : ℝ) * x * g x ^ 2 := by
    have hF : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ -(1 / 2 : ℝ) * z * Real.exp (-z ^ 2))
        ((y * g y) ^ 2 - (1 / 2 : ℝ) * g y ^ 2) y := by
      intro y
      have h1 : HasDerivAt (fun z : ℝ ↦ -(1 / 2 : ℝ) * z) (-(1 / 2 : ℝ)) y :=
        ((hasDerivAt_id y).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun z : ℝ ↦ -z ^ 2) (-2 * y) y :=
        ((hasDerivAt_pow 2 y).neg).congr_deriv (by ring)
      have h2 := (Real.hasDerivAt_exp (-y ^ 2)).comp y hd1
      refine (h1.fun_mul h2).congr_deriv ?_
      have hexp2 : Real.exp (-(y ^ 2 / 2)) ^ 2 = Real.exp (-y ^ 2) := by
        rw [← Real.exp_nat_mul]
        ring_nf
      change -(1 / 2 : ℝ) * Real.exp (-y ^ 2) +
          -(1 / 2 : ℝ) * y * (Real.exp (-y ^ 2) * (-2 * y)) =
        (y * Real.exp (-(y ^ 2 / 2))) ^ 2 - (1 / 2 : ℝ) * Real.exp (-(y ^ 2 / 2)) ^ 2
      rw [mul_pow, hexp2]
      ring
    have h_ev : ∀ᶠ a : ℝ in Filter.atBot,
        (∫ y in a..x, ((y * g y) ^ 2 - (1 / 2 : ℝ) * g y ^ 2)) =
          -(1 / 2 : ℝ) * x * Real.exp (-x ^ 2) - -(1 / 2 : ℝ) * a * Real.exp (-a ^ 2) := by
      filter_upwards [eventually_le_atBot x] with a _
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hF y)
        ((integrable_ou_mul_gauss_sq.sub
          (integrable_ou_gauss_sq.const_mul (1 / 2 : ℝ))).intervalIntegrable (a := a) (b := x))
    have hL := MeasureTheory.intervalIntegral_tendsto_integral_Iic (μ := volume) x
      (integrable_ou_mul_gauss_sq.sub (integrable_ou_gauss_sq.const_mul (1 / 2 : ℝ))).integrableOn
      tendsto_id
    have hR : Filter.Tendsto
        (fun a : ℝ ↦ -(1 / 2 : ℝ) * x * Real.exp (-x ^ 2) - -(1 / 2 : ℝ) * a * Real.exp (-a ^ 2))
        Filter.atBot (𝓝 (-(1 / 2 : ℝ) * x * Real.exp (-x ^ 2) - -(1 / 2 : ℝ) * 0)) := by
      have hmul : Filter.Tendsto (fun a : ℝ ↦ -(1 / 2 : ℝ) * (a * Real.exp (-a ^ 2)))
          Filter.atBot (𝓝 (-(1 / 2 : ℝ) * 0)) :=
        tendsto_const_nhds.mul tendsto_id_mul_exp_neg_sq_atBot
      have hmul' : Filter.Tendsto (fun a : ℝ ↦ -(1 / 2 : ℝ) * a * Real.exp (-a ^ 2))
          Filter.atBot (𝓝 (-(1 / 2 : ℝ) * 0)) := by
        simpa [mul_assoc] using hmul
      exact tendsto_const_nhds.sub hmul'
    have huniq := tendsto_nhds_unique (hL.congr' h_ev) hR
    have hL_eq : (∫ y in Set.Iic x, ((fun z ↦ (z * g z) ^ 2) -
        fun z ↦ (1 / 2 : ℝ) * g z ^ 2) y) =
        ∫ y in Set.Iic x, ((y * g y) ^ 2 - (1 / 2 : ℝ) * g y ^ 2) :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ rfl)
    have hsub : (∫ y in Set.Iic x, ((y * g y) ^ 2 - (1 / 2 : ℝ) * g y ^ 2)) =
        (∫ y in Set.Iic x, (y * g y) ^ 2) - (1 / 2 : ℝ) * jx := by
      rw [MeasureTheory.integral_sub integrable_ou_mul_gauss_sq.integrableOn
        (integrable_ou_gauss_sq.const_mul (1 / 2 : ℝ)).integrableOn,
        MeasureTheory.integral_const_mul, hjx]
      rfl
    have hgx : Real.exp (-x ^ 2) = g x ^ 2 := by
      change Real.exp (-x ^ 2) = Real.exp (-(x ^ 2 / 2)) ^ 2
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hL_eq, hsub, hgx] at huniq
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∫ y in Set.Iic x, (y * g y) ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∫ y in Set.Iic x, g y * (y * g y) := ⟨_, rfl⟩
  have hB_nn : 0 ≤ B := by
    rw [hB]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Iic fun y _ ↦ sq_nonneg (y * g y)
  have hquad : ∀ t : ℝ, 0 ≤ jx - 2 * t * C + t ^ 2 * B := by
    intro t
    have hnn : 0 ≤ ∫ y in Set.Iic x, (g y - t * (y * g y)) ^ 2 :=
      MeasureTheory.setIntegral_nonneg measurableSet_Iic fun y _ ↦ sq_nonneg _
    have hi1 : IntegrableOn (fun y ↦ g y ^ 2) (Set.Iic x) volume :=
      integrable_ou_gauss_sq.integrableOn
    have hi2 : IntegrableOn (fun y ↦ g y * (y * g y)) (Set.Iic x) volume := by
      have hfn : (fun y ↦ g y * (y * g y)) = fun y ↦ y * g y ^ 2 := funext fun y ↦ by ring
      rw [hfn]
      exact integrable_ou_id_mul_gauss_sq.integrableOn
    have hi3 : IntegrableOn (fun y ↦ (y * g y) ^ 2) (Set.Iic x) volume :=
      integrable_ou_mul_gauss_sq.integrableOn
    have hexp : (fun y ↦ (g y - t * (y * g y)) ^ 2) =
        fun y ↦ (g y ^ 2 - 2 * t * (g y * (y * g y))) + t ^ 2 * (y * g y) ^ 2 :=
      funext fun y ↦ by ring
    have hadd := MeasureTheory.integral_add
      (hi1.sub (hi2.const_mul (2 * t))) (hi3.const_mul (t ^ 2))
    have hsub := MeasureTheory.integral_sub hi1 (hi2.const_mul (2 * t))
    simp only [Pi.sub_apply, MeasureTheory.integral_const_mul] at hadd hsub
    rw [hexp, hadd, hsub] at hnn
    have hjx' : (∫ y in Set.Iic x, g y ^ 2) = jx := hjx.symm
    rw [hjx', ← hC, ← hB] at hnn
    linarith
  have hCS : C ^ 2 ≤ jx * B := by
    rcases eq_or_lt_of_le hB_nn with hB0 | hBpos
    · have hC0 : C = 0 := by
        by_contra hCn
        have hq := hquad ((jx + 1) / (2 * C))
        rw [← hB0] at hq
        have hsimpl : 2 * ((jx + 1) / (2 * C)) * C = jx + 1 := by
          field_simp [mul_ne_zero two_ne_zero hCn]
        linarith
      rw [hC0, ← hB0]
      norm_num
    · have hq := hquad (C / B)
      have h1 : 2 * (C / B) * C = 2 * C ^ 2 / B := by ring
      have h2 : (C / B) ^ 2 * B = C ^ 2 / B := by field_simp [hBpos.ne']
      rw [h1, h2] at hq
      have hmul := mul_nonneg hq hBpos.le
      have h3 : (jx - 2 * C ^ 2 / B + C ^ 2 / B) * B = jx * B - C ^ 2 := by
        field_simp [hBpos.ne']
        ring
      linarith
  have hC_eq : C = -(1 / 2 : ℝ) * g x ^ 2 := by
    have hfn : (fun y ↦ g y * (y * g y)) = fun y ↦ y * g y ^ 2 := funext fun y ↦ by ring
    rw [hC, hfn, hint_id_g]
  have hB_eq : B = (1 / 2 : ℝ) * (jx - x * g x ^ 2) := by
    rw [hB]
    linarith [hint_yg]
  obtain ⟨gx, hgx_def⟩ : ∃ gx : ℝ, gx = g x := ⟨_, rfl⟩
  rw [← hgx_def] at hC_eq hB_eq hiso_formula
  have hgx4 : gx ^ 4 ≤ 2 * jx * (jx - x * gx ^ 2) := by
    rw [hC_eq, hB_eq] at hCS
    linarith
  have hdiff_nn : 0 ≤ jx - x * gx ^ 2 := by linarith
  have hJx_pos : 0 < jx := hjx ▸ hJ_pos x
  have hstrict : 2 * jx * (jx - x * gx ^ 2) <
      2 * (jx + lam 0) * (jx - x * gx ^ 2 + lam 1) := by
    nlinarith
  have hnum_neg : gx ^ 4 - 2 * (jx + lam 0) * (jx - x * gx ^ 2 + lam 1) < 0 := by
    linarith
  have hden_pos : 0 < gx * (jx + lam 1) := by
    rw [hgx_def]
    exact mul_pos (Real.exp_pos _) (by linarith)
  rw [hiso_formula, ← hjx]
  exact div_neg_of_neg_of_pos hnum_neg hden_pos

/-- Unconditional domain-authentic benchmark verification on the Ornstein–Uhlenbeck Fokker–Planck
system (`U(y) = y^2 - 1`, `φ₀(y) = exp(-y^2 / 2)`, `φ₁(y) = y exp(-y^2 / 2)`,
`φ₂(y) = (2y^2 - 1) exp(-y^2 / 2)` with eigenvalues `0, 2, 4`):
verifies for arbitrary parameters `lam : ℕ → ℝ` with `lam 0 > 0` and `lam 1 > 0`:
1. global nonvanishing of `virtualStateSingle φ I lam 0` and `isoVirtualState φ I lam 0 1` on `ℝ`;
2. exact $L^2$ norm of `virtualStateSingle φ I_fin lam 0`⁻¹ on `[0, 1]`;
3. 1-parameter and 2-parameter isospectral Schrödinger eigenvalue equations for `k = 0, 1, 2`;
4. annihilation of lowest eigenstates by `isoIntertwiner`;
5. exact 1-parameter and 2-parameter isospectral FPE satisfaction for all `x, t : ℝ`. -/
theorem ornsteinUhlenbeck_isospectral_witness (c₀ c₁ c₂ x t : ℝ)
    (lam : ℕ → ℝ) (hlam0 : 0 < lam 0) (hlam1 : 0 < lam 1) :
    let U : ℝ → ℝ := fun y ↦ y ^ 2 - 1
    let g : ℝ → ℝ := fun y ↦ Real.exp (-(y ^ 2 / 2))
    let φ : ℕ → ℝ → ℝ := fun k y ↦
      match k with
      | 0 => g y
      | 1 => y * g y
      | _ => (2 * y ^ 2 - 1) * g y
    let ε : ℕ → ℝ := fun k ↦
      match k with
      | 0 => 0
      | 1 => 2
      | _ => 4
    let c : ℕ → ℝ := fun k ↦
      match k with
      | 0 => c₀
      | 1 => c₁
      | _ => c₂
    let I : ℕ → ℝ → ℝ := fun s ↦ cumulativeSqUniv (darbouxEigenstate φ s s)
    let I_fin : ℕ → ℝ → ℝ := fun s ↦ cumulativeSqFinite (darbouxEigenstate φ s s) 0
    (∀ y : ℝ, virtualStateSingle φ I lam 0 y ≠ 0) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, virtualStateSingle φ I_fin lam 0 y ≠ 0) ∧
    (∀ y : ℝ, isoVirtualState φ I lam 0 1 y ≠ 0) ∧
    (∫ y in (0 : ℝ)..1, (virtualStateSingle φ I_fin lam 0 y)⁻¹ ^ 2) =
      I_fin 0 1 / (lam 0 * (I_fin 0 1 + lam 0)) ∧
    isoIntertwiner φ I lam 1 (φ 0) x = 0 ∧
    (∀ k < 3, ODE.schrodingerOp (isoPotential U φ ε I lam 1) (isoEigenstate φ I lam 1 k) x =
      ε k * isoEigenstate φ I lam 1 k x) ∧
    deriv (fun s ↦ isoFPESolution φ ε I lam c 1 3 x s) t =
      fpeOp (isoDrift φ I lam 1) (fun y ↦ isoFPESolution φ ε I lam c 1 3 y t) x ∧
    isoIntertwiner φ I lam 2 (φ 0) x = 0 ∧
    isoIntertwiner φ I lam 2 (φ 1) x = 0 ∧
    (∀ k < 3, ODE.schrodingerOp (isoPotential U φ ε I lam 2) (isoEigenstate φ I lam 2 k) x =
      ε k * isoEigenstate φ I lam 2 k x) ∧
    deriv (fun s ↦ isoFPESolution φ ε I lam c 2 3 x s) t =
      fpeOp (isoDrift φ I lam 2) (fun y ↦ isoFPESolution φ ε I lam c 2 3 y t) x := by
  intro U g φ ε c I I_fin
  have hφ_eq : φ = ouBasis := rfl
  have hε_eq : ε = ouEigenval := rfl
  rw [hφ_eq, hε_eq]
  have hint0 : MeasureTheory.Integrable (fun y : ℝ ↦ (Real.exp (-(y ^ 2 / 2))) ^ 2) :=
    integrable_ou_gauss_sq
  have hφ_cd : ∀ k : ℕ, ContDiff ℝ 8 (ouBasis k) := contDiff_ouBasis
  have hI0_univ : ∀ y : ℝ, HasDerivAt (cumulativeSqUniv (darbouxEigenstate ouBasis 0 0))
      ((darbouxEigenstate ouBasis 0 0 y) ^ 2) y := fun y ↦
    hasDerivAt_cumulativeSqUniv (hφ_cd 0).continuous hint0 y
  have hI1_univ : ∀ y : ℝ, HasDerivAt (cumulativeSqUniv (darbouxEigenstate ouBasis 1 1))
      ((darbouxEigenstate ouBasis 1 1 y) ^ 2) y := fun y ↦ by
    have hint1' : MeasureTheory.Integrable (fun z ↦ (darbouxEigenstate ouBasis 1 1 z) ^ 2) := by
      rw [ouBasis_darboux_one_one]; exact hint0
    exact hasDerivAt_cumulativeSqUniv
      (ouBasis_darboux_one_one ▸ (hφ_cd 0).continuous) hint1' y
  have hnot0 : lam 0 ∉ Set.Icc (-∫ y : ℝ, (darbouxEigenstate ouBasis 0 0 y) ^ 2) 0 := by
    rw [Set.mem_Icc, not_and_or]
    exact Or.inr (not_le.mpr hlam0)
  have hnot1 : lam 1 ∉ Set.Icc (-∫ y : ℝ, (darbouxEigenstate ouBasis 1 1 y) ^ 2) 0 := by
    rw [Set.mem_Icc, not_and_or]
    exact Or.inr (not_le.mpr hlam1)
  have hΦ0_ne : ∀ y : ℝ,
      virtualStateSingle ouBasis (fun s ↦ cumulativeSqUniv (darbouxEigenstate ouBasis s s))
        lam 0 y ≠ 0 :=
    virtualStateSingle_ne_zero_of_notMem_Icc_univ
      (fun y ↦ (Real.exp_pos _).ne') hint0 rfl hnot0
  have hΦ1_ne : ∀ y : ℝ,
      virtualStateSingle ouBasis (fun s ↦ cumulativeSqUniv (darbouxEigenstate ouBasis s s))
        lam 1 y ≠ 0 :=
    virtualStateSingle_ne_zero_of_notMem_Icc_univ
      (fun y ↦ by rw [ouBasis_darboux_one_one]; exact (Real.exp_pos _).ne')
      (by rw [ouBasis_darboux_one_one]; exact hint0) rfl hnot1
  have hΦ01_ne_all : ∀ y : ℝ,
      isoVirtualState ouBasis (fun s ↦ cumulativeSqUniv (darbouxEigenstate ouBasis s s))
        lam 0 1 y ≠ 0 := fun y ↦
    (ou_isoVirtualState_zero_one_neg lam hlam0 hlam1 y).ne
  have hnot_fin :
      lam 0 ∉ Set.Icc (-cumulativeSqFinite (darbouxEigenstate ouBasis 0 0) 0 1) 0 :=
    fun h ↦ absurd h.2 (not_le.mpr hlam0)
  have hΦ0_fin_ne : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      virtualStateSingle ouBasis
        (fun s ↦ cumulativeSqFinite (darbouxEigenstate ouBasis s s) 0) lam 0 y ≠ 0 :=
    virtualStateSingle_ne_zero_of_notMem_Icc (hφ_cd 0).continuous.continuousOn
      (fun y _ ↦ (Real.exp_pos _).ne') rfl hnot_fin
  have hl2_fin :
      (∫ y in (0 : ℝ)..1,
        (virtualStateSingle ouBasis
          (fun s ↦ cumulativeSqFinite (darbouxEigenstate ouBasis s s) 0) lam 0 y)⁻¹ ^ 2) =
      cumulativeSqFinite (darbouxEigenstate ouBasis 0 0) 0 1 /
        (lam 0 * (cumulativeSqFinite (darbouxEigenstate ouBasis 0 0) 0 1 + lam 0)) :=
    inv_virtualStateSingle_sq_integral (by norm_num) (hφ_cd 0).continuous.continuousOn
      (fun y _ ↦ (Real.exp_pos _).ne') rfl hnot_fin
  let I_ou : ℕ → ℝ → ℝ := fun s ↦ cumulativeSqUniv (darbouxEigenstate ouBasis s s)
  let hcd4 : ∀ k : ℕ, ContDiffAt ℝ 4 (ouBasis k) x := fun k ↦
    contDiffAt_of_le_nat (m := 4) (n := 8) (hφ_cd k).contDiffAt (by omega)
  let hcd6 : ∀ k : ℕ, ContDiffAt ℝ 6 (ouBasis k) x := fun k ↦
    contDiffAt_of_le_nat (m := 6) (n := 8) (hφ_cd k).contDiffAt (by omega)
  let heig_ev : ∀ k : ℕ,
      ODE.schrodingerOp (fun z : ℝ ↦ z ^ 2 - 1) (ouBasis k) =ᶠ[𝓝 x]
        fun y ↦ ouEigenval k * ouBasis k y :=
    fun k ↦ EventuallyEq.of_eq (funext (schrodingerOp_ouBasis k))
  let hI_ev2 : ∀ s : Fin 2, ∀ᶠ y in 𝓝 x,
      HasDerivAt (I_ou s.val) ((darbouxEigenstate ouBasis s.val s.val y) ^ 2) y := by
    rintro ⟨_ | _ | s, hs⟩
    · exact Eventually.of_forall hI0_univ
    · exact Eventually.of_forall hI1_univ
    · omega
  have hΦ01_ne : isoVirtualState ouBasis I_ou lam 0 1 x ≠ 0 := hΦ01_ne_all x
  let hΦ_ev2 : ∀ s r, s + r < 2 → isoVirtualState ouBasis I_ou lam s r x ≠ 0 := by
    intro s r hsr
    match s, r with
    | 0, 0 => rw [isoVirtualState_zero]; exact hΦ0_ne x
    | 0, 1 => exact hΦ01_ne
    | 1, 0 => rw [isoVirtualState_zero]; exact hΦ1_ne x
    | _ + 2, _ => omega
    | _, _ + 2 => omega
    | 1, _ + 1 => omega
  have hann1 : isoIntertwiner ouBasis I_ou lam 1 (ouBasis 0) x = 0 :=
    isoIntertwiner_eq_zero_of_lt (by omega)
      (fun j ↦ contDiffAt_of_le_nat (m := 2) (n := 8) (hφ_cd j.val).contDiffAt (by omega))
      (fun m hm ↦ ouBasis_wronskian_ne_zero m (by omega) x)
  have heig1_k : ∀ k < 3,
      ODE.schrodingerOp (isoPotential U ouBasis ouEigenval I_ou lam 1)
          (isoEigenstate ouBasis I_ou lam 1 k) x =
        ouEigenval k * isoEigenstate ouBasis I_ou lam 1 k x := fun k _ ↦ by
    have h := (oneParamIso_eigen (U := U) (φ := ouBasis) (ε := ouEigenval) (I := I_ou)
      (lam := lam) (k := k) (x := x) (hcd4 0) (hcd4 k) (heig_ev 0) (heig_ev k)
      (Real.exp_pos _).ne' (Eventually.of_forall hI0_univ) (hΦ0_ne x)).2.2
    simpa [ouEigenval] using h
  have hfpe1 : deriv (fun s ↦ isoFPESolution ouBasis ouEigenval I_ou lam c 1 3 x s) t =
      fpeOp (isoDrift ouBasis I_ou lam 1)
        (fun y ↦ isoFPESolution ouBasis ouEigenval I_ou lam c 1 3 y t) x := by
    have h0_ne : isoEigenstate ouBasis I_ou lam 1 0 x ≠ 0 := by
      rw [isoEigenstate_def, isoIntermEigenstate_succ]
      split_ifs with h
      · rw [isoVirtualState_zero]; exact inv_ne_zero (hΦ0_ne x)
      · exact absurd rfl h
    exact isoFPESolution_solves_fpe rfl (fun j ↦ hcd4 j.val) (fun k _ ↦ hcd4 k)
      (fun j ↦ heig_ev j.val) (fun k _ ↦ heig_ev k)
      (fun m hm ↦ ouBasis_wronskian_ne_zero m (by omega) x)
      (fun s ↦ by have hs : s = 0 := Fin.eq_zero s; rw [hs]; exact Eventually.of_forall hI0_univ)
      (fun s r hsr ↦ by
        have hs : s = 0 := by omega
        have hr : r = 0 := by omega
        subst hs; subst hr; rw [isoVirtualState_zero]; exact hΦ0_ne x) h0_ne
  have hann2_0 : isoIntertwiner ouBasis I_ou lam 2 (ouBasis 0) x = 0 :=
    isoIntertwiner_eq_zero_of_lt (by omega)
      (fun j ↦ contDiffAt_of_le_nat (m := 3) (n := 8) (hφ_cd j.val).contDiffAt (by omega))
      (fun m hm ↦ ouBasis_wronskian_ne_zero m hm x)
  have hann2_1 : isoIntertwiner ouBasis I_ou lam 2 (ouBasis 1) x = 0 :=
    isoIntertwiner_eq_zero_of_lt (by omega)
      (fun j ↦ contDiffAt_of_le_nat (m := 3) (n := 8) (hφ_cd j.val).contDiffAt (by omega))
      (fun m hm ↦ ouBasis_wronskian_ne_zero m hm x)
  have heig2_k : ∀ k < 3,
      ODE.schrodingerOp (isoPotential U ouBasis ouEigenval I_ou lam 2)
          (isoEigenstate ouBasis I_ou lam 2 k) x =
        ouEigenval k * isoEigenstate ouBasis I_ou lam 2 k x := fun k _ ↦ by
    have h := (twoParamIso_eigen (U := U) (φ := ouBasis) (ε := ouEigenval) (I := I_ou)
      (lam := lam) (k := k) (x := x) (fun j ↦ hcd6 j.val) (hcd6 k)
      (fun j ↦ heig_ev j.val) (heig_ev k)
      (fun m hm ↦ ouBasis_wronskian_ne_zero m hm x) hI_ev2
      (hΦ0_ne x) (hΦ1_ne x) hΦ01_ne).2.2.2
    simpa [ouEigenval] using h
  have hfpe2 : deriv (fun s ↦ isoFPESolution ouBasis ouEigenval I_ou lam c 2 3 x s) t =
      fpeOp (isoDrift ouBasis I_ou lam 2)
        (fun y ↦ isoFPESolution ouBasis ouEigenval I_ou lam c 2 3 y t) x := by
    have h0_ne : isoEigenstate ouBasis I_ou lam 2 0 x ≠ 0 := by
      rw [isoEigenstate_def, isoIntermEigenstate_succ]
      split_ifs with h
      · exact inv_ne_zero hΦ01_ne
      · exact absurd rfl h
    exact isoFPESolution_solves_fpe rfl (fun j ↦ hcd6 j.val) (fun k _ ↦ hcd6 k)
      (fun j ↦ heig_ev j.val) (fun k _ ↦ heig_ev k)
      (fun m hm ↦ ouBasis_wronskian_ne_zero m hm x) hI_ev2 hΦ_ev2 h0_ne
  exact ⟨hΦ0_ne, hΦ0_fin_ne, hΦ01_ne_all, hl2_fin, hann1, heig1_k, hfpe1, hann2_0, hann2_1,
    heig2_k, hfpe2⟩

/-! ### 4. Compiling Counterexamples for Section IV Source Discrepancies -/

private lemma ouBasis_darboux_two_two :
    darbouxEigenstate ouBasis 2 2 = fun y ↦ 4 * ouBasis 0 y := by
  have h12 : darbouxEigenstate ouBasis 1 2 = fun y ↦ 4 * y * ouBasis 0 y := by
    ext y
    change darbouxEigenstate ouBasis (0 + 1) 2 y = 4 * y * ouBasis 0 y
    rw [funext (darbouxEigenstate_succ ouBasis 0 2), funext (darbouxEigenstate_zero ouBasis 2),
      funext (darbouxEigenstate_zero ouBasis 0), logDarbouxLower_def]
    have hp2 : Differentiable ℝ (fun z : ℝ ↦ 2 * z ^ 2 - 1) :=
      ((differentiable_const 2).mul (differentiable_id.pow 2)).sub (differentiable_const 1)
    have hp2' : deriv (fun z : ℝ ↦ 2 * z ^ 2 - 1) = fun z ↦ 4 * z := funext fun z ↦
      ((((hasDerivAt_pow 2 z).const_mul 2).sub
        (hasDerivAt_const z (1 : ℝ))).congr_deriv (by ring)).deriv
    have hd2 : deriv (ouBasis 2) y = (-2 * y ^ 3 + 5 * y) * ouBasis 0 y := by
      have hfn : ouBasis 2 = fun z ↦ (2 * z ^ 2 - 1) * Real.exp (-(z ^ 2 / 2)) := rfl
      rw [hfn, deriv_poly_mul_gauss' _ hp2, hp2']
      change (4 * y - y * (2 * y ^ 2 - 1)) * ouBasis 0 y = (-2 * y ^ 3 + 5 * y) * ouBasis 0 y
      ring
    have hd0 : deriv (ouBasis 0) y = -y * ouBasis 0 y := (hasDerivAt_gauss_half_sq' y).deriv
    have hg_ne : ouBasis 0 y ≠ 0 := (Real.exp_pos _).ne'
    change deriv (ouBasis 2) y - (deriv (ouBasis 0) y / ouBasis 0 y) * ouBasis 2 y =
      4 * y * ouBasis 0 y
    rw [hd2, hd0]
    change (-2 * y ^ 3 + 5 * y) * ouBasis 0 y -
        (-y * ouBasis 0 y / ouBasis 0 y) * ((2 * y ^ 2 - 1) * ouBasis 0 y) =
      4 * y * ouBasis 0 y
    field_simp [hg_ne]
    ring
  ext y
  change darbouxEigenstate ouBasis (1 + 1) 2 y = 4 * ouBasis 0 y
  rw [funext (darbouxEigenstate_succ ouBasis 1 2), ouBasis_darboux_one_one, h12,
    logDarbouxLower_def]
  have hp : Differentiable ℝ (fun z : ℝ ↦ 4 * z) := (differentiable_const 4).mul differentiable_id
  have hp' : deriv (fun z : ℝ ↦ 4 * z) = fun _ ↦ 4 := funext fun z ↦
    (((hasDerivAt_id z).const_mul 4).congr_deriv (by ring)).deriv
  have hd12 : deriv (fun z ↦ 4 * z * ouBasis 0 z) y = (4 - 4 * y ^ 2) * ouBasis 0 y := by
    have hfn : (fun z ↦ 4 * z * ouBasis 0 z) = fun z ↦ (4 * z) * Real.exp (-(z ^ 2 / 2)) := rfl
    rw [hfn, deriv_poly_mul_gauss' _ hp, hp']
    change (4 - y * (4 * y)) * ouBasis 0 y = (4 - 4 * y ^ 2) * ouBasis 0 y
    ring
  have hd0 : deriv (ouBasis 0) y = -y * ouBasis 0 y := (hasDerivAt_gauss_half_sq' y).deriv
  have hg_ne : ouBasis 0 y ≠ 0 := (Real.exp_pos _).ne'
  rw [hd12, hd0]
  field_simp [hg_ne]
  ring

/-- Counterexample to the Section IV.A claim (lines 225–228 of `IsoFPE_v2.tex`) that
`A^(0)† Φ₀(x; λ₀) = 0`: on the Ornstein–Uhlenbeck system (`φ₀(x) = exp (-x^2 / 2)`,
`I₀(x) = ∫_{-∞}^x φ₀(y)^2 dy`) with `λ₀ = 1`, `(A^(0)† Φ₀)(0; 1) = -1 ≠ 0`, whereas
`A^(0) (A^(0)† Φ₀(·; λ₀))(x) = 0`. -/
theorem darbouxStepAdjoint_virtualStateSingle_ou_counterexample :
    let g : ℝ → ℝ := fun y ↦ Real.exp (-(y ^ 2 / 2))
    let φ : ℕ → ℝ → ℝ := fun k y ↦
      match k with
      | 0 => g y
      | 1 => y * g y
      | _ => (2 * y ^ 2 - 1) * g y
    let I_ou : ℕ → ℝ → ℝ := fun s ↦ cumulativeSqUniv (darbouxEigenstate φ s s)
    darbouxStepAdjoint φ 0 (virtualStateSingle φ I_ou (fun _ ↦ 1) 0) 0 = -1 ∧
    darbouxStepAdjoint φ 0 (virtualStateSingle φ I_ou (fun _ ↦ 1) 0) 0 ≠ 0 ∧
    ∀ x : ℝ, darbouxStepOperator φ 0
      (darbouxStepAdjoint φ 0 (virtualStateSingle φ I_ou (fun _ ↦ 1) 0)) x = 0 := by
  intro g φ I_ou
  have hφ_eq : φ = ouBasis := rfl
  rw [hφ_eq]
  have hI0 : ∀ y : ℝ, HasDerivAt (I_ou 0) ((darbouxEigenstate ouBasis 0 0 y) ^ 2) y :=
    hasDerivAt_cumulativeSqUniv (contDiff_ouBasis 0).continuous integrable_ou_gauss_sq
  have hcd0 : ContDiffAt ℝ 1 (darbouxEigenstate ouBasis 0 0) 0 :=
    contDiffAt_of_le_nat (m := 1) (n := 8) (contDiff_ouBasis 0).contDiffAt (by omega)
  have hat0 : darbouxStepAdjoint ouBasis 0
      (virtualStateSingle ouBasis I_ou (fun _ ↦ 1) 0) 0 = -1 := by
    rw [darbouxStepAdjoint_virtualStateSingle hcd0 (Real.exp_pos _).ne' (hI0 0),
      darbouxEigenstate_zero]
    change -Real.exp (-(0 ^ 2 / 2)) = -1
    norm_num
  have hcomp : ∀ x : ℝ, darbouxStepOperator ouBasis 0
      (darbouxStepAdjoint ouBasis 0 (virtualStateSingle ouBasis I_ou (fun _ ↦ 1) 0)) x = 0 :=
    fun x ↦ darbouxStepOperator_comp_darbouxStepAdjoint_virtualStateSingle
      (contDiffAt_of_le_nat (m := 1) (n := 8) (contDiff_ouBasis 0).contDiffAt (by omega))
      (Real.exp_pos _).ne' (Eventually.of_forall hI0)
  exact ⟨hat0, by linarith, hcomp⟩

/-- Counterexample to the Section IV.B identity (line 255 of `IsoFPE_v2.tex`)
`A^(1) A^(1)† = A^(2)† A^(2) + ε₂`: on the Ornstein–Uhlenbeck system (`ε₁ = 2, ε₂ = 4`)
applied to `f ≡ 1` at `x = 0`, `(A^(1) A^(1)† 1)(0) = 1 ≠ 3 = (A^(2)† A^(2) 1)(0) + ε₂`,
whereas including the `-ε₁` offset gives `(A^(2)† A^(2) 1)(0) + (ε₂ - ε₁) = 1`
(`darbouxStepOperator_comp_darbouxStepAdjoint`). -/
theorem darbouxStepOperator_comp_darbouxStepAdjoint_ou_counterexample :
    let g : ℝ → ℝ := fun y ↦ Real.exp (-(y ^ 2 / 2))
    let φ : ℕ → ℝ → ℝ := fun k y ↦
      match k with
      | 0 => g y
      | 1 => y * g y
      | _ => (2 * y ^ 2 - 1) * g y
    let ε : ℕ → ℝ := fun k ↦
      match k with
      | 0 => 0
      | 1 => 2
      | _ => 4
    let f : ℝ → ℝ := fun _ ↦ 1
    darbouxStepOperator φ 1 (darbouxStepAdjoint φ 1 f) 0 = 1 ∧
    darbouxStepAdjoint φ 2 (darbouxStepOperator φ 2 f) 0 + ε 2 = 3 ∧
    darbouxStepOperator φ 1 (darbouxStepAdjoint φ 1 f) 0 ≠
      darbouxStepAdjoint φ 2 (darbouxStepOperator φ 2 f) 0 + ε 2 ∧
    darbouxStepOperator φ 1 (darbouxStepAdjoint φ 1 f) 0 =
      darbouxStepAdjoint φ 2 (darbouxStepOperator φ 2 f) 0 + (ε 2 - ε 1) := by
  intro g φ ε f
  have hφ_eq : φ = ouBasis := rfl
  have hε_eq : ε = ouEigenval := rfl
  rw [hφ_eq, hε_eq]
  have hd0 : ∀ y, deriv (ouBasis 0) y = -y * ouBasis 0 y := fun y ↦
    (hasDerivAt_gauss_half_sq' y).deriv
  have hf0 : ∀ y, deriv f y = 0 := fun y ↦ deriv_const y 1
  have hadj1 : darbouxStepAdjoint ouBasis 1 f = id := funext fun y ↦ by
    rw [darbouxStepAdjoint_def, logDarbouxRaise_def, ouBasis_darboux_one_one, hd0, hf0]
    have hg_ne : ouBasis 0 y ≠ 0 := (Real.exp_pos _).ne'
    change -0 - (-y * ouBasis 0 y / ouBasis 0 y) * 1 = y
    field_simp [hg_ne]; ring
  have hLHS : darbouxStepOperator ouBasis 1 (darbouxStepAdjoint ouBasis 1 f) 0 = 1 := by
    rw [hadj1, darbouxStepOperator_def, logDarbouxLower_def, ouBasis_darboux_one_one, hd0,
      (hasDerivAt_id (0 : ℝ)).deriv]
    simp
  have hd4 : ∀ y, deriv (fun z ↦ 4 * ouBasis 0 z) y = 4 * (-y * ouBasis 0 y) := fun y ↦
    ((hasDerivAt_gauss_half_sq' y).const_mul 4).deriv
  have hop2 : darbouxStepOperator ouBasis 2 f = id := funext fun y ↦ by
    rw [darbouxStepOperator_def, logDarbouxLower_def, ouBasis_darboux_two_two, hd4, hf0]
    have hg_ne : ouBasis 0 y ≠ 0 := (Real.exp_pos _).ne'
    change 0 - (4 * (-y * ouBasis 0 y) / (4 * ouBasis 0 y)) * 1 = y
    field_simp [hg_ne]; ring
  have hRHS_base : darbouxStepAdjoint ouBasis 2 (darbouxStepOperator ouBasis 2 f) 0 = -1 := by
    rw [hop2, darbouxStepAdjoint_def, logDarbouxRaise_def, ouBasis_darboux_two_two, hd4,
      (hasDerivAt_id (0 : ℝ)).deriv]
    simp
  have hRHS :
      darbouxStepAdjoint ouBasis 2 (darbouxStepOperator ouBasis 2 f) 0 + ouEigenval 2 = 3 := by
    rw [hRHS_base]; change (-1 : ℝ) + 4 = 3; norm_num
  have hrep : darbouxStepOperator ouBasis 1 (darbouxStepAdjoint ouBasis 1 f) 0 =
      darbouxStepAdjoint ouBasis 2 (darbouxStepOperator ouBasis 2 f) 0 +
        (ouEigenval 2 - ouEigenval 1) := by
    rw [hLHS, hRHS_base]; change (1 : ℝ) = -1 + (4 - 2); norm_num
  exact ⟨hLHS, hRHS, by linarith, hrep⟩

/-- Counterexample to the literal `Φ₀` outer prefactor in `\eqref{P_Iso}` (line 329 of
`IsoFPE_v2.tex`): on the 1-parameter Ornstein–Uhlenbeck system (`λ₀ = 1`, `c₀ = 1`, `N = 1`),
replacing `isoEigenstate φ I lam 1 0` by `isoVirtualState φ I lam 1 0 0` (`= Φ₀`) yields the
spatially constant function `P_lit(x, t) = 1`, which fails the isospectral Fokker–Planck
equation at `(x, t) = (0, 0)` (`deriv (P_lit 0) 0 = 0 ≠ fpeOp D (P_lit · 0) 0`). -/
theorem isoFPESolution_prefactor_ou_counterexample :
    let g : ℝ → ℝ := fun y ↦ Real.exp (-(y ^ 2 / 2))
    let φ : ℕ → ℝ → ℝ := fun k y ↦
      match k with
      | 0 => g y
      | 1 => y * g y
      | _ => (2 * y ^ 2 - 1) * g y
    let ε : ℕ → ℝ := fun k ↦
      match k with
      | 0 => 0
      | 1 => 2
      | _ => 4
    let lam : ℕ → ℝ := fun _ ↦ 1
    let c : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    let I_ou : ℕ → ℝ → ℝ := fun s ↦ cumulativeSqUniv (darbouxEigenstate φ s s)
    let P_lit : ℝ → ℝ → ℝ := fun x t ↦
      isoVirtualState φ I_ou lam 0 0 x *
        (∑ s ∈ Finset.range 1,
          c s * isoEigenstate φ I_ou lam 1 s x * Real.exp (-ε s * t) +
        isoIntertwiner φ I_ou lam 1
          (fun y ↦ ∑ k ∈ Finset.Ico 1 1, c k * φ k y * Real.exp (-ε k * t)) x)
    deriv (fun s ↦ P_lit 0 s) 0 ≠
      fpeOp (isoDrift φ I_ou lam 1) (fun y ↦ P_lit y 0) 0 := by
  intro g φ ε lam c I_ou P_lit
  have hφ_eq : φ = ouBasis := rfl
  let J : ℝ → ℝ := cumulativeSqUniv (ouBasis 0)
  have hJ_pos : ∀ y : ℝ, 0 < J y := cumulativeSqUniv_gauss_pos
  have hJ_deriv : ∀ y : ℝ, HasDerivAt J (ouBasis 0 y ^ 2) y :=
    hasDerivAt_cumulativeSqUniv (contDiff_ouBasis 0).continuous integrable_ou_gauss_sq
  have hI0_eq : I_ou 0 = J := funext fun y ↦ by
    change cumulativeSqUniv (darbouxEigenstate φ 0 0) y = cumulativeSqUniv (ouBasis 0) y
    rw [hφ_eq, cumulativeSqUniv_def, cumulativeSqUniv_def]; congr 1
  have hvs0 : ∀ y : ℝ, virtualStateSingle ouBasis I_ou lam 0 y = (J y + 1) / ouBasis 0 y := by
    intro y; rw [virtualStateSingle_def, hI0_eq, darbouxEigenstate_zero]
  have hvs0_ne : ∀ y : ℝ, virtualStateSingle ouBasis I_ou lam 0 y ≠ 0 := fun y ↦ by
    rw [hvs0 y]; exact div_ne_zero (add_pos (hJ_pos y) zero_lt_one).ne' (Real.exp_pos _).ne'
  have hP_one : ∀ x t : ℝ, P_lit x t = 1 := by
    intro x t
    have hint_zero : isoIntertwiner ouBasis I_ou lam 1 (fun _ : ℝ ↦ 0) x = 0 := by
      simpa using isoIntertwiner_smul ouBasis I_ou lam 1 0 (fun _ ↦ 0) x
    have heig0 : isoEigenstate ouBasis I_ou lam 1 0 x =
        (virtualStateSingle ouBasis I_ou lam 0 x)⁻¹ := by
      rw [isoEigenstate_apply, isoIntermEigenstate_succ]
      split_ifs with h
      · rw [isoVirtualState_zero]
      · exact absurd rfl h
    change isoVirtualState ouBasis I_ou lam 0 0 x *
        (∑ s ∈ Finset.range 1,
          c s * isoEigenstate ouBasis I_ou lam 1 s x * Real.exp (-ouEigenval s * t) +
        isoIntertwiner ouBasis I_ou lam 1
          (fun y ↦ ∑ k ∈ Finset.Ico 1 1, c k * ouBasis k y * Real.exp (-ouEigenval k * t)) x) = 1
    simp only [Finset.range_one, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty,
      hint_zero, add_zero, isoVirtualState_zero, heig0]
    have hc0 : c 0 = 1 := rfl
    have he0 : ouEigenval 0 = 0 := rfl
    rw [hc0, he0]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, mul_one]
    exact mul_inv_cancel₀ (hvs0_ne x)
  have hLHS : deriv (fun s ↦ P_lit 0 s) 0 = 0 := by
    have hfn : (fun s ↦ P_lit 0 s) = fun _ ↦ 1 := funext fun s ↦ hP_one 0 s
    rw [hfn, deriv_const]
  have hD_fn : isoDrift ouBasis I_ou lam 1 =
      fun y ↦ -2 * y - 2 * ouBasis 0 y ^ 2 / (J y + 1) := by
    ext y
    rw [isoDrift_def]
    have hlog_fn : (fun z ↦ Real.log |isoEigenstate ouBasis I_ou lam 1 0 z|) =
        fun z ↦ -(z ^ 2 / 2) - Real.log (J z + 1) := by
      ext z
      have heig0 : isoEigenstate ouBasis I_ou lam 1 0 z = ouBasis 0 z / (J z + 1) := by
        rw [isoEigenstate_apply, isoIntermEigenstate_succ]
        split_ifs with h
        · rw [isoVirtualState_zero, hvs0 z, inv_div]
        · exact absurd rfl h
      have hou_pos : 0 < ouBasis 0 z := Real.exp_pos _
      have hpos : 0 < ouBasis 0 z / (J z + 1) :=
        div_pos hou_pos (add_pos (hJ_pos z) zero_lt_one)
      rw [heig0, abs_of_pos hpos, Real.log_div hou_pos.ne'
        (add_pos (hJ_pos z) zero_lt_one).ne',
        show Real.log (ouBasis 0 z) = -(z ^ 2 / 2) from Real.log_exp _]
    have hd_log : HasDerivAt (fun z ↦ -(z ^ 2 / 2) - Real.log (J z + 1))
        (-y - ouBasis 0 y ^ 2 / (J y + 1)) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ -(z ^ 2 / 2)) (-y) y :=
        (((hasDerivAt_pow 2 y).div_const 2).neg).congr_deriv (by ring)
      have h2 : HasDerivAt (fun z ↦ Real.log (J z + 1)) (ouBasis 0 y ^ 2 / (J y + 1)) y :=
        ((hJ_deriv y).add_const 1).log (add_pos (hJ_pos y) zero_lt_one).ne'
      exact h1.sub h2
    rw [hlog_fn, hd_log.deriv]
    ring
  have hd_D : HasDerivAt (isoDrift ouBasis I_ou lam 1) (-2 + 2 / (J 0 + 1) ^ 2) 0 := by
    rw [hD_fn]
    have h1 : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) 0 :=
      ((hasDerivAt_id 0).const_mul (-2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * ouBasis 0 y ^ 2) 0 0 := by
      have hg0 : HasDerivAt (ouBasis 0) 0 0 := by
        have hfn : ouBasis 0 = fun z : ℝ ↦ Real.exp (-(z ^ 2 / 2)) := rfl
        rw [hfn]
        exact (hasDerivAt_gauss_half_sq' 0).congr_deriv (by ring)
      simpa using (hg0.pow 2).const_mul 2
    have h0sq : ouBasis 0 0 ^ 2 = 1 := by simp [ouBasis]
    have h3 : HasDerivAt (fun y : ℝ ↦ J y + 1) 1 0 := by
      simpa [h0sq] using (hJ_deriv 0).add_const 1
    have hJ0_ne : J 0 + 1 ≠ 0 := (add_pos (hJ_pos 0) zero_lt_one).ne'
    refine (h1.sub (h2.div h3 hJ0_ne)).congr_deriv ?_
    rw [h0sq]; field_simp [hJ0_ne]; ring
  have hRHS : fpeOp (isoDrift ouBasis I_ou lam 1) (fun y ↦ P_lit y 0) 0 =
      2 - 2 / (J 0 + 1) ^ 2 := by
    have hP0 : (fun y ↦ P_lit y 0) = fun _ ↦ 1 := funext fun y ↦ hP_one y 0
    have hmul : (fun y ↦ isoDrift ouBasis I_ou lam 1 y * 1) = isoDrift ouBasis I_ou lam 1 :=
      funext fun y ↦ mul_one _
    have hd2 : deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) 0 = 0 := by simp
    rw [hP0, fpeOp_def, hmul, hd_D.deriv, hd2]
    ring
  rw [hφ_eq, hLHS, hRHS]
  have hJ0_pos : 0 < J 0 := hJ_pos 0
  have hsq_gt : 1 < (J 0 + 1) ^ 2 := by nlinarith
  have hdiv_lt : 2 / (J 0 + 1) ^ 2 < 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

end Papers.arxiv_2506_12939
