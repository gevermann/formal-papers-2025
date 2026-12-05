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

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Multi-Step Darboux–Crum Transformation and Partner Fokker–Planck Equations

Formalizes Section III (`\ref{crum}`–`\ref{P_DC}`, lines 154–205) of Choon-Lin Ho,
"Multi-parameter isospectral Fokker-Planck equations" (`arXiv:2506.12939v1`):

- inductive Darboux–Crum eigenstates `φ_k^(s)` (`darbouxEigenstate`), iterated lowering
  operators `A^(s-1) ⋯ A^(0)` (`iteratedDarboux`), step operators `A^(s)` (`darbouxStepOperator`)
  and `A^(s)†` (`darbouxStepAdjoint`), and shifted Hamiltonians `H_s` (`crumShiftedPotential`);
- Crum's Wronskian representation `\eqref{crum}` (`darbouxEigenstate_eq_crumTransform`,
  `darbouxEigenstate_eventuallyEq_crumTransform`), smoothness (`contDiffAt_darbouxEigenstate`),
  linearity of `iteratedDarboux`, and annihilation of the lowest `n` eigenstates
  (`darbouxEigenstate_eq_zero_of_lt`, `iteratedDarboux_eq_zero_of_lt`);
- isospectral eigenvalue equation `H_n φ_k^(n) = (ε_k - ε_n) φ_k^(n)`
  (`schrodingerOp_crumShiftedPotential_eigen`) and operator factorizations
  `A^(s)† A^(s) = H_s` (`darbouxStepAdjoint_comp_darbouxStepOperator`) and
  `A^(s) A^(s)† = H_{s+1} + (ε_{s+1} - ε_s)` (`darbouxStepOperator_comp_darbouxStepAdjoint`);
- partner Fokker–Planck drift `D^(n) = 2 (log |φ_n^(n)|)'` (`crumDrift`), separable modes
  (`crumFPEMode`), finite superpositions (`crumFPESolution`), forward PDE verification
  (`crumFPEMode_solves_fpe`, `crumFPESolution_solves_fpe`), and Darboux–Crum FPE solution
  transport `\eqref{P_DC}` (`crumFPESolution_eq_iteratedDarboux_original`).

## Main declarations

* `Papers.arxiv_2506_12939.darbouxEigenstate`, `Papers.arxiv_2506_12939.iteratedDarboux`,
  `Papers.arxiv_2506_12939.crumPrefix`, `Papers.arxiv_2506_12939.crumShiftedPotential`,
  `Papers.arxiv_2506_12939.darbouxStepOperator`,
  `Papers.arxiv_2506_12939.darbouxStepAdjoint`: inductive Darboux–Crum states, operators,
  and shifted potentials.
* `Papers.arxiv_2506_12939.darbouxEigenstate_eq_crumTransform`,
  `Papers.arxiv_2506_12939.darbouxEigenstate_eventuallyEq_crumTransform`,
  `Papers.arxiv_2506_12939.contDiffAt_darbouxEigenstate`,
  `Papers.arxiv_2506_12939.darbouxEigenstate_eq_zero_of_lt`,
  `Papers.arxiv_2506_12939.iteratedDarboux_eq_zero_of_lt`: Crum's Wronskian representation
  and annihilation of deleted eigenstates.
* `Papers.arxiv_2506_12939.schrodingerOp_crumShiftedPotential_eigen`,
  `Papers.arxiv_2506_12939.darbouxStepAdjoint_comp_darbouxStepOperator`,
  `Papers.arxiv_2506_12939.darbouxStepOperator_comp_darbouxStepAdjoint`: shifted Hamiltonian
  eigenvalue identity and intertwining operator factorizations.
* `Papers.arxiv_2506_12939.crumDrift`, `Papers.arxiv_2506_12939.crumFPEMode`,
  `Papers.arxiv_2506_12939.crumFPESolution`,
  `Papers.arxiv_2506_12939.crumFPEMode_solves_fpe`,
  `Papers.arxiv_2506_12939.crumFPESolution_solves_fpe`,
  `Papers.arxiv_2506_12939.crumFPESolution_eq_iteratedDarboux_original`: partner FPE drift
  and Darboux–Crum transport of Fokker–Planck solutions.
* `Papers.arxiv_2506_12939.ornsteinUhlenbeck_darbouxCrum_witness`: two-step Darboux–Crum
  benchmark verification on the Ornstein–Uhlenbeck Fokker–Planck system.

## Source correspondence

* `IsoFPE_v2.tex`, Section III (`\ref{crum}`–`\ref{P_DC}`,
  lines 154–205):
  - Eqs. (10)–(13): `darbouxEigenstate`, `iteratedDarboux`, `crumPrefix`,
    `crumShiftedPotential`, `darbouxStepOperator`, `darbouxStepAdjoint`,
    `schrodingerOp_crumShiftedPotential_eigen`,
    `darbouxStepAdjoint_comp_darbouxStepOperator`,
    `darbouxStepOperator_comp_darbouxStepAdjoint`, `darbouxEigenstate_eq_zero_of_lt`.
  - `\eqref{crum}`: `darbouxEigenstate_eq_crumTransform`,
    `darbouxEigenstate_eventuallyEq_crumTransform`.
  - `\eqref{P_DC}`: `crumDrift`, `crumFPEMode`, `crumFPESolution`,
    `crumFPEMode_solves_fpe`, `crumFPESolution_solves_fpe`,
    `crumFPESolution_eq_iteratedDarboux_original`, `iteratedDarboux_eq_zero_of_lt`.

## Formalization Notes

* In Section III of `IsoFPE_v2.tex` (`arXiv:2506.12939v1`), Eqs. (10)–(12) contain minor
  typographical misprints in concrete low-index displays—printing `A^(1)† A^(1)†` and `A^(0)†`
  in Eq. (10), `φ_1^(1)` in `A^(2)` in Eq. (11), and `A^(2) φ_2^(2) = 0` in Eq. (12)—whereas
  Eq. (13) states the general definition `A^(s) = ∂_x - (ln |φ_s^(s)|)'`, formalized in full
  generality in `darbouxStepOperator_comp_darbouxStepAdjoint` and
  `darbouxEigenstate_eq_zero_of_lt`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2506_12939

private lemma contDiffAt_of_le_nat {m n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (h : m ≤ n) : ContDiffAt ℝ m f x :=
  hf.of_le (by exact_mod_cast h)

private lemma eventually_contDiffAt_of_nat {m : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ m f x) : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ m f t :=
  hf.eventually (fun h ↦ ENat.natCast_ne_top m (WithTop.coe_injective h))

private lemma contDiffAt_analyticWronskian_snoc {m r : ℕ} {ψ : Fin m → ℝ → ℝ}
    {f : ℝ → ℝ} {x : ℝ}
    (hψ : ∀ j, ContDiffAt ℝ (m + r : ℕ) (ψ j) x)
    (hf : ContDiffAt ℝ (m + r : ℕ) f x) :
    ContDiffAt ℝ r (ODE.analyticWronskian (Fin.snoc ψ f)) x :=
  ODE.contDiffAt_analyticWronskian (n := r) (Fin.lastCases
    (by simpa [add_comm] using hf)
    (fun j ↦ by simpa [add_comm] using hψ j))

private lemma logDarbouxLower_congr {u₁ u₂ v₁ v₂ : ℝ → ℝ} {x : ℝ}
    (hu : u₁ =ᶠ[𝓝 x] u₂) (hv : v₁ =ᶠ[𝓝 x] v₂) :
    logDarbouxLower u₁ v₁ =ᶠ[𝓝 x] logDarbouxLower u₂ v₂ := by
  filter_upwards [hu.eventuallyEq_nhds, hv.eventuallyEq_nhds] with y huy hvy
  rw [logDarbouxLower_def, logDarbouxLower_def, huy.eq_of_nhds, huy.deriv_eq,
    hvy.eq_of_nhds, hvy.deriv_eq]

private lemma logDarbouxLower_eventuallyEq_zero {ψ f : ℝ → ℝ} {x : ℝ}
    (hf : f =ᶠ[𝓝 x] 0) :
    logDarbouxLower ψ f =ᶠ[𝓝 x] 0 := by
  filter_upwards [hf.eventuallyEq_nhds] with y hy
  rw [logDarbouxLower_def, hy.deriv_eq, hy.eq_of_nhds]
  simp

private lemma logDarbouxLower_add {ψ f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    logDarbouxLower ψ (fun y ↦ f y + g y) x =
      logDarbouxLower ψ f x + logDarbouxLower ψ g x := by
  rw [logDarbouxLower_def, logDarbouxLower_def, logDarbouxLower_def, deriv_fun_add hf hg]
  ring

private lemma logDarbouxLower_smul (ψ : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    logDarbouxLower ψ (fun y ↦ c * f y) x = c * logDarbouxLower ψ f x := by
  rw [logDarbouxLower_def, logDarbouxLower_def, deriv_const_mul_field]
  ring

private lemma schrodingerOp_sub_const (V f : ℝ → ℝ) (c x : ℝ) :
    ODE.schrodingerOp (fun y ↦ V y - c) f x = ODE.schrodingerOp V f x - c * f x := by
  rw [ODE.schrodingerOp_def, ODE.schrodingerOp_def]
  ring

private lemma schrodingerOp_add_const (V f : ℝ → ℝ) (c x : ℝ) :
    ODE.schrodingerOp (fun y ↦ V y + c) f x = ODE.schrodingerOp V f x + c * f x := by
  rw [ODE.schrodingerOp_def, ODE.schrodingerOp_def]
  ring

private lemma contDiffAt_two_deriv_log_abs {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hx : f x ≠ 0) :
    ContDiffAt ℝ 1 (fun y ↦ 2 * deriv (fun z ↦ Real.log |f z|) y) x := by
  have hlog : (fun z ↦ Real.log |f z|) = fun z ↦ (1 / 2 : ℝ) * Real.log (f z ^ 2) :=
    funext fun z ↦ by rw [Real.log_abs, Real.log_pow]; push_cast; ring
  have hcd2 : ContDiffAt ℝ 2 (fun z ↦ Real.log |f z|) x := by
    rw [hlog]
    exact contDiffAt_const.mul ((hf.pow 2).log (pow_ne_zero 2 hx))
  exact contDiffAt_const.mul (hcd2.derivWithin (m := 1) (by norm_num))

/-! ### 1. Inductive Darboux–Crum States, Operators, and Shifted Hamiltonians -/

/-- The `s`-step Darboux–Crum transformed eigenstate `φ_k^(s)(x)`, defined inductively by
`φ_k^(0) = φ_k` and `φ_k^(s + 1) = A^(s) φ_k^(s)`. -/
noncomputable def darbouxEigenstate (φ : ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, k, x => φ k x
  | s + 1, k, x => logDarbouxLower (darbouxEigenstate φ s s) (darbouxEigenstate φ s k) x

/-- Definitional formula for `darbouxEigenstate`. -/
theorem darbouxEigenstate_def (φ : ℕ → ℝ → ℝ) (s k : ℕ) (x : ℝ) :
    darbouxEigenstate φ s k x = match s with
      | 0 => φ k x
      | s + 1 => logDarbouxLower (darbouxEigenstate φ s s) (darbouxEigenstate φ s k) x := by
  cases s <;> rfl

/-- Base case `s = 0` for `darbouxEigenstate`. -/
@[simp, grind =]
theorem darbouxEigenstate_zero (φ : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) :
    darbouxEigenstate φ 0 k x = φ k x := rfl

/-- Inductive step `s + 1` for `darbouxEigenstate`. -/
@[simp, grind =]
theorem darbouxEigenstate_succ (φ : ℕ → ℝ → ℝ) (s k : ℕ) (x : ℝ) :
    darbouxEigenstate φ (s + 1) k x =
      logDarbouxLower (darbouxEigenstate φ s s) (darbouxEigenstate φ s k) x := rfl

/-- The `s`-step iterated Darboux lowering operator `A^(s - 1) ⋯ A^(0)` applied to `f`. -/
noncomputable def iteratedDarboux (φ : ℕ → ℝ → ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | s + 1, f => logDarbouxLower (darbouxEigenstate φ s s) (iteratedDarboux φ s f)

/-- Definitional formula for `iteratedDarboux`. -/
theorem iteratedDarboux_def (φ : ℕ → ℝ → ℝ) (s : ℕ) (f : ℝ → ℝ) :
    iteratedDarboux φ s f = match s with
      | 0 => f
      | s + 1 => logDarbouxLower (darbouxEigenstate φ s s) (iteratedDarboux φ s f) := by
  cases s <;> rfl

/-- Base case `s = 0` for `iteratedDarboux`. -/
@[simp, grind =]
theorem iteratedDarboux_zero (φ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) :
    iteratedDarboux φ 0 f = f := rfl

/-- Inductive step `s + 1` for `iteratedDarboux`. -/
@[simp, grind =]
theorem iteratedDarboux_succ (φ : ℕ → ℝ → ℝ) (s : ℕ) (f : ℝ → ℝ) :
    iteratedDarboux φ (s + 1) f =
      logDarbouxLower (darbouxEigenstate φ s s) (iteratedDarboux φ s f) := rfl

/-- Applying the `n`-step iterated Darboux operator to `φ k` yields `darbouxEigenstate φ n k`. -/
@[simp]
theorem iteratedDarboux_eigenstate (φ : ℕ → ℝ → ℝ) (n k : ℕ) (x : ℝ) :
    iteratedDarboux φ n (φ k) x = darbouxEigenstate φ n k x := by
  have hfn : iteratedDarboux φ n (φ k) = darbouxEigenstate φ n k := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iteratedDarboux_succ, ih]
      rfl
  exact congrFun hfn x

/-- Prefix tuple `(φ 0, …, φ (n - 1))` of the first `n` eigenstates. -/
noncomputable def crumPrefix (φ : ℕ → ℝ → ℝ) (n : ℕ) : Fin n → ℝ → ℝ :=
  fun i ↦ φ i.val

/-- Definitional formula for `crumPrefix`. -/
theorem crumPrefix_def (φ : ℕ → ℝ → ℝ) (n : ℕ) :
    crumPrefix φ n = fun i ↦ φ i.val := rfl

/-- Pointwise evaluation of `crumPrefix`. -/
@[simp, grind =]
theorem crumPrefix_apply (φ : ℕ → ℝ → ℝ) (n : ℕ) (i : Fin n) :
    crumPrefix φ n i = φ i.val := rfl

private lemma snoc_crumPrefix (φ : ℕ → ℝ → ℝ) (n : ℕ) :
    Fin.snoc (α := fun _ ↦ ℝ → ℝ) (crumPrefix φ n) (φ n) = crumPrefix φ (n + 1) := by
  ext i y
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last, crumPrefix_apply]
    rfl
  · rw [Fin.snoc_castSucc, crumPrefix_apply, crumPrefix_apply]
    rfl

private lemma eventually_crumPrefix_wronskian_ne_zero {φ : ℕ → ℝ → ℝ} {k n : ℕ} {x : ℝ}
    (hkn : k ≤ n)
    (hφ : ∀ j : Fin n, ContDiffAt ℝ (n + 1 : ℕ) (φ j.val) x)
    (hW : ∀ m ≤ k, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) :
    ∀ᶠ t in 𝓝 x, ∀ m ≤ k, ODE.analyticWronskian (crumPrefix φ m) t ≠ 0 := by
  have hall : ∀ᶠ t in 𝓝 x,
      ∀ m : Fin (k + 1), ODE.analyticWronskian (crumPrefix φ m.val) t ≠ 0 := by
    refine Filter.eventually_all.mpr fun m ↦ ?_
    have hcd : ContDiffAt ℝ 1 (ODE.analyticWronskian (crumPrefix φ m.val)) x :=
      ODE.contDiffAt_analyticWronskian (n := 1) fun j ↦ by
        rw [crumPrefix_apply]
        exact contDiffAt_of_le_nat
          (hφ ⟨j.val, lt_of_lt_of_le (lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp m.isLt))
            hkn⟩) (by omega)
    exact hcd.continuousAt.eventually_ne (hW m.val (Nat.lt_succ_iff.mp m.isLt))
  exact hall.mono fun t ht m hm ↦ ht ⟨m, Nat.lt_succ_of_le hm⟩

/-- The `n`-step shifted Darboux–Crum potential
`U_n(x) = U(x) - 2 (log |W[φ_0, …, φ_{n-1}]|)''(x) - ε_n`, corresponding to `H_n = A^(n)† A^(n)`. -/
noncomputable def crumShiftedPotential (U : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ)
    (n : ℕ) (x : ℝ) : ℝ :=
  ODE.crumPotential U (crumPrefix φ n) x - ε n

/-- Definitional formula for `crumShiftedPotential`. -/
theorem crumShiftedPotential_def (U : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ)
    (n : ℕ) (x : ℝ) :
    crumShiftedPotential U φ ε n x = ODE.crumPotential U (crumPrefix φ n) x - ε n := rfl

/-- Pointwise evaluation of `crumShiftedPotential`. -/
@[simp, grind =]
theorem crumShiftedPotential_apply (U : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ)
    (n : ℕ) (x : ℝ) :
    crumShiftedPotential U φ ε n x = ODE.crumPotential U (crumPrefix φ n) x - ε n := rfl

/-- At `n = 0`, `crumShiftedPotential U φ ε 0 x = U x - ε 0`. -/
theorem crumShiftedPotential_zero (U : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (x : ℝ) :
    crumShiftedPotential U φ ε 0 x = U x - ε 0 := by
  rw [crumShiftedPotential_def, ODE.crumPotential_zero]

/-- The `s`-step Darboux lowering operator `A^(s) = ∂_x - (log |φ_s^(s)|)'`. -/
noncomputable def darbouxStepOperator (φ : ℕ → ℝ → ℝ) (s : ℕ) : (ℝ → ℝ) → (ℝ → ℝ) :=
  logDarbouxLower (darbouxEigenstate φ s s)

/-- Definitional formula for `darbouxStepOperator`. -/
theorem darbouxStepOperator_def (φ : ℕ → ℝ → ℝ) (s : ℕ) :
    darbouxStepOperator φ s = logDarbouxLower (darbouxEigenstate φ s s) := rfl

/-- Pointwise evaluation of `darbouxStepOperator`. -/
@[simp, grind =]
theorem darbouxStepOperator_apply (φ : ℕ → ℝ → ℝ) (s : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    darbouxStepOperator φ s f x = logDarbouxLower (darbouxEigenstate φ s s) f x := rfl

/-- The `s`-step Darboux raising operator `A^(s)† = -∂_x - (log |φ_s^(s)|)'`. -/
noncomputable def darbouxStepAdjoint (φ : ℕ → ℝ → ℝ) (s : ℕ) : (ℝ → ℝ) → (ℝ → ℝ) :=
  logDarbouxRaise (darbouxEigenstate φ s s)

/-- Definitional formula for `darbouxStepAdjoint`. -/
theorem darbouxStepAdjoint_def (φ : ℕ → ℝ → ℝ) (s : ℕ) :
    darbouxStepAdjoint φ s = logDarbouxRaise (darbouxEigenstate φ s s) := rfl

/-- Pointwise evaluation of `darbouxStepAdjoint`. -/
@[simp, grind =]
theorem darbouxStepAdjoint_apply (φ : ℕ → ℝ → ℝ) (s : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    darbouxStepAdjoint φ s f x = logDarbouxRaise (darbouxEigenstate φ s s) f x := rfl

/-! ### 2. Crum's Wronskian Formula, Smoothness, Linearity, and Annihilation -/

/-- Local equality on `𝓝 x` between the `n`-step inductive Darboux eigenstate
`darbouxEigenstate φ n k` and Crum's Wronskian ratio `ODE.crumTransform (crumPrefix φ n) (φ k)`. -/
theorem darbouxEigenstate_eventuallyEq_crumTransform :
    ∀ {n k : ℕ} {φ : ℕ → ℝ → ℝ} {x : ℝ},
      (∀ j : Fin n, ContDiffAt ℝ (n + 1 : ℕ) (φ j.val) x) →
      ContDiffAt ℝ (n + 1 : ℕ) (φ k) x →
      (∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) →
      darbouxEigenstate φ n k =ᶠ[𝓝 x] ODE.crumTransform (crumPrefix φ n) (φ k)
  | 0, k, φ, x, _, _, _ => by
    filter_upwards with t
    rw [darbouxEigenstate_zero, ODE.crumTransform_zero]
  | n + 1, k, φ, x, hφ, hφk, hW => by
    have hφ_ev : ∀ᶠ t in 𝓝 x, ∀ j : Fin (n + 1), ContDiffAt ℝ (n + 2 : ℕ) (φ j.val) t :=
      Filter.eventually_all.mpr fun j ↦ eventually_contDiffAt_of_nat (hφ j)
    have hφk_ev : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ (n + 2 : ℕ) (φ k) t :=
      eventually_contDiffAt_of_nat hφk
    have hW_ev := eventually_crumPrefix_wronskian_ne_zero le_rfl hφ hW
    filter_upwards [hφ_ev, hφk_ev, hW_ev] with t hφt hφkt hWt
    have hφt_n : ∀ j : Fin n, ContDiffAt ℝ (n + 1 : ℕ) (φ j.val) t :=
      fun j ↦ contDiffAt_of_le_nat (hφt j.castSucc) (by omega)
    have hφnt : ContDiffAt ℝ (n + 1 : ℕ) (φ n) t :=
      contDiffAt_of_le_nat (hφt (Fin.last n)) (by omega)
    have hφkt' : ContDiffAt ℝ (n + 1 : ℕ) (φ k) t := contDiffAt_of_le_nat hφkt (by omega)
    have hWt_n : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) t ≠ 0 :=
      fun m hm ↦ hWt m (Nat.le_succ_of_le hm)
    have hev_n : darbouxEigenstate φ n n =ᶠ[𝓝 t] ODE.crumTransform (crumPrefix φ n) (φ n) :=
      darbouxEigenstate_eventuallyEq_crumTransform hφt_n hφnt hWt_n
    have hev_k : darbouxEigenstate φ n k =ᶠ[𝓝 t] ODE.crumTransform (crumPrefix φ n) (φ k) :=
      darbouxEigenstate_eventuallyEq_crumTransform hφt_n hφkt' hWt_n
    rw [darbouxEigenstate_succ, (logDarbouxLower_congr hev_n hev_k).eq_of_nhds]
    let ψ₀ : Fin n → ℝ → ℝ := crumPrefix φ n
    let φₙ : ℝ → ℝ := ODE.crumTransform ψ₀ (φ n)
    let χₙ : ℝ → ℝ := ODE.crumTransform ψ₀ (φ k)
    have hWn : ODE.analyticWronskian ψ₀ t ≠ 0 := hWt n (Nat.le_succ n)
    have hWn1 : ODE.analyticWronskian (crumPrefix φ (n + 1)) t ≠ 0 := hWt (n + 1) le_rfl
    have hφₙ_ne : φₙ t ≠ 0 := by
      simp only [φₙ, ODE.crumTransform_def, ψ₀, snoc_crumPrefix]
      exact div_ne_zero hWn1 hWn
    rw [logDarbouxLower_eq_darbouxTransform hφₙ_ne, ODE.darbouxTransform_def]
    let F : Fin 2 → ℝ → ℝ :=
      ![fun s ↦ ODE.analyticWronskian (Fin.snoc ψ₀ (φ n)) s,
        fun s ↦ ODE.analyticWronskian (Fin.snoc ψ₀ (φ k)) s]
    have hW0_cd : ContDiffAt ℝ 2 (ODE.analyticWronskian ψ₀) t := by
      refine ODE.contDiffAt_analyticWronskian (n := 2) fun j ↦ ?_
      change ContDiffAt ℝ (2 + (n - 1) : ℕ) (crumPrefix φ n j) t
      rw [crumPrefix_apply]
      exact contDiffAt_of_le_nat (hφt j.castSucc) (by omega)
    have hF_cd : ∀ j : Fin 2, ContDiffAt ℝ 2 (F j) t := fun j ↦ by
      fin_cases j
      · exact contDiffAt_analyticWronskian_snoc
          (fun i ↦ by
            change ContDiffAt ℝ (n + 2 : ℕ) (crumPrefix φ n i) t
            rw [crumPrefix_apply]
            exact hφt i.castSucc)
          (hφt (Fin.last n))
      · exact contDiffAt_analyticWronskian_snoc
          (fun i ↦ by
            change ContDiffAt ℝ (n + 2 : ℕ) (crumPrefix φ n i) t
            rw [crumPrefix_apply]
            exact hφt i.castSucc)
          hφkt
    have hmul : ODE.analyticWronskian ![φₙ, χₙ] t =
        (ODE.analyticWronskian ψ₀ t)⁻¹ ^ 2 * ODE.analyticWronskian F t := by
      rw [show ![φₙ, χₙ] = fun j s ↦ (ODE.analyticWronskian ψ₀ s)⁻¹ * F j s from by
        ext j s
        fin_cases j <;> simp [F, φₙ, χₙ, ODE.crumTransform_def, div_eq_inv_mul]]
      exact ODE.analyticWronskian_mul_left (hW0_cd.inv hWn) hF_cd
    have hSJ := ODE.analyticWronskian_pair_wronskian (ψ := ψ₀) (f := φ n) (g := φ k) (x := t)
      hφt_n hφnt hφkt'
    rw [hmul, hSJ]
    simp only [φₙ, ODE.crumTransform_def, ψ₀, snoc_crumPrefix]
    field_simp
    rw [mul_div_cancel_left₀ _ hWn]

/-- Crum's Wronskian representation:
`φ_k^(n)(x) = W[φ_0, …, φ_{n-1}, φ_k](x) / W[φ_0, …, φ_{n-1}](x)`. -/
theorem darbouxEigenstate_eq_crumTransform {φ : ℕ → ℝ → ℝ} {n k : ℕ} {x : ℝ}
    (hφ : ∀ j : Fin n, ContDiffAt ℝ (n + 1 : ℕ) (φ j.val) x)
    (hφk : ContDiffAt ℝ (n + 1 : ℕ) (φ k) x)
    (hW : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) :
    darbouxEigenstate φ n k x = ODE.crumTransform (crumPrefix φ n) (φ k) x :=
  (darbouxEigenstate_eventuallyEq_crumTransform hφ hφk hW).eq_of_nhds

/-- Smoothness of `darbouxEigenstate`: `C^(n + r)` inputs (`1 ≤ r`) with nonvanishing prefix
Wronskians at `x` produce a `C^r` Darboux eigenstate `φ_k^(n)` at `x`. -/
theorem contDiffAt_darbouxEigenstate {φ : ℕ → ℝ → ℝ} {n k r : ℕ} {x : ℝ}
    (hr : 1 ≤ r)
    (hφ : ∀ j : Fin n, ContDiffAt ℝ (n + r : ℕ) (φ j.val) x)
    (hφk : ContDiffAt ℝ (n + r : ℕ) (φ k) x)
    (hW : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) :
    ContDiffAt ℝ r (darbouxEigenstate φ n k) x := by
  have hev := darbouxEigenstate_eventuallyEq_crumTransform
    (fun j ↦ contDiffAt_of_le_nat (hφ j) (by omega))
    (contDiffAt_of_le_nat hφk (by omega)) hW
  have hnum : ContDiffAt ℝ r
      (ODE.analyticWronskian (Fin.snoc (crumPrefix φ n) (φ k))) x :=
    contDiffAt_analyticWronskian_snoc (fun i ↦ by rw [crumPrefix_apply]; exact hφ i) hφk
  have hden : ContDiffAt ℝ r (ODE.analyticWronskian (crumPrefix φ n)) x :=
    ODE.contDiffAt_analyticWronskian (n := r) fun i ↦ by
      rw [crumPrefix_apply]
      exact contDiffAt_of_le_nat (hφ i) (by omega)
  have hcrum : ContDiffAt ℝ r (ODE.crumTransform (crumPrefix φ n) (φ k)) x := by
    rw [show ODE.crumTransform (crumPrefix φ n) (φ k) =
      fun t ↦ ODE.analyticWronskian (Fin.snoc (crumPrefix φ n) (φ k)) t /
        ODE.analyticWronskian (crumPrefix φ n) t from
      funext (ODE.crumTransform_def (crumPrefix φ n) (φ k))]
    exact hnum.div hden (hW n le_rfl)
  exact hcrum.congr_of_eventuallyEq hev

/-- Pointwise annihilation `A^(s) φ_s^(s)(x) = 0` at a single step where `φ_s^(s)(x) ≠ 0`. -/
theorem darbouxEigenstate_succ_self {φ : ℕ → ℝ → ℝ} {s : ℕ} {x : ℝ}
    (h0 : darbouxEigenstate φ s s x ≠ 0) :
    darbouxEigenstate φ (s + 1) s x = 0 := by
  rw [darbouxEigenstate_succ, logDarbouxLower_self h0]

/-- Annihilation of all lower eigenstates: for `s < n`, `φ_s^(n)(x) = 0`. -/
theorem darbouxEigenstate_eq_zero_of_lt {φ : ℕ → ℝ → ℝ} {s n : ℕ} {x : ℝ}
    (hsn : s < n)
    (hφ : ∀ j : Fin (s + 1), ContDiffAt ℝ (s + 1 : ℕ) (φ j.val) x)
    (hW : ∀ m ≤ s + 1, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) :
    darbouxEigenstate φ n s x = 0 := by
  have hφ_s : ∀ j : Fin s, ContDiffAt ℝ (s + 1 : ℕ) (φ j.val) x :=
    fun j ↦ hφ j.castSucc
  have hφs : ContDiffAt ℝ (s + 1 : ℕ) (φ s) x := hφ (Fin.last s)
  have hW_s : ∀ m ≤ s, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0 :=
    fun m hm ↦ hW m (Nat.le_succ_of_le hm)
  have hcd : ContDiffAt ℝ 1 (darbouxEigenstate φ s s) x :=
    contDiffAt_darbouxEigenstate (r := 1) le_rfl hφ_s hφs hW_s
  have hne : darbouxEigenstate φ s s x ≠ 0 := by
    rw [darbouxEigenstate_eq_crumTransform hφ_s hφs hW_s, ODE.crumTransform_def, snoc_crumPrefix]
    exact div_ne_zero (hW (s + 1) le_rfl) (hW s (Nat.le_succ s))
  have hbase : darbouxEigenstate φ (s + 1) s =ᶠ[𝓝 x] 0 := by
    filter_upwards [hcd.continuousAt.eventually_ne hne] with y hy
    exact darbouxEigenstate_succ_self hy
  have hstep : ∀ d : ℕ, darbouxEigenstate φ (s + 1 + d) s =ᶠ[𝓝 x] 0 := by
    intro d
    induction d with
    | zero => simpa using hbase
    | succ d ih =>
      have hfn : darbouxEigenstate φ (s + 1 + (d + 1)) s =
          logDarbouxLower (darbouxEigenstate φ (s + 1 + d) (s + 1 + d))
            (darbouxEigenstate φ (s + 1 + d) s) :=
        funext (darbouxEigenstate_succ φ (s + 1 + d) s)
      rw [hfn]
      exact logDarbouxLower_eventuallyEq_zero ih
  have hsub : s + 1 + (n - (s + 1)) = n := Nat.add_sub_cancel' hsn
  exact (hsub ▸ hstep (n - (s + 1))).eq_of_nhds

/-- Annihilation of all lower eigenstates under `iteratedDarboux`: for `s < n`,
`A^(n - 1) ⋯ A^(0) φ_s(x) = 0`. -/
theorem iteratedDarboux_eq_zero_of_lt {φ : ℕ → ℝ → ℝ} {s n : ℕ} {x : ℝ}
    (hsn : s < n)
    (hφ : ∀ j : Fin (s + 1), ContDiffAt ℝ (s + 1 : ℕ) (φ j.val) x)
    (hW : ∀ m ≤ s + 1, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) :
    iteratedDarboux φ n (φ s) x = 0 := by
  rw [iteratedDarboux_eigenstate]
  exact darbouxEigenstate_eq_zero_of_lt hsn hφ hW

/-- Local congruence of `iteratedDarboux` under neighborhood equality `=ᶠ[𝓝 x]`. -/
theorem iteratedDarboux_congr (φ : ℕ → ℝ → ℝ) :
    ∀ {n : ℕ} {f g : ℝ → ℝ} {x : ℝ},
      f =ᶠ[𝓝 x] g → iteratedDarboux φ n f =ᶠ[𝓝 x] iteratedDarboux φ n g
  | 0, _, _, _, h => h
  | n + 1, f, g, x, h => by
    have ih := iteratedDarboux_congr φ (n := n) h
    rw [iteratedDarboux_succ φ n f, iteratedDarboux_succ φ n g]
    exact logDarbouxLower_congr EventuallyEq.rfl ih

/-- Scalar homogeneity of `iteratedDarboux`. -/
theorem iteratedDarboux_smul (φ : ℕ → ℝ → ℝ) :
    ∀ (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ),
      iteratedDarboux φ n (fun y ↦ c * f y) x = c * iteratedDarboux φ n f x
  | 0, _, _, _ => rfl
  | n + 1, c, f, x => by
    have hfn : iteratedDarboux φ n (fun y ↦ c * f y) =
        fun y ↦ c * iteratedDarboux φ n f y :=
      funext (iteratedDarboux_smul φ n c f)
    rw [iteratedDarboux_succ, hfn, logDarbouxLower_smul, iteratedDarboux_succ]

/-- Smoothness preservation for `iteratedDarboux`: `C^(n + r)` inputs with `C^(n + r + 1)`
seeds and nonvanishing prefix Wronskians yield a `C^r` output at `x`. -/
theorem contDiffAt_iteratedDarboux {φ : ℕ → ℝ → ℝ} :
    ∀ {n r : ℕ} {f : ℝ → ℝ} {x : ℝ},
      (∀ j : Fin n, ContDiffAt ℝ (n + r + 1 : ℕ) (φ j.val) x) →
      ContDiffAt ℝ (n + r : ℕ) f x →
      (∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) →
      ContDiffAt ℝ r (iteratedDarboux φ n f) x
  | 0, _, _, _, _, hf, _ => by simpa using hf
  | n + 1, r, f, x, hφ, hf, hW => by
    have hφ_n : ∀ j : Fin n, ContDiffAt ℝ (n + (r + 1) + 1 : ℕ) (φ j.val) x :=
      fun j ↦ contDiffAt_of_le_nat (hφ j.castSucc) (by omega)
    have hW_n : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0 :=
      fun m hm ↦ hW m (Nat.le_succ_of_le hm)
    have hf_cd : ContDiffAt ℝ (r + 1 : ℕ) (iteratedDarboux φ n f) x :=
      contDiffAt_iteratedDarboux hφ_n (contDiffAt_of_le_nat hf (by omega)) hW_n
    have hψ_cd : ContDiffAt ℝ (r + 1 : ℕ) (darbouxEigenstate φ n n) x :=
      contDiffAt_darbouxEigenstate (by omega)
        (fun j ↦ contDiffAt_of_le_nat (hφ j.castSucc) (by omega))
        (contDiffAt_of_le_nat (hφ (Fin.last n)) (by omega)) hW_n
    have hψ_ne : darbouxEigenstate φ n n x ≠ 0 := by
      have hφn : ContDiffAt ℝ (n + 1 : ℕ) (φ n) x :=
        contDiffAt_of_le_nat (hφ (Fin.last n)) (by omega)
      rw [darbouxEigenstate_eq_crumTransform
        (fun j ↦ contDiffAt_of_le_nat (hφ j.castSucc) (by omega)) hφn hW_n,
        ODE.crumTransform_def, snoc_crumPrefix]
      exact div_ne_zero (hW (n + 1) le_rfl) (hW n (Nat.le_succ n))
    have hfn : iteratedDarboux φ (n + 1) f =
        fun y ↦ deriv (iteratedDarboux φ n f) y -
          (deriv (darbouxEigenstate φ n n) y / darbouxEigenstate φ n n y) *
            iteratedDarboux φ n f y := funext fun y ↦ by
      rw [iteratedDarboux_succ, logDarbouxLower_def]
    rw [hfn]
    have h1 : ContDiffAt ℝ r (deriv (iteratedDarboux φ n f)) x :=
      hf_cd.derivWithin (m := r) (by simp)
    have h2 : ContDiffAt ℝ r (deriv (darbouxEigenstate φ n n)) x :=
      hψ_cd.derivWithin (m := r) (by simp)
    exact h1.sub ((h2.div (contDiffAt_of_le_nat hψ_cd (by omega)) hψ_ne).mul
      (contDiffAt_of_le_nat hf_cd (by omega)))

/-- Local additivity of `iteratedDarboux` on `C^n` functions at `x`. -/
theorem iteratedDarboux_add {φ : ℕ → ℝ → ℝ} :
    ∀ {n : ℕ} {f g : ℝ → ℝ} {x : ℝ},
      (∀ j : Fin n, ContDiffAt ℝ (n + 1 : ℕ) (φ j.val) x) →
      ContDiffAt ℝ n f x →
      ContDiffAt ℝ n g x →
      (∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) →
      iteratedDarboux φ n (fun y ↦ f y + g y) =ᶠ[𝓝 x]
        fun y ↦ iteratedDarboux φ n f y + iteratedDarboux φ n g y
  | 0, _, _, _, _, _, _, _ => EventuallyEq.rfl
  | n + 1, f, g, x, hφ, hf, hg, hW => by
    have hφ_ev : ∀ᶠ t in 𝓝 x, ∀ j : Fin (n + 1), ContDiffAt ℝ (n + 2 : ℕ) (φ j.val) t :=
      Filter.eventually_all.mpr fun j ↦ eventually_contDiffAt_of_nat (hφ j)
    have hW_ev := eventually_crumPrefix_wronskian_ne_zero (Nat.le_succ n) hφ
      (fun m hm ↦ hW m (Nat.le_succ_of_le hm))
    filter_upwards [hφ_ev, eventually_contDiffAt_of_nat hf, eventually_contDiffAt_of_nat hg,
      hW_ev] with t hφt hft hgt hWt
    have hφt_n : ∀ j : Fin n, ContDiffAt ℝ (n + 1 : ℕ) (φ j.val) t :=
      fun j ↦ contDiffAt_of_le_nat (hφt j.castSucc) (by omega)
    have hφt_n2 : ∀ j : Fin n, ContDiffAt ℝ (n + 1 + 1 : ℕ) (φ j.val) t :=
      fun j ↦ hφt j.castSucc
    have hih : iteratedDarboux φ n (fun y ↦ f y + g y) =ᶠ[𝓝 t]
        fun y ↦ iteratedDarboux φ n f y + iteratedDarboux φ n g y :=
      iteratedDarboux_add hφt_n (contDiffAt_of_le_nat hft (by omega))
        (contDiffAt_of_le_nat hgt (by omega)) hWt
    have hdf : DifferentiableAt ℝ (iteratedDarboux φ n f) t :=
      (contDiffAt_iteratedDarboux (r := 1) hφt_n2 hft hWt).differentiableAt (by simp)
    have hdg : DifferentiableAt ℝ (iteratedDarboux φ n g) t :=
      (contDiffAt_iteratedDarboux (r := 1) hφt_n2 hgt hWt).differentiableAt (by simp)
    rw [iteratedDarboux_succ,
      (logDarbouxLower_congr EventuallyEq.rfl hih).eq_of_nhds,
      logDarbouxLower_add hdf hdg, iteratedDarboux_succ, iteratedDarboux_succ]

/-- Finite-sum linearity of `iteratedDarboux` on `C^n` summands at `x`. -/
theorem iteratedDarboux_finset_sum {ι : Type*} (s : Finset ι) {φ : ℕ → ℝ → ℝ}
    {f : ι → ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hφ : ∀ j : Fin n, ContDiffAt ℝ (n + 1 : ℕ) (φ j.val) x)
    (hW : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0)
    (hf : ∀ k ∈ s, ContDiffAt ℝ n (f k) x) :
    iteratedDarboux φ n (fun y ↦ ∑ k ∈ s, f k y) x =
      ∑ k ∈ s, iteratedDarboux φ n (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using iteratedDarboux_smul φ n 0 (fun _ ↦ 0) x
  | @insert a s ha ih =>
    have hsum_cd : ContDiffAt ℝ n (fun y ↦ ∑ k ∈ s, f k y) x :=
      ContDiffAt.sum fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert ha]
    rw [(iteratedDarboux_add hφ (hf a (Finset.mem_insert_self a s)) hsum_cd hW).eq_of_nhds,
      ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))]

/-! ### 3. Shifted Hamiltonian Eigenvalue and Factorization Identities -/

/-- Eigenvalue equation `H_n φ_k^(n)(x) = (ε_k - ε_n) φ_k^(n)(x)` for the `n`-step shifted
Darboux–Crum Hamiltonian `H_n = ODE.schrodingerOp (crumShiftedPotential U φ ε n)`. -/
theorem schrodingerOp_crumShiftedPotential_eigen {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
    {ε : ℕ → ℝ} {n k : ℕ} {x : ℝ}
    (hφ : ∀ j : Fin n, ContDiffAt ℝ (n + 2 : ℕ) (φ j.val) x)
    (hφk : ContDiffAt ℝ (n + 2 : ℕ) (φ k) x)
    (heig : ∀ j : Fin n,
      ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 x] fun y ↦ ε j.val * φ j.val y)
    (heigk : ODE.schrodingerOp U (φ k) =ᶠ[𝓝 x] fun y ↦ ε k * φ k y)
    (hW : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) :
    ODE.schrodingerOp (crumShiftedPotential U φ ε n) (darbouxEigenstate φ n k) x =
      (ε k - ε n) * darbouxEigenstate φ n k x := by
  have hcrum := ODE.schrodingerOp_crumTransform (U := U) (ψ := crumPrefix φ n)
    (Eψ := fun j : Fin n ↦ ε j.val) (φ := φ k) (E := ε k) (x := x)
    hφ hφk heig heigk (fun m hm ↦ hW m hm)
  have hev : darbouxEigenstate φ n k =ᶠ[𝓝 x] ODE.crumTransform (crumPrefix φ n) (φ k) :=
    darbouxEigenstate_eventuallyEq_crumTransform
      (fun j ↦ contDiffAt_of_le_nat (hφ j) (by omega))
      (contDiffAt_of_le_nat hφk (by omega)) hW
  have heig_crum :
      ODE.schrodingerOp (ODE.crumPotential U (crumPrefix φ n))
        (darbouxEigenstate φ n k) x = ε k * darbouxEigenstate φ n k x := by
    rw [ODE.schrodingerOp_congr rfl hev, hev.eq_of_nhds]
    exact hcrum
  have hpot : crumShiftedPotential U φ ε n =
      fun y ↦ ODE.crumPotential U (crumPrefix φ n) y - ε n :=
    funext (crumShiftedPotential_def U φ ε n)
  rw [hpot, schrodingerOp_sub_const, heig_crum]
  ring

private lemma schrodingerOp_crumShiftedPotential_ground_eventuallyEq {U : ℝ → ℝ}
    {φ : ℕ → ℝ → ℝ} {ε : ℕ → ℝ} {s : ℕ} {x : ℝ}
    (hφ : ∀ j : Fin (s + 1), ContDiffAt ℝ (s + 3 : ℕ) (φ j.val) x)
    (heig : ∀ j : Fin (s + 1),
      ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 x] fun y ↦ ε j.val * φ j.val y)
    (hW : ∀ m ≤ s + 1, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) :
    ODE.schrodingerOp (crumShiftedPotential U φ ε s) (darbouxEigenstate φ s s) =ᶠ[𝓝 x]
      fun y ↦ 0 * darbouxEigenstate φ s s y := by
  have hφ_ev : ∀ᶠ y in 𝓝 x, ∀ j : Fin (s + 1), ContDiffAt ℝ (s + 3 : ℕ) (φ j.val) y :=
    Filter.eventually_all.mpr fun j ↦ eventually_contDiffAt_of_nat (hφ j)
  have heig_ev : ∀ᶠ y in 𝓝 x,
      ∀ j : Fin (s + 1), ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 y] fun z ↦ ε j.val * φ j.val z :=
    Filter.eventually_all.mpr fun j ↦ (heig j).eventuallyEq_nhds
  have hW_ev := eventually_crumPrefix_wronskian_ne_zero le_rfl
    (fun j ↦ contDiffAt_of_le_nat (hφ j) (by omega)) hW
  filter_upwards [hφ_ev, heig_ev, hW_ev] with y hφy heigy hWy
  have h := schrodingerOp_crumShiftedPotential_eigen (U := U) (φ := φ) (ε := ε)
    (n := s) (k := s) (x := y)
    (fun j ↦ contDiffAt_of_le_nat (hφy j.castSucc) (by omega))
    (contDiffAt_of_le_nat (hφy (Fin.last s)) (by omega))
    (fun j ↦ heigy j.castSucc) (heigy (Fin.last s))
    (fun m hm ↦ hWy m (Nat.le_succ_of_le hm))
  simpa using h

/-- Factorization `A^(s)† A^(s) = H_s` of the `s`-step shifted Schrödinger Hamiltonian. -/
theorem darbouxStepAdjoint_comp_darbouxStepOperator {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
    {ε : ℕ → ℝ} {f : ℝ → ℝ} {s : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x)
    (hφ : ∀ j : Fin (s + 1), ContDiffAt ℝ (s + 3 : ℕ) (φ j.val) x)
    (heig : ∀ j : Fin (s + 1),
      ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 x] fun y ↦ ε j.val * φ j.val y)
    (hW : ∀ m ≤ s + 1, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) :
    darbouxStepAdjoint φ s (darbouxStepOperator φ s f) x =
      ODE.schrodingerOp (crumShiftedPotential U φ ε s) f x := by
  have hφ_s : ∀ j : Fin s, ContDiffAt ℝ (s + 2 : ℕ) (φ j.val) x :=
    fun j ↦ contDiffAt_of_le_nat (hφ j.castSucc) (by omega)
  have hφs : ContDiffAt ℝ (s + 2 : ℕ) (φ s) x :=
    contDiffAt_of_le_nat (hφ (Fin.last s)) (by omega)
  have hW_s : ∀ m ≤ s, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0 :=
    fun m hm ↦ hW m (Nat.le_succ_of_le hm)
  have hψ_cd : ContDiffAt ℝ 2 (darbouxEigenstate φ s s) x :=
    contDiffAt_darbouxEigenstate (r := 2) (by norm_num) hφ_s hφs hW_s
  have hψ_ne : darbouxEigenstate φ s s x ≠ 0 := by
    rw [darbouxEigenstate_eq_crumTransform
      (fun j ↦ contDiffAt_of_le_nat (hφ_s j) (by omega))
      (contDiffAt_of_le_nat hφs (by omega)) hW_s,
      ODE.crumTransform_def, snoc_crumPrefix]
    exact div_ne_zero (hW (s + 1) le_rfl) (hW s (Nat.le_succ s))
  have heig_ψ := schrodingerOp_crumShiftedPotential_ground_eventuallyEq hφ heig hW
  rw [darbouxStepAdjoint_def, darbouxStepOperator_def,
    logDarbouxRaise_comp_logDarbouxLower hψ_cd hf hψ_ne heig_ψ]
  ring

/-- Partner factorization `A^(s) A^(s)† = H_{s+1} + (ε_{s+1} - ε_s)` relating `s` to `s + 1`. -/
theorem darbouxStepOperator_comp_darbouxStepAdjoint {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
    {ε : ℕ → ℝ} {f : ℝ → ℝ} {s : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x)
    (hφ : ∀ j : Fin (s + 1), ContDiffAt ℝ (s + 3 : ℕ) (φ j.val) x)
    (heig : ∀ j : Fin (s + 1),
      ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 x] fun y ↦ ε j.val * φ j.val y)
    (hW : ∀ m ≤ s + 1, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) :
    darbouxStepOperator φ s (darbouxStepAdjoint φ s f) x =
      ODE.schrodingerOp (crumShiftedPotential U φ ε (s + 1)) f x +
        (ε (s + 1) - ε s) * f x := by
  have hφ_s : ∀ j : Fin s, ContDiffAt ℝ (s + 2 : ℕ) (φ j.val) x :=
    fun j ↦ contDiffAt_of_le_nat (hφ j.castSucc) (by omega)
  have hφs : ContDiffAt ℝ (s + 2 : ℕ) (φ s) x :=
    contDiffAt_of_le_nat (hφ (Fin.last s)) (by omega)
  have hW_s : ∀ m ≤ s, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0 :=
    fun m hm ↦ hW m (Nat.le_succ_of_le hm)
  have hψ_cd : ContDiffAt ℝ 2 (darbouxEigenstate φ s s) x :=
    contDiffAt_darbouxEigenstate (r := 2) (by norm_num) hφ_s hφs hW_s
  have hψ_ne : darbouxEigenstate φ s s x ≠ 0 := by
    rw [darbouxEigenstate_eq_crumTransform
      (fun j ↦ contDiffAt_of_le_nat (hφ_s j) (by omega))
      (contDiffAt_of_le_nat hφs (by omega)) hW_s,
      ODE.crumTransform_def, snoc_crumPrefix]
    exact div_ne_zero (hW (s + 1) le_rfl) (hW s (Nat.le_succ s))
  have heig_ψ := schrodingerOp_crumShiftedPotential_ground_eventuallyEq hφ heig hW
  have hcomp := logDarbouxLower_comp_logDarbouxRaise (φ := f) hψ_cd hf hψ_ne heig_ψ
  have hW0_cd : ContDiffAt ℝ 2 (ODE.analyticWronskian (crumPrefix φ s)) x :=
    ODE.contDiffAt_analyticWronskian (n := 2) fun j ↦ by
      rw [crumPrefix_apply]
      exact contDiffAt_of_le_nat (hφ j.castSucc) (by omega)
  have hW1_cd : ContDiffAt ℝ 2 (ODE.analyticWronskian (crumPrefix φ (s + 1))) x :=
    ODE.contDiffAt_analyticWronskian (n := 2) fun j ↦ by
      rw [crumPrefix_apply]
      exact contDiffAt_of_le_nat (hφ j) (by omega)
  have hev_log : (fun z ↦ Real.log |darbouxEigenstate φ s s z|) =ᶠ[𝓝 x]
      fun z ↦ Real.log |ODE.analyticWronskian (crumPrefix φ (s + 1)) z /
        ODE.analyticWronskian (crumPrefix φ s) z| := by
    have hev := darbouxEigenstate_eventuallyEq_crumTransform
      (fun j ↦ contDiffAt_of_le_nat (hφ_s j) (by omega))
      (contDiffAt_of_le_nat hφs (by omega)) hW_s
    filter_upwards [hev] with z hz
    rw [hz, ODE.crumTransform_def, snoc_crumPrefix]
  have hlog_div := ODE.deriv_deriv_log_abs_div hW1_cd hW0_cd
    (hW (s + 1) le_rfl) (hW s (Nat.le_succ s))
  have hpot_x : ODE.darbouxPotential (crumShiftedPotential U φ ε s)
      (darbouxEigenstate φ s s) x =
      crumShiftedPotential U φ ε (s + 1) x + (ε (s + 1) - ε s) := by
    rw [ODE.darbouxPotential_def, crumShiftedPotential_def, crumShiftedPotential_def,
      ODE.crumPotential_def, ODE.crumPotential_def, hev_log.deriv.deriv_eq, hlog_div]
    ring
  rw [darbouxStepOperator_def, darbouxStepAdjoint_def, hcomp,
    ODE.schrodingerOp_congr
      (U₂ := fun y ↦ crumShiftedPotential U φ ε (s + 1) y + (ε (s + 1) - ε s))
      hpot_x EventuallyEq.rfl,
    schrodingerOp_add_const]
  ring

/-! ### 4. Partner Fokker–Planck Drift and Solution Transport -/

/-- Partner Fokker–Planck drift coefficient `D^(n)(x) = 2 (log |φ_n^(n)|)'(x)`. -/
noncomputable def crumDrift (φ : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  2 * deriv (fun y ↦ Real.log |darbouxEigenstate φ n n y|) x

/-- Definitional formula for `crumDrift`. -/
theorem crumDrift_def (φ : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    crumDrift φ n x = 2 * deriv (fun y ↦ Real.log |darbouxEigenstate φ n n y|) x := rfl

/-- Pointwise evaluation of `crumDrift`. -/
@[simp, grind =]
theorem crumDrift_apply (φ : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    crumDrift φ n x = 2 * deriv (fun y ↦ Real.log |darbouxEigenstate φ n n y|) x := rfl

/-- Separable `k`-th mode `φ_n^(n)(x) φ_k^(n)(x) exp (-(ε_k - ε_n) t)` of the `n`-step
Darboux–Crum partner Fokker–Planck equation. -/
noncomputable def crumFPEMode (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (n k : ℕ) (x t : ℝ) : ℝ :=
  darbouxEigenstate φ n n x * darbouxEigenstate φ n k x * Real.exp (-(ε k - ε n) * t)

/-- Definitional formula for `crumFPEMode`. -/
theorem crumFPEMode_def (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (n k : ℕ) (x t : ℝ) :
    crumFPEMode φ ε n k x t =
      darbouxEigenstate φ n n x * darbouxEigenstate φ n k x * Real.exp (-(ε k - ε n) * t) := rfl

/-- Pointwise evaluation of `crumFPEMode`. -/
@[simp, grind =]
theorem crumFPEMode_apply (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (n k : ℕ) (x t : ℝ) :
    crumFPEMode φ ε n k x t =
      darbouxEigenstate φ n n x * darbouxEigenstate φ n k x * Real.exp (-(ε k - ε n) * t) := rfl

/-- Finite Darboux–Crum partner Fokker–Planck solution
`P^(n)(x, t) = φ_n^(n)(x) ∑_{k = n}^{N - 1} c_k φ_k^(n)(x) exp (-(ε_k - ε_n) t)`. -/
noncomputable def crumFPESolution (φ : ℕ → ℝ → ℝ) (ε c : ℕ → ℝ)
    (n N : ℕ) (x t : ℝ) : ℝ :=
  darbouxEigenstate φ n n x *
    ∑ k ∈ Finset.Ico n N, c k * darbouxEigenstate φ n k x * Real.exp (-(ε k - ε n) * t)

/-- Definitional formula for `crumFPESolution`. -/
theorem crumFPESolution_def (φ : ℕ → ℝ → ℝ) (ε c : ℕ → ℝ) (n N : ℕ) (x t : ℝ) :
    crumFPESolution φ ε c n N x t =
      darbouxEigenstate φ n n x *
        ∑ k ∈ Finset.Ico n N,
          c k * darbouxEigenstate φ n k x * Real.exp (-(ε k - ε n) * t) := rfl

/-- Pointwise evaluation of `crumFPESolution`. -/
@[simp, grind =]
theorem crumFPESolution_apply (φ : ℕ → ℝ → ℝ) (ε c : ℕ → ℝ) (n N : ℕ) (x t : ℝ) :
    crumFPESolution φ ε c n N x t =
      darbouxEigenstate φ n n x *
        ∑ k ∈ Finset.Ico n N,
          c k * darbouxEigenstate φ n k x * Real.exp (-(ε k - ε n) * t) := rfl

private lemma hasDerivAt_crumFPEMode (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (n k : ℕ) (x t : ℝ) :
    HasDerivAt (fun s ↦ crumFPEMode φ ε n k x s)
      (-(ε k - ε n) * crumFPEMode φ ε n k x t) t := by
  have hfn : (fun s ↦ crumFPEMode φ ε n k x s) =
      fun s ↦ (darbouxEigenstate φ n n x * darbouxEigenstate φ n k x) *
        Real.exp (-(ε k - ε n) * s) := funext fun s ↦ by
    rw [crumFPEMode_def]
  rw [hfn]
  have hd := (((Real.hasDerivAt_exp (-(ε k - ε n) * t)).comp t
    ((hasDerivAt_id t).const_mul (-(ε k - ε n)))).const_mul
    (darbouxEigenstate φ n n x * darbouxEigenstate φ n k x))
  refine hd.congr_deriv ?_
  rw [crumFPEMode_def]
  ring

/-- Every `k`-th Darboux–Crum mode `crumFPEMode φ ε n k` solves the partner Fokker–Planck
equation with drift `crumDrift φ n` at `(x, t)`. -/
theorem crumFPEMode_solves_fpe {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} {ε : ℕ → ℝ}
    {n k : ℕ} {x t : ℝ}
    (hφ : ∀ j : Fin (n + 1), ContDiffAt ℝ (n + 2 : ℕ) (φ j.val) x)
    (hφk : ContDiffAt ℝ (n + 2 : ℕ) (φ k) x)
    (heig : ∀ j : Fin (n + 1),
      ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 x] fun y ↦ ε j.val * φ j.val y)
    (heigk : ODE.schrodingerOp U (φ k) =ᶠ[𝓝 x] fun y ↦ ε k * φ k y)
    (hW : ∀ m ≤ n + 1, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) :
    deriv (fun s ↦ crumFPEMode φ ε n k x s) t =
      fpeOp (crumDrift φ n) (fun y ↦ crumFPEMode φ ε n k y t) x := by
  have hφ_n : ∀ j : Fin n, ContDiffAt ℝ (n + 2 : ℕ) (φ j.val) x :=
    fun j ↦ hφ j.castSucc
  have hφn : ContDiffAt ℝ (n + 2 : ℕ) (φ n) x := hφ (Fin.last n)
  have heig_n : ∀ j : Fin n,
      ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 x] fun y ↦ ε j.val * φ j.val y :=
    fun j ↦ heig j.castSucc
  have heign : ODE.schrodingerOp U (φ n) =ᶠ[𝓝 x] fun y ↦ ε n * φ n y := heig (Fin.last n)
  have hW_n : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0 :=
    fun m hm ↦ hW m (Nat.le_succ_of_le hm)
  have hψ₀_cd : ContDiffAt ℝ 2 (darbouxEigenstate φ n n) x :=
    contDiffAt_darbouxEigenstate (r := 2) (by norm_num) hφ_n hφn hW_n
  have hψk_cd : ContDiffAt ℝ 2 (darbouxEigenstate φ n k) x :=
    contDiffAt_darbouxEigenstate (r := 2) (by norm_num) hφ_n hφk hW_n
  have hψ₀_ne : darbouxEigenstate φ n n x ≠ 0 := by
    rw [darbouxEigenstate_eq_crumTransform
      (fun j ↦ contDiffAt_of_le_nat (hφ_n j) (by omega))
      (contDiffAt_of_le_nat hφn (by omega)) hW_n,
      ODE.crumTransform_def, snoc_crumPrefix]
    exact div_ne_zero (hW (n + 1) le_rfl) (hW n (Nat.le_succ n))
  have heig₀ : ODE.schrodingerOp (crumShiftedPotential U φ ε n)
      (darbouxEigenstate φ n n) x = 0 * darbouxEigenstate φ n n x := by
    have h := schrodingerOp_crumShiftedPotential_eigen hφ_n hφn heig_n heign hW_n
    simpa using h
  have heigk' : ODE.schrodingerOp (crumShiftedPotential U φ ε n)
      (darbouxEigenstate φ n k) x = (ε k - ε n) * darbouxEigenstate φ n k x :=
    schrodingerOp_crumShiftedPotential_eigen hφ_n hφk heig_n heigk hW_n
  have hsim := fpeOp_two_deriv_log_abs_mul_eigen hψ₀_cd hψk_cd hψ₀_ne heig₀ heigk'
  have hD : crumDrift φ n =
      fun y ↦ 2 * deriv (fun z ↦ Real.log |darbouxEigenstate φ n n z|) y :=
    funext (crumDrift_def φ n)
  have hP : (fun y ↦ crumFPEMode φ ε n k y t) =
      fun y ↦ Real.exp (-(ε k - ε n) * t) *
        (darbouxEigenstate φ n n y * darbouxEigenstate φ n k y) := funext fun y ↦ by
    rw [crumFPEMode_def]
    ring
  rw [(hasDerivAt_crumFPEMode φ ε n k x t).deriv, hD, hP, fpeOp_smul, hsim, crumFPEMode_def]
  ring

/-- Every finite Darboux–Crum superposition `crumFPESolution φ ε c n N` solves the partner
Fokker–Planck equation with drift `crumDrift φ n` at `(x, t)`. -/
theorem crumFPESolution_solves_fpe {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} {ε c : ℕ → ℝ}
    {n N : ℕ} {x t : ℝ}
    (hφ : ∀ j : Fin (n + 1), ContDiffAt ℝ (n + 2 : ℕ) (φ j.val) x)
    (hφ_ico : ∀ k ∈ Finset.Ico n N, ContDiffAt ℝ (n + 2 : ℕ) (φ k) x)
    (heig : ∀ j : Fin (n + 1),
      ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 x] fun y ↦ ε j.val * φ j.val y)
    (heig_ico : ∀ k ∈ Finset.Ico n N,
      ODE.schrodingerOp U (φ k) =ᶠ[𝓝 x] fun y ↦ ε k * φ k y)
    (hW : ∀ m ≤ n + 1, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) :
    deriv (fun s ↦ crumFPESolution φ ε c n N x s) t =
      fpeOp (crumDrift φ n) (fun y ↦ crumFPESolution φ ε c n N y t) x := by
  have hφ_n : ∀ j : Fin n, ContDiffAt ℝ (n + 2 : ℕ) (φ j.val) x :=
    fun j ↦ hφ j.castSucc
  have hφn : ContDiffAt ℝ (n + 2 : ℕ) (φ n) x := hφ (Fin.last n)
  have hW_n : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0 :=
    fun m hm ↦ hW m (Nat.le_succ_of_le hm)
  have hψ₀_cd : ContDiffAt ℝ 2 (darbouxEigenstate φ n n) x :=
    contDiffAt_darbouxEigenstate (r := 2) (by norm_num) hφ_n hφn hW_n
  have hψ₀_ne : darbouxEigenstate φ n n x ≠ 0 := by
    rw [darbouxEigenstate_eq_crumTransform
      (fun j ↦ contDiffAt_of_le_nat (hφ_n j) (by omega))
      (contDiffAt_of_le_nat hφn (by omega)) hW_n,
      ODE.crumTransform_def, snoc_crumPrefix]
    exact div_ne_zero (hW (n + 1) le_rfl) (hW n (Nat.le_succ n))
  have hD_cd : ContDiffAt ℝ 1 (crumDrift φ n) x := by
    rw [show crumDrift φ n =
      fun y ↦ 2 * deriv (fun z ↦ Real.log |darbouxEigenstate φ n n z|) y from
      funext (crumDrift_def φ n)]
    exact contDiffAt_two_deriv_log_abs hψ₀_cd hψ₀_ne
  have hsum_t : (fun s ↦ crumFPESolution φ ε c n N x s) =
      fun s ↦ ∑ k ∈ Finset.Ico n N, c k * crumFPEMode φ ε n k x s := funext fun s ↦ by
    rw [crumFPESolution_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [crumFPEMode_def]
    ring
  have hsum_y : (fun y ↦ crumFPESolution φ ε c n N y t) =
      fun y ↦ ∑ k ∈ Finset.Ico n N, c k * crumFPEMode φ ε n k y t := funext fun y ↦ by
    rw [crumFPESolution_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [crumFPEMode_def]
    ring
  have hd_t : HasDerivAt
      (fun s ↦ ∑ k ∈ Finset.Ico n N, c k * crumFPEMode φ ε n k x s)
      (∑ k ∈ Finset.Ico n N, c k * (-(ε k - ε n) * crumFPEMode φ ε n k x t)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_crumFPEMode φ ε n k x t).const_mul (c k)
  have hP_cd : ∀ k ∈ Finset.Ico n N,
      ContDiffAt ℝ 2 (fun y ↦ c k * crumFPEMode φ ε n k y t) x := fun k hk ↦ by
    have hψk_cd : ContDiffAt ℝ 2 (darbouxEigenstate φ n k) x :=
      contDiffAt_darbouxEigenstate (r := 2) (by norm_num) hφ_n (hφ_ico k hk) hW_n
    rw [show (fun y ↦ c k * crumFPEMode φ ε n k y t) =
      fun y ↦ c k * (darbouxEigenstate φ n n y * darbouxEigenstate φ n k y *
        Real.exp (-(ε k - ε n) * t)) from funext fun y ↦ by rw [crumFPEMode_def]]
    exact contDiffAt_const.mul ((hψ₀_cd.mul hψk_cd).mul contDiffAt_const)
  rw [hsum_t, hd_t.deriv, hsum_y, fpeOp_finset_sum (Finset.Ico n N) hD_cd hP_cd]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [fpeOp_smul, ← crumFPEMode_solves_fpe hφ (hφ_ico k hk) heig (heig_ico k hk) hW,
    (hasDerivAt_crumFPEMode φ ε n k x t).deriv]

/-- Darboux–Crum FPE solution transport: applying `iteratedDarboux φ n` to `φ 0⁻¹ · P(·, t)`
annihilates the lowest `n` modes and reproduces `crumFPESolution φ ε c n N x t`. -/
theorem crumFPESolution_eq_iteratedDarboux_original {φ : ℕ → ℝ → ℝ} {ε c : ℕ → ℝ}
    {P : ℝ → ℝ → ℝ} {n N : ℕ} {x t : ℝ}
    (hnN : n ≤ N)
    (h0 : φ 0 x ≠ 0)
    (hφ : ∀ k ∈ Finset.range N, ContDiffAt ℝ (n + 1 : ℕ) (φ k) x)
    (hW : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0)
    (hP : ∀ y, P y t = φ 0 y * ∑ k ∈ Finset.range N, c k * φ k y * Real.exp (-ε k * t)) :
    Real.exp (ε n * t) * darbouxEigenstate φ n n x *
        iteratedDarboux φ n (fun y ↦ (φ 0 y)⁻¹ * P y t) x =
      crumFPESolution φ ε c n N x t := by
  by_cases hN0 : N = 0
  · subst hN0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnN
    subst hn0
    have hP0 : (fun y ↦ (φ 0 y)⁻¹ * P y t) = 0 := funext fun y ↦ by
      simp [hP y]
    rw [hP0, iteratedDarboux_zero, crumFPESolution_def]
    simp
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hφ0_cont : ContinuousAt (φ 0) x :=
      (hφ 0 (Finset.mem_range.mpr hNpos)).continuousAt
    have hev_P : (fun y ↦ (φ 0 y)⁻¹ * P y t) =ᶠ[𝓝 x]
        fun y ↦ ∑ k ∈ Finset.range N, (c k * Real.exp (-ε k * t)) * φ k y := by
      filter_upwards [hφ0_cont.eventually_ne h0] with y hy
      rw [hP y, inv_mul_cancel_left₀ hy]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hφ_n : ∀ j : Fin n, ContDiffAt ℝ (n + 1 : ℕ) (φ j.val) x :=
      fun j ↦ hφ j.val (Finset.mem_range.mpr (lt_of_lt_of_le j.isLt hnN))
    have hf_cd : ∀ k ∈ Finset.range N,
        ContDiffAt ℝ n (fun y ↦ (c k * Real.exp (-ε k * t)) * φ k y) x := fun k hk ↦
      contDiffAt_const.mul (contDiffAt_of_le_nat (hφ k hk) (Nat.le_succ n))
    rw [(iteratedDarboux_congr φ hev_P).eq_of_nhds,
      iteratedDarboux_finset_sum (Finset.range N) hφ_n hW hf_cd]
    have hterm : ∀ k,
        iteratedDarboux φ n (fun y ↦ (c k * Real.exp (-ε k * t)) * φ k y) x =
          (c k * Real.exp (-ε k * t)) * darbouxEigenstate φ n k x := fun k ↦ by
      rw [iteratedDarboux_smul, iteratedDarboux_eigenstate]
    simp_rw [hterm, ← Finset.sum_range_add_sum_Ico _ hnN]
    have hlow : ∑ k ∈ Finset.range n,
        (c k * Real.exp (-ε k * t)) * darbouxEigenstate φ n k x = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hzero := darbouxEigenstate_eq_zero_of_lt hkn
        (fun j ↦ contDiffAt_of_le_nat
          (hφ j.val (Finset.mem_range.mpr (lt_of_lt_of_le j.isLt (le_trans hkn hnN))))
          (by omega))
        (fun m hm ↦ hW m (le_trans hm hkn))
      rw [hzero, mul_zero]
    rw [hlow, zero_add, crumFPESolution_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Real.exp (ε n * t) * Real.exp (-ε k * t) = Real.exp (-(ε k - ε n) * t) := by
      rw [← Real.exp_add]
      ring_nf
    calc
      Real.exp (ε n * t) * darbouxEigenstate φ n n x *
          ((c k * Real.exp (-ε k * t)) * darbouxEigenstate φ n k x)
          = darbouxEigenstate φ n n x * (c k * darbouxEigenstate φ n k x *
              (Real.exp (ε n * t) * Real.exp (-ε k * t))) := by ring
      _ = darbouxEigenstate φ n n x * (c k * darbouxEigenstate φ n k x *
              Real.exp (-(ε k - ε n) * t)) := by rw [hexp]

/-! ### 5. Domain-Authentic Two-Step Benchmark Witness (Ornstein–Uhlenbeck Process) -/

private lemma hasDerivAt_gauss_half_sq (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.exp (-(z ^ 2 / 2)))
      (-y * Real.exp (-(y ^ 2 / 2))) y := by
  have hg : HasDerivAt (fun z : ℝ ↦ -(z ^ 2 / 2)) (-y) y := by
    refine (((hasDerivAt_pow 2 y).div_const 2).neg).congr_deriv ?_
    ring
  refine ((Real.hasDerivAt_exp (-(y ^ 2 / 2))).comp y hg).congr_deriv ?_
  ring

private lemma deriv_gauss_half_sq :
    deriv (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) =
      fun y ↦ -y * Real.exp (-(y ^ 2 / 2)) :=
  funext fun y ↦ (hasDerivAt_gauss_half_sq y).deriv

private lemma deriv_deriv_gauss_half_sq :
    deriv (deriv (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2)))) =
      fun y ↦ (y ^ 2 - 1) * Real.exp (-(y ^ 2 / 2)) := by
  rw [deriv_gauss_half_sq]
  ext y
  have h1 : HasDerivAt (fun z : ℝ ↦ -z) (-1) y := (hasDerivAt_id y).neg.congr_deriv rfl
  exact (h1.fun_mul (hasDerivAt_gauss_half_sq y)).deriv.trans (by ring)

private lemma deriv_poly_mul_gauss (p : ℝ → ℝ) (hp : Differentiable ℝ p) :
    deriv (fun y ↦ p y * Real.exp (-(y ^ 2 / 2))) =
      fun y ↦ (deriv p y - y * p y) * Real.exp (-(y ^ 2 / 2)) := by
  ext y
  exact ((hp y).hasDerivAt.fun_mul (hasDerivAt_gauss_half_sq y)).deriv.trans (by ring)

/-- Two-step Darboux–Crum benchmark witness on the Ornstein–Uhlenbeck system (`U(x) = x^2 - 1`,
eigenstates `φ_0(x) = exp (-x^2 / 2)`, `φ_1(x) = x exp (-x^2 / 2)`,
`φ_2(x) = (2 x^2 - 1) exp (-x^2 / 2)` with energies `0, 2, 4`):
verifies nonvanishing of prefix Wronskians `W_0, W_1, W_2, W_3`, annihilation
`φ_0^(2) = φ_1^(2) = 0`, shape-invariant ground state `φ_2^(2)(x) = 4 exp (-x^2 / 2)`,
partner drift `D^(2)(x) = -2 x`, partner FPE evolution, and Darboux–Crum solution transport
for all `x, t : ℝ`. -/
theorem ornsteinUhlenbeck_darbouxCrum_witness (c₀ c₁ c₂ x t : ℝ) :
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
    let P : ℝ → ℝ → ℝ := fun y s ↦
      φ 0 y * ∑ k ∈ Finset.range 3, c k * φ k y * Real.exp (-ε k * s)
    (∀ m ≤ 3, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) ∧
    darbouxEigenstate φ 2 0 x = 0 ∧
    darbouxEigenstate φ 2 1 x = 0 ∧
    darbouxEigenstate φ 2 2 x = 4 * g x ∧
    crumShiftedPotential U φ ε 1 x = x ^ 2 - 1 ∧
    darbouxStepAdjoint φ 1 (darbouxStepOperator φ 1 (φ 2)) x = 4 * φ 2 x ∧
    crumDrift φ 2 x = -2 * x ∧
    deriv (fun s ↦ crumFPESolution φ ε c 2 3 x s) t =
      fpeOp (crumDrift φ 2) (fun y ↦ crumFPESolution φ ε c 2 3 y t) x ∧
    Real.exp (ε 2 * t) * darbouxEigenstate φ 2 2 x *
        iteratedDarboux φ 2 (fun y ↦ (φ 0 y)⁻¹ * P y t) x =
      crumFPESolution φ ε c 2 3 x t := by
  intro U g φ ε c P
  have hg_cd : ContDiff ℝ 5 g := (((contDiff_id.pow 2).div_const 2).neg.exp)
  have hφ_cd : ∀ k : ℕ, ContDiff ℝ 5 (φ k) := fun k ↦ by
    rcases k with _ | _ | k
    · exact hg_cd
    · exact contDiff_id.mul hg_cd
    · exact ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const).mul hg_cd
  have hφ0_eq : φ 0 = g := rfl
  have hφ1_eq : φ 1 = fun y ↦ y * g y := rfl
  have heig : ∀ k : ℕ, ∀ y : ℝ, ODE.schrodingerOp U (φ k) y = ε k * φ k y := by
    intro k y
    rcases k with _ | _ | k
    · rw [ODE.schrodingerOp_def, hφ0_eq, deriv_deriv_gauss_half_sq]
      simp [U, ε]
      ring
    · have hp1 : Differentiable ℝ (fun z : ℝ ↦ z) := differentiable_id
      have hp1' : deriv (fun z : ℝ ↦ z) = fun _ ↦ 1 :=
        funext fun z ↦ (hasDerivAt_id z).deriv
      have hd1 : deriv (φ 1) = fun z ↦ (1 - z ^ 2) * g z := by
        rw [hφ1_eq, deriv_poly_mul_gauss _ hp1, hp1']
        ext z
        ring
      have hp1b : Differentiable ℝ (fun z : ℝ ↦ 1 - z ^ 2) :=
        (differentiable_const 1).sub (differentiable_id.pow 2)
      have hp1b' : deriv (fun z : ℝ ↦ 1 - z ^ 2) = fun z ↦ -2 * z := funext fun z ↦
        (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z)).congr_deriv (by ring)).deriv
      have hdd1 : deriv (deriv (φ 1)) = fun z ↦ (z ^ 3 - 3 * z) * g z := by
        rw [hd1, deriv_poly_mul_gauss _ hp1b, hp1b']
        ext z
        ring
      rw [ODE.schrodingerOp_def, hdd1]
      simp [φ, U, ε]
      ring
    · have hpk : φ (k + 2) = fun z ↦ (2 * z ^ 2 - 1) * g z := rfl
      have hp2 : Differentiable ℝ (fun z : ℝ ↦ 2 * z ^ 2 - 1) :=
        ((differentiable_const 2).mul (differentiable_id.pow 2)).sub (differentiable_const 1)
      have hp2' : deriv (fun z : ℝ ↦ 2 * z ^ 2 - 1) = fun z ↦ 4 * z := funext fun z ↦
        ((((hasDerivAt_pow 2 z).const_mul 2).sub
          (hasDerivAt_const z (1 : ℝ))).congr_deriv (by ring)).deriv
      have hd2 : deriv (φ (k + 2)) = fun z ↦ (-2 * z ^ 3 + 5 * z) * g z := by
        rw [hpk, deriv_poly_mul_gauss _ hp2, hp2']
        ext z
        ring
      have hp2b : Differentiable ℝ (fun z : ℝ ↦ -2 * z ^ 3 + 5 * z) :=
        ((differentiable_const (-2)).mul (differentiable_id.pow 3)).add
          ((differentiable_const 5).mul differentiable_id)
      have hp2b' : deriv (fun z : ℝ ↦ -2 * z ^ 3 + 5 * z) = fun z ↦ -6 * z ^ 2 + 5 :=
        funext fun z ↦
          ((((hasDerivAt_pow 3 z).const_mul (-2)).add
            ((hasDerivAt_id z).const_mul 5)).congr_deriv (by ring)).deriv
      have hdd2 : deriv (deriv (φ (k + 2))) =
          fun z ↦ (2 * z ^ 4 - 11 * z ^ 2 + 5) * g z := by
        rw [hd2, deriv_poly_mul_gauss _ hp2b, hp2b']
        ext z
        ring
      rw [ODE.schrodingerOp_def, hdd2]
      simp [φ, U, ε]
      ring
  let q : ℕ → ℝ → ℝ := fun k y ↦
    match k with
    | 0 => 1
    | 1 => y
    | _ => 2 * y ^ 2 - 1
  have hq_cd : ∀ k : ℕ, ContDiff ℝ 5 (q k) := fun k ↦ by
    rcases k with _ | _ | k
    · exact contDiff_const
    · exact contDiff_id
    · exact (contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const
  have hW_formula : ∀ m ≤ 3, ∀ y : ℝ,
      ODE.analyticWronskian (crumPrefix φ m) y =
        g y ^ m * ODE.analyticWronskian (crumPrefix q m) y := fun m hm y ↦ by
    have hfn : crumPrefix φ m = fun j z ↦ g z * crumPrefix q m j z := by
      ext j z
      rw [crumPrefix_apply, crumPrefix_apply]
      rcases j with ⟨_ | _ | j, hj⟩ <;> simp [φ, q, mul_comm]
    rw [hfn]
    exact ODE.analyticWronskian_mul_left (contDiffAt_of_le_nat (n := 5) hg_cd.contDiffAt (by omega))
      fun j ↦ contDiffAt_of_le_nat (n := 5) (hq_cd j.val).contDiffAt (by omega)
  have hWq0 : ∀ y : ℝ, ODE.analyticWronskian (crumPrefix q 0) y = 1 := fun y ↦ by
    rw [ODE.analyticWronskian_zero]
  have hWq1 : ∀ y : ℝ, ODE.analyticWronskian (crumPrefix q 1) y = 1 := fun y ↦ by
    rw [ODE.analyticWronskian_one, crumPrefix_apply]
    rfl
  have hWq2 : ∀ y : ℝ, ODE.analyticWronskian (crumPrefix q 2) y = 1 := fun y ↦ by
    rw [ODE.analyticWronskian_two, crumPrefix_apply, crumPrefix_apply]
    have hq0 : deriv (q 0) y = 0 := deriv_const y 1
    have hq1 : deriv (q 1) y = 1 := (hasDerivAt_id y).deriv
    change q 0 y * deriv (q 1) y - deriv (q 0) y * q 1 y = 1
    rw [hq0, hq1]
    simp [q]
  have hWq3 : ∀ y : ℝ, ODE.analyticWronskian (crumPrefix q 3) y = 4 := fun y ↦ by
    rw [ODE.analyticWronskian_def, Matrix.det_fin_three]
    have hd0 : deriv (q 0) = 0 := funext fun z ↦ deriv_const z 1
    have hd1 : deriv (q 1) = fun _ ↦ 1 := funext fun z ↦ (hasDerivAt_id z).deriv
    have hd2 : deriv (q 2) = fun z ↦ 4 * z := funext fun z ↦
      ((((hasDerivAt_pow 2 z).const_mul 2).sub
        (hasDerivAt_const z (1 : ℝ))).congr_deriv (by ring)).deriv
    simp only [ODE.analyticWronskianMatrix_apply, crumPrefix_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two, Function.iterate_zero, Function.iterate_succ_apply',
      id_eq, hd0, Pi.zero_apply, hd1, hd2]
    have hdd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) y = 0 := deriv_const y 1
    have hdd2 : deriv (fun z : ℝ ↦ 4 * z) y = 4 :=
      ((hasDerivAt_id y).const_mul 4).congr_deriv (by ring) |>.deriv
    rw [hdd1, hdd2]
    simp [q]
  have hW_ne : ∀ m ≤ 3, ∀ y : ℝ, ODE.analyticWronskian (crumPrefix φ m) y ≠ 0 := by
    intro m hm y
    rw [hW_formula m hm y]
    refine mul_ne_zero (pow_ne_zero m (Real.exp_pos _).ne') ?_
    rcases m with _ | _ | _ | _ | m
    · rw [hWq0]; norm_num
    · rw [hWq1]; norm_num
    · rw [hWq2]; norm_num
    · rw [hWq3]; norm_num
    · omega
  have h0_eq : darbouxEigenstate φ 2 0 x = 0 :=
    darbouxEigenstate_eq_zero_of_lt (by omega)
      (fun j ↦ contDiffAt_of_le_nat (n := 5) (hφ_cd j.val).contDiffAt (by omega))
      (fun m hm ↦ hW_ne m (by omega) x)
  have h1_eq : darbouxEigenstate φ 2 1 x = 0 :=
    darbouxEigenstate_eq_zero_of_lt (by omega)
      (fun j ↦ contDiffAt_of_le_nat (n := 5) (hφ_cd j.val).contDiffAt (by omega))
      (fun m hm ↦ hW_ne m (by omega) x)
  have h2_fn : darbouxEigenstate φ 2 2 = fun y ↦ 4 * g y := funext fun y ↦ by
    rw [darbouxEigenstate_eq_crumTransform (k := 2)
      (fun j ↦ contDiffAt_of_le_nat (n := 5) (hφ_cd j.val).contDiffAt (by omega))
      (contDiffAt_of_le_nat (n := 5) (hφ_cd 2).contDiffAt (by omega))
      (fun m hm ↦ hW_ne m (by omega) y),
      ODE.crumTransform_def, snoc_crumPrefix, hW_formula 3 (by omega) y,
      hW_formula 2 (by omega) y, hWq3 y, hWq2 y]
    have hg_ne : g y ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  have hpot1_fn : crumShiftedPotential U φ ε 1 = U := funext fun y ↦ by
    rw [crumShiftedPotential_def, ODE.crumPotential_def]
    have hW1_fn : (fun z ↦ Real.log |ODE.analyticWronskian (crumPrefix φ 1) z|) =
        fun z ↦ -(z ^ 2 / 2) := funext fun z ↦ by
      rw [hW_formula 1 (by omega) z, hWq1 z, pow_one, mul_one,
        abs_of_pos (Real.exp_pos _), Real.log_exp]
    have hd_half : deriv (fun z : ℝ ↦ -(z ^ 2 / 2)) = fun z ↦ -z := funext fun z ↦ by
      have hd : HasDerivAt (fun w : ℝ ↦ -(w ^ 2 / 2)) (-z) z := by
        refine (((hasDerivAt_pow 2 z).div_const 2).neg).congr_deriv ?_
        ring
      exact hd.deriv
    have hdd_half : deriv (deriv (fun z : ℝ ↦ -(z ^ 2 / 2))) y = -1 := by
      rw [hd_half]
      exact (hasDerivAt_id y).neg.deriv
    rw [hW1_fn, hdd_half]
    simp [U, ε]
  have hadj_op : darbouxStepAdjoint φ 1 (darbouxStepOperator φ 1 (φ 2)) x = 4 * φ 2 x := by
    rw [darbouxStepAdjoint_comp_darbouxStepOperator
      (contDiffAt_of_le_nat (m := 2) (n := 5) (hφ_cd 2).contDiffAt (by omega))
      (fun j ↦ contDiffAt_of_le_nat (n := 5) (hφ_cd j.val).contDiffAt (by omega))
      (fun j ↦ EventuallyEq.of_eq (funext (heig j.val)))
      (fun m hm ↦ hW_ne m (by omega) x), hpot1_fn]
    simpa [ε] using heig 2 x
  have hD_eq : crumDrift φ 2 x = -2 * x := by
    rw [crumDrift_def, h2_fn]
    have hlog : (fun y : ℝ ↦ Real.log |4 * g y|) = fun y ↦ Real.log 4 - y ^ 2 / 2 :=
      funext fun y ↦ by
        have hpos : 0 < 4 * g y := mul_pos (by norm_num) (Real.exp_pos _)
        rw [abs_of_pos hpos, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        ring
    rw [hlog]
    have hd : HasDerivAt (fun y : ℝ ↦ Real.log 4 - y ^ 2 / 2) (-x) x := by
      convert (hasDerivAt_const x (Real.log 4)).sub ((hasDerivAt_pow 2 x).div_const 2) using 1
      ring
    rw [hd.deriv]
    ring
  have hfpe : deriv (fun s ↦ crumFPESolution φ ε c 2 3 x s) t =
      fpeOp (crumDrift φ 2) (fun y ↦ crumFPESolution φ ε c 2 3 y t) x :=
    crumFPESolution_solves_fpe
      (fun j ↦ contDiffAt_of_le_nat (n := 5) (hφ_cd j.val).contDiffAt (by omega))
      (fun k _ ↦ contDiffAt_of_le_nat (n := 5) (hφ_cd k).contDiffAt (by omega))
      (fun j ↦ EventuallyEq.of_eq (funext (heig j.val)))
      (fun k _ ↦ EventuallyEq.of_eq (funext (heig k)))
      (fun m hm ↦ hW_ne m hm x)
  have htrans : Real.exp (ε 2 * t) * darbouxEigenstate φ 2 2 x *
      iteratedDarboux φ 2 (fun y ↦ (φ 0 y)⁻¹ * P y t) x =
      crumFPESolution φ ε c 2 3 x t :=
    crumFPESolution_eq_iteratedDarboux_original (by omega)
      (Real.exp_pos _).ne'
      (fun k _ ↦ contDiffAt_of_le_nat (n := 5) (hφ_cd k).contDiffAt (by omega))
      (fun m hm ↦ hW_ne m (by omega) x)
      (fun _ ↦ rfl)
  exact ⟨fun m hm ↦ hW_ne m hm x, h0_eq, h1_eq, congrFun h2_fn x, congrFun hpot1_fn x,
    hadj_op, hD_eq, hfpe, htrans⟩

end Papers.arxiv_2506_12939
