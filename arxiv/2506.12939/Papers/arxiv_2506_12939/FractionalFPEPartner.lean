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

public import Papers.arxiv_2506_12939.DarbouxCrum
public import Papers.arxiv_2506_12939.FokkerPlanckSchrodinger
public import Papers.arxiv_2506_12939.FractionalFPE
public import Papers.arxiv_2506_12939.IsospectralFPE
public import Papers.arxiv_2506_12939.IsospectralSpectrum
public import Papers.arxiv_2506_12939.IsospectralVirtual

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Darboux–Crum and Isospectral Partner Time-Fractional Fokker–Planck Equations

Formalizes the original, Darboux–Crum, and $n$-parameter isospectral partner solutions of the
time-fractional Fokker–Planck equation from Section V of Choon-Lin Ho, "Multi-parameter isospectral
Fokker-Planck equations" (`arXiv:2506.12939v1`, lines 378–398):

- finite eigenfunction expansion `fractionalFpeExpansion` (`\eqref{fP}`) and forward fractional
  Fokker–Planck PDE verification `fractionalFpeExpansion_solves`;
- $n$-step Darboux–Crum partner fractional FPE solution `crumFractionalFPESolution` with scaled
  temporal factor $E_\alpha(-(\epsilon_k - \epsilon_n) t^\alpha)$ and forward PDE verification
  `crumFractionalFPESolution_solves_fpe`;
- $n$-parameter isospectral partner fractional FPE solution `isoFractionalFPESolution` with outer
  reinstated ground-state factor $\hat{\phi}_0^{(0)} = \Phi_0^{-1}$ and scaled temporal factor
  $E_\alpha(-\epsilon_k t^\alpha)$, together with eigenfunction-expansion equivalence
  `isoFractionalFPESolution_eq_eigenExpansion`, intertwiner transport
  `isoFractionalFPESolution_eq_intertwiner_original`, and forward PDE verification
  `isoFractionalFPESolution_solves_fpe`;
- Ornstein–Uhlenbeck counterexample `crumFractionalFPE_unscaled_ou_counterexample` disproving the
  unscaled Darboux–Crum partner fractional FPE formula with
  $E_\alpha(-(\epsilon_2 - \epsilon_1) t)$, and domain-authentic benchmark verification
  `ornsteinUhlenbeck_fractionalFpe_witness`.

## Main declarations

- `Papers.arxiv_2506_12939.fractionalFpeExpansion`,
  `Papers.arxiv_2506_12939.fractionalFpeExpansion_solves`: original eigenfunction-expansion
  solution of the time-fractional Fokker–Planck equation (`\eqref{fP}`).
- `Papers.arxiv_2506_12939.crumFractionalFPESolution`,
  `Papers.arxiv_2506_12939.crumFractionalFPESolution_solves_fpe`: Darboux–Crum partner
  time-fractional Fokker–Planck solution and PDE satisfaction.
- `Papers.arxiv_2506_12939.isoFractionalFPESolution`,
  `Papers.arxiv_2506_12939.isoFractionalFPESolution_eq_eigenExpansion`,
  `Papers.arxiv_2506_12939.isoFractionalFPESolution_eq_intertwiner_original`,
  `Papers.arxiv_2506_12939.isoFractionalFPESolution_solves_fpe`: $n$-parameter isospectral partner
  time-fractional Fokker–Planck solution, eigenfunction expansion, intertwiner transport, and PDE
  satisfaction.
- `Papers.arxiv_2506_12939.crumFractionalFPE_unscaled_ou_counterexample`,
  `Papers.arxiv_2506_12939.ornsteinUhlenbeck_fractionalFpe_witness`: unscaled partner PDE
  counterexample and Ornstein–Uhlenbeck benchmark verification.

## Source correspondence

- Section V of `IsoFPE_v2.tex` (`arXiv:2506.12939v1`, lines 378–398):
  - Original eigenfunction-expansion solution (`\eqref{fP}`, line 382): `fractionalFpeExpansion`,
    `fractionalFpeExpansion_solves`.
  - Darboux–Crum partner fractional FPE solution (line 389): `crumFractionalFPESolution`,
    `crumFractionalFPESolution_solves_fpe`, `crumFractionalFPE_unscaled_ou_counterexample`.
  - Multi-parameter isospectral partner fractional FPE solution (line 396):
    `isoFractionalFPESolution`, `isoFractionalFPESolution_eq_eigenExpansion`,
    `isoFractionalFPESolution_eq_intertwiner_original`, `isoFractionalFPESolution_solves_fpe`,
    `ornsteinUhlenbeck_fractionalFpe_witness`.

## Formalization Notes

- In Section V of `IsoFPE_v2.tex` (`arXiv:2506.12939v1`), the displayed Darboux–Crum partner
  solution (line 389) writes $E_\alpha[-(\epsilon_k - \epsilon_n) t]$ and the multi-parameter
  isospectral partner solution (line 396) writes outer prefactor $\Phi_0$ and temporal factor
  $E_\alpha(-\epsilon_s t)$ instead of outer prefactor $\hat{\phi}_0^{(0)} = \Phi_0^{-1}$ and
  scaled temporal arguments $E_\alpha(-(\epsilon_k - \epsilon_n) t^\alpha)$ and
  $E_\alpha(-\epsilon_s t^\alpha)$. `crumFractionalFPE_unscaled_ou_counterexample` proves under
  standard Lean axioms that the unscaled Darboux–Crum partner expression fails the partner
  fractional FPE on the Ornstein–Uhlenbeck system, whereas `crumFractionalFPESolution_solves_fpe`
  and `isoFractionalFPESolution_solves_fpe` prove exact PDE satisfaction with $\hat{\phi}_0^{(0)}$
  and $t^\alpha$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2506_12939

private lemma contDiffAt_of_le_nat_frac {m n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (h : m ≤ n) : ContDiffAt ℝ m f x :=
  hf.of_le (by exact_mod_cast h)

private lemma eventually_contDiffAt_of_nat_frac {m : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ m f x) : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ m f t :=
  hf.eventually (fun h ↦ ENat.natCast_ne_top m (WithTop.coe_injective h))

private lemma differentiableAt_two_deriv_log_abs_frac {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hx : f x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ 2 * deriv (fun z ↦ Real.log |f z|) y) x := by
  have hlog : (fun z ↦ Real.log |f z|) = fun z ↦ (1 / 2 : ℝ) * Real.log (f z ^ 2) :=
    funext fun z ↦ by rw [Real.log_abs, Real.log_pow]; push_cast; ring
  have hcd2 : ContDiffAt ℝ 2 (fun z ↦ Real.log |f z|) x := by
    rw [hlog]
    exact contDiffAt_const.mul ((hf.pow 2).log (pow_ne_zero 2 hx))
  exact (contDiffAt_const.mul (hcd2.derivWithin (m := 1) (by norm_num))).differentiableAt
    one_ne_zero

private lemma eventually_crumPrefix_wronskian_ne_zero_frac {φ : ℕ → ℝ → ℝ} {k n : ℕ} {x : ℝ}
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
        exact contDiffAt_of_le_nat_frac
          (hφ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) (by omega)
    exact hcd.continuousAt.eventually_ne (hW m.val (Nat.lt_succ_iff.mp m.isLt))
  filter_upwards [Filter.eventually_all.mpr hall] with y hy m hm
  exact hy ⟨m, Nat.lt_succ_of_le hm⟩

private lemma snoc_crumPrefix (φ : ℕ → ℝ → ℝ) (n : ℕ) :
    Fin.snoc (α := fun _ ↦ ℝ → ℝ) (crumPrefix φ n) (φ n) = crumPrefix φ (n + 1) := by
  ext i y
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last, crumPrefix_apply]
    rfl
  · rw [Fin.snoc_castSucc, crumPrefix_apply, crumPrefix_apply]
    rfl

/-! ### 1. Original, Darboux–Crum, and Isospectral Fractional FPE Solutions -/

/-- Finite eigenfunction expansion for the time-fractional Fokker–Planck equation (`\eqref{fP}`):
$P(x, t) = \phi_0(x) \sum_{k = 0}^{N - 1} c_k \phi_k(x) E_\alpha(-\epsilon_k t^\alpha)$. -/
noncomputable def fractionalFpeExpansion (φ₀ : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε c : ℕ → ℝ)
    (α : ℝ) (N : ℕ) (x t : ℝ) : ℝ :=
  φ₀ x * ∑ k ∈ Finset.range N, c k * φ k x * fractionalRelaxation α (ε k) t

/-- Definitional formula for `fractionalFpeExpansion`. -/
theorem fractionalFpeExpansion_def (φ₀ : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε c : ℕ → ℝ)
    (α : ℝ) (N : ℕ) (x t : ℝ) :
    fractionalFpeExpansion φ₀ φ ε c α N x t =
      φ₀ x * ∑ k ∈ Finset.range N, c k * φ k x * fractionalRelaxation α (ε k) t := rfl

/-- Pointwise evaluation of `fractionalFpeExpansion`. -/
@[simp, grind =]
theorem fractionalFpeExpansion_apply (φ₀ : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε c : ℕ → ℝ)
    (α : ℝ) (N : ℕ) (x t : ℝ) :
    fractionalFpeExpansion φ₀ φ ε c α N x t =
      φ₀ x * ∑ k ∈ Finset.range N, c k * φ k x * fractionalRelaxation α (ε k) t := rfl

/-- Every finite eigenfunction superposition `fractionalFpeExpansion (zeroMode W) φ ε c α N`
solves the time-fractional Fokker–Planck equation at `(x, t)` for $\alpha > 0$ (and in particular
$0 < \alpha < 1$) and $t > 0$. -/
theorem fractionalFpeExpansion_solves {W : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} {ε c : ℕ → ℝ}
    {α : ℝ} {N : ℕ} {x t : ℝ}
    (hα0 : 0 < α) (ht : 0 < t)
    (hW : ContDiffAt ℝ 2 W x)
    (hφ : ∀ k ∈ Finset.range N, ContDiffAt ℝ 2 (φ k) x)
    (heig : ∀ k ∈ Finset.range N,
      ODE.schrodingerOp (susyPotential W) (φ k) x = ε k * φ k x) :
    deriv (fun s ↦ fractionalFpeExpansion (zeroMode W) φ ε c α N x s) t =
      MeasureTheory.riemannLiouvilleDeriv (1 - α) 0
        (fun s ↦ fractionalFpeSpatial (driftOfSuperpotential W)
          (fun y ↦ fractionalFpeExpansion (zeroMode W) φ ε c α N y s) x) t := by
  have hsum : ∀ y s, fractionalFpeExpansion (zeroMode W) φ ε c α N y s =
      ∑ k ∈ Finset.range N,
        c k * (zeroMode W y * φ k y) * fractionalRelaxation α (ε k) s := by
    intro y s
    rw [fractionalFpeExpansion_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hD : DifferentiableAt ℝ (driftOfSuperpotential W) x := by
    rw [show driftOfSuperpotential W = fun y ↦ -2 * deriv W y from
      funext (driftOfSuperpotential_def W)]
    exact ((hW.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).const_mul (-2)
  have hψ : ∀ k ∈ Finset.range N, ContDiffAt ℝ 2 (fun y ↦ zeroMode W y * φ k y) x := by
    intro k hk
    rw [show zeroMode W = fun y ↦ Real.exp (-W y) from funext (zeroMode_def W)]
    exact hW.neg.exp.mul (hφ k hk)
  have hEig : ∀ k ∈ Finset.range N,
      fractionalFpeSpatial (driftOfSuperpotential W) (fun y ↦ zeroMode W y * φ k y) x =
        -ε k * (zeroMode W x * φ k x) := by
    intro k hk
    have hfpe := (fpe_eigenmode_solves (t := 0) hW (hφ k hk) (heig k hk)).symm
    have hP : (fun y ↦ zeroMode W y * Real.exp (-ε k * 0) * φ k y) =
        fun y ↦ zeroMode W y * φ k y := funext fun y ↦ by simp
    have hd : HasDerivAt (fun s ↦ zeroMode W x * Real.exp (-ε k * s) * φ k x)
        (-ε k * (zeroMode W x * φ k x)) 0 := by
      have h1 : HasDerivAt (fun s ↦ (zeroMode W x * φ k x) * Real.exp (-ε k * s))
          ((zeroMode W x * φ k x) * (Real.exp (-ε k * 0) * (-ε k))) 0 :=
        (((Real.hasDerivAt_exp (-ε k * 0)).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_mul (-ε k))).congr_deriv (by ring)).const_mul _
      simpa [mul_comm, mul_left_comm, mul_assoc] using h1
    rw [fractionalFpeSpatial_eq_fpeOp, ← hP, hfpe, hd.deriv]
  simp_rw [hsum]
  exact fractionalFpe_superposition_solves (Finset.range N) hα0 ht hD hψ hEig

/-- Finite Darboux–Crum partner time-fractional Fokker–Planck solution (with scaled temporal
relaxation $E_\alpha(-(\epsilon_k - \epsilon_n) t^\alpha)$):
$P^{(n)}(x, t) = \phi_n^{(n)}(x) \sum_{k = n}^{N - 1} c_k \phi_k^{(n)}(x)
E_\alpha(-(\epsilon_k - \epsilon_n) t^\alpha)$. -/
noncomputable def crumFractionalFPESolution (φ : ℕ → ℝ → ℝ) (ε c : ℕ → ℝ)
    (α : ℝ) (n N : ℕ) (x t : ℝ) : ℝ :=
  darbouxEigenstate φ n n x *
    ∑ k ∈ Finset.Ico n N,
      c k * darbouxEigenstate φ n k x * fractionalRelaxation α (ε k - ε n) t

/-- Definitional formula for `crumFractionalFPESolution`. -/
theorem crumFractionalFPESolution_def (φ : ℕ → ℝ → ℝ) (ε c : ℕ → ℝ)
    (α : ℝ) (n N : ℕ) (x t : ℝ) :
    crumFractionalFPESolution φ ε c α n N x t =
      darbouxEigenstate φ n n x *
        ∑ k ∈ Finset.Ico n N,
          c k * darbouxEigenstate φ n k x * fractionalRelaxation α (ε k - ε n) t := rfl

/-- Pointwise evaluation of `crumFractionalFPESolution`. -/
@[simp, grind =]
theorem crumFractionalFPESolution_apply (φ : ℕ → ℝ → ℝ) (ε c : ℕ → ℝ)
    (α : ℝ) (n N : ℕ) (x t : ℝ) :
    crumFractionalFPESolution φ ε c α n N x t =
      darbouxEigenstate φ n n x *
        ∑ k ∈ Finset.Ico n N,
          c k * darbouxEigenstate φ n k x * fractionalRelaxation α (ε k - ε n) t := rfl

/-- Every finite Darboux–Crum partner superposition `crumFractionalFPESolution φ ε c α n N`
solves the partner time-fractional Fokker–Planck equation with drift `crumDrift φ n` at `(x, t)`
for $\alpha > 0$ (and in particular $0 < \alpha < 1$) and $t > 0$. -/
theorem crumFractionalFPESolution_solves_fpe {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} {ε c : ℕ → ℝ}
    {α : ℝ} {n N : ℕ} {x t : ℝ}
    (hα0 : 0 < α) (ht : 0 < t)
    (hφ : ∀ j : Fin (n + 1), ContDiffAt ℝ (n + 2 : ℕ) (φ j.val) x)
    (hφ_ico : ∀ k ∈ Finset.Ico n N, ContDiffAt ℝ (n + 2 : ℕ) (φ k) x)
    (heig : ∀ j : Fin (n + 1),
      ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 x] fun y ↦ ε j.val * φ j.val y)
    (heig_ico : ∀ k ∈ Finset.Ico n N,
      ODE.schrodingerOp U (φ k) =ᶠ[𝓝 x] fun y ↦ ε k * φ k y)
    (hW : ∀ m ≤ n + 1, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) :
    deriv (fun s ↦ crumFractionalFPESolution φ ε c α n N x s) t =
      MeasureTheory.riemannLiouvilleDeriv (1 - α) 0
        (fun s ↦ fractionalFpeSpatial (crumDrift φ n)
          (fun y ↦ crumFractionalFPESolution φ ε c α n N y s) x) t := by
  have hsum : ∀ y s, crumFractionalFPESolution φ ε c α n N y s =
      ∑ k ∈ Finset.Ico n N,
        c k * (darbouxEigenstate φ n n y * darbouxEigenstate φ n k y) *
          fractionalRelaxation α (ε k - ε n) s := by
    intro y s
    rw [crumFractionalFPESolution_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hφ_n : ∀ j : Fin n, ContDiffAt ℝ (n + 2 : ℕ) (φ j.val) x :=
    fun j ↦ hφ j.castSucc
  have hφn : ContDiffAt ℝ (n + 2 : ℕ) (φ n) x := hφ (Fin.last n)
  have hW_n : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0 :=
    fun m hm ↦ hW m (Nat.le_succ_of_le hm)
  have hψ₀_cd : ContDiffAt ℝ 2 (darbouxEigenstate φ n n) x :=
    contDiffAt_darbouxEigenstate (r := 2) (by norm_num) hφ_n hφn hW_n
  have hψ₀_ne : darbouxEigenstate φ n n x ≠ 0 := by
    rw [darbouxEigenstate_eq_crumTransform
      (fun j ↦ contDiffAt_of_le_nat_frac (hφ_n j) (by omega))
      (contDiffAt_of_le_nat_frac hφn (by omega)) hW_n,
      ODE.crumTransform_def, snoc_crumPrefix]
    exact div_ne_zero (hW (n + 1) le_rfl) (hW n (Nat.le_succ n))
  have hD : DifferentiableAt ℝ (crumDrift φ n) x := by
    rw [show crumDrift φ n =
      fun y ↦ 2 * deriv (fun z ↦ Real.log |darbouxEigenstate φ n n z|) y from
      funext (crumDrift_def φ n)]
    exact differentiableAt_two_deriv_log_abs_frac hψ₀_cd hψ₀_ne
  have hψ : ∀ k ∈ Finset.Ico n N,
      ContDiffAt ℝ 2 (fun y ↦ darbouxEigenstate φ n n y * darbouxEigenstate φ n k y) x :=
    fun k hk ↦ hψ₀_cd.mul
      (contDiffAt_darbouxEigenstate (r := 2) (by norm_num) hφ_n (hφ_ico k hk) hW_n)
  have hEig : ∀ k ∈ Finset.Ico n N,
      fractionalFpeSpatial (crumDrift φ n)
          (fun y ↦ darbouxEigenstate φ n n y * darbouxEigenstate φ n k y) x =
        -(ε k - ε n) * (darbouxEigenstate φ n n x * darbouxEigenstate φ n k x) := by
    intro k hk
    have hfpe := (crumFPEMode_solves_fpe (t := 0) hφ (hφ_ico k hk) heig (heig_ico k hk) hW).symm
    have hP : (fun y ↦ crumFPEMode φ ε n k y 0) =
        fun y ↦ darbouxEigenstate φ n n y * darbouxEigenstate φ n k y := funext fun y ↦ by
      rw [crumFPEMode_def]
      simp
    have hd : HasDerivAt (fun s ↦ crumFPEMode φ ε n k x s)
        (-(ε k - ε n) * (darbouxEigenstate φ n n x * darbouxEigenstate φ n k x)) 0 := by
      have hfn : (fun s ↦ crumFPEMode φ ε n k x s) =
          fun s ↦ (darbouxEigenstate φ n n x * darbouxEigenstate φ n k x) *
            Real.exp (-(ε k - ε n) * s) := funext fun s ↦ by
        rw [crumFPEMode_def]
      rw [hfn]
      exact (((Real.hasDerivAt_exp (-(ε k - ε n) * 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_mul (-(ε k - ε n)))).const_mul
        (darbouxEigenstate φ n n x * darbouxEigenstate φ n k x)).congr_deriv (by simp; ring)
    rw [fractionalFpeSpatial_eq_fpeOp, ← hP, hfpe, hd.deriv]
  simp_rw [hsum]
  exact fractionalFpe_superposition_solves (Finset.Ico n N) hα0 ht hD hψ hEig

/-- Finite superposition solution $\hat{P}^{(n)}(x, t)$ of the $n$-parameter isospectral
time-fractional Fokker–Planck equation (with outer reinstated ground-state factor
$\hat{\phi}_0^{(0)} = \Phi_0^{-1}$ and scaled Mittag–Leffler temporal relaxation
$E_\alpha(-\epsilon_k t^\alpha)$):
$\hat{P}^{(n)}(x, t) = \hat{\phi}_0^{(0)}(x)
  \left[\sum_{s = 0}^{\min(n, N) - 1} c_s \hat{\phi}_s^{(0)}(x) E_\alpha(-\epsilon_s t^\alpha)
  + \mathcal{L}_n \left(\sum_{k = n}^{N - 1} c_k \phi_k E_\alpha(-\epsilon_k t^\alpha)\right)(x)
  \right]$. -/
noncomputable def isoFractionalFPESolution (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (I : ℕ → ℝ → ℝ)
    (lam c : ℕ → ℝ) (α : ℝ) (n N : ℕ) (x t : ℝ) : ℝ :=
  isoEigenstate φ I lam n 0 x *
    (∑ s ∈ Finset.range (min n N),
      c s * isoEigenstate φ I lam n s x * fractionalRelaxation α (ε s) t +
    isoIntertwiner φ I lam n
      (fun y ↦ ∑ k ∈ Finset.Ico n N, c k * φ k y * fractionalRelaxation α (ε k) t) x)

/-- Definitional formula for `isoFractionalFPESolution`. -/
theorem isoFractionalFPESolution_def (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (I : ℕ → ℝ → ℝ)
    (lam c : ℕ → ℝ) (α : ℝ) (n N : ℕ) (x t : ℝ) :
    isoFractionalFPESolution φ ε I lam c α n N x t =
      isoEigenstate φ I lam n 0 x *
        (∑ s ∈ Finset.range (min n N),
          c s * isoEigenstate φ I lam n s x * fractionalRelaxation α (ε s) t +
        isoIntertwiner φ I lam n
          (fun y ↦ ∑ k ∈ Finset.Ico n N, c k * φ k y * fractionalRelaxation α (ε k) t) x) := rfl

/-- Pointwise evaluation of `isoFractionalFPESolution`. -/
@[simp, grind =]
theorem isoFractionalFPESolution_apply (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (I : ℕ → ℝ → ℝ)
    (lam c : ℕ → ℝ) (α : ℝ) (n N : ℕ) (x t : ℝ) :
    isoFractionalFPESolution φ ε I lam c α n N x t =
      isoEigenstate φ I lam n 0 x *
        (∑ s ∈ Finset.range (min n N),
          c s * isoEigenstate φ I lam n s x * fractionalRelaxation α (ε s) t +
        isoIntertwiner φ I lam n
          (fun y ↦ ∑ k ∈ Finset.Ico n N, c k * φ k y * fractionalRelaxation α (ε k) t) x) := rfl

/-- Eigenfunction-expansion form of the $n$-parameter isospectral time-fractional FPE
solution:
$\hat{P}^{(n)}(x, t) = \hat{\phi}_0^{(0)}(x)
  \sum_{k = 0}^{N - 1} c_k \hat{\phi}_k^{(0)}(x) E_\alpha(-\epsilon_k t^\alpha)$. -/
theorem isoFractionalFPESolution_eq_eigenExpansion
    {φ : ℕ → ℝ → ℝ} {ε : ℕ → ℝ} {I : ℕ → ℝ → ℝ}
    {lam c : ℕ → ℝ} {α : ℝ} {n N : ℕ} {x t : ℝ}
    (hφ : ∀ j : Fin n, ContDiffAt ℝ (2 * n + 2 : ℕ) (φ j.val) x)
    (hφ_ico : ∀ k ∈ Finset.Ico n N, ContDiffAt ℝ (2 * n + 1 : ℕ) (φ k) x)
    (hW : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0)
    (hI : ∀ s : Fin n, ∀ᶠ y in 𝓝 x,
      HasDerivAt (I s.val) ((darbouxEigenstate φ s.val s.val y) ^ 2) y)
    (hΦ : ∀ s r, s + r < n → isoVirtualState φ I lam s r x ≠ 0) :
    isoFractionalFPESolution φ ε I lam c α n N x t =
      isoEigenstate φ I lam n 0 x *
        ∑ k ∈ Finset.range N,
          c k * isoEigenstate φ I lam n k x * fractionalRelaxation α (ε k) t := by
  rw [isoFractionalFPESolution_def]
  have hsum_eq :
      isoIntertwiner φ I lam n
          (fun y ↦ ∑ k ∈ Finset.Ico n N, c k * φ k y * fractionalRelaxation α (ε k) t) x =
        ∑ k ∈ Finset.Ico n N,
          c k * isoEigenstate φ I lam n k x * fractionalRelaxation α (ε k) t := by
    have hfn : (fun y ↦ ∑ k ∈ Finset.Ico n N, c k * φ k y * fractionalRelaxation α (ε k) t) =
        fun y ↦ ∑ k ∈ Finset.Ico n N, (c k * fractionalRelaxation α (ε k) t) * φ k y :=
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

/-- Transport form of the $n$-parameter isospectral time-fractional FPE solution acting directly on
$\phi_0^{-1} P(\cdot, t)$: since $\mathcal{L}_n$ annihilates the lowest $n$ modes,
$\hat{\phi}_0^{(0)}(x) \left[\sum_{s = 0}^{n - 1} c_s \hat{\phi}_s^{(0)}(x)
E_\alpha(-\epsilon_s t^\alpha) + \mathcal{L}_n(\phi_0^{-1} P(\cdot, t))(x)\right]
= \hat{P}^{(n)}(x, t)$. -/
theorem isoFractionalFPESolution_eq_intertwiner_original
    {φ : ℕ → ℝ → ℝ} {ε : ℕ → ℝ} {I : ℕ → ℝ → ℝ}
    {lam c : ℕ → ℝ} {α : ℝ} {n N : ℕ} {x t : ℝ}
    (hnN : n ≤ N)
    (h0 : φ 0 x ≠ 0)
    (hφ : ∀ j : Fin n, ContDiffAt ℝ (2 * n + 2 : ℕ) (φ j.val) x)
    (hφ_range : ∀ k ∈ Finset.range N, ContDiffAt ℝ (2 * n + 1 : ℕ) (φ k) x)
    (hW : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0)
    (hI : ∀ s : Fin n, ∀ᶠ y in 𝓝 x,
      HasDerivAt (I s.val) ((darbouxEigenstate φ s.val s.val y) ^ 2) y)
    (hΦ : ∀ s r, s + r < n → isoVirtualState φ I lam s r x ≠ 0) :
    let P : ℝ → ℝ → ℝ := fractionalFpeExpansion (φ 0) φ ε c α N
    isoEigenstate φ I lam n 0 x *
        (∑ s ∈ Finset.range n,
          c s * isoEigenstate φ I lam n s x * fractionalRelaxation α (ε s) t +
        isoIntertwiner φ I lam n (fun y ↦ (φ 0 y)⁻¹ * P y t) x) =
      isoFractionalFPESolution φ ε I lam c α n N x t := by
  intro P
  by_cases hN0 : N = 0
  · subst hN0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnN
    subst hn0
    have hP0 : (fun y ↦ (φ 0 y)⁻¹ * P y t) = 0 := funext fun y ↦ by
      simp [P]
    rw [hP0, isoFractionalFPESolution_def]
    simp
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hφ0_cont : ContinuousAt (φ 0) x :=
      (hφ_range 0 (Finset.mem_range.mpr hNpos)).continuousAt
    have hev_P : (fun y ↦ (φ 0 y)⁻¹ * P y t) =ᶠ[𝓝 x]
        fun y ↦ ∑ k ∈ Finset.range N, (c k * fractionalRelaxation α (ε k) t) * φ k y := by
      filter_upwards [hφ0_cont.eventually_ne h0] with y hy
      dsimp only [P]
      rw [fractionalFpeExpansion_def, inv_mul_cancel_left₀ hy]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hf_cd : ∀ k ∈ Finset.range N,
        ContDiffAt ℝ (2 * n + 1 : ℕ)
          (fun y ↦ (c k * fractionalRelaxation α (ε k) t) * φ k y) x :=
      fun k hk ↦ contDiffAt_const.mul (hφ_range k hk)
    rw [(isoIntertwiner_congr φ I lam n hev_P).eq_of_nhds,
      isoIntertwiner_finset_sum (Finset.range N) hφ hW hI hΦ hf_cd]
    have hterm : ∀ k,
        isoIntertwiner φ I lam n
            (fun y ↦ (c k * fractionalRelaxation α (ε k) t) * φ k y) x =
          (c k * fractionalRelaxation α (ε k) t) * isoIntertwiner φ I lam n (φ k) x :=
      fun k ↦ isoIntertwiner_smul φ I lam n (c k * fractionalRelaxation α (ε k) t) (φ k) x
    simp_rw [hterm, ← Finset.sum_range_add_sum_Ico _ hnN]
    have hlow : ∑ k ∈ Finset.range n,
        (c k * fractionalRelaxation α (ε k) t) * isoIntertwiner φ I lam n (φ k) x = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hzero := isoIntertwiner_eq_zero_of_lt (I := I) (lam := lam) hkn
        (fun j ↦ contDiffAt_of_le_nat_frac (hφ j) (by omega)) hW
      rw [hzero, mul_zero]
    rw [hlow, zero_add, isoFractionalFPESolution_def, min_eq_left hnN]
    congr 1
    congr 1
    have hfn : (fun y ↦ ∑ k ∈ Finset.Ico n N, c k * φ k y * fractionalRelaxation α (ε k) t) =
        fun y ↦ ∑ k ∈ Finset.Ico n N, (c k * fractionalRelaxation α (ε k) t) * φ k y :=
      funext fun y ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfn, isoIntertwiner_finset_sum (Finset.Ico n N) hφ hW hI hΦ
      (fun k hk ↦ contDiffAt_const.mul
        (hφ_range k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [isoIntertwiner_smul]

/-- Forward time-fractional Fokker–Planck PDE verification for $\hat{P}^{(n)}(x, t)$:
$\partial_t \hat{P}^{(n)}(x, t) =
{}_0 D_t^{1-\alpha} [-\partial_x D^{(n)}(x) + \partial_x^2] \hat{P}^{(n)}(x, t)$
with $D^{(n)}(x) = 2 (\ln |\hat{\phi}_0^{(0)}|)'(x)$ for $\alpha > 0$ (and in particular
$0 < \alpha < 1$) and $t > 0$. -/
theorem isoFractionalFPESolution_solves_fpe {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
    {ε : ℕ → ℝ} {I : ℕ → ℝ → ℝ} {lam c : ℕ → ℝ} {α : ℝ} {n N : ℕ} {x t : ℝ}
    (hα0 : 0 < α) (ht : 0 < t)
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
    deriv (fun s ↦ isoFractionalFPESolution φ ε I lam c α n N x s) t =
      MeasureTheory.riemannLiouvilleDeriv (1 - α) 0
        (fun s ↦ fractionalFpeSpatial (isoDrift φ I lam n)
          (fun y ↦ isoFractionalFPESolution φ ε I lam c α n N y s) x) t := by
  by_cases hN0 : N = 0
  · subst hN0
    have hzero_fn : ∀ y s, isoFractionalFPESolution φ ε I lam c α n 0 y s = 0 := fun y s ↦ by
      rw [isoFractionalFPESolution_def, min_zero, Finset.range_zero, Finset.sum_empty,
        Finset.Ico_eq_empty_of_le (Nat.zero_le n)]
      have h0 : (fun z : ℝ ↦ ∑ k ∈ (∅ : Finset ℕ),
          c k * φ k z * fractionalRelaxation α (ε k) s) = fun _ ↦ 0 :=
        funext fun _ ↦ Finset.sum_empty
      rw [h0]
      have him : isoIntertwiner φ I lam n (fun _ : ℝ ↦ 0) y = 0 := by
        simpa using isoIntertwiner_smul φ I lam n 0 (fun _ ↦ 0) y
      rw [him, add_zero, mul_zero]
    have h0t : (fun s ↦ isoFractionalFPESolution φ ε I lam c α n 0 x s) = fun _ ↦ 0 :=
      funext fun s ↦ hzero_fn x s
    have h0x : ∀ s, (fun y ↦ isoFractionalFPESolution φ ε I lam c α n 0 y s) =ᶠ[𝓝 x]
        fun _ ↦ 0 := fun s ↦ Eventually.of_forall fun y ↦ hzero_fn y s
    have hR0 : (fun s ↦ fractionalFpeSpatial (isoDrift φ I lam n)
        (fun y ↦ isoFractionalFPESolution φ ε I lam c α n 0 y s) x) =
        fun _ ↦ (0 : ℝ) * (1 : ℝ) := funext fun s ↦ by
      rw [fractionalFpeSpatial_eq_fpeOp, fpeOp_congr EventuallyEq.rfl (h0x s)]
      simp
    rw [h0t, deriv_const, hR0, riemannLiouvilleDeriv_const_mul, zero_mul]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hφ_ico : ∀ k ∈ Finset.Ico n N, ContDiffAt ℝ (2 * n + 1 : ℕ) (φ k) x :=
      fun k hk ↦ contDiffAt_of_le_nat_frac
        (hφ_range k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)) (by omega)
    have hΦ_ev : ∀ᶠ y in 𝓝 x, ∀ s r, s + r < n → isoVirtualState φ I lam s r y ≠ 0 := by
      have hpair : ∀ p : Fin n × Fin n,
          ∀ᶠ y in 𝓝 x, p.1.val + p.2.val < n →
            isoVirtualState φ I lam p.1.val p.2.val y ≠ 0 := by
        rintro ⟨⟨s, hs⟩, ⟨r, hr⟩⟩
        by_cases hlt : s + r < n
        · have hcd := contDiffAt_isoVirtualState (φ := φ) (I := I) (lam := lam)
            (s := s) (r := r) (x := x)
            (fun j ↦ contDiffAt_of_le_nat_frac (hφ ⟨j.val, by omega⟩) (by omega))
            (fun m' hm' ↦ hW m' (by omega))
            (fun q hq ↦ hI ⟨q, by omega⟩)
            (fun s' r' h'' ↦ hΦ s' r' (by
              rcases h'' with h1 | ⟨h1, _⟩ <;> omega))
          exact (hcd.continuousAt.eventually_ne (hΦ s r hlt)).mono fun y hy _ ↦ hy
        · exact Eventually.of_forall fun _ hbad ↦ absurd hbad hlt
      filter_upwards [Filter.eventually_all.mpr hpair] with y hy s r hlt
      exact hy (⟨s, by omega⟩, ⟨r, by omega⟩) hlt
    let P : ℝ → ℝ → ℝ := fun y s ↦
      ∑ k ∈ Finset.range N,
        c k * (isoEigenstate φ I lam n 0 y * isoEigenstate φ I lam n k y) *
          fractionalRelaxation α (ε k) s
    have hev_P : ∀ᶠ y in 𝓝 x, ∀ s : ℝ,
        isoFractionalFPESolution φ ε I lam c α n N y s = P y s := by
      have hφ_ev : ∀ᶠ y in 𝓝 x, ∀ j : Fin n, ContDiffAt ℝ (2 * n + 2 : ℕ) (φ j.val) y :=
        Filter.eventually_all.mpr fun j ↦ eventually_contDiffAt_of_nat_frac (hφ j)
      have hico_ev : ∀ᶠ y in 𝓝 x,
          ∀ k ∈ Finset.Ico n N, ContDiffAt ℝ (2 * n + 1 : ℕ) (φ k) y :=
        (Filter.eventually_all_finset (Finset.Ico n N)).mpr fun k hk ↦
          eventually_contDiffAt_of_nat_frac (hφ_ico k hk)
      have hW_ev := eventually_crumPrefix_wronskian_ne_zero_frac le_rfl
        (fun j ↦ contDiffAt_of_le_nat_frac (m := n + 1) (hφ j) (by omega)) hW
      have hI_ev : ∀ᶠ y in 𝓝 x, ∀ s : Fin n,
          ∀ᶠ z in 𝓝 y, HasDerivAt (I s.val) ((darbouxEigenstate φ s.val s.val z) ^ 2) z := by
        have hfin : ∀ s : Fin n,
            ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y,
              HasDerivAt (I s.val) ((darbouxEigenstate φ s.val s.val z) ^ 2) z :=
          fun s ↦ (hI s).eventually_nhds
        filter_upwards [Filter.eventually_all.mpr hfin] with y hy s
        exact hy s
      filter_upwards [hφ_ev, hico_ev, hW_ev, hI_ev, hΦ_ev] with y hyφ hyico hyW hyI hyΦ s
      dsimp only [P]
      rw [isoFractionalFPESolution_eq_eigenExpansion hyφ hyico hyW hyI hyΦ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hL_fun : (fun s ↦ isoFractionalFPESolution φ ε I lam c α n N x s) = fun s ↦ P x s :=
      funext (hev_P.self_of_nhds)
    have hR_fun :
        (fun s ↦ fractionalFpeSpatial (isoDrift φ I lam n)
          (fun y ↦ isoFractionalFPESolution φ ε I lam c α n N y s) x) =
        fun s ↦ fractionalFpeSpatial (isoDrift φ I lam n) (fun y ↦ P y s) x := by
      ext s
      rw [fractionalFpeSpatial_eq_fpeOp]
      exact fpeOp_congr EventuallyEq.rfl (hev_P.mono fun y hy ↦ hy s)
    have hφ0_cd : ContDiffAt ℝ (2 * n + 2 : ℕ) (φ 0) x :=
      hφ_range 0 (Finset.mem_range.mpr hNpos)
    have heig0_orig : ODE.schrodingerOp U (φ 0) =ᶠ[𝓝 x] fun y ↦ ε 0 * φ 0 y :=
      heig_range 0 (Finset.mem_range.mpr hNpos)
    have h0_cd : ContDiffAt ℝ 2 (isoEigenstate φ I lam n 0) x :=
      contDiffAt_of_le_nat_frac (m := 2)
        (contDiffAt_isoIntermEigenstate le_rfl hφ hφ0_cd hW hI hΦ) (by omega)
    have hD : DifferentiableAt ℝ (isoDrift φ I lam n) x := by
      rw [show isoDrift φ I lam n =
        fun y ↦ 2 * deriv (fun z ↦ Real.log |isoEigenstate φ I lam n 0 z|) y from
        funext (isoDrift_def φ I lam n)]
      exact differentiableAt_two_deriv_log_abs_frac h0_cd h0_ne
    have hψ : ∀ k ∈ Finset.range N,
        ContDiffAt ℝ 2
          (fun y ↦ isoEigenstate φ I lam n 0 y * isoEigenstate φ I lam n k y) x := by
      intro k hk
      have hk_cd : ContDiffAt ℝ 2 (isoEigenstate φ I lam n k) x :=
        contDiffAt_of_le_nat_frac (m := 2)
          (contDiffAt_isoIntermEigenstate le_rfl hφ (hφ_range k hk) hW hI hΦ) (by omega)
      exact h0_cd.mul hk_cd
    have heig0 : ODE.schrodingerOp (isoPotential U φ ε I lam n) (isoEigenstate φ I lam n 0) x =
        0 * isoEigenstate φ I lam n 0 x := by
      have h := schrodingerOp_isoPotential_eigen hφ hφ0_cd heig heig0_orig hW hI hΦ
      simpa [hε₀] using h
    have hD_fn : isoDrift φ I lam n =
        fun y ↦ 2 * deriv (fun z ↦ Real.log |isoEigenstate φ I lam n 0 z|) y :=
      funext (isoDrift_def φ I lam n)
    have hEig : ∀ k ∈ Finset.range N,
        fractionalFpeSpatial (isoDrift φ I lam n)
            (fun y ↦ isoEigenstate φ I lam n 0 y * isoEigenstate φ I lam n k y) x =
          -ε k * (isoEigenstate φ I lam n 0 x * isoEigenstate φ I lam n k x) := by
      intro k hk
      have hk_cd : ContDiffAt ℝ 2 (isoEigenstate φ I lam n k) x :=
        contDiffAt_of_le_nat_frac (m := 2)
          (contDiffAt_isoIntermEigenstate le_rfl hφ (hφ_range k hk) hW hI hΦ) (by omega)
      have heigk : ODE.schrodingerOp (isoPotential U φ ε I lam n) (isoEigenstate φ I lam n k) x =
          ε k * isoEigenstate φ I lam n k x := by
        have h := schrodingerOp_isoPotential_eigen hφ (hφ_range k hk) heig (heig_range k hk)
          hW hI hΦ
        simpa [hε₀] using h
      rw [fractionalFpeSpatial_eq_fpeOp, hD_fn,
        fpeOp_two_deriv_log_abs_mul_eigen h0_cd hk_cd h0_ne heig0 heigk]
      ring
    rw [hL_fun, hR_fun]
    exact fractionalFpe_superposition_solves (Finset.range N) hα0 ht hD hψ hEig

/-! ### 2. Unscaled Partner PDE Counterexample and Ornstein–Uhlenbeck Benchmark -/

private lemma hasDerivAt_gauss_half_sq_frac (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.exp (-(z ^ 2 / 2)))
      (-y * Real.exp (-(y ^ 2 / 2))) y := by
  have hg : HasDerivAt (fun z : ℝ ↦ -(z ^ 2 / 2)) (-y) y :=
    (((hasDerivAt_pow 2 y).div_const 2).neg :
      HasDerivAt (fun z : ℝ ↦ -(z ^ 2 / 2)) _ y).congr_deriv (by ring)
  have hd := (Real.hasDerivAt_exp (-(y ^ 2 / 2))).comp y hg
  rw [mul_comm] at hd
  exact hd

/-- Counterexample to the unscaled Section V Darboux–Crum partner fractional FPE formula
(lines 388–390 of `IsoFPE_v2.tex`): on the 1-step Darboux–Crum Ornstein–Uhlenbeck system
(`ε₁ = 2, ε₂ = 4`) at `x = 1`, for every `0 < α < 1`, the unscaled function
`P_lit(y, s) = φ_1^(1)(y) φ_2^(1)(y) E_α(-(ε₂ - ε₁) s)` fails the time-fractional
Fokker–Planck equation at some `t ∈ (0, 1)`. -/
theorem crumFractionalFPE_unscaled_ou_counterexample {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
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
    let P_lit : ℝ → ℝ → ℝ := fun y s ↦
      darbouxEigenstate φ 1 1 y * darbouxEigenstate φ 1 2 y *
        Real.mittagLefflerOne α (-(ε 2 - ε 1) * s)
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun s ↦ P_lit 1 s) t ≠
        MeasureTheory.riemannLiouvilleDeriv (1 - α) 0
          (fun s ↦ fractionalFpeSpatial (crumDrift φ 1) (fun y ↦ P_lit y s) 1) t := by
  intro g φ ε P_lit
  dsimp only [P_lit]
  have hφ_eq : φ = ouBasis := rfl
  have hε_eq : ε = ouEigenval := rfl
  rw [hφ_eq, hε_eq]
  have h11 : darbouxEigenstate ouBasis 1 1 1 = Real.exp (-(1 ^ 2 / 2)) := by
    rw [ouBasis_darboux_one_one]; rfl
  have h12 : darbouxEigenstate ouBasis 1 2 1 = 4 * Real.exp (-(1 ^ 2 / 2)) := by
    change darbouxEigenstate ouBasis (0 + 1) 2 1 = 4 * Real.exp (-(1 ^ 2 / 2))
    rw [funext (darbouxEigenstate_succ ouBasis 0 2), funext (darbouxEigenstate_zero ouBasis 2),
      funext (darbouxEigenstate_zero ouBasis 0), logDarbouxLower_def]
    have hd0 : deriv (ouBasis 0) 1 = -1 * Real.exp (-(1 ^ 2 / 2)) :=
      (hasDerivAt_gauss_half_sq_frac 1).deriv
    have hp2 : HasDerivAt (fun z : ℝ ↦ 2 * z ^ 2 - 1) (4 * 1) 1 :=
      (((hasDerivAt_pow 2 (1 : ℝ)).const_mul 2).sub
        (hasDerivAt_const (1 : ℝ) (1 : ℝ))).congr_deriv (by ring)
    have hd2 : deriv (ouBasis 2) 1 = 3 * Real.exp (-(1 ^ 2 / 2)) := by
      have hfn : ouBasis 2 = fun z ↦ (2 * z ^ 2 - 1) * Real.exp (-(z ^ 2 / 2)) := rfl
      rw [hfn]
      exact (hp2.fun_mul (hasDerivAt_gauss_half_sq_frac 1)).deriv.trans (by ring)
    have he_ne : Real.exp (-(1 ^ 2 / 2)) ≠ 0 := (Real.exp_pos _).ne'
    change deriv (ouBasis 2) 1 - (deriv (ouBasis 0) 1 / ouBasis 0 1) * ouBasis 2 1 =
      4 * Real.exp (-(1 ^ 2 / 2))
    rw [hd2, hd0]
    change 3 * Real.exp (-(1 ^ 2 / 2)) -
        (-1 * Real.exp (-(1 ^ 2 / 2)) / Real.exp (-(1 ^ 2 / 2))) *
          ((2 * 1 ^ 2 - 1) * Real.exp (-(1 ^ 2 / 2))) =
      4 * Real.exp (-(1 ^ 2 / 2))
    field_simp [he_ne]
    ring
  let K : ℝ := darbouxEigenstate ouBasis 1 1 1 * darbouxEigenstate ouBasis 1 2 1
  have hK_ne : K ≠ 0 := by
    dsimp only [K]
    rw [h11, h12]
    exact mul_ne_zero (Real.exp_pos _).ne' (mul_ne_zero (by norm_num) (Real.exp_pos _).ne')
  have hφ_cd : ∀ j : Fin 2, ContDiffAt ℝ 3 (ouBasis j.val) 1 := fun j ↦
    contDiffAt_of_le_nat_frac (m := 3) (n := 8) (contDiff_ouBasis j.val).contDiffAt (by omega)
  have hφ2_cd : ContDiffAt ℝ 3 (ouBasis 2) 1 :=
    contDiffAt_of_le_nat_frac (m := 3) (n := 8) (contDiff_ouBasis 2).contDiffAt (by omega)
  have heig_j : ∀ j : Fin 2,
      ODE.schrodingerOp (fun z : ℝ ↦ z ^ 2 - 1) (ouBasis j.val) =ᶠ[𝓝 1]
        fun y ↦ ouEigenval j.val * ouBasis j.val y :=
    fun j ↦ EventuallyEq.of_eq (funext (schrodingerOp_ouBasis j.val))
  have heig_2 : ODE.schrodingerOp (fun z : ℝ ↦ z ^ 2 - 1) (ouBasis 2) =ᶠ[𝓝 1]
      fun y ↦ ouEigenval 2 * ouBasis 2 y :=
    EventuallyEq.of_eq (funext (schrodingerOp_ouBasis 2))
  have hW : ∀ m ≤ 2, ODE.analyticWronskian (crumPrefix ouBasis m) 1 ≠ 0 :=
    fun m hm ↦ ouBasis_wronskian_ne_zero m hm 1
  have hψ1_cd : ContDiffAt ℝ 2 (darbouxEigenstate ouBasis 1 1) 1 :=
    contDiffAt_darbouxEigenstate (r := 2) (by norm_num)
      (fun j ↦ hφ_cd j.castSucc) (hφ_cd (Fin.last 1)) (fun m hm ↦ hW m (by omega))
  have hψ2_cd : ContDiffAt ℝ 2 (darbouxEigenstate ouBasis 1 2) 1 :=
    contDiffAt_darbouxEigenstate (r := 2) (by norm_num)
      (fun j ↦ hφ_cd j.castSucc) hφ2_cd (fun m hm ↦ hW m (by omega))
  have hD : DifferentiableAt ℝ (crumDrift ouBasis 1) 1 := by
    rw [show crumDrift ouBasis 1 =
      fun y ↦ 2 * deriv (fun z ↦ Real.log |darbouxEigenstate ouBasis 1 1 z|) y from
      funext (crumDrift_def ouBasis 1)]
    exact differentiableAt_two_deriv_log_abs_frac hψ1_cd (by rw [h11]; exact (Real.exp_pos _).ne')
  have hEig : fractionalFpeSpatial (crumDrift ouBasis 1)
      (fun y ↦ darbouxEigenstate ouBasis 1 1 y * darbouxEigenstate ouBasis 1 2 y) 1 = -2 * K := by
    have hfpe := (crumFPEMode_solves_fpe (t := 0) hφ_cd hφ2_cd heig_j heig_2 hW).symm
    have hP : (fun y ↦ crumFPEMode ouBasis ouEigenval 1 2 y 0) =
        fun y ↦ darbouxEigenstate ouBasis 1 1 y * darbouxEigenstate ouBasis 1 2 y :=
      funext fun y ↦ by rw [crumFPEMode_def]; simp
    have hd : HasDerivAt (fun s ↦ crumFPEMode ouBasis ouEigenval 1 2 1 s) (-2 * K) 0 := by
      have hfn : (fun s ↦ crumFPEMode ouBasis ouEigenval 1 2 1 s) =
          fun s ↦ K * Real.exp (-2 * s) := funext fun s ↦ by
        rw [crumFPEMode_def]
        change darbouxEigenstate ouBasis 1 1 1 * darbouxEigenstate ouBasis 1 2 1 *
          Real.exp (-((4 : ℝ) - 2) * s) = K * Real.exp (-2 * s)
        norm_num [K]
      rw [hfn]
      exact (((Real.hasDerivAt_exp (-2 * (0 : ℝ))).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_mul (-2))).const_mul K).congr_deriv (by simp; ring)
    rw [fractionalFpeSpatial_eq_fpeOp, ← hP, hfpe, hd.deriv]
  obtain ⟨t, ht_Ioo, hfail⟩ :=
    unscaled_mittagLefflerOne_fails_fractionalRelaxation hα0 hα1 (by norm_num : (2 : ℝ) ≠ 0)
  refine ⟨t, ht_Ioo, fun heq ↦ hfail ?_⟩
  have hev_diff : (ouEigenval 2 - ouEigenval 1 : ℝ) = 2 := by
    change (4 : ℝ) - 2 = 2; norm_num
  have hL : deriv (fun s ↦ darbouxEigenstate ouBasis 1 1 1 * darbouxEigenstate ouBasis 1 2 1 *
      Real.mittagLefflerOne α (-(ouEigenval 2 - ouEigenval 1) * s)) t =
      K * deriv (fun s ↦ Real.mittagLefflerOne α (-2 * s)) t := by
    rw [hev_diff, deriv_const_mul_field]
  have hR : MeasureTheory.riemannLiouvilleDeriv (1 - α) 0
      (fun s ↦ fractionalFpeSpatial (crumDrift ouBasis 1)
        (fun y ↦ darbouxEigenstate ouBasis 1 1 y * darbouxEigenstate ouBasis 1 2 y *
          Real.mittagLefflerOne α (-(ouEigenval 2 - ouEigenval 1) * s)) 1) t =
      K * (-2 * MeasureTheory.riemannLiouvilleDeriv (1 - α) 0
        (fun s ↦ Real.mittagLefflerOne α (-2 * s)) t) := by
    have hfn : (fun s ↦ fractionalFpeSpatial (crumDrift ouBasis 1)
        (fun y ↦ darbouxEigenstate ouBasis 1 1 y * darbouxEigenstate ouBasis 1 2 y *
          Real.mittagLefflerOne α (-(ouEigenval 2 - ouEigenval 1) * s)) 1) =
        fun s ↦ (-2 * K) * Real.mittagLefflerOne α (-2 * s) := funext fun s ↦ by
      rw [fractionalFpeSpatial_mul_const hD (hψ1_cd.mul hψ2_cd), hEig, hev_diff]
      ring
    rw [hfn, riemannLiouvilleDeriv_const_mul]
    ring
  exact mul_left_cancel₀ hK_ne (by rw [← hL, ← hR]; exact heq)

private lemma ouBasis_wronskian_three_ne_zero (m : ℕ) (hm : m ≤ 3) (y : ℝ) :
    ODE.analyticWronskian (crumPrefix ouBasis m) y ≠ 0 := by
  let g : ℝ → ℝ := fun z ↦ Real.exp (-(z ^ 2 / 2))
  let q : ℕ → ℝ → ℝ := fun k z ↦
    match k with
    | 0 => 1
    | 1 => z
    | _ => 2 * z ^ 2 - 1
  have hg_cd : ContDiff ℝ 5 g :=
    Real.contDiff_exp.comp ((contDiff_id.pow 2).div_const 2).neg
  have hq_cd : ∀ k : ℕ, ContDiff ℝ 5 (q k) := fun k ↦ by
    rcases k with _ | _ | k
    · exact contDiff_const
    · exact contDiff_id
    · exact (contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const
  have hW_formula :
      ODE.analyticWronskian (crumPrefix ouBasis m) y =
        g y ^ m * ODE.analyticWronskian (crumPrefix q m) y := by
    have hfn : crumPrefix ouBasis m = fun j z ↦ g z * crumPrefix q m j z := by
      ext j z
      rw [crumPrefix_apply, crumPrefix_apply]
      rcases j with ⟨_ | _ | j, hj⟩ <;> (rw [ouBasis_apply]; simp [g, q, mul_comm])
    rw [hfn]
    exact ODE.analyticWronskian_mul_left
      (contDiffAt_of_le_nat_frac (n := 5) hg_cd.contDiffAt (by omega))
      fun j ↦ contDiffAt_of_le_nat_frac (n := 5) (hq_cd j.val).contDiffAt (by omega)
  rw [hW_formula]
  refine mul_ne_zero (pow_ne_zero m (Real.exp_pos _).ne') ?_
  rcases m with _ | _ | _ | _ | m
  · rw [ODE.analyticWronskian_zero]; exact one_ne_zero
  · rw [ODE.analyticWronskian_one, crumPrefix_apply]; exact one_ne_zero
  · rw [ODE.analyticWronskian_two, crumPrefix_apply, crumPrefix_apply]
    have hq0 : deriv (q 0) y = 0 := deriv_const y 1
    have hq1 : deriv (q 1) y = 1 := (hasDerivAt_id y).deriv
    change q 0 y * deriv (q 1) y - deriv (q 0) y * q 1 y ≠ 0
    rw [hq0, hq1]
    simp [q]
  · rw [ODE.analyticWronskian_def, Matrix.det_fin_three]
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
  · omega

/-- Domain-authentic Ornstein–Uhlenbeck benchmark verification for Section V time-fractional
Fokker–Planck dynamics (`W(y) = y^2 / 2`, `U(y) = y^2 - 1`, `φ₀(y) = exp(-y^2 / 2)`,
`φ₁(y) = y exp(-y^2 / 2)`, `φ₂(y) = (2y^2 - 1) exp(-y^2 / 2)` with eigenvalues `0, 2, 4`):
verifies for all `α > 0` (and in particular `0 < α < 1`), `t > 0`, `λ₀ > 0`, `λ₁ > 0`, and
`x, c₀, c₁, c₂ : ℝ`:
1. original fractional FPE expansion (`fractionalFpeExpansion`, `\eqref{fP}`);
2. 2-step Darboux–Crum partner fractional FPE solution (`crumFractionalFPESolution`);
3. 1-parameter and 2-parameter isospectral intertwiner transport
   (`isoFractionalFPESolution_eq_intertwiner_original`) and partner fractional FPE PDE
   satisfaction (`isoFractionalFPESolution_solves_fpe`). -/
theorem ornsteinUhlenbeck_fractionalFpe_witness (c₀ c₁ c₂ x t α : ℝ)
    (hα0 : 0 < α) (ht : 0 < t)
    (lam : ℕ → ℝ) (hlam0 : 0 < lam 0) (hlam1 : 0 < lam 1) :
    let W : ℝ → ℝ := fun y ↦ y ^ 2 / 2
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
    deriv (fun s ↦ fractionalFpeExpansion (zeroMode W) φ ε c α 3 x s) t =
      MeasureTheory.riemannLiouvilleDeriv (1 - α) 0
        (fun s ↦ fractionalFpeSpatial (driftOfSuperpotential W)
          (fun y ↦ fractionalFpeExpansion (zeroMode W) φ ε c α 3 y s) x) t ∧
    deriv (fun s ↦ crumFractionalFPESolution φ ε c α 2 3 x s) t =
      MeasureTheory.riemannLiouvilleDeriv (1 - α) 0
        (fun s ↦ fractionalFpeSpatial (crumDrift φ 2)
          (fun y ↦ crumFractionalFPESolution φ ε c α 2 3 y s) x) t ∧
    isoEigenstate φ I lam 1 0 x *
        (∑ s ∈ Finset.range 1,
          c s * isoEigenstate φ I lam 1 s x * fractionalRelaxation α (ε s) t +
        isoIntertwiner φ I lam 1
          (fun y ↦ (φ 0 y)⁻¹ * fractionalFpeExpansion (φ 0) φ ε c α 3 y t) x) =
      isoFractionalFPESolution φ ε I lam c α 1 3 x t ∧
    deriv (fun s ↦ isoFractionalFPESolution φ ε I lam c α 1 3 x s) t =
      MeasureTheory.riemannLiouvilleDeriv (1 - α) 0
        (fun s ↦ fractionalFpeSpatial (isoDrift φ I lam 1)
          (fun y ↦ isoFractionalFPESolution φ ε I lam c α 1 3 y s) x) t ∧
    isoEigenstate φ I lam 2 0 x *
        (∑ s ∈ Finset.range 2,
          c s * isoEigenstate φ I lam 2 s x * fractionalRelaxation α (ε s) t +
        isoIntertwiner φ I lam 2
          (fun y ↦ (φ 0 y)⁻¹ * fractionalFpeExpansion (φ 0) φ ε c α 3 y t) x) =
      isoFractionalFPESolution φ ε I lam c α 2 3 x t ∧
    deriv (fun s ↦ isoFractionalFPESolution φ ε I lam c α 2 3 x s) t =
      MeasureTheory.riemannLiouvilleDeriv (1 - α) 0
        (fun s ↦ fractionalFpeSpatial (isoDrift φ I lam 2)
          (fun y ↦ isoFractionalFPESolution φ ε I lam c α 2 3 y s) x) t := by
  intro W g φ ε c I
  dsimp only [I]
  have hφ_eq : φ = ouBasis := rfl
  have hε_eq : ε = ouEigenval := rfl
  rw [hφ_eq, hε_eq]
  have hW_cd : ContDiff ℝ 2 W := (contDiff_id.pow 2).div_const 2
  have hsusy : susyPotential W = fun z : ℝ ↦ z ^ 2 - 1 := funext fun y ↦ by
    have hdW : deriv W = id := funext fun z ↦
      (((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by simp)).deriv
    have hddW : deriv (deriv W) y = 1 := by rw [hdW]; exact (hasDerivAt_id y).deriv
    rw [susyPotential_def, hddW, hdW, id_eq]
  have hφ_cd : ∀ k : ℕ, ContDiff ℝ 8 (ouBasis k) := contDiff_ouBasis
  have hcd2 : ∀ k : ℕ, ContDiffAt ℝ 2 (ouBasis k) x := fun k ↦
    contDiffAt_of_le_nat_frac (m := 2) (n := 8) (hφ_cd k).contDiffAt (by omega)
  have hcd4 : ∀ k : ℕ, ContDiffAt ℝ 4 (ouBasis k) x := fun k ↦
    contDiffAt_of_le_nat_frac (m := 4) (n := 8) (hφ_cd k).contDiffAt (by omega)
  have hcd6 : ∀ k : ℕ, ContDiffAt ℝ 6 (ouBasis k) x := fun k ↦
    contDiffAt_of_le_nat_frac (m := 6) (n := 8) (hφ_cd k).contDiffAt (by omega)
  have heig_ev : ∀ k : ℕ,
      ODE.schrodingerOp (fun z : ℝ ↦ z ^ 2 - 1) (ouBasis k) =ᶠ[𝓝 x]
        fun y ↦ ouEigenval k * ouBasis k y :=
    fun k ↦ EventuallyEq.of_eq (funext (schrodingerOp_ouBasis k))
  have horig : deriv (fun s ↦ fractionalFpeExpansion (zeroMode W) ouBasis ouEigenval c α 3 x s) t =
      MeasureTheory.riemannLiouvilleDeriv (1 - α) 0
        (fun s ↦ fractionalFpeSpatial (driftOfSuperpotential W)
          (fun y ↦ fractionalFpeExpansion (zeroMode W) ouBasis ouEigenval c α 3 y s) x) t :=
    fractionalFpeExpansion_solves hα0 ht hW_cd.contDiffAt (fun k _ ↦ hcd2 k)
      (fun k _ ↦ by rw [hsusy]; exact schrodingerOp_ouBasis k x)
  have hcrum : deriv (fun s ↦ crumFractionalFPESolution ouBasis ouEigenval c α 2 3 x s) t =
      MeasureTheory.riemannLiouvilleDeriv (1 - α) 0
        (fun s ↦ fractionalFpeSpatial (crumDrift ouBasis 2)
          (fun y ↦ crumFractionalFPESolution ouBasis ouEigenval c α 2 3 y s) x) t :=
    crumFractionalFPESolution_solves_fpe hα0 ht (fun j ↦ hcd4 j.val) (fun k _ ↦ hcd4 k)
      (fun j ↦ heig_ev j.val) (fun k _ ↦ heig_ev k)
      (fun m hm ↦ ouBasis_wronskian_three_ne_zero m hm x)
  have hint0 : MeasureTheory.Integrable (fun y : ℝ ↦ (Real.exp (-(y ^ 2 / 2))) ^ 2) :=
    integrable_ou_gauss_sq
  have hI0_univ : ∀ y : ℝ, HasDerivAt (cumulativeSqUniv (darbouxEigenstate ouBasis 0 0))
      ((darbouxEigenstate ouBasis 0 0 y) ^ 2) y :=
    hasDerivAt_cumulativeSqUniv (hφ_cd 0).continuous hint0
  have hI1_univ : ∀ y : ℝ, HasDerivAt (cumulativeSqUniv (darbouxEigenstate ouBasis 1 1))
      ((darbouxEigenstate ouBasis 1 1 y) ^ 2) y := fun y ↦ by
    rw [ouBasis_darboux_one_one]
    exact hasDerivAt_cumulativeSqUniv (hφ_cd 0).continuous hint0 y
  have hnot0 : lam 0 ∉ Set.Icc (-∫ y : ℝ, (darbouxEigenstate ouBasis 0 0 y) ^ 2) 0 :=
    fun h ↦ absurd h.2 (not_le.mpr hlam0)
  have hnot1 : lam 1 ∉ Set.Icc (-∫ y : ℝ, (darbouxEigenstate ouBasis 1 1 y) ^ 2) 0 :=
    fun h ↦ absurd h.2 (not_le.mpr hlam1)
  have hΦ0_ne : ∀ y : ℝ,
      virtualStateSingle ouBasis (fun s ↦ cumulativeSqUniv (darbouxEigenstate ouBasis s s))
        lam 0 y ≠ 0 :=
    virtualStateSingle_ne_zero_of_notMem_Icc_univ
      (fun _ ↦ (Real.exp_pos _).ne') hint0 rfl hnot0
  have hΦ1_ne : ∀ y : ℝ,
      virtualStateSingle ouBasis (fun s ↦ cumulativeSqUniv (darbouxEigenstate ouBasis s s))
        lam 1 y ≠ 0 :=
    virtualStateSingle_ne_zero_of_notMem_Icc_univ
      (fun _ ↦ by rw [ouBasis_darboux_one_one]; exact (Real.exp_pos _).ne')
      (by rw [ouBasis_darboux_one_one]; exact hint0) rfl hnot1
  have hΦ01_ne :
      isoVirtualState ouBasis (fun s ↦ cumulativeSqUniv (darbouxEigenstate ouBasis s s))
        lam 0 1 x ≠ 0 :=
    (ou_isoVirtualState_zero_one_neg lam hlam0 hlam1 x).ne
  let I_ou : ℕ → ℝ → ℝ := fun s ↦ cumulativeSqUniv (darbouxEigenstate ouBasis s s)
  have hI_ev1 : ∀ s : Fin 1, ∀ᶠ y in 𝓝 x,
      HasDerivAt (I_ou s.val) ((darbouxEigenstate ouBasis s.val s.val y) ^ 2) y := fun s ↦ by
    have hs : s = 0 := Fin.eq_zero s
    rw [hs]
    exact Eventually.of_forall hI0_univ
  have hΦ_ev1 : ∀ s r, s + r < 1 → isoVirtualState ouBasis I_ou lam s r x ≠ 0 := by
    intro s r hsr
    have hs : s = 0 := by omega
    have hr : r = 0 := by omega
    subst hs; subst hr; rw [isoVirtualState_zero]; exact hΦ0_ne x
  have hI_ev2 : ∀ s : Fin 2, ∀ᶠ y in 𝓝 x,
      HasDerivAt (I_ou s.val) ((darbouxEigenstate ouBasis s.val s.val y) ^ 2) y := by
    rintro ⟨_ | _ | s, hs⟩
    · exact Eventually.of_forall hI0_univ
    · exact Eventually.of_forall hI1_univ
    · omega
  have hΦ_ev2 : ∀ s r, s + r < 2 → isoVirtualState ouBasis I_ou lam s r x ≠ 0 := by
    intro s r hsr
    match s, r with
    | 0, 0 => rw [isoVirtualState_zero]; exact hΦ0_ne x
    | 0, 1 => exact hΦ01_ne
    | 1, 0 => rw [isoVirtualState_zero]; exact hΦ1_ne x
    | _ + 2, _ => omega
    | _, _ + 2 => omega
    | 1, _ + 1 => omega
  have htr1 := isoFractionalFPESolution_eq_intertwiner_original (φ := ouBasis) (ε := ouEigenval)
    (I := I_ou) (lam := lam) (c := c) (α := α) (n := 1) (N := 3) (x := x) (t := t)
    (by omega) (Real.exp_pos _).ne' (fun j ↦ hcd4 j.val)
    (fun k _ ↦ contDiffAt_of_le_nat_frac (m := 3) (n := 4) (hcd4 k) (by omega))
    (fun m hm ↦ ouBasis_wronskian_ne_zero m (by omega) x) hI_ev1 hΦ_ev1
  have h0_ne1 : isoEigenstate ouBasis I_ou lam 1 0 x ≠ 0 := by
    rw [isoEigenstate_def, isoIntermEigenstate_succ]
    split_ifs with h
    · rw [isoVirtualState_zero]; exact inv_ne_zero (hΦ0_ne x)
    · exact absurd rfl h
  have hfpe1 := isoFractionalFPESolution_solves_fpe (c := c) (n := 1) (N := 3) hα0 ht rfl
    (fun j ↦ hcd4 j.val) (fun k _ ↦ hcd4 k) (fun j ↦ heig_ev j.val) (fun k _ ↦ heig_ev k)
    (fun m hm ↦ ouBasis_wronskian_ne_zero m (by omega) x) hI_ev1 hΦ_ev1 h0_ne1
  have htr2 := isoFractionalFPESolution_eq_intertwiner_original (φ := ouBasis) (ε := ouEigenval)
    (I := I_ou) (lam := lam) (c := c) (α := α) (n := 2) (N := 3) (x := x) (t := t)
    (by omega) (Real.exp_pos _).ne' (fun j ↦ hcd6 j.val)
    (fun k _ ↦ contDiffAt_of_le_nat_frac (m := 5) (n := 6) (hcd6 k) (by omega))
    (fun m hm ↦ ouBasis_wronskian_ne_zero m hm x) hI_ev2 hΦ_ev2
  have h0_ne2 : isoEigenstate ouBasis I_ou lam 2 0 x ≠ 0 := by
    rw [isoEigenstate_def, isoIntermEigenstate_succ]
    split_ifs with h
    · exact inv_ne_zero hΦ01_ne
    · exact absurd rfl h
  have hfpe2 := isoFractionalFPESolution_solves_fpe (c := c) (n := 2) (N := 3) hα0 ht rfl
    (fun j ↦ hcd6 j.val) (fun k _ ↦ hcd6 k) (fun j ↦ heig_ev j.val) (fun k _ ↦ heig_ev k)
    (fun m hm ↦ ouBasis_wronskian_ne_zero m hm x) hI_ev2 hΦ_ev2 h0_ne2
  dsimp only [I_ou] at htr1 hfpe1 htr2 hfpe2
  exact ⟨horig, hcrum, htr1, hfpe1, htr2, hfpe2⟩

end Papers.arxiv_2506_12939
