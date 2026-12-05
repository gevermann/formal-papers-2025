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

public import Papers.arxiv_2506_12939.IsospectralVirtual

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Multi-Parameter Isospectral Hamiltonians and Eigenstates

Formalizes the reverse Darboux operator factorizations, multi-parameter virtual-state
eigenvalue equations, and $n$-parameter isospectral Hamiltonians and eigenstates of
Section IV (`\ref{1-para}`–`\ref{n-para}`, `\eqref{n-iso}`, lines 208–317) of Choon-Lin Ho,
"Multi-parameter isospectral Fokker-Planck equations" (`arXiv:2506.12939v1`):

- reverse Darboux factorizations `B† B = H_D - E₀`
  (`reverseDarbouxAdjoint_comp_reverseDarbouxOp`) and `B B† = H - E₀`
  (`reverseDarbouxOp_comp_reverseDarbouxAdjoint`), together with the intertwining identity
  `H_D (B† f) = E (B† f)` (`schrodingerOp_darbouxPotential_reverseDarbouxAdjoint`);
- smoothness and shifted Schrödinger eigenvalue equations for multi-parameter virtual states
  `isoVirtualState` (`contDiffAt_isoVirtualState`, `schrodingerOp_isoVirtualState`);
- smoothness and eigenvalue verification for the backward-inductive intermediate potentials
  and eigenstates (`contDiffAt_isoIntermEigenstate`, `schrodingerOp_isoIntermPotential_eigen`),
  the complete $n$-parameter isospectral Hamiltonian (`schrodingerOp_isoPotential_eigen`),
  and the 1- and 2-parameter specializations (`oneParamIso_eigen`, `twoParamIso_eigen`).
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

private lemma snoc_crumPrefix' (φ : ℕ → ℝ → ℝ) (n : ℕ) :
    Fin.snoc (α := fun _ ↦ ℝ → ℝ) (crumPrefix φ n) (φ n) = crumPrefix φ (n + 1) := by
  ext i y
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last, crumPrefix_apply]
    rfl
  · rw [Fin.snoc_castSucc, crumPrefix_apply, crumPrefix_apply]
    rfl

private lemma fin_foldl_nat_succ {α : Type*} (step : α → ℕ → α) (m : ℕ) (x : α) :
    Fin.foldl (m + 1) (fun a j ↦ step a j.val) x =
      step (Fin.foldl m (fun a j ↦ step a j.val) x) m :=
  Fin.foldl_succ_last (fun a j ↦ step a j.val) x

private lemma fin_foldl_congr {α : Type*} :
    ∀ (m : ℕ) {f g : α → Fin m → α}, (∀ a j, f a j = g a j) → ∀ x : α,
      Fin.foldl m f x = Fin.foldl m g x
  | 0, _, _, _, _ => rfl
  | m + 1, f, g, h, x => by
    rw [Fin.foldl_succ, Fin.foldl_succ, h x 0]
    exact fin_foldl_congr m (fun a j ↦ h a j.succ) (g x 0)

private lemma eventually_all_nat_le {α : Type*} [TopologicalSpace α] {x : α} (n : ℕ)
    {P : ℕ → α → Prop} (h : ∀ q ≤ n, ∀ᶠ y in 𝓝 x, P q y) :
    ∀ᶠ y in 𝓝 x, ∀ q ≤ n, P q y := by
  have hfin : ∀ q : Fin (n + 1), ∀ᶠ y in 𝓝 x, P q.val y :=
    fun q ↦ h q.val (Nat.lt_succ_iff.mp q.isLt)
  filter_upwards [Filter.eventually_all.mpr hfin] with y hy q hq
  exact hy ⟨q, Nat.lt_succ_of_le hq⟩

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

private lemma contDiffAt_logDarbouxLower {r : ℕ} {ψ f : ℝ → ℝ} {x : ℝ}
    (hψ : ContDiffAt ℝ (r + 1 : ℕ) ψ x) (hf : ContDiffAt ℝ (r + 1 : ℕ) f x)
    (hψx : ψ x ≠ 0) :
    ContDiffAt ℝ r (logDarbouxLower ψ f) x := by
  have hfn : logDarbouxLower ψ f = fun y ↦ deriv f y - (deriv ψ y / ψ y) * f y :=
    funext (logDarbouxLower_def ψ f)
  rw [hfn]
  exact (hf.derivWithin (m := r) (by simp)).sub
    (((hψ.derivWithin (m := r) (by simp)).div
      (contDiffAt_of_le_nat hψ (Nat.le_succ r)) hψx).mul
      (contDiffAt_of_le_nat hf (Nat.le_succ r)))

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

private lemma schrodingerOp_add_const (V f : ℝ → ℝ) (c x : ℝ) :
    ODE.schrodingerOp (fun y ↦ V y + c) f x = ODE.schrodingerOp V f x + c * f x := by
  rw [ODE.schrodingerOp_def, ODE.schrodingerOp_def]
  ring

private lemma logDarbouxLower_congr' {ψ₁ ψ₂ f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (hψ : ψ₁ =ᶠ[𝓝 x] ψ₂) (hf : f₁ =ᶠ[𝓝 x] f₂) :
    logDarbouxLower ψ₁ f₁ =ᶠ[𝓝 x] logDarbouxLower ψ₂ f₂ := by
  filter_upwards [hψ.eventuallyEq_nhds, hf.eventuallyEq_nhds] with y hyψ hyf
  rw [logDarbouxLower_def, logDarbouxLower_def, hyψ.eq_of_nhds, hyψ.deriv_eq,
    hyf.eq_of_nhds, hyf.deriv_eq]

private lemma logDarbouxLower_smul' (ψ : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    logDarbouxLower ψ (fun y ↦ c * f y) x = c * logDarbouxLower ψ f x := by
  rw [logDarbouxLower_def, logDarbouxLower_def, deriv_const_mul_field]
  ring

private lemma reverseDarbouxAdjoint_congr {ψ₁ ψ₂ f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (hψ : ψ₁ =ᶠ[𝓝 x] ψ₂) (hf : f₁ =ᶠ[𝓝 x] f₂) :
    reverseDarbouxAdjoint ψ₁ f₁ =ᶠ[𝓝 x] reverseDarbouxAdjoint ψ₂ f₂ := by
  have hinv : (fun y ↦ (ψ₁ y)⁻¹) =ᶠ[𝓝 x] fun y ↦ (ψ₂ y)⁻¹ :=
    hψ.mono fun _ hy ↦ congrArg Inv.inv hy
  filter_upwards [hinv.eventuallyEq_nhds, hf.eventuallyEq_nhds] with y hyψ hyf
  rw [reverseDarbouxAdjoint_def, reverseDarbouxAdjoint_def, logDarbouxRaise_def,
    logDarbouxRaise_def, hyψ.eq_of_nhds, hyψ.deriv_eq, hyf.eq_of_nhds, hyf.deriv_eq]

private lemma reverseDarbouxAdjoint_smul (ψ : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    reverseDarbouxAdjoint ψ (fun y ↦ c * f y) x = c * reverseDarbouxAdjoint ψ f x := by
  rw [reverseDarbouxAdjoint_def, reverseDarbouxAdjoint_def, logDarbouxRaise_def,
    logDarbouxRaise_def, deriv_const_mul_field]
  ring

/-! ### 1. Reverse and Forward Darboux Intertwining Identities -/

/-- Involution of `ODE.darbouxPotential` under reciprocal seed `ψ⁻¹`:
`darbouxPotential (darbouxPotential V ψ) ψ⁻¹ x = V x` for `C^2` nonvanishing `ψ` at `x`. -/
theorem darbouxPotential_darbouxPotential_inv {V ψ : ℝ → ℝ} {x : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hψx : ψ x ≠ 0) :
    ODE.darbouxPotential (ODE.darbouxPotential V ψ) (fun y ↦ (ψ y)⁻¹) x = V x := by
  have hev : (fun y ↦ Real.log |(ψ y)⁻¹|) =ᶠ[𝓝 x] fun y ↦ -Real.log |ψ y| := by
    filter_upwards [hψ.continuousAt.eventually_ne hψx] with y _
    rw [abs_inv, Real.log_inv]
  have hneg : deriv (fun y ↦ -Real.log |ψ y|) = fun y ↦ -deriv (fun z ↦ Real.log |ψ z|) y :=
    funext fun y ↦ by
      rw [show (fun z ↦ -Real.log |ψ z|) = fun z ↦ (-1 : ℝ) * Real.log |ψ z| from
        funext fun _ ↦ by ring, deriv_const_mul_field]
      ring
  have hneg2 : deriv (deriv (fun y ↦ -Real.log |ψ y|)) x =
      -deriv (deriv (fun z ↦ Real.log |ψ z|)) x := by
    rw [hneg, show (fun y ↦ -deriv (fun z ↦ Real.log |ψ z|) y) =
      fun y ↦ (-1 : ℝ) * deriv (fun z ↦ Real.log |ψ z|) y from funext fun _ ↦ by ring,
      deriv_const_mul_field]
    ring
  rw [ODE.darbouxPotential_def, ODE.darbouxPotential_def, hev.deriv.deriv_eq, hneg2]
  ring

private lemma schrodingerOp_darbouxPotential_inv_eventuallyEq {V ψ : ℝ → ℝ} {E₀ x : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hψx : ψ x ≠ 0)
    (heig₀ : ODE.schrodingerOp V ψ =ᶠ[𝓝 x] fun y ↦ E₀ * ψ y) :
    ODE.schrodingerOp (ODE.darbouxPotential V ψ) (fun y ↦ (ψ y)⁻¹) =ᶠ[𝓝 x]
      fun y ↦ E₀ * (ψ y)⁻¹ := by
  filter_upwards [eventually_contDiffAt_of_nat hψ, hψ.continuousAt.eventually_ne hψx,
    heig₀.eventuallyEq_nhds] with y hy hyn heigy
  exact schrodingerOp_darbouxPotential_inv hy hyn heigy

/-- Factorization `B† B f x = H_D f x - E₀ f x` for `C^2` nonvanishing `ψ` with
`H ψ =ᶠ[𝓝 x] E₀ ψ`. -/
theorem reverseDarbouxAdjoint_comp_reverseDarbouxOp {V ψ f : ℝ → ℝ} {E₀ x : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hf : ContDiffAt ℝ 2 f x) (hψx : ψ x ≠ 0)
    (heig₀ : ODE.schrodingerOp V ψ =ᶠ[𝓝 x] fun y ↦ E₀ * ψ y) :
    reverseDarbouxAdjoint ψ (reverseDarbouxOp ψ f) x =
      ODE.schrodingerOp (ODE.darbouxPotential V ψ) f x - E₀ * f x := by
  have hOp : reverseDarbouxOp ψ f = logDarbouxLower (fun y ↦ (ψ y)⁻¹) f :=
    funext (reverseDarbouxOp_def ψ f)
  rw [reverseDarbouxAdjoint_def, hOp]
  exact logDarbouxRaise_comp_logDarbouxLower (hψ.inv hψx) hf (inv_ne_zero hψx)
    (schrodingerOp_darbouxPotential_inv_eventuallyEq hψ hψx heig₀)

/-- Partner factorization `B B† f x = H f x - E₀ f x` for `C^2` nonvanishing `ψ` with
`H ψ =ᶠ[𝓝 x] E₀ ψ`. -/
theorem reverseDarbouxOp_comp_reverseDarbouxAdjoint {V ψ f : ℝ → ℝ} {E₀ x : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hf : ContDiffAt ℝ 2 f x) (hψx : ψ x ≠ 0)
    (heig₀ : ODE.schrodingerOp V ψ =ᶠ[𝓝 x] fun y ↦ E₀ * ψ y) :
    reverseDarbouxOp ψ (reverseDarbouxAdjoint ψ f) x =
      ODE.schrodingerOp V f x - E₀ * f x := by
  have hAdj : reverseDarbouxAdjoint ψ f = logDarbouxRaise (fun y ↦ (ψ y)⁻¹) f :=
    funext (reverseDarbouxAdjoint_def ψ f)
  have hcomp := logDarbouxLower_comp_logDarbouxRaise
    (U := ODE.darbouxPotential V ψ) (φ₀ := fun y ↦ (ψ y)⁻¹) (φ := f)
    (hψ.inv hψx) hf (inv_ne_zero hψx)
    (schrodingerOp_darbouxPotential_inv_eventuallyEq hψ hψx heig₀)
  rw [ODE.schrodingerOp_congr (darbouxPotential_darbouxPotential_inv hψ hψx) EventuallyEq.rfl]
    at hcomp
  rw [reverseDarbouxOp_def, hAdj, hcomp]

/-- Intertwining property of `reverseDarbouxAdjoint`: if `ψ` is a `C^3` nonvanishing zero mode
of `H = ODE.schrodingerOp V` near `x` and `H f =ᶠ[𝓝 x] E f`, then
`H_D (B† f) x = E (B† f) x` where `H_D = ODE.schrodingerOp (ODE.darbouxPotential V ψ)`. -/
theorem schrodingerOp_darbouxPotential_reverseDarbouxAdjoint {V ψ f : ℝ → ℝ} {E x : ℝ}
    (hψ : ContDiffAt ℝ 3 ψ x) (hf : ContDiffAt ℝ 3 f x) (hψx : ψ x ≠ 0)
    (heig₀ : ODE.schrodingerOp V ψ =ᶠ[𝓝 x] fun _ ↦ 0)
    (heigf : ODE.schrodingerOp V f =ᶠ[𝓝 x] fun y ↦ E * f y) :
    ODE.schrodingerOp (ODE.darbouxPotential V ψ) (reverseDarbouxAdjoint ψ f) x =
      E * reverseDarbouxAdjoint ψ f x := by
  have hψ2 : ContDiffAt ℝ 2 ψ x := contDiffAt_of_le_nat hψ (by norm_num)
  have hf2 : ContDiffAt ℝ 2 f x := contDiffAt_of_le_nat hf (by norm_num)
  have hBf2 : ContDiffAt ℝ 2 (reverseDarbouxAdjoint ψ f) x :=
    contDiffAt_reverseDarbouxAdjoint hψ hf hψx
  have heig₀' : ODE.schrodingerOp V ψ =ᶠ[𝓝 x] fun y ↦ (0 : ℝ) * ψ y :=
    heig₀.mono fun y hy ↦ by change ODE.schrodingerOp V ψ y = 0 at hy; rw [hy]; ring
  have hcomp1 := reverseDarbouxAdjoint_comp_reverseDarbouxOp hψ2 hBf2 hψx heig₀'
  have hev_comp : reverseDarbouxOp ψ (reverseDarbouxAdjoint ψ f) =ᶠ[𝓝 x] fun y ↦ E * f y := by
    filter_upwards [eventually_contDiffAt_of_nat hψ2, eventually_contDiffAt_of_nat hf2,
      hψ2.continuousAt.eventually_ne hψx, heig₀'.eventuallyEq_nhds, heigf]
      with y hyψ hyf hyn heig0y heigfy
    have h := reverseDarbouxOp_comp_reverseDarbouxAdjoint hyψ hyf hyn heig0y
    rw [h, heigfy, zero_mul, sub_zero]
  have hcongr : reverseDarbouxAdjoint ψ (reverseDarbouxOp ψ (reverseDarbouxAdjoint ψ f)) x =
      reverseDarbouxAdjoint ψ (fun y ↦ E * f y) x :=
    (reverseDarbouxAdjoint_congr EventuallyEq.rfl hev_comp).eq_of_nhds
  rw [hcongr, reverseDarbouxAdjoint_smul] at hcomp1
  linarith

private lemma schrodingerOp_crumShiftedPotential_darbouxStepOperator {U : ℝ → ℝ}
    {φ : ℕ → ℝ → ℝ} {ε : ℕ → ℝ} {f : ℝ → ℝ} {E : ℝ} {p : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x)
    (hφ : ∀ j : Fin (p + 1), ContDiffAt ℝ (p + 3 : ℕ) (φ j.val) x)
    (heig : ∀ j : Fin (p + 1),
      ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 x] fun y ↦ ε j.val * φ j.val y)
    (hW : ∀ m ≤ p + 1, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0)
    (heigf : ODE.schrodingerOp (crumShiftedPotential U φ ε p) f =ᶠ[𝓝 x]
      fun y ↦ E * f y) :
    ODE.schrodingerOp (crumShiftedPotential U φ ε (p + 1))
        (darbouxStepOperator φ p f) x =
      (E - (ε (p + 1) - ε p)) * darbouxStepOperator φ p f x := by
  have hφ_p : ∀ j : Fin p, ContDiffAt ℝ (p + 3 : ℕ) (φ j.val) x := fun j ↦ hφ j.castSucc
  have hφp : ContDiffAt ℝ (p + 3 : ℕ) (φ p) x := hφ (Fin.last p)
  have hW_p : ∀ m ≤ p, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0 :=
    fun m hm ↦ hW m (Nat.le_succ_of_le hm)
  have hψ_cd : ContDiffAt ℝ 3 (darbouxEigenstate φ p p) x :=
    contDiffAt_darbouxEigenstate (n := p) (k := p) (r := 3) (by norm_num) hφ_p hφp hW_p
  have hψ_ne : darbouxEigenstate φ p p x ≠ 0 := by
    rw [darbouxEigenstate_eq_crumTransform (n := p) (k := p)
      (fun j ↦ contDiffAt_of_le_nat (hφ_p j) (by omega))
      (contDiffAt_of_le_nat hφp (by omega)) hW_p,
      ODE.crumTransform_def, snoc_crumPrefix']
    exact div_ne_zero (hW (p + 1) le_rfl) (hW p (Nat.le_succ p))
  have hAf_cd : ContDiffAt ℝ 2 (darbouxStepOperator φ p f) x := by
    rw [darbouxStepOperator_def]
    exact contDiffAt_logDarbouxLower hψ_cd hf hψ_ne
  have hcomp := darbouxStepOperator_comp_darbouxStepAdjoint hAf_cd hφ heig hW
  have hev_adj : darbouxStepAdjoint φ p (darbouxStepOperator φ p f) =ᶠ[𝓝 x]
      fun y ↦ E * f y := by
    have hφ_ev : ∀ᶠ y in 𝓝 x, ∀ j : Fin (p + 1), ContDiffAt ℝ (p + 3 : ℕ) (φ j.val) y :=
      Filter.eventually_all.mpr fun j ↦ eventually_contDiffAt_of_nat (hφ j)
    have heig_ev : ∀ᶠ y in 𝓝 x,
        ∀ j : Fin (p + 1), ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 y] fun z ↦ ε j.val * φ j.val z :=
      Filter.eventually_all.mpr fun j ↦ (heig j).eventuallyEq_nhds
    have hW_ev := eventually_crumPrefix_wronskian_ne_zero le_rfl
      (fun j ↦ contDiffAt_of_le_nat (hφ j) (Nat.le_succ _)) hW
    filter_upwards [eventually_contDiffAt_of_nat (contDiffAt_of_le_nat (m := 2) hf (by norm_num)),
      hφ_ev, heig_ev, hW_ev, heigf] with y hyf hyφ hyeig hyW hyef
    rw [darbouxStepAdjoint_comp_darbouxStepOperator hyf hyφ hyeig hyW, hyef]
  have hcongr : darbouxStepOperator φ p (darbouxStepAdjoint φ p (darbouxStepOperator φ p f)) x =
      darbouxStepOperator φ p (fun y ↦ E * f y) x := by
    rw [darbouxStepOperator_def]
    exact (logDarbouxLower_congr' EventuallyEq.rfl hev_adj).eq_of_nhds
  have hsmul : darbouxStepOperator φ p (fun y ↦ E * f y) x = E * darbouxStepOperator φ p f x := by
    rw [darbouxStepOperator_def, logDarbouxLower_smul']
  rw [hcongr, hsmul] at hcomp
  linarith

/-! ### 2. Smoothness and Eigenvalue Verification for Multi-Parameter Virtual States -/

private lemma contDiffAt_of_hasDerivAt' {r : ℕ} {f f' : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, HasDerivAt f (f' y) y) (hf' : ContDiffAt ℝ r f' x) :
    ContDiffAt ℝ (r + 1 : ℕ) f x := by
  rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun y ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (f' y),
    eventually_iff_exists_mem.mp (hf.mono fun y hy ↦ hy.hasFDerivAt), ?_⟩
  exact (contDiffAt_const (c := ContinuousLinearMap.id ℝ ℝ)).smulRight hf'

private lemma contDiffAt_virtualStateSingle {φ I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ}
    {r s : ℕ} {x : ℝ} (hr : 1 ≤ r)
    (hφ : ∀ j : Fin (s + 1), ContDiffAt ℝ (s + r : ℕ) (φ j.val) x)
    (hW : ∀ m ≤ s + 1, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0)
    (hI : ∀ᶠ y in 𝓝 x, HasDerivAt (I s) ((darbouxEigenstate φ s s y) ^ 2) y) :
    ContDiffAt ℝ r (virtualStateSingle φ I lam s) x := by
  have hφ_s : ∀ j : Fin s, ContDiffAt ℝ (s + r : ℕ) (φ j.val) x := fun j ↦ hφ j.castSucc
  have hφs : ContDiffAt ℝ (s + r : ℕ) (φ s) x := hφ (Fin.last s)
  have hW_s : ∀ m ≤ s, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0 :=
    fun m hm ↦ hW m (Nat.le_succ_of_le hm)
  have hψ_cd : ContDiffAt ℝ r (darbouxEigenstate φ s s) x :=
    contDiffAt_darbouxEigenstate hr hφ_s hφs hW_s
  have hψ_ne : darbouxEigenstate φ s s x ≠ 0 := by
    rw [darbouxEigenstate_eq_crumTransform
      (fun j ↦ contDiffAt_of_le_nat (hφ_s j) (by omega))
      (contDiffAt_of_le_nat hφs (by omega)) hW_s,
      ODE.crumTransform_def, snoc_crumPrefix']
    exact div_ne_zero (hW (s + 1) le_rfl) (hW s (Nat.le_succ s))
  have hI_cd : ContDiffAt ℝ r (I s) x :=
    contDiffAt_of_le_nat (contDiffAt_of_hasDerivAt' hI (hψ_cd.pow 2)) (Nat.le_succ r)
  rw [show virtualStateSingle φ I lam s =
    fun y ↦ (I s y + lam s) / darbouxEigenstate φ s s y from
    funext (virtualStateSingle_def φ I lam s)]
  exact (hI_cd.add contDiffAt_const).div hψ_cd hψ_ne

private lemma contDiffAt_forwardDarbouxFrom {φ : ℕ → ℝ → ℝ} :
    ∀ {q s r : ℕ} {f : ℝ → ℝ} {x : ℝ},
      1 ≤ r →
      (∀ j : Fin (s + q + 1), ContDiffAt ℝ (s + q + r + 1 : ℕ) (φ j.val) x) →
      ContDiffAt ℝ (q + r : ℕ) f x →
      (∀ m ≤ s + q + 1, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) →
      ContDiffAt ℝ r (forwardDarbouxFrom φ (s + 1) q f) x
  | 0, s, r, f, x, _, _, hf, _ => by
    rw [show forwardDarbouxFrom φ (s + 1) 0 f = f from
      funext fun y ↦ by rw [forwardDarbouxFrom_zero]]
    simpa using hf
  | q + 1, s, r, f, x, hr, hφ, hf, hW => by
    have hcd_q : ContDiffAt ℝ (r + 1 : ℕ) (forwardDarbouxFrom φ (s + 1) q f) x :=
      contDiffAt_forwardDarbouxFrom (q := q) (s := s) (r := r + 1) (by omega)
        (fun j ↦ contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
        (contDiffAt_of_le_nat hf (by omega))
        (fun m hm ↦ hW m (by omega))
    have hψ_cd : ContDiffAt ℝ (r + 1 : ℕ) (darbouxEigenstate φ (s + 1 + q) (s + 1 + q)) x :=
      contDiffAt_darbouxEigenstate (by omega)
        (fun j ↦ contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
        (contDiffAt_of_le_nat (hφ ⟨s + 1 + q, by omega⟩) (by omega))
        (fun m hm ↦ hW m (by omega))
    have hψ_ne : darbouxEigenstate φ (s + 1 + q) (s + 1 + q) x ≠ 0 := by
      rw [darbouxEigenstate_eq_crumTransform (n := s + 1 + q) (k := s + 1 + q)
        (fun j ↦ contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
        (contDiffAt_of_le_nat (hφ ⟨s + 1 + q, by omega⟩) (by omega))
        (fun m hm ↦ hW m (by omega)),
        ODE.crumTransform_def, snoc_crumPrefix']
      exact div_ne_zero (hW (s + 1 + q + 1) (by omega)) (hW (s + 1 + q) (by omega))
    rw [show forwardDarbouxFrom φ (s + 1) (q + 1) f =
      logDarbouxLower (darbouxEigenstate φ (s + 1 + q) (s + 1 + q))
        (forwardDarbouxFrom φ (s + 1) q f) from
      funext fun y ↦ by rw [forwardDarbouxFrom_succ]]
    exact contDiffAt_logDarbouxLower hψ_cd hcd_q hψ_ne

private lemma isoVirtualState_contDiffAt_aux :
    ∀ r s : ℕ, ∀ (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (x : ℝ),
      (∀ j : Fin (s + r + 1), ContDiffAt ℝ (2 * (s + r + 1) + 2 : ℕ) (φ j.val) x) →
      (∀ m ≤ s + r + 1, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) →
      (∀ q ≤ s + r, ∀ᶠ y in 𝓝 x, HasDerivAt (I q) ((darbouxEigenstate φ q q y) ^ 2) y) →
      (∀ s' r', s' + r' < s + r ∨ (s' + r' = s + r ∧ r' < r) →
        isoVirtualState φ I lam s' r' x ≠ 0) →
      ContDiffAt ℝ (s + 3 : ℕ) (isoVirtualState φ I lam s r) x := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih_r =>
    intro s φ I lam x hφ hW hI hΦ
    rcases r with _ | m
    · rw [show isoVirtualState φ I lam s 0 = virtualStateSingle φ I lam s from
        funext (isoVirtualState_zero φ I lam s)]
      exact contDiffAt_virtualStateSingle (by omega)
        (fun j ↦ contDiffAt_of_le_nat (hφ j) (by omega)) hW (hI s le_rfl)
    · let N : ℕ := s + m + 2
      have hcd0 : ContDiffAt ℝ (2 * N + 2 - s : ℕ) (virtualStateSingle φ I lam s) x :=
        contDiffAt_virtualStateSingle (by omega)
          (fun j ↦ contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
          (fun m' hm' ↦ hW m' (by omega)) (hI s (by omega))
      have hfwd : ContDiffAt ℝ (N + 2 : ℕ)
          (forwardDarbouxFrom φ (s + 1) (m + 1) (virtualStateSingle φ I lam s)) x :=
        contDiffAt_forwardDarbouxFrom (q := m + 1) (s := s) (r := N + 2) (by omega)
          (fun j ↦ contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
          (contDiffAt_of_le_nat hcd0 (by omega))
          (fun m' hm' ↦ hW m' (by omega))
      let step : (ℝ → ℝ) → ℕ → (ℝ → ℝ) :=
        fun g q ↦ reverseDarbouxAdjoint (isoVirtualState φ I lam (N - (q + 1)) q) g
      let g₀ : ℝ → ℝ := forwardDarbouxFrom φ (s + 1) (m + 1) (virtualStateSingle φ I lam s)
      have hfold : ∀ k ≤ m + 1,
          ContDiffAt ℝ (N + 2 - k : ℕ) (Fin.foldl k (fun a j ↦ step a j.val) g₀) x := by
        intro k
        induction k with
        | zero =>
          intro _
          rw [Fin.foldl_zero]
          exact contDiffAt_of_le_nat hfwd (by omega)
        | succ k ihk =>
          intro hk
          have hcd_k := ihk (by omega)
          obtain ⟨sk, hsk_add⟩ : ∃ sk : ℕ, sk + k + 1 = N := ⟨N - (k + 1), by omega⟩
          have hsk_eq : N - (k + 1) = sk := by omega
          have hψ_cd : ContDiffAt ℝ (sk + 3 : ℕ) (isoVirtualState φ I lam sk k) x :=
            ih_r k (by omega) sk φ I lam x
              (fun j ↦ contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
              (fun m' hm' ↦ hW m' (by omega))
              (fun q hq ↦ hI q (by omega))
              (fun s' r' hlt ↦ hΦ s' r'
                (Or.imp (fun h ↦ by omega) (fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩) hlt))
          have hψ_ne : isoVirtualState φ I lam sk k x ≠ 0 :=
            hΦ sk k (Or.inr ⟨by omega, by omega⟩)
          rw [fin_foldl_nat_succ]
          dsimp only [step]
          rw [hsk_eq]
          exact contDiffAt_reverseDarbouxAdjoint
            (contDiffAt_of_le_nat hψ_cd (by omega))
            (contDiffAt_of_le_nat hcd_k (by omega)) hψ_ne
      have hiso_eq : isoVirtualState φ I lam s (m + 1) =
          Fin.foldl (m + 1) (fun a j ↦ step a j.val) g₀ := funext fun y ↦ by
        rw [isoVirtualState_succ]
        exact congrFun (fin_foldl_congr (m + 1)
          (f := fun g j ↦ reverseDarbouxAdjoint
            (isoVirtualState φ I lam (s + m + 1 - j.val) j.val) g)
          (g := fun a j ↦ step a j.val)
          (fun a j ↦ by
            dsimp only [step]
            rw [show s + m + 1 - j.val = N - (j.val + 1) from by omega]) g₀) y
      rw [hiso_eq]
      exact contDiffAt_of_le_nat (hfold (m + 1) le_rfl) (by omega)

/-- Smoothness `ContDiffAt ℝ (s + 3) (isoVirtualState φ I lam s r) x` for multi-parameter
virtual eigenstates under nonvanishing Wronskians and lower-order virtual states. -/
theorem contDiffAt_isoVirtualState {φ I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ} {s r : ℕ} {x : ℝ}
    (hφ : ∀ j : Fin (s + r + 1), ContDiffAt ℝ (2 * (s + r + 1) + 2 : ℕ) (φ j.val) x)
    (hW : ∀ m ≤ s + r + 1, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0)
    (hI : ∀ q ≤ s + r, ∀ᶠ y in 𝓝 x, HasDerivAt (I q) ((darbouxEigenstate φ q q y) ^ 2) y)
    (hΦ : ∀ s' r', s' + r' < s + r ∨ (s' + r' = s + r ∧ r' < r) →
      isoVirtualState φ I lam s' r' x ≠ 0) :
    ContDiffAt ℝ (s + 3 : ℕ) (isoVirtualState φ I lam s r) x :=
  isoVirtualState_contDiffAt_aux r s φ I lam x hφ hW hI hΦ

private lemma isoVirtualState_eigen_aux :
    ∀ r s : ℕ, ∀ (U : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (I : ℕ → ℝ → ℝ)
      (lam : ℕ → ℝ) (x : ℝ),
      (∀ j : Fin (s + r + 1), ContDiffAt ℝ (2 * (s + r + 1) + 2 : ℕ) (φ j.val) x) →
      (∀ j : Fin (s + r + 1),
        ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 x] fun y ↦ ε j.val * φ j.val y) →
      (∀ m ≤ s + r + 1, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0) →
      (∀ q ≤ s + r, ∀ᶠ y in 𝓝 x, HasDerivAt (I q) ((darbouxEigenstate φ q q y) ^ 2) y) →
      (∀ s' r', s' + r' < s + r ∨ (s' + r' = s + r ∧ r' < r) →
        isoVirtualState φ I lam s' r' x ≠ 0) →
      ODE.schrodingerOp (isoIntermPotential U φ ε I lam (s + r + 1) r)
          (isoVirtualState φ I lam s r) x =
        (ε s - ε (s + 1)) * isoVirtualState φ I lam s r x := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih_r =>
    intro s U φ ε I lam x hφ heig hW hI hΦ
    have hΦ_ev : ∀ᶠ y in 𝓝 x,
        ∀ s' r', s' + r' < s + r ∨ (s' + r' = s + r ∧ r' < r) →
          isoVirtualState φ I lam s' r' y ≠ 0 := by
      let B : ℕ := s + r + 1
      have hpair : ∀ p : Fin B × Fin B,
          ∀ᶠ y in 𝓝 x, p.1.val + p.2.val < s + r ∨ (p.1.val + p.2.val = s + r ∧ p.2.val < r) →
            isoVirtualState φ I lam p.1.val p.2.val y ≠ 0 := by
        intro p
        by_cases hlt : p.1.val + p.2.val < s + r ∨ (p.1.val + p.2.val = s + r ∧ p.2.val < r)
        · have hcd := contDiffAt_isoVirtualState (φ := φ) (I := I) (lam := lam)
            (s := p.1.val) (r := p.2.val) (x := x)
            (fun j ↦ contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
            (fun m hm ↦ hW m (by omega))
            (fun q hq ↦ hI q (by omega))
            (fun s'' r'' h'' ↦ hΦ s'' r'' (by
              rcases hlt with hlt1 | ⟨hlt1, hlt2⟩ <;> rcases h'' with h''1 | ⟨h''1, h''2⟩
              · exact Or.inl (by omega)
              · exact Or.inl (by omega)
              · exact Or.inl (by omega)
              · exact Or.inr ⟨by omega, by omega⟩))
          exact (hcd.continuousAt.eventually_ne (hΦ p.1.val p.2.val hlt)).mono
            fun y hy _ ↦ hy
        · exact Eventually.of_forall fun _ hbad ↦ absurd hbad hlt
      filter_upwards [Filter.eventually_all.mpr hpair] with y hy s' r' hlt
      have hs'B : s' < B := by omega
      have hr'B : r' < B := by omega
      exact hy (⟨s', hs'B⟩, ⟨r', hr'B⟩) hlt
    rcases r with _ | m
    · rw [show isoVirtualState φ I lam s 0 = virtualStateSingle φ I lam s from
        funext (isoVirtualState_zero φ I lam s)]
      exact schrodingerOp_virtualStateSingle
        (fun j ↦ contDiffAt_of_le_nat (hφ j) (by omega)) heig hW (hI s le_rfl)
    · let N : ℕ := s + m + 2
      have hcd0 : ContDiffAt ℝ (2 * N + 2 - s : ℕ) (virtualStateSingle φ I lam s) x :=
        contDiffAt_virtualStateSingle (by omega)
          (fun j ↦ contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
          (fun m' hm' ↦ hW m' (by omega)) (hI s (by omega))
      have hfwd : ∀ q ≤ m + 1,
          ODE.schrodingerOp (crumShiftedPotential U φ ε (s + 1 + q))
            (forwardDarbouxFrom φ (s + 1) q (virtualStateSingle φ I lam s)) =ᶠ[𝓝 x]
            fun y ↦ (ε s - ε (s + 1 + q)) *
              forwardDarbouxFrom φ (s + 1) q (virtualStateSingle φ I lam s) y := by
        intro q
        induction q with
        | zero =>
          intro _
          rw [show forwardDarbouxFrom φ (s + 1) 0 (virtualStateSingle φ I lam s) =
            virtualStateSingle φ I lam s from funext fun y ↦ by rw [forwardDarbouxFrom_zero]]
          have hφ_ev : ∀ᶠ y in 𝓝 x, ∀ j : Fin (s + 1), ContDiffAt ℝ (s + 3 : ℕ) (φ j.val) y :=
            Filter.eventually_all.mpr fun j ↦
              eventually_contDiffAt_of_nat (contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
          have heig_ev : ∀ᶠ y in 𝓝 x,
              ∀ j : Fin (s + 1), ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 y]
                fun z ↦ ε j.val * φ j.val z :=
            Filter.eventually_all.mpr fun j ↦ (heig ⟨j.val, by omega⟩).eventuallyEq_nhds
          have hW_ev := eventually_crumPrefix_wronskian_ne_zero (k := s + 1) (n := N)
            (by omega) (fun j ↦ contDiffAt_of_le_nat (hφ j) (by omega))
            (fun m' hm' ↦ hW m' (by omega))
          filter_upwards [hφ_ev, heig_ev, hW_ev, (hI s (by omega)).eventually_nhds]
            with y hyφ hyeig hyW hyI
          simpa using schrodingerOp_virtualStateSingle hyφ hyeig hyW hyI
        | succ q ihq =>
          intro hq
          have heig_q := ihq (by omega)
          let p : ℕ := s + 1 + q
          have hφ_ev : ∀ᶠ y in 𝓝 x, ∀ j : Fin (p + 1), ContDiffAt ℝ (p + 3 : ℕ) (φ j.val) y :=
            Filter.eventually_all.mpr fun j ↦
              eventually_contDiffAt_of_nat
                (contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
          have heig_ev : ∀ᶠ y in 𝓝 x,
              ∀ j : Fin (p + 1), ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 y]
                fun z ↦ ε j.val * φ j.val z :=
            Filter.eventually_all.mpr fun j ↦ (heig ⟨j.val, by omega⟩).eventuallyEq_nhds
          have hW_ev := eventually_crumPrefix_wronskian_ne_zero (k := p + 1) (n := N)
            (by omega) (fun j ↦ contDiffAt_of_le_nat (hφ j) (by omega))
            (fun m' hm' ↦ hW m' (by omega))
          have hf3 : ContDiffAt ℝ 3
              (forwardDarbouxFrom φ (s + 1) q (virtualStateSingle φ I lam s)) x :=
            contDiffAt_forwardDarbouxFrom (q := q) (s := s) (r := 3) (by omega)
              (fun j ↦ contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
              (contDiffAt_of_le_nat hcd0 (by omega))
              (fun m' hm' ↦ hW m' (by omega))
          filter_upwards [eventually_contDiffAt_of_nat hf3, hφ_ev, heig_ev, hW_ev,
            heig_q.eventuallyEq_nhds] with y hyf hyφ hyeig hyW hyef
          have hstep := schrodingerOp_crumShiftedPotential_darbouxStepOperator
            hyf hyφ hyeig hyW hyef
          have hp1 : p + 1 = s + 1 + (q + 1) := by omega
          rw [show forwardDarbouxFrom φ (s + 1) (q + 1) (virtualStateSingle φ I lam s) =
            darbouxStepOperator φ p
              (forwardDarbouxFrom φ (s + 1) q (virtualStateSingle φ I lam s)) from
            funext fun z ↦ by rw [forwardDarbouxFrom_succ, darbouxStepOperator_def]]
          rw [← hp1, hstep]
          congr 1
          rw [hp1]
          ring
      let step : (ℝ → ℝ) → ℕ → (ℝ → ℝ) :=
        fun g q ↦ reverseDarbouxAdjoint (isoVirtualState φ I lam (N - (q + 1)) q) g
      let g₀ : ℝ → ℝ := forwardDarbouxFrom φ (s + 1) (m + 1) (virtualStateSingle φ I lam s)
      have hfwd_cd : ContDiffAt ℝ (N + 2 : ℕ) g₀ x :=
        contDiffAt_forwardDarbouxFrom (q := m + 1) (s := s) (r := N + 2) (by omega)
          (fun j ↦ contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
          (contDiffAt_of_le_nat hcd0 (by omega))
          (fun m' hm' ↦ hW m' (by omega))
      have hfold_cd : ∀ k ≤ m + 1,
          ContDiffAt ℝ (N + 2 - k : ℕ) (Fin.foldl k (fun a j ↦ step a j.val) g₀) x := by
        intro k
        induction k with
        | zero =>
          intro _; rw [Fin.foldl_zero]; exact hfwd_cd
        | succ k ihk =>
          intro hk
          obtain ⟨sk, hsk_add⟩ : ∃ sk : ℕ, sk + k + 1 = N := ⟨N - (k + 1), by omega⟩
          have hsk_eq : N - (k + 1) = sk := by omega
          have hψ_cd : ContDiffAt ℝ (sk + 3 : ℕ) (isoVirtualState φ I lam sk k) x :=
            contDiffAt_isoVirtualState (φ := φ) (I := I) (lam := lam)
              (s := sk) (r := k) (x := x)
              (fun j ↦ contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
              (fun m' hm' ↦ hW m' (by omega))
              (fun q hq ↦ hI q (by omega))
              (fun s' r' hlt ↦ hΦ s' r'
                (Or.imp (fun h ↦ by omega) (fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩) hlt))
          rw [fin_foldl_nat_succ]
          dsimp only [step]
          rw [hsk_eq]
          exact contDiffAt_reverseDarbouxAdjoint
            (contDiffAt_of_le_nat hψ_cd (by omega))
            (contDiffAt_of_le_nat (ihk (by omega)) (by omega))
            (hΦ sk k (Or.inr ⟨by omega, by omega⟩))
      have hfold_eig : ∀ k ≤ m + 1,
          ODE.schrodingerOp (isoIntermPotential U φ ε I lam N k)
            (Fin.foldl k (fun a j ↦ step a j.val) g₀) =ᶠ[𝓝 x]
            fun y ↦ (ε s - ε (N - k)) * Fin.foldl k (fun a j ↦ step a j.val) g₀ y := by
        intro k
        induction k with
        | zero =>
          intro _
          rw [Fin.foldl_zero, isoIntermPotential_zero]
          have hN_add : N = s + 1 + (m + 1) := by omega
          change ODE.schrodingerOp (crumShiftedPotential U φ ε N) g₀ =ᶠ[𝓝 x]
            fun y ↦ (ε s - ε (N - 0)) * g₀ y
          rw [Nat.sub_zero, hN_add]
          exact hfwd (m + 1) le_rfl
        | succ k ihk =>
          intro hk
          have heig_k := ihk (by omega)
          obtain ⟨sk, hsk_add⟩ : ∃ sk : ℕ, sk + k + 1 = N := ⟨N - (k + 1), by omega⟩
          have hsk_eq : N - (k + 1) = sk := by omega
          have hψ_cd : ContDiffAt ℝ 3 (isoVirtualState φ I lam sk k) x := by
            have h := contDiffAt_isoVirtualState (φ := φ) (I := I) (lam := lam)
              (s := sk) (r := k) (x := x)
              (fun j ↦ contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
              (fun m' hm' ↦ hW m' (by omega))
              (fun q hq ↦ hI q (by omega))
              (fun s' r' hlt ↦ hΦ s' r'
                (Or.imp (fun h ↦ by omega) (fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩) hlt))
            exact contDiffAt_of_le_nat (m := 3) h (by omega)
          have hψ_ne : isoVirtualState φ I lam sk k x ≠ 0 :=
            hΦ sk k (Or.inr ⟨by omega, by omega⟩)
          have hψ_ev : ODE.schrodingerOp (isoIntermPotential U φ ε I lam N k)
              (isoVirtualState φ I lam sk k) =ᶠ[𝓝 x]
              fun y ↦ (ε sk - ε (N - k)) * isoVirtualState φ I lam sk k y := by
            have hφ_ev : ∀ᶠ y in 𝓝 x, ∀ j : Fin (sk + k + 1),
                ContDiffAt ℝ (2 * (sk + k + 1) + 2 : ℕ) (φ j.val) y :=
              Filter.eventually_all.mpr fun j ↦
                eventually_contDiffAt_of_nat
                  (contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
            have heig_ev : ∀ᶠ y in 𝓝 x,
                ∀ j : Fin (sk + k + 1), ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 y]
                  fun z ↦ ε j.val * φ j.val z :=
              Filter.eventually_all.mpr fun j ↦
                (heig ⟨j.val, by omega⟩).eventuallyEq_nhds
            have hW_ev := eventually_crumPrefix_wronskian_ne_zero (k := sk + k + 1) (n := N)
              (by omega) (fun j ↦ contDiffAt_of_le_nat (hφ j) (by omega))
              (fun m' hm' ↦ hW m' (by omega))
            filter_upwards [hφ_ev, heig_ev, hW_ev,
              eventually_all_nat_le (s + (m + 1)) (fun q hq ↦ (hI q hq).eventually_nhds),
              hΦ_ev] with y hyφ hyeig hyW hyI hyΦ
            have hres := ih_r k (by omega) sk U φ ε I lam y
              hyφ hyeig hyW
              (fun q hq ↦ hyI q (by omega))
              (fun s' r' hlt ↦ hyΦ s' r'
                (Or.imp (fun h ↦ by omega) (fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩) hlt))
            have hsk1 : sk + 1 = N - k := by omega
            rw [hsk_add, hsk1] at hres
            exact hres
          have hgk_cd3 : ContDiffAt ℝ 3 (Fin.foldl k (fun a j ↦ step a j.val) g₀) x :=
            contDiffAt_of_le_nat (m := 3) (hfold_cd k (by omega)) (by omega)
          filter_upwards [eventually_contDiffAt_of_nat hψ_cd,
            eventually_contDiffAt_of_nat hgk_cd3, hψ_cd.continuousAt.eventually_ne hψ_ne,
            hψ_ev.eventuallyEq_nhds, heig_k.eventuallyEq_nhds]
            with y hyψ hyg hyne hyψ_eig hygk_eig
          let V : ℝ → ℝ := fun z ↦
            isoIntermPotential U φ ε I lam N k z + (ε (N - k) - ε sk)
          have hV_ψ : ODE.schrodingerOp V (isoVirtualState φ I lam sk k) =ᶠ[𝓝 y]
              fun _ ↦ 0 := by
            filter_upwards [hyψ_eig] with z hz
            rw [schrodingerOp_add_const, hz]
            ring
          have hV_g : ODE.schrodingerOp V (Fin.foldl k (fun a j ↦ step a j.val) g₀) =ᶠ[𝓝 y]
              fun z ↦ (ε s - ε sk) *
                Fin.foldl k (fun a j ↦ step a j.val) g₀ z := by
            filter_upwards [hygk_eig] with z hz
            rw [schrodingerOp_add_const, hz]
            ring
          have hstep := schrodingerOp_darbouxPotential_reverseDarbouxAdjoint
            hyψ hyg hyne hV_ψ hV_g
          rw [fin_foldl_nat_succ, isoIntermPotential_succ]
          dsimp only [step]
          rw [hsk_eq]
          exact hstep
      have hiso_eq : isoVirtualState φ I lam s (m + 1) =
          Fin.foldl (m + 1) (fun a j ↦ step a j.val) g₀ := funext fun y ↦ by
        rw [isoVirtualState_succ]
        exact congrFun (fin_foldl_congr (m + 1)
          (f := fun g j ↦ reverseDarbouxAdjoint
            (isoVirtualState φ I lam (s + m + 1 - j.val) j.val) g)
          (g := fun a j ↦ step a j.val)
          (fun a j ↦ by
            dsimp only [step]
            rw [show s + m + 1 - j.val = N - (j.val + 1) from by omega]) g₀) y
      have heig_fin := (hfold_eig (m + 1) le_rfl).eq_of_nhds
      rw [hiso_eq]
      have hN_fin : N - (m + 1) = s + 1 := by omega
      rw [hN_fin] at heig_fin
      exact heig_fin

/-- Shifted Schrödinger eigenvalue equation for multi-parameter virtual states:
`H_{s+r+1, r} Φ_s(x; λ_s, …, λ_{s+r}) = (ε_s - ε_{s+1}) Φ_s(x; λ_s, …, λ_{s+r})`. -/
theorem schrodingerOp_isoVirtualState {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
    {ε : ℕ → ℝ} {I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ} {s r : ℕ} {x : ℝ}
    (hφ : ∀ j : Fin (s + r + 1), ContDiffAt ℝ (2 * (s + r + 1) + 2 : ℕ) (φ j.val) x)
    (heig : ∀ j : Fin (s + r + 1),
      ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 x] fun y ↦ ε j.val * φ j.val y)
    (hW : ∀ m ≤ s + r + 1, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0)
    (hI : ∀ q ≤ s + r, ∀ᶠ y in 𝓝 x, HasDerivAt (I q) ((darbouxEigenstate φ q q y) ^ 2) y)
    (hΦ : ∀ s' r', s' + r' < s + r ∨ (s' + r' = s + r ∧ r' < r) →
      isoVirtualState φ I lam s' r' x ≠ 0) :
    ODE.schrodingerOp (isoIntermPotential U φ ε I lam (s + r + 1) r)
        (isoVirtualState φ I lam s r) x =
      (ε s - ε (s + 1)) * isoVirtualState φ I lam s r x :=
  isoVirtualState_eigen_aux r s U φ ε I lam x hφ heig hW hI hΦ

/-! ### 3. Multi-Parameter Isospectral Hamiltonians and Eigenstates -/

/-- Smoothness `ContDiffAt ℝ (n + 2 - m) (isoIntermEigenstate φ I lam n m k) x` along the
backward-inductive chain `0 ≤ m ≤ n`. -/
theorem contDiffAt_isoIntermEigenstate {φ I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ}
    {n m k : ℕ} {x : ℝ} (hmn : m ≤ n)
    (hφ : ∀ j : Fin n, ContDiffAt ℝ (2 * n + 2 : ℕ) (φ j.val) x)
    (hφk : ContDiffAt ℝ (2 * n + 2 : ℕ) (φ k) x)
    (hW : ∀ m' ≤ n, ODE.analyticWronskian (crumPrefix φ m') x ≠ 0)
    (hI : ∀ s : Fin n, ∀ᶠ y in 𝓝 x,
      HasDerivAt (I s.val) ((darbouxEigenstate φ s.val s.val y) ^ 2) y)
    (hΦ : ∀ s r, s + r < n → isoVirtualState φ I lam s r x ≠ 0) :
    ContDiffAt ℝ (n + 2 - m : ℕ) (isoIntermEigenstate φ I lam n m k) x := by
  induction m with
  | zero =>
    rw [show isoIntermEigenstate φ I lam n 0 k = darbouxEigenstate φ n k from
      funext fun y ↦ by rw [isoIntermEigenstate_zero]]
    exact contDiffAt_darbouxEigenstate (by omega)
      (fun j ↦ contDiffAt_of_le_nat (hφ j) (by omega))
      (contDiffAt_of_le_nat hφk (by omega)) hW
  | succ m ihm =>
    have hcd_m := ihm (by omega)
    obtain ⟨s, hs_add⟩ : ∃ s : ℕ, s + m + 1 = n := ⟨n - (m + 1), by omega⟩
    have hs_eq : n - (m + 1) = s := by omega
    have hψ_cd : ContDiffAt ℝ (s + 3 : ℕ) (isoVirtualState φ I lam s m) x :=
      contDiffAt_isoVirtualState (φ := φ) (I := I) (lam := lam)
        (s := s) (r := m) (x := x)
        (fun j ↦ contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
        (fun m' hm' ↦ hW m' (by omega))
        (fun q hq ↦ hI ⟨q, by omega⟩)
        (fun s' r' hlt ↦ hΦ s' r' (by omega))
    have hψ_ne : isoVirtualState φ I lam s m x ≠ 0 := hΦ s m (by omega)
    by_cases hk : k = s
    · rw [show isoIntermEigenstate φ I lam n (m + 1) k =
        fun y ↦ (isoVirtualState φ I lam s m y)⁻¹ from funext fun y ↦ by
          rw [isoIntermEigenstate_succ, hs_eq]
          split_ifs; rfl]
      exact contDiffAt_of_le_nat (hψ_cd.inv hψ_ne) (by omega)
    · rw [show isoIntermEigenstate φ I lam n (m + 1) k =
        reverseDarbouxAdjoint (isoVirtualState φ I lam s m) (isoIntermEigenstate φ I lam n m k) from
        funext fun y ↦ by
          rw [isoIntermEigenstate_succ, hs_eq]
          split_ifs; rfl]
      have hcd_m' : ContDiffAt ℝ ((n + 2 - (m + 1)) + 1 : ℕ)
          (isoIntermEigenstate φ I lam n m k) x :=
        contDiffAt_of_le_nat hcd_m (by omega)
      exact contDiffAt_reverseDarbouxAdjoint
        (contDiffAt_of_le_nat hψ_cd (by omega)) hcd_m' hψ_ne

private lemma schrodingerOp_isoIntermPotential_eigen_eventuallyEq {U : ℝ → ℝ}
    {φ : ℕ → ℝ → ℝ} {ε : ℕ → ℝ} {I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ} {n m k : ℕ} {x : ℝ}
    (hmn : m ≤ n)
    (hφ : ∀ j : Fin n, ContDiffAt ℝ (2 * n + 2 : ℕ) (φ j.val) x)
    (hφk : ContDiffAt ℝ (2 * n + 2 : ℕ) (φ k) x)
    (heig : ∀ j : Fin n,
      ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 x] fun y ↦ ε j.val * φ j.val y)
    (heigk : ODE.schrodingerOp U (φ k) =ᶠ[𝓝 x] fun y ↦ ε k * φ k y)
    (hW : ∀ m' ≤ n, ODE.analyticWronskian (crumPrefix φ m') x ≠ 0)
    (hI : ∀ s : Fin n, ∀ᶠ y in 𝓝 x,
      HasDerivAt (I s.val) ((darbouxEigenstate φ s.val s.val y) ^ 2) y)
    (hΦ : ∀ s r, s + r < n → isoVirtualState φ I lam s r x ≠ 0) :
    ODE.schrodingerOp (isoIntermPotential U φ ε I lam n m)
        (isoIntermEigenstate φ I lam n m k) =ᶠ[𝓝 x]
      fun y ↦ (ε k - ε (n - m)) * isoIntermEigenstate φ I lam n m k y := by
  have hΦ_ev : ∀ᶠ y in 𝓝 x, ∀ s r, s + r < n → isoVirtualState φ I lam s r y ≠ 0 := by
    have hpair : ∀ p : Fin n × Fin n,
        ∀ᶠ y in 𝓝 x, p.1.val + p.2.val < n → isoVirtualState φ I lam p.1.val p.2.val y ≠ 0 := by
      intro p
      by_cases hlt : p.1.val + p.2.val < n
      · have hcd := contDiffAt_isoVirtualState (φ := φ) (I := I) (lam := lam)
          (s := p.1.val) (r := p.2.val) (x := x)
          (fun j ↦ contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
          (fun m' hm' ↦ hW m' (by omega))
          (fun q hq ↦ hI ⟨q, by omega⟩)
          (fun s' r' h'' ↦ hΦ s' r' (by omega))
        exact (hcd.continuousAt.eventually_ne (hΦ p.1.val p.2.val hlt)).mono
          fun y hy _ ↦ hy
      · exact Eventually.of_forall fun _ hbad ↦ absurd hbad hlt
    filter_upwards [Filter.eventually_all.mpr hpair] with y hy s r hlt
    have hsd : s < n := by omega
    have hrd : r < n := by omega
    exact hy (⟨s, hsd⟩, ⟨r, hrd⟩) hlt
  induction m with
  | zero =>
    have hφ_ev : ∀ᶠ y in 𝓝 x, ∀ j : Fin n, ContDiffAt ℝ (n + 2 : ℕ) (φ j.val) y :=
      Filter.eventually_all.mpr fun j ↦
        eventually_contDiffAt_of_nat (contDiffAt_of_le_nat (hφ j) (by omega))
    have heig_ev : ∀ᶠ y in 𝓝 x,
        ∀ j : Fin n, ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 y] fun z ↦ ε j.val * φ j.val z :=
      Filter.eventually_all.mpr fun j ↦ (heig j).eventuallyEq_nhds
    have hW_ev := eventually_crumPrefix_wronskian_ne_zero le_rfl
      (fun j ↦ contDiffAt_of_le_nat (m := n + 1) (hφ j) (by omega)) hW
    filter_upwards [hφ_ev,
      eventually_contDiffAt_of_nat (contDiffAt_of_le_nat (m := n + 2) hφk (by omega)),
      heig_ev, heigk.eventuallyEq_nhds, hW_ev] with y hyφ hyφk hyeig hyeigk hyW
    rw [isoIntermPotential_zero, isoIntermEigenstate_zero, Nat.sub_zero]
    exact schrodingerOp_crumShiftedPotential_eigen hyφ hyφk hyeig hyeigk hyW
  | succ m ihm =>
    have hmn1 : m + 1 ≤ n := hmn
    have hev_m := ihm (by omega)
    obtain ⟨s, hs_add⟩ : ∃ s : ℕ, s + m + 1 = n := ⟨n - (m + 1), by omega⟩
    have hs_eq : n - (m + 1) = s := by omega
    have hψ_cd : ContDiffAt ℝ 3 (isoVirtualState φ I lam s m) x := by
      have h := contDiffAt_isoVirtualState (φ := φ) (I := I) (lam := lam)
        (s := s) (r := m) (x := x)
        (fun j ↦ contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
        (fun m' hm' ↦ hW m' (by omega))
        (fun q hq ↦ hI ⟨q, by omega⟩)
        (fun s' r' hlt ↦ hΦ s' r' (by omega))
      exact contDiffAt_of_le_nat (m := 3) h (by omega)
    have hψ_ne : isoVirtualState φ I lam s m x ≠ 0 := hΦ s m (by omega)
    have hψ_eig : ODE.schrodingerOp (isoIntermPotential U φ ε I lam n m)
        (isoVirtualState φ I lam s m) =ᶠ[𝓝 x]
        fun y ↦ (ε s - ε (n - m)) * isoVirtualState φ I lam s m y := by
      have hφ_ev : ∀ᶠ y in 𝓝 x, ∀ j : Fin (s + m + 1),
          ContDiffAt ℝ (2 * (s + m + 1) + 2 : ℕ) (φ j.val) y :=
        Filter.eventually_all.mpr fun j ↦
          eventually_contDiffAt_of_nat (contDiffAt_of_le_nat (hφ ⟨j.val, by omega⟩) (by omega))
      have heig_ev : ∀ᶠ y in 𝓝 x,
          ∀ j : Fin (s + m + 1), ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 y]
            fun z ↦ ε j.val * φ j.val z :=
        Filter.eventually_all.mpr fun j ↦ (heig ⟨j.val, by omega⟩).eventuallyEq_nhds
      have hW_ev : ∀ᶠ y in 𝓝 x, ∀ m' ≤ s + m + 1, ODE.analyticWronskian (crumPrefix φ m') y ≠ 0 :=
        eventually_crumPrefix_wronskian_ne_zero (k := s + m + 1) (n := n) (by omega)
          (fun j ↦ contDiffAt_of_le_nat (m := n + 1) (hφ j) (by omega))
          (fun m' hm' ↦ hW m' (by omega))
      have hI_ev : ∀ᶠ y in 𝓝 x, ∀ q ≤ s + m,
          ∀ᶠ z in 𝓝 y, HasDerivAt (I q) ((darbouxEigenstate φ q q z) ^ 2) z := by
        have hfin : ∀ q : Fin (s + m + 1),
            ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y,
              HasDerivAt (I q.val) ((darbouxEigenstate φ q.val q.val z) ^ 2) z :=
          fun q ↦ (hI ⟨q.val, by omega⟩).eventually_nhds
        filter_upwards [Filter.eventually_all.mpr hfin] with y hy q hq
        exact hy ⟨q, Nat.lt_succ_of_le hq⟩
      filter_upwards [hφ_ev, heig_ev, hW_ev, hI_ev, hΦ_ev] with y hyφ hyeig hyW hyI hyΦ
      have hres := schrodingerOp_isoVirtualState (U := U) (φ := φ) (ε := ε) (I := I) (lam := lam)
        (s := s) (r := m) (x := y) hyφ hyeig hyW hyI (fun s' r' hlt ↦ hyΦ s' r' (by omega))
      have hs1 : s + 1 = n - m := by omega
      rw [hs_add, hs1] at hres
      exact hres
    by_cases hk : k = s
    · rw [show isoIntermEigenstate φ I lam n (m + 1) k =
        fun y ↦ (isoVirtualState φ I lam s m y)⁻¹ from funext fun y ↦ by
          rw [isoIntermEigenstate_succ, hs_eq]
          split_ifs; rfl]
      filter_upwards
        [eventually_contDiffAt_of_nat (contDiffAt_of_le_nat (m := 2) hψ_cd (by norm_num)),
          hψ_cd.continuousAt.eventually_ne hψ_ne, hψ_eig.eventuallyEq_nhds]
        with y hyψ hyne hyψ_eig
      let V : ℝ → ℝ := fun z ↦
        isoIntermPotential U φ ε I lam n m z + (ε (n - m) - ε s)
      have hV_ψ : ODE.schrodingerOp V (isoVirtualState φ I lam s m) =ᶠ[𝓝 y]
          fun z ↦ (0 : ℝ) * isoVirtualState φ I lam s m z := by
        filter_upwards [hyψ_eig] with z hz
        rw [schrodingerOp_add_const, hz]
        ring
      have hinv := schrodingerOp_darbouxPotential_inv (V := V) (E₀ := 0) hyψ hyne hV_ψ
      rw [isoIntermPotential_succ, hs_eq, hk, sub_self, zero_mul]
      change ODE.schrodingerOp (ODE.darbouxPotential V (isoVirtualState φ I lam s m))
        (fun y ↦ (isoVirtualState φ I lam s m y)⁻¹) y = 0
      rw [hinv, zero_mul]
    · rw [show isoIntermEigenstate φ I lam n (m + 1) k =
        reverseDarbouxAdjoint (isoVirtualState φ I lam s m) (isoIntermEigenstate φ I lam n m k) from
        funext fun y ↦ by
          rw [isoIntermEigenstate_succ, hs_eq]
          split_ifs; rfl]
      have hm_cd : ContDiffAt ℝ 3 (isoIntermEigenstate φ I lam n m k) x := by
        have h := contDiffAt_isoIntermEigenstate (n := n) (m := m) (k := k)
          (by omega) hφ hφk hW hI hΦ
        exact contDiffAt_of_le_nat (m := 3) h (by omega)
      filter_upwards [eventually_contDiffAt_of_nat hψ_cd, eventually_contDiffAt_of_nat hm_cd,
        hψ_cd.continuousAt.eventually_ne hψ_ne, hψ_eig.eventuallyEq_nhds,
        hev_m.eventuallyEq_nhds] with y hyψ hym hyne hyψ_eig hym_eig
      let V : ℝ → ℝ := fun z ↦
        isoIntermPotential U φ ε I lam n m z + (ε (n - m) - ε s)
      have hV_ψ : ODE.schrodingerOp V (isoVirtualState φ I lam s m) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [hyψ_eig] with z hz
        rw [schrodingerOp_add_const, hz]
        ring
      have hV_m : ODE.schrodingerOp V (isoIntermEigenstate φ I lam n m k) =ᶠ[𝓝 y]
          fun z ↦ (ε k - ε s) * isoIntermEigenstate φ I lam n m k z := by
        filter_upwards [hym_eig] with z hz
        rw [schrodingerOp_add_const, hz]
        ring
      have hstep := schrodingerOp_darbouxPotential_reverseDarbouxAdjoint
        hyψ hym hyne hV_ψ hV_m
      rw [isoIntermPotential_succ, hs_eq]
      exact hstep

/-- Intermediate isospectral Schrödinger eigenvalue equation along `0 ≤ m ≤ n`:
`H_{n, m} \hat{\phi}_k^{(n, m)}(x) = (\epsilon_k - \epsilon_{n - m}) \hat{\phi}_k^{(n, m)}(x)`. -/
theorem schrodingerOp_isoIntermPotential_eigen {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
    {ε : ℕ → ℝ} {I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ} {n m k : ℕ} {x : ℝ} (hmn : m ≤ n)
    (hφ : ∀ j : Fin n, ContDiffAt ℝ (2 * n + 2 : ℕ) (φ j.val) x)
    (hφk : ContDiffAt ℝ (2 * n + 2 : ℕ) (φ k) x)
    (heig : ∀ j : Fin n,
      ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 x] fun y ↦ ε j.val * φ j.val y)
    (heigk : ODE.schrodingerOp U (φ k) =ᶠ[𝓝 x] fun y ↦ ε k * φ k y)
    (hW : ∀ m' ≤ n, ODE.analyticWronskian (crumPrefix φ m') x ≠ 0)
    (hI : ∀ s : Fin n, ∀ᶠ y in 𝓝 x,
      HasDerivAt (I s.val) ((darbouxEigenstate φ s.val s.val y) ^ 2) y)
    (hΦ : ∀ s r, s + r < n → isoVirtualState φ I lam s r x ≠ 0) :
    ODE.schrodingerOp (isoIntermPotential U φ ε I lam n m)
        (isoIntermEigenstate φ I lam n m k) x =
      (ε k - ε (n - m)) * isoIntermEigenstate φ I lam n m k x :=
  (schrodingerOp_isoIntermPotential_eigen_eventuallyEq
    hmn hφ hφk heig heigk hW hI hΦ).eq_of_nhds

/-- Complete eigenvalue theorem for the `n`-parameter isospectral Schrödinger Hamiltonian
`\hat{H}^{(0)} = ODE.schrodingerOp (isoPotential U φ ε I lam n)`:
`\hat{H}^{(0)} \hat{\phi}_k^{(0)}(x) = (\epsilon_k - \epsilon_0) \hat{\phi}_k^{(0)}(x)`
for all `n, k : ℕ` (both reinstated `k < n` and intertwined `k ≥ n` eigenstates). -/
theorem schrodingerOp_isoPotential_eigen {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
    {ε : ℕ → ℝ} {I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ} {n k : ℕ} {x : ℝ}
    (hφ : ∀ j : Fin n, ContDiffAt ℝ (2 * n + 2 : ℕ) (φ j.val) x)
    (hφk : ContDiffAt ℝ (2 * n + 2 : ℕ) (φ k) x)
    (heig : ∀ j : Fin n,
      ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 x] fun y ↦ ε j.val * φ j.val y)
    (heigk : ODE.schrodingerOp U (φ k) =ᶠ[𝓝 x] fun y ↦ ε k * φ k y)
    (hW : ∀ m ≤ n, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0)
    (hI : ∀ s : Fin n, ∀ᶠ y in 𝓝 x,
      HasDerivAt (I s.val) ((darbouxEigenstate φ s.val s.val y) ^ 2) y)
    (hΦ : ∀ s r, s + r < n → isoVirtualState φ I lam s r x ≠ 0) :
    ODE.schrodingerOp (isoPotential U φ ε I lam n) (isoEigenstate φ I lam n k) x =
      (ε k - ε 0) * isoEigenstate φ I lam n k x := by
  simpa [isoPotential_def, isoEigenstate_def] using
    schrodingerOp_isoIntermPotential_eigen le_rfl hφ hφk heig heigk hW hI hΦ

private lemma isoIntermEigenstate_succ_eq {φ I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ}
    {n m k : ℕ} (hk : k = n - (m + 1)) (x : ℝ) :
    isoIntermEigenstate φ I lam n (m + 1) k x =
      (isoVirtualState φ I lam (n - (m + 1)) m x)⁻¹ := by
  rw [isoIntermEigenstate_succ, hk]
  split_ifs with h
  · rfl
  · exact absurd rfl h

private lemma isoIntermEigenstate_succ_ne {φ I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ}
    {n m k : ℕ} (hk : k ≠ n - (m + 1)) (x : ℝ) :
    isoIntermEigenstate φ I lam n (m + 1) k x =
      reverseDarbouxAdjoint (isoVirtualState φ I lam (n - (m + 1)) m)
        (isoIntermEigenstate φ I lam n m k) x := by
  rw [isoIntermEigenstate_succ]
  split_ifs with h
  · exact absurd h hk
  · rfl

/-- One-parameter (`n = 1`) isospectral Hamiltonian eigenstates (`\ref{1-para}`):
reinstated ground state `\hat{\phi}_0^{(0)} = \Phi_0(\lambda_0)^{-1}` with eigenvalue `0`
and excited states `\hat{\phi}_k^{(0)} = B_0^\dagger(\lambda_0) A^{(0)} \phi_k` (`k ≥ 1`)
with eigenvalue `\epsilon_k - \epsilon_0`. -/
theorem oneParamIso_eigen {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
    {ε : ℕ → ℝ} {I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ} {k : ℕ} {x : ℝ}
    (hφ₀ : ContDiffAt ℝ 4 (φ 0) x)
    (hφk : ContDiffAt ℝ 4 (φ k) x)
    (heig₀ : ODE.schrodingerOp U (φ 0) =ᶠ[𝓝 x] fun y ↦ ε 0 * φ 0 y)
    (heigk : ODE.schrodingerOp U (φ k) =ᶠ[𝓝 x] fun y ↦ ε k * φ k y)
    (hW₀ : φ 0 x ≠ 0)
    (hI₀ : ∀ᶠ y in 𝓝 x, HasDerivAt (I 0) ((darbouxEigenstate φ 0 0 y) ^ 2) y)
    (hΦ₀ : virtualStateSingle φ I lam 0 x ≠ 0) :
    isoEigenstate φ I lam 1 0 x = (virtualStateSingle φ I lam 0 x)⁻¹ ∧
    (1 ≤ k → isoEigenstate φ I lam 1 k x =
      reverseDarbouxAdjoint (virtualStateSingle φ I lam 0) (darbouxStepOperator φ 0 (φ k)) x) ∧
    ODE.schrodingerOp (isoPotential U φ ε I lam 1) (isoEigenstate φ I lam 1 k) x =
      (ε k - ε 0) * isoEigenstate φ I lam 1 k x := by
  have hW : ∀ m ≤ 1, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0 := by
    intro m hm
    rcases m with _ | _ | m
    · rw [ODE.analyticWronskian_zero]; exact one_ne_zero
    · rw [ODE.analyticWronskian_one, crumPrefix_apply]; exact hW₀
    · omega
  have hΦ : ∀ s r, s + r < 1 → isoVirtualState φ I lam s r x ≠ 0 := by
    intro s r hsr
    have hs : s = 0 := by omega
    have hr : r = 0 := by omega
    subst hs; subst hr
    rw [isoVirtualState_zero]; exact hΦ₀
  refine ⟨?_, ?_, ?_⟩
  · rw [isoEigenstate_apply, isoIntermEigenstate_succ_eq rfl, isoVirtualState_zero]
  · intro hk
    rw [isoEigenstate_apply, isoIntermEigenstate_succ_ne (by omega),
      show 1 - (0 + 1) = 0 from rfl,
      show isoVirtualState φ I lam 0 0 = virtualStateSingle φ I lam 0 from
        funext (isoVirtualState_zero φ I lam 0),
      show isoIntermEigenstate φ I lam 1 0 k = darbouxStepOperator φ 0 (φ k) from
        funext fun y ↦ by
          rw [isoIntermEigenstate_zero, show (1 : ℕ) = 0 + 1 from rfl,
            funext (darbouxEigenstate_succ φ 0 k), funext (darbouxEigenstate_zero φ k),
            darbouxStepOperator_def]]
  · exact schrodingerOp_isoPotential_eigen (n := 1)
      (fun j ↦ by have hj : j = 0 := Fin.eq_zero j; rw [hj]; exact hφ₀)
      hφk
      (fun j ↦ by have hj : j = 0 := Fin.eq_zero j; rw [hj]; exact heig₀)
      heigk hW
      (fun s ↦ by have hs : s = 0 := Fin.eq_zero s; rw [hs]; exact hI₀) hΦ

/-- Two-parameter (`n = 2`) isospectral Hamiltonian eigenstates (`\ref{2-para}`):
`\hat{\phi}_0^{(0)} = \Phi_0(\lambda_0, \lambda_1)^{-1}`,
`\hat{\phi}_1^{(0)} = B_0^\dagger(\lambda_0, \lambda_1) \Phi_1(\lambda_1)^{-1}`, and
`\hat{\phi}_k^{(0)} = B_0^\dagger(\lambda_0, \lambda_1) B_1^\dagger(\lambda_1)
  A^{(1)} A^{(0)} \phi_k` (`k ≥ 2`), all satisfying
`\hat{H}^{(0)} \hat{\phi}_k^{(0)} = (\epsilon_k - \epsilon_0) \hat{\phi}_k^{(0)}`. -/
theorem twoParamIso_eigen {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
    {ε : ℕ → ℝ} {I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ} {k : ℕ} {x : ℝ}
    (hφ : ∀ j : Fin 2, ContDiffAt ℝ 6 (φ j.val) x)
    (hφk : ContDiffAt ℝ 6 (φ k) x)
    (heig : ∀ j : Fin 2,
      ODE.schrodingerOp U (φ j.val) =ᶠ[𝓝 x] fun y ↦ ε j.val * φ j.val y)
    (heigk : ODE.schrodingerOp U (φ k) =ᶠ[𝓝 x] fun y ↦ ε k * φ k y)
    (hW : ∀ m ≤ 2, ODE.analyticWronskian (crumPrefix φ m) x ≠ 0)
    (hI : ∀ s : Fin 2, ∀ᶠ y in 𝓝 x,
      HasDerivAt (I s.val) ((darbouxEigenstate φ s.val s.val y) ^ 2) y)
    (hΦ₀ : virtualStateSingle φ I lam 0 x ≠ 0)
    (hΦ₁ : virtualStateSingle φ I lam 1 x ≠ 0)
    (hΦ₀₁ : isoVirtualState φ I lam 0 1 x ≠ 0) :
    isoEigenstate φ I lam 2 0 x = (isoVirtualState φ I lam 0 1 x)⁻¹ ∧
    isoEigenstate φ I lam 2 1 x =
      reverseDarbouxAdjoint (isoVirtualState φ I lam 0 1)
        (fun y ↦ (virtualStateSingle φ I lam 1 y)⁻¹) x ∧
    (2 ≤ k → isoEigenstate φ I lam 2 k x =
      reverseDarbouxAdjoint (isoVirtualState φ I lam 0 1)
        (reverseDarbouxAdjoint (virtualStateSingle φ I lam 1)
          (darbouxStepOperator φ 1 (darbouxStepOperator φ 0 (φ k)))) x) ∧
    ODE.schrodingerOp (isoPotential U φ ε I lam 2) (isoEigenstate φ I lam 2 k) x =
      (ε k - ε 0) * isoEigenstate φ I lam 2 k x := by
  have hΦ : ∀ s r, s + r < 2 → isoVirtualState φ I lam s r x ≠ 0 := by
    intro s r hsr
    match s, r with
    | 0, 0 => rw [isoVirtualState_zero]; exact hΦ₀
    | 0, 1 => exact hΦ₀₁
    | 1, 0 => rw [isoVirtualState_zero]; exact hΦ₁
    | _ + 2, _ => omega
    | _, _ + 2 => omega
    | 1, _ + 1 => omega
  have h1 : isoIntermEigenstate φ I lam 2 1 1 =
      fun y ↦ (virtualStateSingle φ I lam 1 y)⁻¹ := funext fun y ↦ by
    rw [isoIntermEigenstate_succ_eq rfl, isoVirtualState_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isoEigenstate_apply, isoIntermEigenstate_succ_eq rfl]
  · rw [isoEigenstate_apply, isoIntermEigenstate_succ_ne (by decide),
      show 2 - (1 + 1) = 0 from rfl, h1]
  · intro hk
    have hk1 : isoIntermEigenstate φ I lam 2 1 k =
        reverseDarbouxAdjoint (virtualStateSingle φ I lam 1)
          (darbouxStepOperator φ 1 (darbouxStepOperator φ 0 (φ k))) := funext fun y ↦ by
      rw [isoIntermEigenstate_succ_ne (by omega), show 2 - (0 + 1) = 1 from rfl,
        show isoVirtualState φ I lam 1 0 = virtualStateSingle φ I lam 1 from
          funext (isoVirtualState_zero φ I lam 1),
        isoIntermEigenstate_zero, show (2 : ℕ) = 1 + 1 from rfl,
        funext (darbouxEigenstate_succ φ 1 k), show (1 : ℕ) = 0 + 1 from rfl,
        funext (darbouxEigenstate_succ φ 0 k), funext (darbouxEigenstate_zero φ k),
        darbouxStepOperator_def, darbouxStepOperator_def]
    rw [isoEigenstate_apply, isoIntermEigenstate_succ_ne (by omega),
      show 2 - (1 + 1) = 0 from rfl, hk1]
  · exact schrodingerOp_isoPotential_eigen hφ hφk heig heigk hW hI hΦ

end Papers.arxiv_2506_12939
