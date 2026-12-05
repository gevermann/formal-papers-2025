module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily E. Tarasov, "General Fractional
   Dynamics", arXiv:2510.17806 (v1), https://arxiv.org/abs/2510.17806, DOI:
   https://doi.org/10.3390/math9131464. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import PaperLib.Analysis.FractionalCalculus.PrabhakarInversion

/-!
# Sonin Kernels, Luchko Function Spaces, and General Fractional Calculus

Formalizes Section 2 ("Equations of General Fractional Dynamical Systems") of Vasily E. Tarasov,
*General Fractional Dynamics*, arXiv:2510.17806v1:
1. **Laplace convolution (`laplaceConv`)**: $(M * X)(t) = \int_{(0, t)} M(t - \tau)\,X(\tau)\,
   \mathrm{d}\tau$ on $(0, \infty)$, together with boundary vanishing for $t \le 0$, interval
   integral equivalence, commutativity, bilinearity, and congruence lemmas.
2. **Power-law kernels (`powerKernel`)**: $h_\alpha(t) = t^{\alpha - 1} / \Gamma(\alpha)$,
   integer-order evaluations $h_1(t) = 1$ and $h_{n+1}(t) = t^n / n!$, bridge to the left-sided
   Riemann–Liouville fractional integral anchored at $0$, and the Euler Beta convolution semigroup
   identity $(h_\alpha * h_\beta)(t) = h_{\alpha + \beta}(t)$.
3. **Luchko weighted continuous spaces (`MemCab`, `MemCnegOne`, `MemCmNegOne`,
   `MemCnegOneKernel`)**: $C_{a,b}(0, \infty)$, $C_{-1}(0, \infty)$, $C^m_{-1}(0, \infty)$, and
   $C_{-1,(K)}(0, \infty)$, including continuity on $(0, \infty)$, local integrability on $[0, t]$,
   closure of $C_{-1}(0, \infty)$ under Laplace convolution, and Fubini associativity of Laplace
   convolution on $C_{-1}(0, \infty)$.
4. **Sonin kernel pairs (`IsSoninPair`)**: the Sonin class $\mathcal{S}_{-1}$ of kernel pairs
   $M, K \in C_{-1, 0}(0, \infty)$ satisfying $(M * K)(t) = 1$ for all $t > 0$, symmetry, and the
   canonical power-law Sonin pair $(h_\alpha, h_{1 - \alpha})$ for $0 < \alpha < 1$.
5. **General fractional integral and derivatives (`gfi`, `gfdRL`, `gfdCaputo`)**: $I^t_{(M)}$,
   Riemann–Liouville general fractional derivative $D^t_{(K)}$, Caputo general fractional
   derivative $D^{t,*}_{(K)}$, action on $C_{-1}(0, \infty)$, repeated integral composition
   $I^t_{(M_1)} I^\tau_{(M_2)} = I^t_{(M_1 * M_2)}$, and power-law specialization to classical
   Riemann–Liouville and Caputo operators.
6. **First and Second Fundamental Theorems of General Fractional Calculus**: left and right
   inversion identities $D^t_{(K)} I^\tau_{(M)} X = X$, $D^{t,*}_{(K)} I^\tau_{(M)} X = X$,
   $I^t_{(M)} D^{\tau,*}_{(K)} X = X(t) - X(0)$, and $I^t_{(M)} D^\tau_{(K)} X = X(t)$ for
   mutually associated Sonin pairs $(M, K) \in \mathcal{S}_{-1}$.

## Main declarations

- `Papers.«arxiv-2510.17806».laplaceConv`, `Papers.«arxiv-2510.17806».laplaceConv_comm`,
  `Papers.«arxiv-2510.17806».laplaceConv_assoc`: Laplace convolution on $(0, t)$, commutativity,
  and associativity on $C_{-1}(0, \infty)$.
- `Papers.«arxiv-2510.17806».powerKernel`,
  `Papers.«arxiv-2510.17806».laplaceConv_powerKernel_powerKernel`: power-law kernel $h_\alpha$ and
  its Beta convolution identity.
- `Papers.«arxiv-2510.17806».MemCab`, `Papers.«arxiv-2510.17806».MemCnegOne`,
  `Papers.«arxiv-2510.17806».MemCmNegOne`, `Papers.«arxiv-2510.17806».MemCnegOneKernel`,
  `Papers.«arxiv-2510.17806».MemCnegOne.laplaceConv`: Luchko spaces and convolution closure.
- `Papers.«arxiv-2510.17806».IsSoninPair`, `Papers.«arxiv-2510.17806».IsSoninPair.symm`,
  `Papers.«arxiv-2510.17806».isSoninPair_powerKernel`: Sonin kernel pairs $\mathcal{S}_{-1}$ and
  power-law witness.
- `Papers.«arxiv-2510.17806».gfi`, `Papers.«arxiv-2510.17806».gfdRL`,
  `Papers.«arxiv-2510.17806».gfdCaputo`,
  `Papers.«arxiv-2510.17806».gfi_gfi_eq_gfi_laplaceConv`: general fractional operators and
  semigroup composition.
- `Papers.«arxiv-2510.17806».gfdRL_gfi_eq`, `Papers.«arxiv-2510.17806».gfdCaputo_gfi_eq`,
  `Papers.«arxiv-2510.17806».gfi_gfdCaputo_eq`, `Papers.«arxiv-2510.17806».gfi_gfdRL_eq`,
  `Papers.«arxiv-2510.17806».gfi_gfdRL_eq_of_memCmNegOne`: First and Second Fundamental Theorems of
  General Fractional Calculus.

## Source correspondence

* `GENERAL_FRACTIONAL_DYNAMICS_ForArXiV.tex` (Section 2,
  lines 186–357):
  - `\eqref{Oper-IM}`–`\eqref{Oper-DKc}`, `\eqref{DEF-GFI}`, `\eqref{DEF-GFD-RL}`,
    `\eqref{DEF-GFD-C}`: `laplaceConv`, `gfi`, `gfdRL`, `gfdCaputo`.
  - Example 1 (`\eqref{M-PL}`, `\eqref{EQ-M-PL}`) and Example 2 (`\eqref{K-PL}`, `\eqref{EQ-K-PL}`):
    `powerKernel`, `gfi_powerKernel_eq_riemannLiouvilleIntegral`,
    `gfdRL_powerKernel_eq_riemannLiouvilleDeriv`, `gfdCaputo_powerKernel_eq_caputoDeriv`.
  - Definition 1 (`\eqref{Sonin-Cond}`, `\eqref{Cabe}`, `\eqref{Son-1}`) and Section 4 compiled
    Example 3 (`\eqref{MK-KM}`, `\eqref{KM-MK}`, `\eqref{Example-1-M}`, `\eqref{Example-1-K}`):
    `MemCab`, `MemCnegOne`, `MemCmNegOne`, `MemCnegOneKernel`, `IsSoninPair`, `IsSoninPair.symm`,
    `isSoninPair_powerKernel`.
  - Definition 2 (`\eqref{DEF-GFI}`, lines 297–322): `MemCnegOne.laplaceConv`, `MemCnegOne.gfi`,
    `laplaceConv_assoc`, `gfi_gfi_eq_gfi_laplaceConv`.
  - Fundamental Theorems of GFC (lines 356, 464, 605, 704): `gfdRL_gfi_eq`, `gfdCaputo_gfi_eq`,
    `gfi_gfdCaputo_eq`, `gfi_gfdRL_eq`, `MemCmNegOne.memCnegOneKernel_one`,
    `gfi_gfdRL_eq_of_memCmNegOne`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Nat Real Topology

namespace Papers.arxiv_2510_17806

/-! ### Laplace Convolution on $(0, \infty)$ -/

/-- Laplace convolution $(M * X)(t) = \int_{(0, t)} M(t - \tau)\,X(\tau)\,\mathrm{d}\tau$ of two
real-valued kernels/functions on $(0, t)$. -/
noncomputable def laplaceConv (M X : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioo 0 t, M (t - τ) * X τ

/-- Definitional unfolding of `laplaceConv`. -/
lemma laplaceConv_def (M X : ℝ → ℝ) (t : ℝ) :
    laplaceConv M X t = ∫ τ in Ioo 0 t, M (t - τ) * X τ := rfl

/-- Whenever $t \le 0$, the domain $(0, t)$ is empty and `laplaceConv M X t = 0`. -/
@[grind =] theorem laplaceConv_of_le {t : ℝ} (ht : t ≤ 0) (M X : ℝ → ℝ) :
    laplaceConv M X t = 0 := by
  rw [laplaceConv_def, Ioo_eq_empty_of_le ht, setIntegral_empty]

/-- Laplace convolution with the zero function on the right vanishes identically. -/
@[simp, grind =] theorem laplaceConv_zero_right (M : ℝ → ℝ) (t : ℝ) :
    laplaceConv M 0 t = 0 := by
  simp [laplaceConv_def]

/-- Laplace convolution with the zero function on the left vanishes identically. -/
@[simp, grind =] theorem laplaceConv_zero_left (X : ℝ → ℝ) (t : ℝ) :
    laplaceConv 0 X t = 0 := by
  simp [laplaceConv_def]

/-- At the origin $t = 0$, `laplaceConv M X 0 = 0`. -/
@[simp, grind =] theorem laplaceConv_zero (M X : ℝ → ℝ) :
    laplaceConv M X 0 = 0 :=
  laplaceConv_of_le le_rfl M X

/-- For $t \ge 0$, `laplaceConv M X t` coincides with the interval integral
$\int_0^t M(t - \tau)\,X(\tau)\,\mathrm{d}\tau$. -/
theorem laplaceConv_eq_intervalIntegral {t : ℝ} (ht : 0 ≤ t) (M X : ℝ → ℝ) :
    laplaceConv M X t = ∫ τ in (0 : ℝ)..t, M (t - τ) * X τ := by
  rw [laplaceConv_def, intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]

/-- Commutativity of Laplace convolution: $(M * X)(t) = (X * M)(t)$ for all $t \in \mathbb{R}$. -/
theorem laplaceConv_comm (M X : ℝ → ℝ) (t : ℝ) :
    laplaceConv M X t = laplaceConv X M t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [laplaceConv_of_le ht, laplaceConv_of_le ht]
  · rw [laplaceConv_eq_intervalIntegral ht.le, laplaceConv_eq_intervalIntegral ht.le]
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ X (t - u) * M u) t
      (a := (0 : ℝ)) (b := t)
    simp only [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [sub_sub_cancel, mul_comm]

/-- Left scalar linearity of `laplaceConv` in the second argument. -/
theorem laplaceConv_const_mul (c : ℝ) (M X : ℝ → ℝ) (t : ℝ) :
    laplaceConv M (fun τ ↦ c * X τ) t = c * laplaceConv M X t := by
  rw [laplaceConv_def, laplaceConv_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring

/-- Right scalar linearity of `laplaceConv` in the second argument. -/
theorem laplaceConv_mul_const (c : ℝ) (M X : ℝ → ℝ) (t : ℝ) :
    laplaceConv M (fun τ ↦ X τ * c) t = laplaceConv M X t * c := by
  rw [laplaceConv_def, laplaceConv_def, ← integral_mul_const]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring

/-- Additivity of `laplaceConv` in the right argument on integrable convolution products. -/
theorem laplaceConv_add {M X₁ X₂ : ℝ → ℝ} {t : ℝ}
    (h₁ : IntegrableOn (fun τ ↦ M (t - τ) * X₁ τ) (Ioo 0 t))
    (h₂ : IntegrableOn (fun τ ↦ M (t - τ) * X₂ τ) (Ioo 0 t)) :
    laplaceConv M (X₁ + X₂) t = laplaceConv M X₁ t + laplaceConv M X₂ t := by
  simp only [laplaceConv_def, Pi.add_apply, mul_add]
  exact integral_add h₁ h₂

/-- Subtractivity of `laplaceConv` in the right argument on integrable convolution products. -/
theorem laplaceConv_sub {M X₁ X₂ : ℝ → ℝ} {t : ℝ}
    (h₁ : IntegrableOn (fun τ ↦ M (t - τ) * X₁ τ) (Ioo 0 t))
    (h₂ : IntegrableOn (fun τ ↦ M (t - τ) * X₂ τ) (Ioo 0 t)) :
    laplaceConv M (X₁ - X₂) t = laplaceConv M X₁ t - laplaceConv M X₂ t := by
  simp only [laplaceConv_def, Pi.sub_apply, mul_sub]
  exact integral_sub h₁ h₂

/-- `laplaceConv M X t` depends only on the restriction of `X` to $(0, t)$. -/
theorem laplaceConv_congr {M X₁ X₂ : ℝ → ℝ} {t : ℝ} (h : EqOn X₁ X₂ (Ioo 0 t)) :
    laplaceConv M X₁ t = laplaceConv M X₂ t :=
  setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by rw [h hτ]

/-- `laplaceConv M X t` depends only on the restriction of `M` to $(0, t)$. -/
theorem laplaceConv_congr_left {M₁ M₂ X : ℝ → ℝ} {t : ℝ} (h : EqOn M₁ M₂ (Ioo 0 t)) :
    laplaceConv M₁ X t = laplaceConv M₂ X t :=
  setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
    have hsub : t - τ ∈ Ioo 0 t := ⟨sub_pos.mpr hτ.2, sub_lt_self t hτ.1⟩
    rw [h hsub]

/-! ### Power-Law Kernel $h_\alpha(t) = t^{\alpha - 1} / \Gamma(\alpha)$ -/

/-- The standard Gel'fand–Shilov power-law kernel $h_\alpha(t) = t^{\alpha - 1} / \Gamma(\alpha)$.
-/
noncomputable def powerKernel (α t : ℝ) : ℝ :=
  t ^ (α - 1) / Real.Gamma α

/-- Definitional unfolding of `powerKernel`. -/
lemma powerKernel_def (α t : ℝ) :
    powerKernel α t = t ^ (α - 1) / Real.Gamma α := rfl

/-- At order $\alpha = 1$, $h_1(t) = 1$ for $t > 0$. -/
theorem powerKernel_one {t : ℝ} (ht : 0 < t) :
    powerKernel 1 t = 1 := by
  rw [powerKernel, sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one, Real.rpow_neg_one,
    mul_inv_cancel₀ ht.ne', Real.Gamma_one, div_one]

/-- For $n \in \mathbb{N}$ and $t > 0$, $h_{n + 1}(t) = t^n / n!$. -/
theorem powerKernel_nat_succ (n : ℕ) {t : ℝ} (ht : 0 < t) :
    powerKernel ((n + 1 : ℕ) : ℝ) t = t ^ n / (n.factorial : ℝ) := by
  rw [powerKernel, sub_eq_add_neg, Real.rpow_add ht, Real.rpow_natCast, pow_succ,
    Real.rpow_neg_one, mul_inv_cancel_right₀ ht.ne', Nat.cast_add, Nat.cast_one,
    Real.Gamma_nat_eq_factorial]

/-- Laplace convolution with the power-law kernel $h_\alpha$ coincides with the left-sided
Riemann–Liouville fractional integral of order $\alpha$ anchored at $0$. -/
theorem laplaceConv_powerKernel_eq_riemannLiouvilleIntegral (α : ℝ) (X : ℝ → ℝ) (t : ℝ) :
    laplaceConv (powerKernel α) X t = MeasureTheory.riemannLiouvilleIntegral α 0 X t := by
  simp only [laplaceConv_def, powerKernel, MeasureTheory.riemannLiouvilleIntegral_def, smul_eq_mul]

/-- Euler Beta convolution semigroup identity for power-law kernels: for $\alpha > 0$, $\beta > 0$,
and $t > 0$, $(h_\alpha * h_\beta)(t) = h_{\alpha + \beta}(t)$. -/
theorem laplaceConv_powerKernel_powerKernel {α β t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    laplaceConv (powerKernel α) (powerKernel β) t = powerKernel (α + β) t := by
  rw [laplaceConv_powerKernel_eq_riemannLiouvilleIntegral]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral α 0 (powerKernel β) t =
      (Real.Gamma β)⁻¹ •
        MeasureTheory.riemannLiouvilleIntegral α 0 (fun τ ↦ (τ - 0) ^ (β - 1)) t := by
    rw [← MeasureTheory.riemannLiouvilleIntegral_const_smul]
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun τ _ ↦ ?_
    simp [powerKernel, sub_zero, div_eq_inv_mul]
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα (by linarith) ht]
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  simp only [powerKernel, smul_eq_mul, sub_zero, show β - 1 + 1 = β by ring,
    show α + (β - 1) = α + β - 1 by ring, show α + β - 1 + 1 = α + β by ring]
  field_simp [hGβ]

/-! ### Luchko Spaces $C_{a,b}(0,\infty)$, $C_{-1}(0,\infty)$, $C^m_{-1}(0,\infty)$, and
$C_{-1,(K)}(0,\infty)$ -/

/-- Membership in the Luchko two-parameter weighted continuous function space
$C_{a, b}(0, \infty) = \{X : \exists p \in (a, b),\,\exists Y \in C([0, \infty)),\,
\forall t > 0,\,X(t) = t^p Y(t)\}$. -/
def MemCab (a b : ℝ) (X : ℝ → ℝ) : Prop :=
  ∃ p, a < p ∧ p < b ∧ ∃ Y : ℝ → ℝ, ContinuousOn Y (Ici 0) ∧ ∀ t > 0, X t = t ^ p * Y t

/-- Unfolding equivalence for `MemCab`. -/
@[simp, grind =] theorem memCab_iff {a b : ℝ} {X : ℝ → ℝ} :
    MemCab a b X ↔
      ∃ p, a < p ∧ p < b ∧ ∃ Y : ℝ → ℝ, ContinuousOn Y (Ici 0) ∧ ∀ t > 0, X t = t ^ p * Y t :=
  Iff.rfl

/-- Membership in the Luchko space
$C_{-1}(0, \infty) = \{X : \exists p > -1,\,\exists Y \in C([0, \infty)),\,
\forall t > 0,\,X(t) = t^p Y(t)\}$. -/
def MemCnegOne (X : ℝ → ℝ) : Prop :=
  ∃ p > (-1 : ℝ), ∃ Y : ℝ → ℝ, ContinuousOn Y (Ici 0) ∧ ∀ t > 0, X t = t ^ p * Y t

/-- Unfolding equivalence for `MemCnegOne`. -/
@[simp, grind =] theorem memCnegOne_iff {X : ℝ → ℝ} :
    MemCnegOne X ↔
      ∃ p > (-1 : ℝ), ∃ Y : ℝ → ℝ, ContinuousOn Y (Ici 0) ∧ ∀ t > 0, X t = t ^ p * Y t :=
  Iff.rfl

/-- Membership in the higher-order Luchko differentiable space $C^m_{-1}(0, \infty)$: $X$ and its
$m$-th iterated derivative belong to $C_{-1}(0, \infty)$, and for all $0 \le k < m$, $X^{(k)}$ is
continuous on $[0, \infty)$ and differentiable on $(0, \infty)$ with derivative $X^{(k+1)}$. -/
def MemCmNegOne (m : ℕ) (X : ℝ → ℝ) : Prop :=
  MemCnegOne X ∧
    MemCnegOne (iteratedDeriv m X) ∧
    (∀ k < m, ContinuousOn (iteratedDeriv k X) (Ici 0)) ∧
    (∀ k < m, ∀ t > 0, HasDerivAt (iteratedDeriv k X) (iteratedDeriv (k + 1) X t) t)

/-- Unfolding equivalence for `MemCmNegOne`. -/
@[simp, grind =] theorem memCmNegOne_iff {m : ℕ} {X : ℝ → ℝ} :
    MemCmNegOne m X ↔
      MemCnegOne X ∧
        MemCnegOne (iteratedDeriv m X) ∧
        (∀ k < m, ContinuousOn (iteratedDeriv k X) (Ici 0)) ∧
        (∀ k < m, ∀ t > 0, HasDerivAt (iteratedDeriv k X) (iteratedDeriv (k + 1) X t) t) :=
  Iff.rfl

/-- Membership in the kernel-associated Luchko image space
$C_{-1, (K)}(0, \infty) = \{X : \exists Y \in C_{-1}(0, \infty),\,\forall t > 0,\,
X(t) = (K * Y)(t)\}$. -/
def MemCnegOneKernel (K X : ℝ → ℝ) : Prop :=
  ∃ Y : ℝ → ℝ, MemCnegOne Y ∧ ∀ t > 0, X t = laplaceConv K Y t

/-- Unfolding equivalence for `MemCnegOneKernel`. -/
@[simp, grind =] theorem memCnegOneKernel_iff {K X : ℝ → ℝ} :
    MemCnegOneKernel K X ↔ ∃ Y : ℝ → ℝ, MemCnegOne Y ∧ ∀ t > 0, X t = laplaceConv K Y t :=
  Iff.rfl

/-- Inclusion $C_{a, b}(0, \infty) \subseteq C_{-1}(0, \infty)$ whenever $a \ge -1$. -/
theorem MemCab.memCnegOne {a b : ℝ} {X : ℝ → ℝ} (ha : -1 ≤ a) (hX : MemCab a b X) :
    MemCnegOne X := by
  rcases hX with ⟨p, hap, _, Y, hY, hXY⟩
  exact ⟨p, ha.trans_lt hap, Y, hY, hXY⟩

/-- Every function in $C_{-1}(0, \infty)$ is continuous on $(0, \infty)$. -/
theorem MemCnegOne.continuousOn_Ioi {X : ℝ → ℝ} (hX : MemCnegOne X) :
    ContinuousOn X (Ioi 0) := by
  rcases hX with ⟨p, _, Y, hY, hXY⟩
  refine ((continuousOn_id.rpow_const fun t ht ↦ Or.inl (ne_of_gt ht)).mul
    (hY.mono Ioi_subset_Ici_self)).congr fun t ht ↦ hXY t ht

private lemma integrableOn_mul_of_continuousOn_Icc {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : IntegrableOn g (Ioo a b)) :
    IntegrableOn (fun u ↦ f u * g u) (Ioo a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (hg.norm.const_mul C).mono'
    (((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul hg.1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC u (Ioo_subset_Icc_self hu)) (norm_nonneg _)

/-- Every function in $C_{-1}(0, \infty)$ is integrable on $(0, t)$ for all $t \ge 0$. -/
theorem MemCnegOne.integrableOn_Ioo {X : ℝ → ℝ} (hX : MemCnegOne X) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn X (Ioo 0 t) := by
  rcases hX with ⟨p, hp, Y, hY, hXY⟩
  have hrpow : IntegrableOn (fun τ : ℝ ↦ τ ^ p) (Ioo 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
      (intervalIntegral.intervalIntegrable_rpow' hp)
  have hprod : IntegrableOn (fun τ : ℝ ↦ Y τ * τ ^ p) (Ioo 0 t) :=
    integrableOn_mul_of_continuousOn_Icc (hY.mono Icc_subset_Ici_self) hrpow
  refine hprod.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [mul_comm, hXY τ hτ.1]

/-- Every function in $C_{-1}(0, \infty)$ is interval-integrable on $[0, t]$ for all $t \ge 0$. -/
theorem MemCnegOne.intervalIntegrable {X : ℝ → ℝ} (hX : MemCnegOne X) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable X volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr (hX.integrableOn_Ioo ht)

/-- Every function continuous on $[0, \infty)$ belongs to $C_{-1}(0, \infty)$ (with $p = 0$). -/
theorem memCnegOne_of_continuousOn_Ici {X : ℝ → ℝ} (hX : ContinuousOn X (Ici 0)) :
    MemCnegOne X :=
  ⟨0, by norm_num, X, hX, fun t _ ↦ by simp⟩

/-- The power-law kernel $h_\alpha$ belongs to $C_{a, b}(0, \infty)$ whenever $a < \alpha - 1 < b$.
-/
theorem memCab_powerKernel {a b α : ℝ} (ha : a < α - 1) (hb : α - 1 < b) :
    MemCab a b (powerKernel α) :=
  ⟨α - 1, ha, hb, fun _ ↦ (Real.Gamma α)⁻¹, continuousOn_const, fun _ _ ↦ by
    rw [powerKernel, div_eq_mul_inv]⟩

/-- For $\alpha > 0$, the power-law kernel $h_\alpha$ belongs to $C_{-1}(0, \infty)$. -/
theorem memCnegOne_powerKernel {α : ℝ} (hα : 0 < α) :
    MemCnegOne (powerKernel α) :=
  (memCab_powerKernel (by linarith) (lt_add_one (α - 1))).memCnegOne le_rfl

private lemma ae_eq_Ioo_union_Ioo {a c x : ℝ} (hac : a < c) (hcx : c < x) :
    (Ioo a x : Set ℝ) =ᵐ[volume] Ioo a c ∪ Ioo c x := by
  refine (ae_eq_set.mpr ⟨by
    rw [sdiff_eq_empty.mpr (union_subset (Ioo_subset_Ioo_right hcx.le)
      (Ioo_subset_Ioo_left hac.le)), measure_empty],
    measure_mono_null (fun u ⟨hu, hnot⟩ ↦ ?_) (measure_singleton c)⟩).symm
  simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hnot.1.elim (not_lt_of_ge · hu.1) (not_lt_of_ge · h)
  · exact hnot.2.elim (not_lt_of_ge · h) (not_lt_of_ge · hu.2)

private lemma integrableOn_sub_rpow_Ioo {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun u : ℝ ↦ (x - u) ^ (α - 1)) (Ioo a x) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp (by
    simpa [sub_self] using
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - a) (r := α - 1)
        (by linarith)).comp_sub_left x).symm)

private lemma integrableOn_rpow_sub_Ioo {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun u : ℝ ↦ (u - a) ^ (α - 1)) (Ioo a x) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp (by
    simpa [sub_self] using
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - a) (r := α - 1)
        (by linarith)).comp_sub_right a))

/-- For $\alpha, \beta > 0$ and $a < x$, the Euler Beta kernel
$(x - u)^{\alpha - 1} (u - a)^{\beta - 1}$ is integrable on $(a, x)$. -/
theorem integrableOn_sub_rpow_mul_rpow_sub_Ioo {α β a x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hax : a < x) :
    IntegrableOn (fun u : ℝ ↦ (x - u) ^ (α - 1) * (u - a) ^ (β - 1)) (Ioo a x) := by
  let m : ℝ := (a + x) / 2
  have ⟨ham, hmx⟩ : a < m ∧ m < x := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  rw [IntegrableOn, Measure.restrict_congr_set (ae_eq_Ioo_union_Ioo ham hmx)]
  exact (integrableOn_mul_of_continuousOn_Icc ((continuousOn_const.sub continuousOn_id).rpow_const
    fun u hu ↦ Or.inl (show x - u ≠ 0 by linarith [hu.2, hmx]))
    (integrableOn_rpow_sub_Ioo hβ ham.le)).union
    ((integrableOn_mul_of_continuousOn_Icc ((continuousOn_id.sub continuousOn_const).rpow_const
      fun u hu ↦ Or.inl (show u - a ≠ 0 by linarith [hu.1, ham]))
      (integrableOn_sub_rpow_Ioo hα hmx.le)).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioo)

private lemma integral_sub_rpow_mul_rpow_sub_Ioo {α β a x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hax : a < x) :
    (∫ u in Ioo a x, (x - u) ^ (α - 1) * (u - a) ^ (β - 1)) =
      Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) * (x - a) ^ (α + β - 1) := by
  have h := MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα (by linarith : -1 < β - 1) hax
  rw [MeasureTheory.riemannLiouvilleIntegral_def,
    show (∫ t in Ioo a x, ((x - t) ^ (α - 1) / Real.Gamma α) • (t - a) ^ (β - 1)) =
      (Real.Gamma α)⁻¹ * ∫ t in Ioo a x, (x - t) ^ (α - 1) * (t - a) ^ (β - 1) by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
          rw [smul_eq_mul]; ring,
    show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
    show α + (β - 1) = α + β - 1 by ring] at h
  have h' := congrArg (Real.Gamma α * ·) h
  rw [← mul_assoc, mul_inv_cancel₀ (Real.Gamma_pos_of_pos hα).ne', one_mul] at h'
  rw [h']
  ring

/-- Closure of the Luchko space $C_{-1}(0, \infty)$ under Laplace convolution: if
$M, X \in C_{-1}(0, \infty)$, then $M * X \in C_{-1}(0, \infty)$. -/
theorem MemCnegOne.laplaceConv {M X : ℝ → ℝ} (hM : MemCnegOne M) (hX : MemCnegOne X) :
    MemCnegOne (laplaceConv M X) := by
  rcases hM with ⟨p, hp, Y₁, hY₁, hMY₁⟩
  rcases hX with ⟨q, hq, Y₂, hY₂, hXY₂⟩
  let Y₁ext : ℝ → ℝ := fun s ↦ Y₁ (max 0 s)
  let Y₂ext : ℝ → ℝ := fun s ↦ Y₂ (max 0 s)
  have hY₁ext : Continuous Y₁ext :=
    hY₁.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hY₂ext : Continuous Y₂ext :=
    hY₂.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  let Z : ℝ → ℝ := fun t ↦
    ∫ u in Ioo (0 : ℝ) 1, ((1 - u) ^ p * u ^ q) * (Y₁ext (t * (1 - u)) * Y₂ext (t * u))
  have hdom_base : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ p * u ^ q) (Ioo (0 : ℝ) 1) := by
    simpa [sub_zero] using
      integrableOn_sub_rpow_mul_rpow_sub_Ioo (α := p + 1) (β := q + 1) (a := 0) (x := 1)
        (by linarith) (by linarith) zero_lt_one
  have hZ_cont : Continuous Z := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let R : ℝ := |t₀| + 1
    have hR : 0 ≤ R := by dsimp [R]; positivity
    obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hY₁ext.continuousOn : ContinuousOn Y₁ext (Icc (-R) R))
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hY₂ext.continuousOn : ContinuousOn Y₂ext (Icc (-R) R))
    have hC₁_nn : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 ⟨by linarith, hR⟩)
    have hnhds : Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
    refine continuousAt_of_dominated
      (bound := fun u ↦ (C₁ * C₂) * ((1 - u) ^ p * u ^ q)) ?_ ?_
      (hdom_base.const_mul (C₁ * C₂)) ?_
    · exact Eventually.of_forall fun t ↦
        ((((measurable_const.sub measurable_id).pow_const p).mul
          (measurable_id.pow_const q)).aestronglyMeasurable).mul
          (((hY₁ext.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).mul
            (hY₂ext.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    · filter_upwards [hnhds] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have ht_abs : |t| ≤ R := abs_le.mpr
        ⟨by dsimp [R]; linarith [ht.1, neg_abs_le t₀],
         by dsimp [R]; linarith [ht.2, le_abs_self t₀]⟩
      have hu1_pos : 0 < 1 - u := sub_pos.mpr hu.2
      have hmem1 : t * (1 - u) ∈ Icc (-R) R := by
        rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos hu1_pos]
        calc |t| * (1 - u) ≤ R * 1 :=
            mul_le_mul ht_abs (by linarith [hu.1]) hu1_pos.le hR
          _ = R := mul_one R
      have hmem2 : t * u ∈ Icc (-R) R := by
        rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos hu.1]
        calc |t| * u ≤ R * 1 :=
            mul_le_mul ht_abs hu.2.le hu.1.le hR
          _ = R := mul_one R
      have hpow_nn : 0 ≤ (1 - u) ^ p * u ^ q :=
        mul_nonneg (Real.rpow_nonneg hu1_pos.le p) (Real.rpow_nonneg hu.1.le q)
      rw [norm_mul, Real.norm_eq_abs ((1 - u) ^ p * u ^ q), abs_of_nonneg hpow_nn, norm_mul]
      calc ((1 - u) ^ p * u ^ q) * (‖Y₁ext (t * (1 - u))‖ * ‖Y₂ext (t * u)‖)
          ≤ ((1 - u) ^ p * u ^ q) * (C₁ * C₂) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hC₁ _ hmem1) (hC₂ _ hmem2) (norm_nonneg _) hC₁_nn) hpow_nn
        _ = C₁ * C₂ * ((1 - u) ^ p * u ^ q) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
      exact continuousAt_const.mul
        ((hY₁ext.continuousAt.comp (continuousAt_id.mul continuousAt_const)).mul
          (hY₂ext.continuousAt.comp (continuousAt_id.mul continuousAt_const)))
  refine ⟨p + q + 1, by linarith, Z, hZ_cont.continuousOn, fun t ht ↦ ?_⟩
  rw [laplaceConv_eq_intervalIntegral ht.le]
  have hmul := intervalIntegral.integral_comp_mul_left
    (fun τ ↦ M (t - τ) * X τ) (a := (0 : ℝ)) (b := 1) ht.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hmul
  have hscale : (∫ τ in (0 : ℝ)..t, M (t - τ) * X τ) =
      t * ∫ u in Ioo (0 : ℝ) 1, M (t - t * u) * X (t * u) := by
    calc (∫ τ in (0 : ℝ)..t, M (t - τ) * X τ)
        = t * (t⁻¹ * ∫ τ in (0 : ℝ)..t, M (t - τ) * X τ) := by
          rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
      _ = t * ∫ u in Ioo (0 : ℝ) 1, M (t - t * u) * X (t * u) := by
          rw [← hmul, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [hscale]
  have hcongr : (∫ u in Ioo (0 : ℝ) 1, M (t - t * u) * X (t * u)) =
      (t ^ p * t ^ q) * Z t := by
    dsimp only [Z]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have htu1 : 0 < t * (1 - u) := mul_pos ht hu1
    have htu2 : 0 < t * u := mul_pos ht hu.1
    rw [show t - t * u = t * (1 - u) by ring, hMY₁ _ htu1, hXY₂ _ htu2,
      Real.mul_rpow ht.le hu1.le, Real.mul_rpow ht.le hu.1.le]
    simp only [Y₁ext, Y₂ext, max_eq_right htu1.le, max_eq_right htu2.le]
    ring
  rw [hcongr, ← mul_assoc]
  congr 1
  calc t * (t ^ p * t ^ q) = t ^ (1 : ℝ) * t ^ p * t ^ q := by rw [Real.rpow_one]; ring
    _ = t ^ (p + q + 1) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 1
      ring

/-- Scalar multiplication preserves membership in $C_{-1}(0, \infty)$. -/
theorem MemCnegOne.const_mul {X : ℝ → ℝ} (c : ℝ) (hX : MemCnegOne X) :
    MemCnegOne (fun t ↦ c * X t) := by
  rcases hX with ⟨p, hp, Y, hY, hXY⟩
  exact ⟨p, hp, fun t ↦ c * Y t, continuousOn_const.mul hY, fun t ht ↦ by
    dsimp only; rw [hXY t ht]; ring⟩

/-- Pointwise addition preserves membership in $C_{-1}(0, \infty)$. -/
theorem MemCnegOne.add {X₁ X₂ : ℝ → ℝ} (hX₁ : MemCnegOne X₁) (hX₂ : MemCnegOne X₂) :
    MemCnegOne (X₁ + X₂) := by
  rcases hX₁ with ⟨p, hp, Y₁, hY₁, hXY₁⟩
  rcases hX₂ with ⟨q, hq, Y₂, hY₂, hXY₂⟩
  refine ⟨min p q, lt_min hp hq,
    fun t ↦ t ^ (p - min p q) * Y₁ t + t ^ (q - min p q) * Y₂ t, ?_, fun t ht ↦ ?_⟩
  · have h1 : ContinuousOn (fun t : ℝ ↦ t ^ (p - min p q)) (Ici 0) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr (min_le_left p q))).continuousOn
    have h2 : ContinuousOn (fun t : ℝ ↦ t ^ (q - min p q)) (Ici 0) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr (min_le_right p q))).continuousOn
    exact (h1.mul hY₁).add (h2.mul hY₂)
  · dsimp only [Pi.add_apply]
    rw [hXY₁ t ht, hXY₂ t ht, mul_add, ← mul_assoc, ← mul_assoc,
      ← Real.rpow_add ht, ← Real.rpow_add ht, add_sub_cancel, add_sub_cancel]

/-- If $M, X \in C_{-1}(0, \infty)$ and $t > 0$, then the convolution integrand
$\tau \mapsto M(t - \tau)\,X(\tau)$ is integrable on $(0, t)$. -/
theorem MemCnegOne.integrableOn_laplaceConv {M X : ℝ → ℝ}
    (hM : MemCnegOne M) (hX : MemCnegOne X) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun τ ↦ M (t - τ) * X τ) (Ioo 0 t) := by
  rcases hM with ⟨p, hp, Y₁, hY₁, hMY₁⟩
  rcases hX with ⟨q, hq, Y₂, hY₂, hXY₂⟩
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hY₁.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hY₂.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))
  have hC₁_nn : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 ⟨le_rfl, ht.le⟩)
  have hdom : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ p * τ ^ q) (Ioo 0 t) := by
    simpa [sub_zero, add_sub_cancel_right] using
      integrableOn_sub_rpow_mul_rpow_sub_Ioo (α := p + 1) (β := q + 1) (a := 0) (x := t)
        (by linarith) (by linarith) ht
  have hmeas : AEStronglyMeasurable (fun τ ↦ M (t - τ) * X τ) (volume.restrict (Ioo 0 t)) := by
    have hM_cont : ContinuousOn (fun τ ↦ M (t - τ)) (Ioo 0 t) :=
      (MemCnegOne.continuousOn_Ioi ⟨p, hp, Y₁, hY₁, hMY₁⟩).comp
        (continuousOn_const.sub continuousOn_id) fun τ hτ ↦ sub_pos.mpr hτ.2
    have hX_cont : ContinuousOn X (Ioo 0 t) :=
      (MemCnegOne.continuousOn_Ioi ⟨q, hq, Y₂, hY₂, hXY₂⟩).mono fun τ hτ ↦ hτ.1
    exact (hM_cont.mul hX_cont).aestronglyMeasurable measurableSet_Ioo
  refine (hdom.const_mul (C₁ * C₂)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hsub : 0 < t - τ := sub_pos.mpr hτ.2
  rw [hMY₁ (t - τ) hsub, hXY₂ τ hτ.1, norm_mul, norm_mul, norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hsub.le p),
    Real.norm_of_nonneg (Real.rpow_nonneg hτ.1.le q)]
  have hb1 : ‖Y₁ (t - τ)‖ ≤ C₁ := hC₁ (t - τ) ⟨hsub.le, by linarith [hτ.1]⟩
  have hb2 : ‖Y₂ τ‖ ≤ C₂ := hC₂ τ (Ioo_subset_Icc_self hτ)
  calc ((t - τ) ^ p * ‖Y₁ (t - τ)‖) * (τ ^ q * ‖Y₂ τ‖)
      = ((t - τ) ^ p * τ ^ q) * (‖Y₁ (t - τ)‖ * ‖Y₂ τ‖) := by ring
    _ ≤ ((t - τ) ^ p * τ ^ q) * (C₁ * C₂) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hb1 hb2 (norm_nonneg _) hC₁_nn)
          (mul_nonneg (Real.rpow_nonneg hsub.le p) (Real.rpow_nonneg hτ.1.le q))
    _ = (C₁ * C₂) * ((t - τ) ^ p * τ ^ q) := by ring

private lemma integral_Ioo_indicator_lt_right {a b x : ℝ} (hx : x ∈ Ioo a b) (G : ℝ × ℝ → ℝ) :
    (∫ u in Ioo a b, ({pair : ℝ × ℝ | pair.2 < pair.1}.indicator G) (x, u)) =
      ∫ u in Ioo a x, G (x, u) := by
  rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le),
    ← integral_indicator (s := Ioo a x) measurableSet_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
    by_cases h : u < x <;> simp [h, hu.1]

private lemma integral_Ioo_indicator_lt_left {a b u : ℝ} (hu : u ∈ Ioo a b) (G : ℝ × ℝ → ℝ) :
    (∫ x in Ioo a b, ({pair : ℝ × ℝ | pair.2 < pair.1}.indicator G) (x, u)) =
      ∫ x in Ioo u b, G (x, u) := by
  rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le),
    ← integral_indicator (s := Ioo u b) measurableSet_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
    by_cases h : u < x <;> simp [h, hx.2]

private lemma integrable_Ioo_indicator_lt {a b : ℝ} {G : ℝ × ℝ → ℝ} {bound : ℝ → ℝ}
    (hG : AEStronglyMeasurable ({pair : ℝ × ℝ | pair.2 < pair.1}.indicator G)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))))
    (hslice : ∀ u ∈ Ioo a b, IntegrableOn (fun x ↦ G (x, u)) (Ioo u b))
    (hbound_int : IntegrableOn bound (Ioo a b))
    (hbound_le : ∀ u ∈ Ioo a b, (∫ x in Ioo u b, ‖G (x, u)‖) ≤ bound u) :
    Integrable ({pair : ℝ × ℝ | pair.2 < pair.1}.indicator G)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) := by
  rw [integrable_prod_iff' hG]
  refine ⟨?_, hbound_int.mono' hG.norm.prod_swap.integral_prod_right' ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    refine ((integrable_indicator_iff measurableSet_Ioo).mpr (by
      rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le)]
      exact hslice u hu)).congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        by_cases h : u < x <;> simp [h, hx.2])
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      show (∫ x in Ioo a b, ‖({pair : ℝ × ℝ | pair.2 < pair.1}.indicator G) (x, u)‖) =
        ∫ x in Ioo u b, ‖G (x, u)‖ by
          simpa only [norm_indicator_eq_indicator_norm] using
            integral_Ioo_indicator_lt_left hu (fun pair ↦ ‖G pair‖)]
    exact hbound_le u hu

/-- Associativity of Laplace convolution on $C_{-1}(0, \infty)$: for
$M_1, M_2, X \in C_{-1}(0, \infty)$ and $t > 0$,
$(M_1 * (M_2 * X))(t) = ((M_1 * M_2) * X)(t)$. -/
theorem laplaceConv_assoc {M₁ M₂ X : ℝ → ℝ}
    (hM₁ : MemCnegOne M₁) (hM₂ : MemCnegOne M₂) (hX : MemCnegOne X) {t : ℝ} (ht : 0 < t) :
    laplaceConv M₁ (laplaceConv M₂ X) t = laplaceConv (laplaceConv M₁ M₂) X t := by
  rcases hM₁ with ⟨p, hp, Y₁, hY₁, hM₁Y₁⟩
  rcases hM₂ with ⟨q, hq, Y₂, hY₂, hM₂Y₂⟩
  rcases hX with ⟨r, hr, Y₃, hY₃, hXY₃⟩
  let M₁' : ℝ → ℝ := fun s ↦ s ^ p * Y₁ (max 0 s)
  let M₂' : ℝ → ℝ := fun s ↦ s ^ q * Y₂ (max 0 s)
  let X' : ℝ → ℝ := fun s ↦ s ^ r * Y₃ (max 0 s)
  have hM₁_eq : ∀ s > 0, M₁ s = M₁' s := fun s hs ↦ by
    dsimp [M₁']; rw [max_eq_right hs.le, hM₁Y₁ s hs]
  have hM₂_eq : ∀ s > 0, M₂ s = M₂' s := fun s hs ↦ by
    dsimp [M₂']; rw [max_eq_right hs.le, hM₂Y₂ s hs]
  have hX_eq : ∀ s > 0, X s = X' s := fun s hs ↦ by
    dsimp [X']; rw [max_eq_right hs.le, hXY₃ s hs]
  have hm₁ : Measurable M₁' :=
    (measurable_id.pow_const p).mul
      (hY₁.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _).measurable
  have hm₂ : Measurable M₂' :=
    (measurable_id.pow_const q).mul
      (hY₂.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _).measurable
  have hm₃ : Measurable X' :=
    (measurable_id.pow_const r).mul
      (hY₃.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _).measurable
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hY₁.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hY₂.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))
  obtain ⟨C₃, hC₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hY₃.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))
  have hC₁_nn : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 ⟨le_rfl, ht.le⟩)
  have hC₂_nn : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0 ⟨le_rfl, ht.le⟩)
  have hC₃_nn : 0 ≤ C₃ := (norm_nonneg _).trans (hC₃ 0 ⟨le_rfl, ht.le⟩)
  have hb₁ : ∀ s ∈ Ioo 0 t, ‖M₁' s‖ ≤ C₁ * s ^ p := fun s hs ↦ by
    dsimp only [M₁']
    rw [max_eq_right hs.1.le, norm_mul, Real.norm_eq_abs (s ^ p),
      abs_of_pos (Real.rpow_pos_of_pos hs.1 p), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC₁ s (Ioo_subset_Icc_self hs))
      (Real.rpow_nonneg hs.1.le p)
  have hb₂ : ∀ s ∈ Ioo 0 t, ‖M₂' s‖ ≤ C₂ * s ^ q := fun s hs ↦ by
    dsimp only [M₂']
    rw [max_eq_right hs.1.le, norm_mul, Real.norm_eq_abs (s ^ q),
      abs_of_pos (Real.rpow_pos_of_pos hs.1 q), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC₂ s (Ioo_subset_Icc_self hs))
      (Real.rpow_nonneg hs.1.le q)
  have hb₃ : ∀ s ∈ Ioo 0 t, ‖X' s‖ ≤ C₃ * s ^ r := fun s hs ↦ by
    dsimp only [X']
    rw [max_eq_right hs.1.le, norm_mul, Real.norm_eq_abs (s ^ r),
      abs_of_pos (Real.rpow_pos_of_pos hs.1 r), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC₃ s (Ioo_subset_Icc_self hs))
      (Real.rpow_nonneg hs.1.le r)
  let S : Set (ℝ × ℝ) := {pair | pair.2 < pair.1}
  let G : ℝ × ℝ → ℝ := fun pair ↦ M₁' (t - pair.1) * (M₂' (pair.1 - pair.2) * X' pair.2)
  have hpt : ∀ s ∈ Ioo 0 t, ∀ τ ∈ Ioo s t,
      ‖G (τ, s)‖ ≤ (C₁ * C₂ * C₃ * s ^ r) * ((t - τ) ^ p * (τ - s) ^ q) := fun s hs τ hτ ↦ by
    have h1 : t - τ ∈ Ioo 0 t := ⟨sub_pos.mpr hτ.2, by linarith [hs.1, hτ.1]⟩
    have h2 : τ - s ∈ Ioo 0 t := ⟨sub_pos.mpr hτ.1, by linarith [hs.1, hτ.2]⟩
    have h23 : ‖M₂' (τ - s)‖ * ‖X' s‖ ≤ (C₂ * (τ - s) ^ q) * (C₃ * s ^ r) :=
      mul_le_mul (hb₂ _ h2) (hb₃ _ hs) (norm_nonneg _)
        (mul_nonneg hC₂_nn (Real.rpow_nonneg h2.1.le q))
    calc ‖G (τ, s)‖
        = ‖M₁' (t - τ)‖ * (‖M₂' (τ - s)‖ * ‖X' s‖) := by
          change ‖M₁' (t - τ) * (M₂' (τ - s) * X' s)‖ = _
          rw [norm_mul (M₁' (t - τ)), norm_mul (M₂' (τ - s))]
      _ ≤ (C₁ * (t - τ) ^ p) * ((C₂ * (τ - s) ^ q) * (C₃ * s ^ r)) :=
          mul_le_mul (hb₁ _ h1) h23 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg hC₁_nn (Real.rpow_nonneg h1.1.le p))
      _ = (C₁ * C₂ * C₃ * s ^ r) * ((t - τ) ^ p * (τ - s) ^ q) := by ring
  have hG_meas : Measurable G :=
    (hm₁.comp (measurable_const.sub measurable_fst)).mul
      ((hm₂.comp (measurable_fst.sub measurable_snd)).mul (hm₃.comp measurable_snd))
  have hslice_dom : ∀ s ∈ Ioo 0 t,
      IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ p * (τ - s) ^ q) (Ioo s t) := fun s hs ↦ by
    simpa using integrableOn_sub_rpow_mul_rpow_sub_Ioo (α := p + 1) (β := q + 1)
      (by linarith) (by linarith) hs.2
  have hslice : ∀ s ∈ Ioo 0 t, IntegrableOn (fun τ ↦ G (τ, s)) (Ioo s t) := fun s hs ↦
    ((hslice_dom s hs).const_mul (C₁ * C₂ * C₃ * s ^ r)).mono'
      (hG_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ using hpt s hs τ hτ)
  have houter_dom : IntegrableOn
      (fun s : ℝ ↦ (C₁ * C₂ * C₃ *
        (Real.Gamma (p + 1) * Real.Gamma (q + 1) / Real.Gamma (p + q + 2))) *
        ((t - s) ^ (p + q + 1) * s ^ r)) (Ioo 0 t) := by
    have hbase := integrableOn_sub_rpow_mul_rpow_sub_Ioo (α := p + q + 2) (β := r + 1)
      (a := 0) (x := t) (by linarith) (by linarith) ht
    have hbase' : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (p + q + 1) * s ^ r) (Ioo 0 t) := by
      simpa only [sub_zero, add_sub_cancel_right, show p + q + 2 - 1 = p + q + 1 by ring] using
        hbase
    exact hbase'.const_mul
      (C₁ * C₂ * C₃ * (Real.Gamma (p + 1) * Real.Gamma (q + 1) / Real.Gamma (p + q + 2)))
  have hG_int : IntegrableOn (S.indicator G) (Ioo 0 t ×ˢ Ioo 0 t) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    refine integrable_Ioo_indicator_lt (a := 0) (b := t) (G := G)
      (hG_meas.aestronglyMeasurable.indicator
        (isOpen_lt continuous_snd continuous_fst).measurableSet)
      hslice houter_dom fun s hs ↦ ?_
    refine (setIntegral_mono_on (hslice s hs).norm
      ((hslice_dom s hs).const_mul (C₁ * C₂ * C₃ * s ^ r))
      measurableSet_Ioo (hpt s hs)).trans_eq ?_
    have heval := integral_sub_rpow_mul_rpow_sub_Ioo (α := p + 1) (β := q + 1)
      (by linarith) (by linarith) hs.2
    simp only [add_sub_cancel_right] at heval
    rw [integral_const_mul, heval, show p + 1 + (q + 1) = p + q + 2 by ring,
      show p + q + 2 - 1 = p + q + 1 by ring]
    ring
  have hLHS : laplaceConv M₁ (laplaceConv M₂ X) t =
      ∫ τ in Ioo 0 t, ∫ s in Ioo 0 t, S.indicator G (τ, s) := by
    rw [laplaceConv_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    rw [integral_Ioo_indicator_lt_right hτ G]
    dsimp only [G]
    rw [integral_const_mul, hM₁_eq (t - τ) (sub_pos.mpr hτ.2)]
    congr 1
    rw [laplaceConv_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [hM₂_eq (τ - s) (sub_pos.mpr hs.2), hX_eq s hs.1]
  have hRHS : (∫ s in Ioo 0 t, ∫ τ in Ioo 0 t, S.indicator G (τ, s)) =
      laplaceConv (laplaceConv M₁ M₂) X t := by
    rw [laplaceConv_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [integral_Ioo_indicator_lt_left hs G]
    dsimp only [G]
    simp_rw [← mul_assoc]
    rw [integral_mul_const, hX_eq s hs.1]
    congr 1
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u ↦ M₁' (t - s - u) * M₂' u) s (a := s) (b := t)
    simp only [sub_self] at hcomp
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le]
    have hshift : (∫ τ in s..t, M₁' (t - τ) * M₂' (τ - s)) =
        ∫ τ in s..t, M₁' (t - s - (τ - s)) * M₂' (τ - s) :=
      intervalIntegral.integral_congr fun τ _ ↦ by rw [show t - s - (τ - s) = t - τ by ring]
    rw [hshift, hcomp, intervalIntegral.integral_of_le hts.le, integral_Ioc_eq_integral_Ioo,
      laplaceConv_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [hM₁_eq (t - s - u) (sub_pos.mpr hu.2), hM₂_eq u hu.1]
  rw [hLHS, ← setIntegral_prod _ hG_int, ← setIntegral_prod_swap,
    setIntegral_prod (fun pair : ℝ × ℝ ↦ S.indicator G pair.swap) hG_int.swap, ← hRHS]
  rfl

/-! ### Sonin Kernel Pairs $\mathcal{S}_{-1}$ -/

/-- A pair of kernels $(M, K)$ belongs to the Sonin class $\mathcal{S}_{-1}$ if
$M, K \in C_{-1, 0}(0, \infty)$ and $(M * K)(t) = 1$ for all $t > 0$. -/
def IsSoninPair (M K : ℝ → ℝ) : Prop :=
  MemCab (-1) 0 M ∧ MemCab (-1) 0 K ∧ ∀ t > 0, laplaceConv M K t = 1

/-- Unfolding equivalence for `IsSoninPair`. -/
@[simp, grind =] theorem isSoninPair_iff {M K : ℝ → ℝ} :
    IsSoninPair M K ↔ MemCab (-1) 0 M ∧ MemCab (-1) 0 K ∧ ∀ t > 0, laplaceConv M K t = 1 :=
  Iff.rfl

/-- Symmetry of the Sonin pair relation: if $(M, K) \in \mathcal{S}_{-1}$, then
$(K, M) \in \mathcal{S}_{-1}$. -/
theorem IsSoninPair.symm {M K : ℝ → ℝ} (h : IsSoninPair M K) :
    IsSoninPair K M := by
  refine ⟨h.2.1, h.1, fun t ht ↦ ?_⟩
  rw [laplaceConv_comm]
  exact h.2.2 t ht

/-- The first kernel of a Sonin pair belongs to $C_{-1}(0, \infty)$. -/
theorem IsSoninPair.memCnegOne_left {M K : ℝ → ℝ} (h : IsSoninPair M K) :
    MemCnegOne M :=
  h.1.memCnegOne le_rfl

/-- The second kernel of a Sonin pair belongs to $C_{-1}(0, \infty)$. -/
theorem IsSoninPair.memCnegOne_right {M K : ℝ → ℝ} (h : IsSoninPair M K) :
    MemCnegOne K :=
  h.2.1.memCnegOne le_rfl

/-- For $0 < \alpha < 1$, the power-law kernels $(h_\alpha, h_{1 - \alpha})$ form a Sonin pair in
$\mathcal{S}_{-1}$. -/
theorem isSoninPair_powerKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsSoninPair (powerKernel α) (powerKernel (1 - α)) := by
  refine ⟨memCab_powerKernel (by linarith) (by linarith),
    memCab_powerKernel (by linarith) (by linarith), fun t ht ↦ ?_⟩
  rw [laplaceConv_powerKernel_powerKernel hα0 (by linarith) ht, add_sub_cancel,
    powerKernel_one ht]

/-! ### General Fractional Integral and Derivatives -/

/-- General fractional integral $(I^t_{(M)} X)(t) = (M * X)(t) =
\int_{(0, t)} M(t - \tau)\,X(\tau)\,\mathrm{d}\tau$ with kernel $M$. -/
noncomputable def gfi (M X : ℝ → ℝ) (t : ℝ) : ℝ :=
  laplaceConv M X t

/-- Definitional unfolding of `gfi`. -/
lemma gfi_def (M X : ℝ → ℝ) (t : ℝ) :
    gfi M X t = laplaceConv M X t := rfl

/-- General fractional derivative of Riemann–Liouville type
$(D^t_{(K)} X)(t) = \frac{\mathrm{d}}{\mathrm{d}t}(K * X)(t)$ with kernel $K$. -/
noncomputable def gfdRL (K X : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (laplaceConv K X) t

/-- Definitional unfolding of `gfdRL`. -/
lemma gfdRL_def (K X : ℝ → ℝ) (t : ℝ) :
    gfdRL K X t = deriv (laplaceConv K X) t := rfl

/-- General fractional derivative of Caputo type
$(D^{t,*}_{(K)} X)(t) = (K * X')(t) = \int_{(0, t)} K(t - \tau)\,X'(\tau)\,\mathrm{d}\tau$ with
kernel $K$. -/
noncomputable def gfdCaputo (K X : ℝ → ℝ) (t : ℝ) : ℝ :=
  laplaceConv K (deriv X) t

/-- Definitional unfolding of `gfdCaputo`. -/
lemma gfdCaputo_def (K X : ℝ → ℝ) (t : ℝ) :
    gfdCaputo K X t = laplaceConv K (deriv X) t := rfl

/-- For $M \in C_{-1}(0, \infty)$, the general fractional integral operator $I^t_{(M)}$ maps
$C_{-1}(0, \infty)$ into $C_{-1}(0, \infty)$. -/
theorem MemCnegOne.gfi {M X : ℝ → ℝ} (hM : MemCnegOne M) (hX : MemCnegOne X) :
    MemCnegOne (gfi M X) :=
  hM.laplaceConv hX

/-- Composition law for general fractional integrals on $C_{-1}(0, \infty)$:
$(I^t_{(M_1)} I^\tau_{(M_2)} X)(t) = (I^t_{(M_1 * M_2)} X)(t)$ for $t > 0$. -/
theorem gfi_gfi_eq_gfi_laplaceConv {M₁ M₂ X : ℝ → ℝ}
    (hM₁ : MemCnegOne M₁) (hM₂ : MemCnegOne M₂) (hX : MemCnegOne X) {t : ℝ} (ht : 0 < t) :
    gfi M₁ (gfi M₂ X) t = gfi (laplaceConv M₁ M₂) X t :=
  laplaceConv_assoc hM₁ hM₂ hX ht

/-- With the power-law kernel $M(t) = h_\alpha(t) = t^{\alpha - 1} / \Gamma(\alpha)$, the general
fractional integral $I^t_{(h_\alpha)}$ coincides with the Riemann–Liouville fractional integral
$I_{0^+}^\alpha$. -/
theorem gfi_powerKernel_eq_riemannLiouvilleIntegral (α : ℝ) (X : ℝ → ℝ) (t : ℝ) :
    gfi (powerKernel α) X t = MeasureTheory.riemannLiouvilleIntegral α 0 X t :=
  laplaceConv_powerKernel_eq_riemannLiouvilleIntegral α X t

/-- With the power-law kernel $K(t) = h_{1 - \alpha}(t) = t^{-\alpha} / \Gamma(1 - \alpha)$, the
Riemann–Liouville general fractional derivative $D^t_{(h_{1 - \alpha})}$ coincides with the
classical Riemann–Liouville fractional derivative $D_{0^+}^\alpha$. -/
theorem gfdRL_powerKernel_eq_riemannLiouvilleDeriv (α : ℝ) (X : ℝ → ℝ) (t : ℝ) :
    gfdRL (powerKernel (1 - α)) X t = MeasureTheory.riemannLiouvilleDeriv α 0 X t := by
  rw [gfdRL_def, MeasureTheory.riemannLiouvilleDeriv_def,
    show laplaceConv (powerKernel (1 - α)) X =
      MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 X from
      funext (laplaceConv_powerKernel_eq_riemannLiouvilleIntegral (1 - α) X)]

/-- With the power-law kernel $K(t) = h_{1 - \alpha}(t) = t^{-\alpha} / \Gamma(1 - \alpha)$, the
Caputo general fractional derivative $D^{t,*}_{(h_{1 - \alpha})}$ coincides with the classical
Caputo fractional derivative ${}^C D_{0^+}^\alpha$. -/
theorem gfdCaputo_powerKernel_eq_caputoDeriv (α : ℝ) (X : ℝ → ℝ) (t : ℝ) :
    gfdCaputo (powerKernel (1 - α)) X t = MeasureTheory.caputoDeriv α 0 X t := by
  rw [gfdCaputo_def, MeasureTheory.caputoDeriv_def]
  exact laplaceConv_powerKernel_eq_riemannLiouvilleIntegral (1 - α) (deriv X) t

/-! ### Fundamental Theorems of General Fractional Calculus for Sonin Pairs -/

/-- **First Fundamental Theorem of General Fractional Calculus (Riemann–Liouville form)**: for a
Sonin pair $(M, K) \in \mathcal{S}_{-1}$, $X \in C_{-1}(0, \infty)$, and $t > 0$,
$(D^t_{(K)} I^\tau_{(M)} X)(t) = X(t)$. -/
theorem gfdRL_gfi_eq {M K X : ℝ → ℝ}
    (hMK : IsSoninPair M K) (hX : MemCnegOne X) {t : ℝ} (ht : 0 < t) :
    gfdRL K (gfi M X) t = X t := by
  have hev : laplaceConv K (gfi M X) =ᶠ[𝓝 t]
      MeasureTheory.riemannLiouvilleIntegral ((0 + 1 : ℕ) : ℝ) 0 X := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs' : 0 < s := mem_Ioi.mp hs
    change laplaceConv K (laplaceConv M X) s = _
    rw [laplaceConv_assoc hMK.memCnegOne_right hMK.memCnegOne_left hX hs']
    have hKM : EqOn (laplaceConv K M) (powerKernel 1) (Ioo 0 s) := fun u hu ↦ by
      rw [hMK.symm.2.2 u hu.1, powerKernel_one hu.1]
    rw [laplaceConv_congr_left hKM, Nat.zero_add, Nat.cast_one,
      laplaceConv_powerKernel_eq_riemannLiouvilleIntegral]
  rw [gfdRL_def, hev.deriv_eq, ← iteratedDeriv_one]
  exact MeasureTheory.iteratedDeriv_riemannLiouvilleIntegral_succ 0
    (a := 0) (b := t + 1) ⟨ht, lt_add_one t⟩
    (hX.continuousOn_Ioi.mono Ioo_subset_Ioi_self)
    (hX.intervalIntegrable (by linarith))

/-- **First Fundamental Theorem of General Fractional Calculus (Caputo form)**: for a Sonin pair
$(M, K) \in \mathcal{S}_{-1}$, $X \in C_{-1, (K)}(0, \infty)$, and $t > 0$,
$(D^{t,*}_{(K)} I^\tau_{(M)} X)(t) = X(t)$. -/
theorem gfdCaputo_gfi_eq {M K X : ℝ → ℝ}
    (hMK : IsSoninPair M K) (hX : MemCnegOneKernel K X) {t : ℝ} (ht : 0 < t) :
    gfdCaputo K (gfi M X) t = X t := by
  rcases hX with ⟨Y, hY, hXY⟩
  have hderiv : ∀ s > 0, deriv (gfi M X) s = Y s := fun s hs ↦ by
    have hev : gfi M X =ᶠ[𝓝 s] laplaceConv M (gfi K Y) := by
      filter_upwards [Ioi_mem_nhds hs] with u _
      exact laplaceConv_congr fun τ hτ ↦ hXY τ hτ.1
    rw [hev.deriv_eq, ← gfdRL_def]
    exact gfdRL_gfi_eq hMK.symm hY hs
  rw [gfdCaputo_def, laplaceConv_congr (fun τ hτ ↦ hderiv τ hτ.1), ← hXY t ht]

/-- **Second Fundamental Theorem of General Fractional Calculus (Caputo form)**: for a Sonin pair
$(M, K) \in \mathcal{S}_{-1}$, $X \in C^1_{-1}(0, \infty)$, and $t > 0$,
$(I^t_{(M)} D^{\tau,*}_{(K)} X)(t) = X(t) - X(0)$. -/
theorem gfi_gfdCaputo_eq {M K X : ℝ → ℝ}
    (hMK : IsSoninPair M K) (hX : MemCmNegOne 1 X) {t : ℝ} (ht : 0 < t) :
    gfi M (gfdCaputo K X) t = X t - X 0 := by
  have hX' : MemCnegOne (deriv X) := by
    simpa only [iteratedDeriv_one] using hX.2.1
  have hX_cont : ContinuousOn X (Ici 0) := by
    simpa only [iteratedDeriv_zero] using hX.2.2.1 0 zero_lt_one
  have hX_deriv : ∀ s > 0, HasDerivAt X (deriv X s) s := fun s hs ↦ by
    simpa only [Nat.zero_add, iteratedDeriv_zero, iteratedDeriv_one] using
      hX.2.2.2 0 zero_lt_one s hs
  change laplaceConv M (laplaceConv K (deriv X)) t = X t - X 0
  rw [laplaceConv_assoc hMK.memCnegOne_left hMK.memCnegOne_right hX' ht]
  have hMK_one : EqOn (laplaceConv M K) (fun _ ↦ 1) (Ioo 0 t) := fun u hu ↦ hMK.2.2 u hu.1
  rw [laplaceConv_congr_left hMK_one, laplaceConv_eq_intervalIntegral ht.le]
  have h1 : (∫ τ in (0 : ℝ)..t, 1 * deriv X τ) = ∫ τ in (0 : ℝ)..t, deriv X τ := by
    simp only [one_mul]
  rw [h1]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
    (hX_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hX_deriv s hs.1)
    (hX'.intervalIntegrable ht.le)

/-- **Second Fundamental Theorem of General Fractional Calculus (Riemann–Liouville form)**: for a
Sonin pair $(M, K) \in \mathcal{S}_{-1}$, $X \in C_{-1, (M)}(0, \infty)$, and $t > 0$,
$(I^t_{(M)} D^\tau_{(K)} X)(t) = X(t)$. -/
theorem gfi_gfdRL_eq {M K X : ℝ → ℝ}
    (hMK : IsSoninPair M K) (hX : MemCnegOneKernel M X) {t : ℝ} (ht : 0 < t) :
    gfi M (gfdRL K X) t = X t := by
  rcases hX with ⟨Y, hY, hXY⟩
  have hgfd : ∀ s > 0, gfdRL K X s = Y s := fun s hs ↦ by
    have hev : laplaceConv K X =ᶠ[𝓝 s] laplaceConv K (gfi M Y) := by
      filter_upwards [Ioi_mem_nhds hs] with u _
      exact laplaceConv_congr fun τ hτ ↦ hXY τ hτ.1
    rw [gfdRL_def, hev.deriv_eq, ← gfdRL_def]
    exact gfdRL_gfi_eq hMK hY hs
  rw [gfi_def, laplaceConv_congr (fun τ hτ ↦ hgfd τ hτ.1), ← hXY t ht]

/-- For every Sonin pair $(M, K) \in \mathcal{S}_{-1}$, the differentiable Luchko space
$C^1_{-1}(0, \infty)$ embeds into $C_{-1, (M)}(0, \infty)$ via
$X = M * (D^{*}_{(K)} X + X(0)\,K)$. -/
theorem MemCmNegOne.memCnegOneKernel_one {M K X : ℝ → ℝ}
    (hMK : IsSoninPair M K) (hX : MemCmNegOne 1 X) :
    MemCnegOneKernel M X := by
  let Y : ℝ → ℝ := fun t ↦ gfdCaputo K X t + X 0 * K t
  have hX' : MemCnegOne (deriv X) := by
    simpa only [iteratedDeriv_one] using hX.2.1
  have h1 : MemCnegOne (gfdCaputo K X) := hMK.memCnegOne_right.laplaceConv hX'
  have h2 : MemCnegOne (fun t ↦ X 0 * K t) := hMK.memCnegOne_right.const_mul (X 0)
  refine ⟨Y, h1.add h2, fun t ht ↦ ?_⟩
  have hadd : laplaceConv M Y t =
      laplaceConv M (gfdCaputo K X) t + laplaceConv M (fun s ↦ X 0 * K s) t :=
    laplaceConv_add (hMK.memCnegOne_left.integrableOn_laplaceConv h1 ht)
      (hMK.memCnegOne_left.integrableOn_laplaceConv h2 ht)
  rw [hadd, ← gfi_def, gfi_gfdCaputo_eq hMK hX ht, laplaceConv_const_mul, hMK.2.2 t ht]
  ring

/-- **Second Fundamental Theorem of General Fractional Calculus (Riemann–Liouville form on
$C^1_{-1}(0, \infty)$)**: for $(M, K) \in \mathcal{S}_{-1}$, $X \in C^1_{-1}(0, \infty)$, and
$t > 0$, $(I^t_{(M)} D^\tau_{(K)} X)(t) = X(t)$. -/
theorem gfi_gfdRL_eq_of_memCmNegOne {M K X : ℝ → ℝ}
    (hMK : IsSoninPair M K) (hX : MemCmNegOne 1 X) {t : ℝ} (ht : 0 < t) :
    gfi M (gfdRL K X) t = X t :=
  gfi_gfdRL_eq hMK (hX.memCnegOneKernel_one hMK) ht

end Papers.arxiv_2510_17806
