/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thanh Tung, Le Xuan Truong, Tan Duc
   Do, Nguyen Ngoc Trong, "Blow-up and blow-up-time estimates for a singular pseudo-parabolic
   equation with a space-time variable exponent", arXiv:2506.04498 (v3),
   https://arxiv.org/abs/2506.04498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04498.Hardy
public import TauCeti.Analysis.Sobolev.Embedding
public import TauCeti.Analysis.Sobolev.W1p.Truncation

/-!
# Singular Pseudo-Parabolic Equation with Space-Time Variable Exponent: Core Definitions

Core definitions, admissibility conditions, energy and Nehari functionals, and weak-solution /
maximal-solution / blow-up predicates for the initial-boundary value problem
$$\frac{u_t}{|x|^2} - \Delta u_t - \Delta u = k(t) |u|^{p(x,t)-2} u$$
on a bounded open domain $\Omega \subset \mathbb{R}^n$ ($n \ge 3$), formalized on canonical
`TauCeti.W1p0` and `Papers.arxiv_2506_04498.hardyL` carriers.

## Main declarations

- `Papers.arxiv_2506_04498.hardyConst`, `Papers.arxiv_2506_04498.sobolevStar`.
- `Papers.arxiv_2506_04498.IsAdmissibleExponent`, `Papers.arxiv_2506_04498.IsAdmissibleCoeff`.
- `Papers.arxiv_2506_04498.energyFunctional`, `Papers.arxiv_2506_04498.nehariFunctional`,
  `Papers.arxiv_2506_04498.modifiedEnergy`, `Papers.arxiv_2506_04498.normEnergyFunctional`.
- `Papers.arxiv_2506_04498.SatisfiesWeakEqAt`, `Papers.arxiv_2506_04498.IsWeakSolutionOn`,
  `Papers.arxiv_2506_04498.IsWeakSolutionIco`, `Papers.arxiv_2506_04498.IsMaximalWeakSolution`,
  `Papers.arxiv_2506_04498.IsWeakSolution`, `Papers.arxiv_2506_04498.IsGlobalSolution`,
  `Papers.arxiv_2506_04498.BlowsUpAt`.

## Source correspondence

- `manuscript_v1.3.tex` (`arXiv:2506.04498v3`):
  - Equation `\eqref{eq:p-assumption}`: `IsAdmissibleExponent` ($2 < p^- \le p(x,t) \le p^+ < 2^*$).
  - Equation `\eqref{eq:k-assumption}`: `IsAdmissibleCoeff`.
  - Definition 1.1 (`\eqref{eq:weak-form}`): `SatisfiesWeakEqAt`, `IsWeakSolutionOn`,
    `IsWeakSolution`.
  - Equation `\eqref{eq:L-def}`: `normEnergyFunctional`.
  - Definition 1.2 (`\eqref{eq:blowup}`): `IsWeakSolutionIco`, `IsMaximalWeakSolution`,
    `IsGlobalSolution`, `BlowsUpAt`.
  - Equations `\eqref{eq:J-def}`, `\eqref{eq:I-def}`, `\eqref{eq:E-def}`: `energyFunctional`,
    `nehariFunctional`, `modifiedEnergy`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_04498

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Dimensional constants and admissibility conditions -/

/-- Hardy inequality constant $H_n = \frac{4}{(n-2)^2}$ in dimension $n \ge 3$. -/
def hardyConst (n : ℕ) : ℝ :=
  4 / ((n : ℝ) - 2) ^ 2

/-- Definitional unfolding of `hardyConst`. -/
lemma hardyConst_def (n : ℕ) : hardyConst n = 4 / ((n : ℝ) - 2) ^ 2 := rfl

/-- Positivity of `hardyConst n` for $n \ge 3$. -/
lemma hardyConst_pos {n : ℕ} (hn : 3 ≤ n) : 0 < hardyConst n := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [hardyConst_def]
  exact div_pos (by norm_num) (sq_pos_of_pos hn2)

/-- Sobolev critical exponent $2^* = \frac{2n}{n-2}$ in dimension $n \ge 3$. -/
def sobolevStar (n : ℕ) : ℝ :=
  2 * (n : ℝ) / ((n : ℝ) - 2)

/-- Definitional unfolding of `sobolevStar`. -/
lemma sobolevStar_def (n : ℕ) : sobolevStar n = 2 * (n : ℝ) / ((n : ℝ) - 2) := rfl

/-- Positivity of `sobolevStar n` for $n \ge 3$. -/
lemma sobolevStar_pos {n : ℕ} (hn : 3 ≤ n) : 0 < sobolevStar n := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [sobolevStar_def]
  exact div_pos (by linarith) (by linarith)

/-- Strict lower bound $2 < 2^*$ for $n \ge 3$. -/
lemma two_lt_sobolevStar {n : ℕ} (hn : 3 ≤ n) : 2 < sobolevStar n := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  rw [sobolevStar_def, lt_div_iff₀ hn2]
  linarith

/-- Admissibility condition `\eqref{eq:p-assumption}` on the space-time variable exponent
$p : \overline{\Omega} \times [0,\infty) \to (0,\infty)$ with $p \in C^1(\overline{Q})$,
$p_t \ge 0$, and $2 < p^- \le p(x,t) \le p^+ < 2^* = \frac{2n}{n-2}$. -/
def IsAdmissibleExponent {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (pMin pMax : ℝ) : Prop :=
  2 < pMin ∧
  pMin ≤ pMax ∧
  pMax < sobolevStar n ∧
  (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t ≥ 0,
    pMin ≤ p x t ∧ p x t ≤ pMax) ∧
  (∀ t ≥ 0, Measurable fun x ↦ p x t) ∧
  ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ p z.1 z.2)
    (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ici 0) ∧
  (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t ≥ 0,
    DifferentiableAt ℝ (p x) t) ∧
  ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (p z.1) z.2)
    (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ici 0) ∧
  (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t ≥ 0,
    0 ≤ deriv (p x) t)

/-- Definitional unfolding of `IsAdmissibleExponent`. -/
lemma isAdmissibleExponent_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (pMin pMax : ℝ) :
    IsAdmissibleExponent Ω p pMin pMax =
      (2 < pMin ∧
      pMin ≤ pMax ∧
      pMax < sobolevStar n ∧
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t ≥ 0,
        pMin ≤ p x t ∧ p x t ≤ pMax) ∧
      (∀ t ≥ 0, Measurable fun x ↦ p x t) ∧
      ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ p z.1 z.2)
        (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ici 0) ∧
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t ≥ 0,
        DifferentiableAt ℝ (p x) t) ∧
      ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (p z.1) z.2)
        (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ici 0) ∧
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t ≥ 0,
        0 ≤ deriv (p x) t)) := rfl

/-- Admissibility condition `\eqref{eq:k-assumption}` on the time-dependent source coefficient
$k \in C^1([0,\infty))$ with $k(0) > 0$, $k'(t) \ge 0$, and $\lim_{t\to\infty} k(t) = k_\infty$. -/
def IsAdmissibleCoeff (k : ℝ → ℝ) (kInf : ℝ) : Prop :=
  (∀ t ≥ 0, DifferentiableAt ℝ k t) ∧
  ContinuousOn (deriv k) (Ici 0) ∧
  0 < k 0 ∧
  (∀ t ≥ 0, 0 ≤ deriv k t) ∧
  Tendsto k atTop (𝓝 kInf)

/-- Definitional unfolding of `IsAdmissibleCoeff`. -/
lemma isAdmissibleCoeff_def (k : ℝ → ℝ) (kInf : ℝ) :
    IsAdmissibleCoeff k kInf =
      ((∀ t ≥ 0, DifferentiableAt ℝ k t) ∧
      ContinuousOn (deriv k) (Ici 0) ∧
      0 < k 0 ∧
      (∀ t ≥ 0, 0 ≤ deriv k t) ∧
      Tendsto k atTop (𝓝 kInf)) := rfl

/-! ### Energy, Nehari, modified energy, and natural Hilbert energy functionals -/

section Functionals

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- Energy functional (`\eqref{eq:J-def}`):
$J(u, t) = \frac{1}{2} \int_\Omega \|\nabla u(x)\|^2\,dx
  - k(t) \int_\Omega \frac{|u(x)|^{p(x,t)}}{p(x,t)}\,dx$. -/
noncomputable def energyFunctional (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    (u : W1p0 volume Ω 2) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
    ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) -
  k t * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
    (1 / p x t) * |W1p.value (u : W1p volume Ω 2) x| ^ p x t)

/-- Definitional unfolding of `energyFunctional`. -/
lemma energyFunctional_def (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    (u : W1p0 volume Ω 2) (t : ℝ) :
    energyFunctional p k u t =
      (1 / 2 : ℝ) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) -
      k t * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 / p x t) * |W1p.value (u : W1p volume Ω 2) x| ^ p x t) := rfl

/-- Nehari functional (`\eqref{eq:I-def}`):
$I(u, t) = \int_\Omega \|\nabla u(x)\|^2\,dx - k(t) \int_\Omega |u(x)|^{p(x,t)}\,dx$. -/
noncomputable def nehariFunctional (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    (u : W1p0 volume Ω 2) (t : ℝ) : ℝ :=
  (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
    ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) -
  k t * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
    |W1p.value (u : W1p volume Ω 2) x| ^ p x t)

/-- Definitional unfolding of `nehariFunctional`. -/
lemma nehariFunctional_def (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    (u : W1p0 volume Ω 2) (t : ℝ) :
    nehariFunctional p k u t =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) -
      k t * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (u : W1p volume Ω 2) x| ^ p x t) := rfl

/-- Algebraic decomposition of $J(u, t)$ in terms of $I(u, t)$:
$$J(u, t) = \frac{1}{p^-} I(u, t)
  + \left(\frac{1}{2} - \frac{1}{p^-}\right)\int_\Omega \|\nabla u\|^2\,dx
  + k(t)\left(\frac{1}{p^-}\int_\Omega |u|^{p(x,t)}\,dx
    - \int_\Omega \frac{1}{p(x,t)}|u|^{p(x,t)}\,dx\right).$$ -/
lemma energyFunctional_eq_sub_nehari (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    (pMin : ℝ) (u : W1p0 volume Ω 2) (t : ℝ) :
    energyFunctional p k u t =
      (1 / pMin) * nehariFunctional p k u t +
      (1 / 2 - 1 / pMin) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) +
      k t * ((1 / pMin) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (u : W1p volume Ω 2) x| ^ p x t) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (1 / p x t) * |W1p.value (u : W1p volume Ω 2) x| ^ p x t)) := by
  rw [energyFunctional_def, nehariFunctional_def]
  ring

/-- Modified energy functional (`\eqref{eq:E-def}`):
$E(u, t) = J(u, t) + k_\infty \int_\Omega \frac{1}{p(x,t)}\,dx$. -/
def modifiedEnergy (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    (kInf : ℝ) (u : W1p0 volume Ω 2) (t : ℝ) : ℝ :=
  energyFunctional p k u t +
    kInf * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), 1 / p x t

/-- Definitional unfolding of `modifiedEnergy`. -/
lemma modifiedEnergy_def (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    (kInf : ℝ) (u : W1p0 volume Ω 2) (t : ℝ) :
    modifiedEnergy p k kInf u t =
      energyFunctional p k u t +
        kInf * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), 1 / p x t := rfl

/-- Natural Hilbert energy quantity (`\eqref{eq:L-def}`):
$L(u) = \frac{1}{2}\left(\|u/|x|\|_{L^2(\Omega)}^2 + \|\nabla u\|_{L^2(\Omega)}^2\right)$,
defined using the continuous linear Hardy operator `hardyL`. -/
def normEnergyFunctional (hn : 3 ≤ n) (u : W1p0 volume Ω 2) : ℝ :=
  (1 / 2 : ℝ) *
    (‖hardyL hn Ω u‖ ^ 2 +
      ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2)

/-- Definitional unfolding of `normEnergyFunctional`. -/
lemma normEnergyFunctional_def (hn : 3 ≤ n) (u : W1p0 volume Ω 2) :
    normEnergyFunctional hn u =
      (1 / 2 : ℝ) *
        (‖hardyL hn Ω u‖ ^ 2 +
          ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2) := rfl

/-- Nonnegativity of `normEnergyFunctional`. -/
lemma normEnergyFunctional_nonneg (hn : 3 ≤ n) (u : W1p0 volume Ω 2) :
    0 ≤ normEnergyFunctional hn u := by
  rw [normEnergyFunctional_def]
  positivity

end Functionals

/-! ### Weak solution, maximal solution, and finite-time blow-up predicates -/

/-- Pointwise-in-time weak formulation `\eqref{eq:weak-form}` at time `t` for state `u_val` and
time derivative `ut_val` in $W^{1,2}_0(\Omega)$: for every $\varphi \in W^{1,2}_0(\Omega)$,
$$\int_\Omega \frac{u_t \varphi}{|x|^2}\,dx + (\nabla u_t, \nabla \varphi)
  + (\nabla u, \nabla \varphi) = k(t)\int_\Omega |u|^{p(x,t)-2} u\,\varphi\,dx.$$ -/
def SatisfiesWeakEqAt {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    (u_val ut_val : W1p0 volume Ω 2) (t : ℝ) : Prop :=
  ∀ φ : W1p0 volume Ω 2,
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (W1p.value (ut_val : W1p volume Ω 2) x * W1p.value (φ : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪W1p.gradient (ut_val : W1p volume Ω 2) x, W1p.gradient (φ : W1p volume Ω 2) x⟫_ℝ) +
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪W1p.gradient (u_val : W1p volume Ω 2) x, W1p.gradient (φ : W1p volume Ω 2) x⟫_ℝ) =
    k t * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value (u_val : W1p volume Ω 2) x| ^ (p x t - 2) *
        W1p.value (u_val : W1p volume Ω 2) x * W1p.value (φ : W1p volume Ω 2) x

/-- Definitional unfolding of `SatisfiesWeakEqAt`. -/
lemma satisfiesWeakEqAt_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    (u_val ut_val : W1p0 volume Ω 2) (t : ℝ) :
    SatisfiesWeakEqAt Ω p k u_val ut_val t =
      (∀ φ : W1p0 volume Ω 2,
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (W1p.value (ut_val : W1p volume Ω 2) x * W1p.value (φ : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.gradient (ut_val : W1p volume Ω 2) x, W1p.gradient (φ : W1p volume Ω 2) x⟫_ℝ) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.gradient (u_val : W1p volume Ω 2) x, W1p.gradient (φ : W1p volume Ω 2) x⟫_ℝ) =
        k t * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          |W1p.value (u_val : W1p volume Ω 2) x| ^ (p x t - 2) *
            W1p.value (u_val : W1p volume Ω 2) x * W1p.value (φ : W1p volume Ω 2) x) := rfl

/-- Weak solution to `(P)` on a compact interval $[0, T]$ (Definition 1.1, `\eqref{eq:weak-form}`):
$u \in C([0, T]; W^{1,2}_0(\Omega))$, $u_t \in L^2(0, T; W^{1,2}_0(\Omega))$,
$u(t) = u_0 + \int_0^t u_t(s)\,ds$ for all $t \in [0, T]$ (in particular $u(0) = u_0$), and
`\eqref{eq:weak-form}` holds for a.e. $t \in (0, T)$ and every $\varphi \in W^{1,2}_0(\Omega)$. -/
def IsWeakSolutionOn {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    (u₀ : W1p0 volume Ω 2) (u u_t : ℝ → W1p0 volume Ω 2) (T : ℝ) : Prop :=
  0 < T ∧
  ContinuousOn u (Icc 0 T) ∧
  MemLp u_t 2 (volume.restrict (Ioo 0 T)) ∧
  (∀ t ∈ Icc 0 T, u t = u₀ + ∫ s in (0 : ℝ)..t, u_t s) ∧
  (∀ᵐ t ∂volume.restrict (Ioo 0 T), SatisfiesWeakEqAt Ω p k (u t) (u_t t) t)

/-- Definitional unfolding of `IsWeakSolutionOn`. -/
lemma isWeakSolutionOn_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    (u₀ : W1p0 volume Ω 2) (u u_t : ℝ → W1p0 volume Ω 2) (T : ℝ) :
    IsWeakSolutionOn Ω p k u₀ u u_t T =
      (0 < T ∧
      ContinuousOn u (Icc 0 T) ∧
      MemLp u_t 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T, u t = u₀ + ∫ s in (0 : ℝ)..t, u_t s) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), SatisfiesWeakEqAt Ω p k (u t) (u_t t) t)) := rfl

/-- Weak solution on a half-open interval $[0, T^*)$ with $T^* \in (0, \infty]$: for every
$0 < T < T^*$, there exists $u_t$ such that `(u, u_t)` is a weak solution on $[0, T]$. -/
def IsWeakSolutionIco {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    (u₀ : W1p0 volume Ω 2) (u : ℝ → W1p0 volume Ω 2) (Tstar : ℝ≥0∞) : Prop :=
  0 < Tstar ∧
  ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tstar →
    ∃ u_t : ℝ → W1p0 volume Ω 2, IsWeakSolutionOn Ω p k u₀ u u_t T

/-- Definitional unfolding of `IsWeakSolutionIco`. -/
lemma isWeakSolutionIco_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    (u₀ : W1p0 volume Ω 2) (u : ℝ → W1p0 volume Ω 2) (Tstar : ℝ≥0∞) :
    IsWeakSolutionIco Ω p k u₀ u Tstar =
      (0 < Tstar ∧
      ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tstar →
        ∃ u_t : ℝ → W1p0 volume Ω 2, IsWeakSolutionOn Ω p k u₀ u u_t T) := rfl

/-- Maximal weak solution to `(P)` on $[0, T^*)$ with $T^* \in (0, \infty]$ (Definition 1.2 &
Proposition 2.3): $u$ is a weak solution on $[0, T^*)$ and cannot be extended
to a weak solution on any strictly larger interval $[0, T']$ with $T^* < T'$. -/
def IsMaximalWeakSolution {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    (u₀ : W1p0 volume Ω 2) (u : ℝ → W1p0 volume Ω 2) (Tstar : ℝ≥0∞) : Prop :=
  IsWeakSolutionIco Ω p k u₀ u Tstar ∧
  ∀ (T' : ℝ) (v v_t : ℝ → W1p0 volume Ω 2),
    0 < T' → Tstar < ENNReal.ofReal T' →
    IsWeakSolutionOn Ω p k u₀ v v_t T' →
    ¬ (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → v t = u t)

/-- Definitional unfolding of `IsMaximalWeakSolution`. -/
lemma isMaximalWeakSolution_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    (u₀ : W1p0 volume Ω 2) (u : ℝ → W1p0 volume Ω 2) (Tstar : ℝ≥0∞) :
    IsMaximalWeakSolution Ω p k u₀ u Tstar =
      (IsWeakSolutionIco Ω p k u₀ u Tstar ∧
      ∀ (T' : ℝ) (v v_t : ℝ → W1p0 volume Ω 2),
        0 < T' → Tstar < ENNReal.ofReal T' →
        IsWeakSolutionOn Ω p k u₀ v v_t T' →
        ¬ (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → v t = u t)) := rfl

/-- $C^1([0, T^*); W^{1,2}_0(\Omega))$ representative of a weak solution to `(P)` on a finite
interval $[0, T^*)$ (as obtained by Proposition 2.3). -/
def IsWeakSolution {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    (u₀ : W1p0 volume Ω 2) (u u_t : ℝ → W1p0 volume Ω 2) (Tstar : ℝ) : Prop :=
  0 < Tstar ∧
  u 0 = u₀ ∧
  (∀ t ∈ Ico 0 Tstar, HasDerivAt u (u_t t) t) ∧
  ContinuousOn u_t (Ico 0 Tstar) ∧
  (∀ t ∈ Ico 0 Tstar, SatisfiesWeakEqAt Ω p k (u t) (u_t t) t)

/-- Definitional unfolding of `IsWeakSolution`. -/
lemma isWeakSolution_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    (u₀ : W1p0 volume Ω 2) (u u_t : ℝ → W1p0 volume Ω 2) (Tstar : ℝ) :
    IsWeakSolution Ω p k u₀ u u_t Tstar =
      (0 < Tstar ∧
      u 0 = u₀ ∧
      (∀ t ∈ Ico 0 Tstar, HasDerivAt u (u_t t) t) ∧
      ContinuousOn u_t (Ico 0 Tstar) ∧
      (∀ t ∈ Ico 0 Tstar, SatisfiesWeakEqAt Ω p k (u t) (u_t t) t)) := rfl

/-- A maximal weak solution on $[0, T^*)$ is global when $T^* = \infty$ (Definition 1.2). -/
def IsGlobalSolution (Tstar : ℝ≥0∞) : Prop :=
  Tstar = ⊤

/-- Definitional unfolding of `IsGlobalSolution`. -/
lemma isGlobalSolution_def (Tstar : ℝ≥0∞) :
    IsGlobalSolution Tstar = (Tstar = ⊤) := rfl

/-- Finite-time blow-up at $T^* \in (0, \infty)$ in the natural Hilbert energy $L(t)$
(Definition 1.2, `\eqref{eq:blowup}`):
$\limsup_{t \to (T^*)^-} L(t) = \infty$. -/
def BlowsUpAt {n : ℕ} (hn : 3 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : ℝ → W1p0 volume Ω 2) (Tstar : ℝ) : Prop :=
  0 < Tstar ∧
  Filter.limsup
    (fun t ↦ (normEnergyFunctional hn (u t) : EReal))
    (nhdsWithin Tstar (Iio Tstar)) = ⊤

/-- Definitional unfolding of `BlowsUpAt`. -/
lemma blowsUpAt_def {n : ℕ} (hn : 3 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : ℝ → W1p0 volume Ω 2) (Tstar : ℝ) :
    BlowsUpAt hn u Tstar =
      (0 < Tstar ∧
      Filter.limsup
        (fun t ↦ (normEnergyFunctional hn (u t) : EReal))
        (nhdsWithin Tstar (Iio Tstar)) = ⊤) := rfl

end Papers.arxiv_2506_04498
