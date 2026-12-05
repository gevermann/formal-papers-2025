module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Handan Oztekin, "A review on
   the Vn-slant helices in lightlike cone Qn+1 En+2", arXiv:2510.20396,
   https://arxiv.org/abs/2510.20396. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_20396.LightlikeCone
public import Papers.arxiv_2510_20396.ConeFrenet
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $V_n$-Slant Helices, Harmonic Curvature Functions, and Axis Representation

This module builds on `VnSlantHelix`, `IsVnSlantHelix`, `frameCoeff`, and
`VnSlantHelix.harmonicCurv` from `Papers.arxiv_2510_20396.Defs` to formalize the
frame-projection differential and integral equations (3.2)–(3.8), the harmonic curvature relations
and downward recurrence of Definition 2 and eqs. (3.9)–(3.24), and Theorem 1 (the representation
of the constant axis vector field $W$, eq. (3.25), including both the $n = 2$ and full $n \ge 3$
expansions) from Section 3 of Almaz and Öztekin (`arXiv:2510.20396`).

## Main declarations

* `frameCoeff_decomp`, `deriv_frameCoeff_one`, `deriv_frameCoeff_two`, `deriv_frameCoeff_mid`,
  `deriv_frameCoeff_V_last`, `deriv_frameCoeff_last`, `frameCoeff_one_integral`,
  `frameCoeff_two_integral`, `frameCoeff_mid_integral`, `frameCoeff_V_last_integral`,
  `frameCoeff_last_integral`, `frameCoeff_decomp_integral`:
  frame expansion (eq. (3.2)) and differential and integral relations for $\eta_1, \dots,
  \eta_{n+2}$ (eqs. (3.4)–(3.8)).
* `VnSlantHelix.harmonicCurv_two`, `VnSlantHelix.inner_x_W_eq`, `VnSlantHelix.inner_V_W_eq`,
  `VnSlantHelix.inner_y_W_eq`, `VnSlantHelix.inner_V_pred_W_eq`, `VnSlantHelix.harmonicCurv_n_eq`,
  `VnSlantHelix.harmonicCurv_one_of_n_eq_two`, `VnSlantHelix.harmonicCurv_recurrence`,
  `VnSlantHelix.frameCoeff_one_eq_harmonicCurv`, `VnSlantHelix.frameCoeff_V_eq_harmonicCurv`,
  `VnSlantHelix.frameCoeff_last_eq_harmonicCurv`:
  relations, eq. (3.11), downward recurrence, and eqs. (3.23)–(3.24) for the harmonic curvature
  functions.
* `VnSlantHelix.axis_eq_harmonicCurv`, `VnSlantHelix.axis_eq_harmonicCurv_of_n_eq_two`,
  `VnSlantHelix.axis_eq_harmonicCurv_recurrence`, `VnSlantHelix.axis_eq_harmonicCurv_of_three_le`:
  representation of the axis $W$ in terms of the harmonic curvature functions (Theorem 1,
  eq. (3.25), including the $n = 2$ and full $n \ge 3$ expansions).

## Source correspondence

* Section 3, Definition 1, eqs. (3.1)–(3.8), Definition 2, eqs. (3.9)–(3.25), and Theorem 1
  (`Vn_slant_helices_Curves_in_Lightlike_Cone_n-Space.tex`).

## Formalization notes

* In eq. (3.5), the source writes $+\tau_i(\eta_{i+2} + \eta_1)$ for all $1 \le i \le n$; from
  eq. (2.2), $-y(s)$ enters only $V_1'(s)$, so $-\eta_1$ appears only for $i = 1$.
* In eq. (3.17), eq. (3.22), Definition 2, and Theorem 1, the source writes $H_{n-2}$ where
  $\langle y, W \rangle = H_{n+2} \langle V_1, W \rangle$ (as written in eq. (3.23c)) yields
  $H_{n+2}$, and $H_1 = \tau_1 / \kappa_2$ holds specifically in the case $n = 2$ (eq. (3.12))
  rather than for general $n \ge 3$ (where eq. (3.11) gives $H_n = (\kappa_n / \tau_{n-1}) H_1$
  and the downward recurrence holds for $2 \le m < n$). Both the general formulas and the $n = 2$
  and $n \ge 3$ specializations are proved here, with counterexamples recorded in `README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2510_20396

open Finset intervalIntegral

/-- Frame expansion of $W$ in terms of $\eta_1, \dots, \eta_{n+2}$ (eq. (3.2)). -/
theorem frameCoeff_decomp {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)
    (W : Fin (n + 2) → ℝ) (s : ℝ) :
    W = frameCoeff C W 1 s • C.x s + frameCoeff C W (n + 2) s • C.y s +
      ∑ i : Fin n, frameCoeff C W (i.1 + 2) s • C.V i s := by
  simp only [frameCoeff_one, frameCoeff_last, frameCoeff_V]
  exact (C.frame s).decomp W

/-- Differential equation for $\eta_1$ (eq. (3.4)):
$\eta_1' = -\sum_{i=1}^n \kappa_i \eta_{i+1}$. -/
theorem deriv_frameCoeff_one {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)
    (W : Fin (n + 2) → ℝ) {s : ℝ} (hs : s ∈ I) :
    deriv (frameCoeff C W 1) s = -∑ i : Fin n, C.κ i s * frameCoeff C W (i.1 + 2) s := by
  have heq : frameCoeff C W 1 = fun t ↦ lorentzInner n W (C.y t) := by
    ext t
    exact frameCoeff_one C W t
  rw [heq, C.deriv_inner_W_y W hs]
  simp only [frameCoeff_V]

/-- Differential equation for $\eta_2$ (eq. (3.5) for $i = 1$):
$\eta_2' = \kappa_1 \eta_{n+2} - \eta_1 + \tau_1 \eta_3$. -/
theorem deriv_frameCoeff_two {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)
    (W : Fin (n + 2) → ℝ) {s : ℝ} (hs : s ∈ I) :
    deriv (frameCoeff C W 2) s =
      C.κ ⟨0, by have := C.dim_ge_two; omega⟩ s * frameCoeff C W (n + 2) s -
        frameCoeff C W 1 s +
        C.τ ⟨0, by have := C.dim_ge_two; omega⟩ s * frameCoeff C W 3 s := by
  have hn := C.dim_ge_two
  have heq : frameCoeff C W 2 = fun t ↦ lorentzInner n W (C.V ⟨0, by omega⟩ t) := by
    ext t
    simpa using frameCoeff_V C W ⟨0, by omega⟩ t
  rw [heq, C.deriv_inner_W_V_first W hs, frameCoeff_last, frameCoeff_one]
  have h3 : frameCoeff C W 3 s = lorentzInner n W (C.V ⟨1, by omega⟩ s) := by
    simpa using frameCoeff_V C W ⟨1, by omega⟩ s
  rw [h3]

/-- Differential equation for $\eta_{i+2}$ ($1 \le i < n - 1$, repaired eq. (3.5)):
$\eta_{i+2}' = \kappa_{i+1} \eta_{n+2} - \tau_i \eta_{i+1} + \tau_{i+1} \eta_{i+3}$. -/
theorem deriv_frameCoeff_mid {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)
    (W : Fin (n + 2) → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) {s : ℝ} (hs : s ∈ I) :
    deriv (frameCoeff C W (i + 2)) s =
      C.κ ⟨i, by omega⟩ s * frameCoeff C W (n + 2) s -
        C.τ ⟨i - 1, by omega⟩ s * frameCoeff C W (i + 1) s +
        C.τ ⟨i, by omega⟩ s * frameCoeff C W (i + 3) s := by
  have heq : frameCoeff C W (i + 2) = fun t ↦ lorentzInner n W (C.V ⟨i, by omega⟩ t) := by
    ext t
    exact frameCoeff_V C W ⟨i, by omega⟩ t
  rw [heq, C.deriv_inner_W_V_mid W i hi1 hi2 hs, frameCoeff_last]
  have hprev : frameCoeff C W (i + 1) s = lorentzInner n W (C.V ⟨i - 1, by omega⟩ s) := by
    have hidx : i - 1 + 2 = i + 1 := by omega
    simpa [hidx] using frameCoeff_V C W ⟨i - 1, by omega⟩ s
  have hnext : frameCoeff C W (i + 3) s = lorentzInner n W (C.V ⟨i + 1, by omega⟩ s) := by
    have hidx : i + 1 + 2 = i + 3 := by omega
    simpa [hidx] using frameCoeff_V C W ⟨i + 1, by omega⟩ s
  rw [hprev, hnext]

/-- Differential equation for $\eta_{n+1}$ (repaired eq. (3.5) for $i = n$):
$\eta_{n+1}' = \kappa_n \eta_{n+2} - \tau_{n-1} \eta_n$. -/
theorem deriv_frameCoeff_V_last {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)
    (W : Fin (n + 2) → ℝ) {s : ℝ} (hs : s ∈ I) :
    deriv (frameCoeff C W (n + 1)) s =
      C.κ ⟨n - 1, by have := C.dim_ge_two; omega⟩ s * frameCoeff C W (n + 2) s -
        C.τ ⟨n - 2, by have := C.dim_ge_two; omega⟩ s * frameCoeff C W n s := by
  have hn := C.dim_ge_two
  have heq : frameCoeff C W (n + 1) = fun t ↦ lorentzInner n W (C.V ⟨n - 1, by omega⟩ t) := by
    ext t
    have hidx : n - 1 + 2 = n + 1 := by omega
    simpa [hidx] using frameCoeff_V C W ⟨n - 1, by omega⟩ t
  rw [heq, C.deriv_inner_W_V_last W hs, frameCoeff_last]
  have hprev : frameCoeff C W n s = lorentzInner n W (C.V ⟨n - 2, by omega⟩ s) := by
    have hidx : n - 2 + 2 = n := by omega
    simpa [hidx] using frameCoeff_V C W ⟨n - 2, by omega⟩ s
  rw [hprev]

/-- Differential equation for $\eta_{n+2}$ (eq. (3.6)): $\eta_{n+2}' = \eta_2$. -/
theorem deriv_frameCoeff_last {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)
    (W : Fin (n + 2) → ℝ) {s : ℝ} (hs : s ∈ I) :
    deriv (frameCoeff C W (n + 2)) s = frameCoeff C W 2 s := by
  have hn := C.dim_ge_two
  have heq : frameCoeff C W (n + 2) = fun t ↦ lorentzInner n W (C.x t) := by
    ext t
    exact frameCoeff_last C W t
  rw [heq, C.deriv_inner_W_x W hs]
  simpa using (frameCoeff_V C W ⟨0, by omega⟩ s).symm

/-- Integral relation for $\eta_1$ on $[a, s] \subseteq I$ (eq. (3.7a)):
$\eta_1(s) - \eta_1(a) = \int_a^s \left(-\sum_{i=1}^n \kappa_i(t) \eta_{i+1}(t)\right)\,dt$. -/
theorem frameCoeff_one_integral {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)
    (W : Fin (n + 2) → ℝ) {a s : ℝ} (has : Set.uIcc a s ⊆ I)
    (hcont : ContinuousOn
      (fun t ↦ -∑ i : Fin n, C.κ i t * frameCoeff C W (i.1 + 2) t) (Set.uIcc a s)) :
    (∫ t in a..s, (-∑ i : Fin n, C.κ i t * frameCoeff C W (i.1 + 2) t)) =
      frameCoeff C W 1 s - frameCoeff C W 1 a := by
  refine integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) (hcont.intervalIntegrable)
  have htI : t ∈ I := has ht
  have hd : DifferentiableAt ℝ (frameCoeff C W 1) t := by
    have heq : frameCoeff C W 1 = fun u ↦ lorentzInner n W (C.y u) := by
      ext u; exact frameCoeff_one C W u
    rw [heq]
    exact (hasDerivAt_lorentzInner_right W (C.y_differentiableAt htI)).differentiableAt
  rw [← deriv_frameCoeff_one C W htI]
  exact hd.hasDerivAt

/-- Integral relation for $\eta_2$ on $[a, s] \subseteq I$ (eq. (3.7b) for $i = 1$):
$\eta_2(s) - \eta_2(a) = \int_a^s (\kappa_1(t) \eta_{n+2}(t) - \eta_1(t) + \tau_1(t)
\eta_3(t))\,dt$.
-/
theorem frameCoeff_two_integral {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)
    (W : Fin (n + 2) → ℝ) {a s : ℝ} (has : Set.uIcc a s ⊆ I)
    (hcont : ContinuousOn
      (fun t ↦ C.κ ⟨0, by have := C.dim_ge_two; omega⟩ t * frameCoeff C W (n + 2) t -
        frameCoeff C W 1 t +
        C.τ ⟨0, by have := C.dim_ge_two; omega⟩ t * frameCoeff C W 3 t) (Set.uIcc a s)) :
    (∫ t in a..s,
      (C.κ ⟨0, by have := C.dim_ge_two; omega⟩ t * frameCoeff C W (n + 2) t -
        frameCoeff C W 1 t +
        C.τ ⟨0, by have := C.dim_ge_two; omega⟩ t * frameCoeff C W 3 t)) =
      frameCoeff C W 2 s - frameCoeff C W 2 a := by
  have hn := C.dim_ge_two
  refine integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) (hcont.intervalIntegrable)
  have htI : t ∈ I := has ht
  have hd : DifferentiableAt ℝ (frameCoeff C W 2) t := by
    have heq : frameCoeff C W 2 = fun u ↦ lorentzInner n W (C.V ⟨0, by omega⟩ u) := by
      ext u; simpa using frameCoeff_V C W ⟨0, by omega⟩ u
    rw [heq]
    exact
      (hasDerivAt_lorentzInner_right W (C.V_differentiableAt ⟨0, by omega⟩ htI)).differentiableAt
  rw [← deriv_frameCoeff_two C W htI]
  exact hd.hasDerivAt

/-- Integral relation for $\eta_{i+2}$ on $[a, s] \subseteq I$ ($1 \le i < n - 1$, repaired
eq. (3.7b)):
$\eta_{i+2}(s) - \eta_{i+2}(a) = \int_a^s (\kappa_{i+1}(t) \eta_{n+2}(t) - \tau_i(t) \eta_{i+1}(t) +
\tau_{i+1}(t) \eta_{i+3}(t))\,dt$. -/
theorem frameCoeff_mid_integral {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)
    (W : Fin (n + 2) → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) {a s : ℝ}
    (has : Set.uIcc a s ⊆ I)
    (hcont : ContinuousOn
      (fun t ↦ C.κ ⟨i, by omega⟩ t * frameCoeff C W (n + 2) t -
        C.τ ⟨i - 1, by omega⟩ t * frameCoeff C W (i + 1) t +
        C.τ ⟨i, by omega⟩ t * frameCoeff C W (i + 3) t) (Set.uIcc a s)) :
    (∫ t in a..s,
      (C.κ ⟨i, by omega⟩ t * frameCoeff C W (n + 2) t -
        C.τ ⟨i - 1, by omega⟩ t * frameCoeff C W (i + 1) t +
        C.τ ⟨i, by omega⟩ t * frameCoeff C W (i + 3) t)) =
      frameCoeff C W (i + 2) s - frameCoeff C W (i + 2) a := by
  refine integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) (hcont.intervalIntegrable)
  have htI : t ∈ I := has ht
  have hd : DifferentiableAt ℝ (frameCoeff C W (i + 2)) t := by
    have heq : frameCoeff C W (i + 2) = fun u ↦ lorentzInner n W (C.V ⟨i, by omega⟩ u) := by
      ext u; exact frameCoeff_V C W ⟨i, by omega⟩ u
    rw [heq]
    exact
      (hasDerivAt_lorentzInner_right W (C.V_differentiableAt ⟨i, by omega⟩ htI)).differentiableAt
  rw [← deriv_frameCoeff_mid C W i hi1 hi2 htI]
  exact hd.hasDerivAt

/-- Integral relation for $\eta_{n+1}$ on $[a, s] \subseteq I$ (repaired eq. (3.7b) for $i = n$):
$\eta_{n+1}(s) - \eta_{n+1}(a) = \int_a^s (\kappa_n(t) \eta_{n+2}(t) - \tau_{n-1}(t)
\eta_n(t))\,dt$.
-/
theorem frameCoeff_V_last_integral {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)
    (W : Fin (n + 2) → ℝ) {a s : ℝ} (has : Set.uIcc a s ⊆ I)
    (hcont : ContinuousOn
      (fun t ↦ C.κ ⟨n - 1, by have := C.dim_ge_two; omega⟩ t * frameCoeff C W (n + 2) t -
        C.τ ⟨n - 2, by have := C.dim_ge_two; omega⟩ t * frameCoeff C W n t) (Set.uIcc a s)) :
    (∫ t in a..s,
      (C.κ ⟨n - 1, by have := C.dim_ge_two; omega⟩ t * frameCoeff C W (n + 2) t -
        C.τ ⟨n - 2, by have := C.dim_ge_two; omega⟩ t * frameCoeff C W n t)) =
      frameCoeff C W (n + 1) s - frameCoeff C W (n + 1) a := by
  have hn := C.dim_ge_two
  refine integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) (hcont.intervalIntegrable)
  have htI : t ∈ I := has ht
  have hd : DifferentiableAt ℝ (frameCoeff C W (n + 1)) t := by
    have heq : frameCoeff C W (n + 1) = fun u ↦ lorentzInner n W (C.V ⟨n - 1, by omega⟩ u) := by
      ext u
      have hidx : n - 1 + 2 = n + 1 := by omega
      simpa [hidx] using frameCoeff_V C W ⟨n - 1, by omega⟩ u
    rw [heq]
    exact
      (hasDerivAt_lorentzInner_right W
        (C.V_differentiableAt ⟨n - 1, by omega⟩ htI)).differentiableAt
  rw [← deriv_frameCoeff_V_last C W htI]
  exact hd.hasDerivAt

/-- Integral relation for $\eta_{n+2}$ on $[a, s] \subseteq I$ (eq. (3.7c)):
$\eta_{n+2}(s) - \eta_{n+2}(a) = \int_a^s \eta_2(t)\,dt$. -/
theorem frameCoeff_last_integral {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)
    (W : Fin (n + 2) → ℝ) {a s : ℝ} (has : Set.uIcc a s ⊆ I)
    (hcont : ContinuousOn (frameCoeff C W 2) (Set.uIcc a s)) :
    (∫ t in a..s, frameCoeff C W 2 t) = frameCoeff C W (n + 2) s - frameCoeff C W (n + 2) a := by
  refine integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) (hcont.intervalIntegrable)
  have htI : t ∈ I := has ht
  have hd : DifferentiableAt ℝ (frameCoeff C W (n + 2)) t := by
    have heq : frameCoeff C W (n + 2) = fun u ↦ lorentzInner n W (C.x u) := by
      ext u; exact frameCoeff_last C W u
    rw [heq]
    exact (hasDerivAt_lorentzInner_right W (C.x_differentiableAt htI)).differentiableAt
  rw [← deriv_frameCoeff_last C W htI]
  exact hd.hasDerivAt

/-- Integral frame expansion of $W$ at $s$ from initial point $a$ (eq. (3.8)):
substituting eqs. (3.7a) and (3.7c) into eq. (3.2) expresses $W$ at $s$ via the integrals of
$-\sum_{i=1}^n \kappa_i \eta_{i+1}$ and $\eta_2$ over $[a, s]$. -/
theorem frameCoeff_decomp_integral {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)
    (W : Fin (n + 2) → ℝ) {a s : ℝ} (has : Set.uIcc a s ⊆ I)
    (hcont1 : ContinuousOn
      (fun t ↦ -∑ i : Fin n, C.κ i t * frameCoeff C W (i.1 + 2) t) (Set.uIcc a s))
    (hcont2 : ContinuousOn (frameCoeff C W 2) (Set.uIcc a s)) :
    W =
      (frameCoeff C W 1 a +
        ∫ t in a..s, (-∑ i : Fin n, C.κ i t * frameCoeff C W (i.1 + 2) t)) • C.x s +
      (frameCoeff C W (n + 2) a + ∫ t in a..s, frameCoeff C W 2 t) • C.y s +
      ∑ i : Fin n, frameCoeff C W (i.1 + 2) s • C.V i s := by
  have h1 : frameCoeff C W 1 s =
      frameCoeff C W 1 a + ∫ t in a..s, (-∑ i : Fin n, C.κ i t * frameCoeff C W (i.1 + 2) t) := by
    linarith [frameCoeff_one_integral C W has hcont1]
  have h2 : frameCoeff C W (n + 2) s =
      frameCoeff C W (n + 2) a + ∫ t in a..s, frameCoeff C W 2 t := by
    linarith [frameCoeff_last_integral C W has hcont2]
  conv_lhs => rw [frameCoeff_decomp C W s]
  rw [h1, h2]

namespace VnSlantHelix

variable {n : ℕ} {I : Set ℝ} {C : LightlikeConeFrenetCurve n I} (H : VnSlantHelix C)

/-- $H_2(s) = 1$ identically whenever $\langle V_1(s), W \rangle \ne 0$. -/
theorem harmonicCurv_two {s : ℝ}
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    H.harmonicCurv 2 s = 1 := by
  have hn := C.dim_ge_two
  have h := H.harmonicCurv_V ⟨0, by omega⟩ s
  rw [zero_add] at h
  exact h.trans (div_self hη₂)

/-- Eq. (3.23a): $\langle x(s), W \rangle = H_1(s) \langle V_1(s), W \rangle$. -/
theorem inner_x_W_eq {s : ℝ}
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    lorentzInner n (C.x s) H.W =
      H.harmonicCurv 1 s * lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W := by
  rw [H.harmonicCurv_one, div_mul_cancel₀ _ hη₂]

/-- Eq. (3.23b): $\langle V_{i+1}(s), W \rangle = H_{i+2}(s) \langle V_1(s), W \rangle$. -/
theorem inner_V_W_eq (i : Fin n) {s : ℝ}
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    lorentzInner n (C.V i s) H.W =
      H.harmonicCurv (i.1 + 2) s *
        lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W := by
  rw [H.harmonicCurv_V, div_mul_cancel₀ _ hη₂]

/-- Eq. (3.23c): $\langle y(s), W \rangle = H_{n+2}(s) \langle V_1(s), W \rangle$. -/
theorem inner_y_W_eq {s : ℝ}
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    lorentzInner n (C.y s) H.W =
      H.harmonicCurv (n + 2) s *
        lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W := by
  rw [H.harmonicCurv_last, div_mul_cancel₀ _ hη₂]

/-- Eq. (3.11): differentiating the slant condition $\langle V_n(s), W \rangle = \eta_{n+1}$ yields
$\langle V_{n-1}(s), W \rangle = \frac{\kappa_n(s)}{\tau_{n-1}(s)} \langle x(s), W \rangle$. -/
theorem inner_V_pred_W_eq {s : ℝ} (hs : s ∈ I) :
    lorentzInner n (C.V ⟨n - 2, by have := C.dim_ge_two; omega⟩ s) H.W =
      (C.κ ⟨n - 1, by have := C.dim_ge_two; omega⟩ s /
        C.τ ⟨n - 2, by have := C.dim_ge_two; omega⟩ s) *
        lorentzInner n (C.x s) H.W := by
  have hn := C.dim_ge_two
  have hconst : (fun t ↦ lorentzInner n (C.V ⟨n - 1, by omega⟩ t) H.W) =ᶠ[nhds s]
      (fun _ ↦ H.η_last) := by
    filter_upwards [H.hI.mem_nhds hs] with t ht
    exact H.V_last_inner_W t ht
  have hderiv0 : deriv (fun t ↦ lorentzInner n (C.V ⟨n - 1, by omega⟩ t) H.W) s = 0 := by
    rw [hconst.deriv_eq, deriv_const]
  have hfrenet : deriv (fun t ↦ lorentzInner n (C.V ⟨n - 1, by omega⟩ t) H.W) s =
      C.κ ⟨n - 1, by omega⟩ s * lorentzInner n (C.x s) H.W -
        C.τ ⟨n - 2, by omega⟩ s * lorentzInner n (C.V ⟨n - 2, by omega⟩ s) H.W := by
    simpa only [lorentzInner_symm] using C.deriv_inner_W_V_last H.W hs
  have hrel : C.τ ⟨n - 2, by omega⟩ s * lorentzInner n (C.V ⟨n - 2, by omega⟩ s) H.W =
      C.κ ⟨n - 1, by omega⟩ s * lorentzInner n (C.x s) H.W := by
    linarith
  have hτ := H.τ_ne_zero ⟨n - 2, by omega⟩ hs
  field_simp [hτ]
  linarith

/-- Eq. (3.11) in harmonic-curvature form:
$H_n(s) = \frac{\kappa_n(s)}{\tau_{n-1}(s)} H_1(s)$. -/
theorem harmonicCurv_n_eq {s : ℝ} (hs : s ∈ I) :
    H.harmonicCurv n s =
      (C.κ ⟨n - 1, by have := C.dim_ge_two; omega⟩ s /
        C.τ ⟨n - 2, by have := C.dim_ge_two; omega⟩ s) *
        H.harmonicCurv 1 s := by
  have hn := C.dim_ge_two
  have hHn : H.harmonicCurv n s =
      lorentzInner n (C.V ⟨n - 2, by omega⟩ s) H.W /
        lorentzInner n (C.V ⟨0, by omega⟩ s) H.W := by
    have hidx : n - 2 + 2 = n := by omega
    simpa [hidx] using H.harmonicCurv_V ⟨n - 2, by omega⟩ s
  rw [hHn, H.harmonicCurv_one, H.inner_V_pred_W_eq hs]
  ring

/-- Eqs. (3.12)–(3.13): for $n = 2$, combining $H_2 = 1$ with $H_2 = (\kappa_2 / \tau_1) H_1$
gives $H_1(s) = \tau_1(s) / \kappa_2(s)$. -/
theorem harmonicCurv_one_of_n_eq_two (hn2 : n = 2) {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    H.harmonicCurv 1 s =
      C.τ ⟨0, by omega⟩ s / C.κ ⟨1, by omega⟩ s := by
  have h2 := H.harmonicCurv_n_eq hs
  subst hn2
  rw [H.harmonicCurv_two hη₂] at h2
  have hκ := H.κ_ne_zero ⟨1, by omega⟩ hs
  have hτ := H.τ_ne_zero ⟨0, by omega⟩ hs
  field_simp [hκ, hτ] at h2 ⊢
  linarith

/-- Downward recurrence for the harmonic curvature functions (repaired Definition 2 / eq. (3.22)):
for $2 \le m < n$ and $\langle V_1(s), W \rangle \ne 0$,
$$H_m(s) = \frac{1}{\tau_{m-1}(s)}\Bigl(\tau_m(s) H_{m+2}(s) + \kappa_m(s) H_1(s) - H_{m+1}'(s)
  + H_{m+1}(s)\bigl(H_{n+2}(s) - \tau_1(s) H_3(s) - \kappa_1(s) H_1(s)\bigr)\Bigr).$$ -/
theorem harmonicCurv_recurrence (m : ℕ) (hm1 : 2 ≤ m) (hm2 : m < n) {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    H.harmonicCurv m s =
      (1 / C.τ ⟨m - 2, by omega⟩ s) *
        (C.τ ⟨m - 1, by omega⟩ s * H.harmonicCurv (m + 2) s +
          C.κ ⟨m - 1, by omega⟩ s * H.harmonicCurv 1 s -
          deriv (H.harmonicCurv (m + 1)) s +
          H.harmonicCurv (m + 1) s *
            (H.harmonicCurv (n + 2) s -
              C.τ ⟨0, by have := C.dim_ge_two; omega⟩ s * H.harmonicCurv 3 s -
              C.κ ⟨0, by have := C.dim_ge_two; omega⟩ s * H.harmonicCurv 1 s)) := by
  have hn := C.dim_ge_two
  let f : ℝ → ℝ := fun t ↦ lorentzInner n (C.V ⟨m - 1, by omega⟩ t) H.W
  let g : ℝ → ℝ := fun t ↦ lorentzInner n (C.V ⟨0, by omega⟩ t) H.W
  have hf_diff : DifferentiableAt ℝ f s :=
    (hasDerivAt_lorentzInner_left H.W (C.V_differentiableAt ⟨m - 1, by omega⟩ hs)).differentiableAt
  have hg_diff : DifferentiableAt ℝ g s :=
    (hasDerivAt_lorentzInner_left H.W (C.V_differentiableAt ⟨0, by omega⟩ hs)).differentiableAt
  have hquot_eq : H.harmonicCurv (m + 1) = fun t ↦ f t / g t := by
    ext t
    have hidx : m - 1 + 2 = m + 1 := by omega
    simpa [f, g, hidx] using H.harmonicCurv_V ⟨m - 1, by omega⟩ t
  have hquot_deriv : deriv (H.harmonicCurv (m + 1)) s =
      (deriv f s * g s - f s * deriv g s) / g s ^ 2 := by
    rw [hquot_eq]
    exact (hf_diff.hasDerivAt.div hg_diff.hasDerivAt hη₂).deriv
  have hmid : m - 1 + 1 < n := by omega
  have hf_deriv : deriv f s =
      C.κ ⟨m - 1, by omega⟩ s * lorentzInner n (C.x s) H.W -
        C.τ ⟨m - 2, by omega⟩ s * lorentzInner n (C.V ⟨m - 2, by omega⟩ s) H.W +
        C.τ ⟨m - 1, by omega⟩ s * lorentzInner n (C.V ⟨m, by omega⟩ s) H.W := by
    have h0 := C.deriv_inner_W_V_mid H.W (m - 1) (by omega) hmid hs
    have hidx1 : (⟨m - 1 - 1, by omega⟩ : Fin n) = ⟨m - 2, by omega⟩ := by
      ext; dsimp; omega
    have hidx2 : (⟨m - 1 + 1, hmid⟩ : Fin n) = ⟨m, hm2⟩ := by
      ext; dsimp; omega
    simp only [hidx1, hidx2, lorentzInner_symm n H.W] at h0
    exact h0
  have hg_deriv : deriv g s =
      C.κ ⟨0, by omega⟩ s * lorentzInner n (C.x s) H.W -
        lorentzInner n (C.y s) H.W +
        C.τ ⟨0, by omega⟩ s * lorentzInner n (C.V ⟨1, by omega⟩ s) H.W := by
    simpa [g, lorentzInner_symm] using C.deriv_inner_W_V_first H.W hs
  have hHm : H.harmonicCurv m s = lorentzInner n (C.V ⟨m - 2, by omega⟩ s) H.W / g s := by
    have hidx : m - 2 + 2 = m := by omega
    simpa [g, hidx] using H.harmonicCurv_V ⟨m - 2, by omega⟩ s
  have hHm1 : H.harmonicCurv (m + 1) s = f s / g s := by
    rw [hquot_eq]
  have hHm2 : H.harmonicCurv (m + 2) s = lorentzInner n (C.V ⟨m, by omega⟩ s) H.W / g s := by
    simpa [g] using H.harmonicCurv_V ⟨m, by omega⟩ s
  have hH3 : H.harmonicCurv 3 s = lorentzInner n (C.V ⟨1, by omega⟩ s) H.W / g s := by
    simpa [g] using H.harmonicCurv_V ⟨1, by omega⟩ s
  have hτ := H.τ_ne_zero ⟨m - 2, by omega⟩ hs
  rw [hHm, hHm1, hHm2, hH3, H.harmonicCurv_one, H.harmonicCurv_last, hquot_deriv,
    hf_deriv, hg_deriv]
  dsimp only [f, g]
  field_simp [hη₂, hτ]
  ring

/-- Eq. (3.24a): $\eta_1(s) = \langle W, y(s) \rangle = H_{n+2}(s) \langle V_1(s), W \rangle$. -/
theorem frameCoeff_one_eq_harmonicCurv {s : ℝ}
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    frameCoeff C H.W 1 s =
      H.harmonicCurv (n + 2) s *
        lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W := by
  rw [frameCoeff_one, lorentzInner_symm, H.inner_y_W_eq hη₂]

/-- Eq. (3.24b): $\eta_{i+2}(s) = \langle W, V_{i+1}(s) \rangle =
H_{i+2}(s) \langle V_1(s), W \rangle$. -/
theorem frameCoeff_V_eq_harmonicCurv (i : Fin n) {s : ℝ}
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    frameCoeff C H.W (i.1 + 2) s =
      H.harmonicCurv (i.1 + 2) s *
        lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W := by
  rw [frameCoeff_V, lorentzInner_symm, H.inner_V_W_eq i hη₂]

/-- Eq. (3.24c): $\eta_{n+2}(s) = \langle W, x(s) \rangle = H_1(s) \langle V_1(s), W \rangle$. -/
theorem frameCoeff_last_eq_harmonicCurv {s : ℝ}
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    frameCoeff C H.W (n + 2) s =
      H.harmonicCurv 1 s *
        lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W := by
  rw [frameCoeff_last, lorentzInner_symm, H.inner_x_W_eq hη₂]

/-- **Theorem 1 (eq. (3.25))**: For a $V_n$-slant helix $\varkappa : I \to \mathbb{Q}^{n+1}
\subset E_1^{n+2}$ with constant unit axis $W$ and $\langle V_1(s), W \rangle \ne 0$, the axis
$W$ is expressed in terms of the harmonic curvature functions by
$$W = \langle V_1(s), W \rangle \left( H_{n+2}(s) x(s) + H_1(s) y(s) +
  \sum_{i=1}^n H_{i+1}(s) V_i(s) \right).$$ -/
theorem axis_eq_harmonicCurv {s : ℝ}
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    H.W = lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W •
      (H.harmonicCurv (n + 2) s • C.x s + H.harmonicCurv 1 s • C.y s +
        ∑ i : Fin n, H.harmonicCurv (i.1 + 2) s • C.V i s) := by
  have hV : ∀ i : Fin n, frameCoeff C H.W (i.1 + 2) s =
      H.harmonicCurv (i.1 + 2) s *
        lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W :=
    fun i ↦ H.frameCoeff_V_eq_harmonicCurv i hη₂
  conv_lhs => rw [frameCoeff_decomp C H.W s]
  rw [H.frameCoeff_one_eq_harmonicCurv hη₂, H.frameCoeff_last_eq_harmonicCurv hη₂]
  simp only [hV, smul_add, Finset.smul_sum, smul_smul]
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; ring

/-- Expanded form of **Theorem 1** for $n = 2$ (where $H_1 = \tau_1 / \kappa_2$ and $H_2 = 1$):
$$W = \langle V_1(s), W \rangle \left( H_4(s) x(s) + \frac{\tau_1(s)}{\kappa_2(s)} y(s) +
  V_1(s) + H_3(s) V_2(s) \right).$$ -/
theorem axis_eq_harmonicCurv_of_n_eq_two (hn2 : n = 2) {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    H.W = lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W •
      (H.harmonicCurv (n + 2) s • C.x s +
        (C.τ ⟨0, by omega⟩ s / C.κ ⟨1, by omega⟩ s) • C.y s +
        (C.V ⟨0, by omega⟩ s + H.harmonicCurv 3 s • C.V ⟨1, by omega⟩ s)) := by
  subst hn2
  have h2 := H.harmonicCurv_two hη₂
  conv_lhs => rw [H.axis_eq_harmonicCurv hη₂]
  rw [H.harmonicCurv_one_of_n_eq_two rfl hs hη₂]
  congr 2
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, zero_add, Fin.val_one, h2, one_smul]
  rfl

/-- Expanded recurrence form for each downward-recurrence term ($0 \le i < n - 2$, i.e.
$2 \le i + 2 < n$, covering $i = 0$ / paper index $1$ through $n - 2$) in **Theorem 1**
(eq. (3.25) combined with eq. (3.22)):
$$H_{i+2}(s) V_{i+1}(s) = \frac{1}{\tau_{i+1}(s)}\Bigl(\tau_{i+2}(s) H_{i+4}(s) +
  \kappa_{i+2}(s) H_1(s) - H_{i+3}'(s) + H_{i+3}(s)\bigl(H_{n+2}(s) - \tau_1(s) H_3(s) -
  \kappa_1(s) H_1(s)\bigr)\Bigr) V_{i+1}(s).$$ -/
theorem axis_eq_harmonicCurv_recurrence (i : ℕ) (hi2 : i + 2 < n)
    {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    H.harmonicCurv (i + 2) s • C.V ⟨i, by omega⟩ s =
      ((1 / C.τ ⟨i, by omega⟩ s) *
        (C.τ ⟨i + 1, by omega⟩ s * H.harmonicCurv (i + 4) s +
          C.κ ⟨i + 1, by omega⟩ s * H.harmonicCurv 1 s -
          deriv (H.harmonicCurv (i + 3)) s +
          H.harmonicCurv (i + 3) s *
            (H.harmonicCurv (n + 2) s -
              C.τ ⟨0, by have := C.dim_ge_two; omega⟩ s * H.harmonicCurv 3 s -
              C.κ ⟨0, by have := C.dim_ge_two; omega⟩ s * H.harmonicCurv 1 s))) •
        C.V ⟨i, by omega⟩ s := by
  have hrec := H.harmonicCurv_recurrence (i + 2) (by omega) hi2 hs hη₂
  have hidx1 : (⟨i + 2 - 2, by omega⟩ : Fin (n - 1)) = ⟨i, by omega⟩ := by congr 1
  have hidx2 : (⟨i + 2 - 1, by omega⟩ : Fin (n - 1)) = ⟨i + 1, by omega⟩ := by congr 1
  have hidx3 : (⟨i + 2 - 1, by omega⟩ : Fin n) = ⟨i + 1, by omega⟩ := Fin.ext (by omega)
  simp only [hidx1, hidx2, hidx3] at hrec
  rw [hrec]

/-- Full $n \ge 3$ expanded form of **Theorem 1** (combining eq. (3.25) with eq. (3.22) for
$1 \le j \le n - 2$ and eq. (3.11) at $j = n - 1$):
$$W = \langle V_1(s), W \rangle \Bigl( H_{n+2}(s) x(s) + H_1(s) y(s) +
  \sum_{j=1}^{n-2} \frac{1}{\tau_j(s)}\bigl(\tau_{j+1}(s) H_{j+3}(s) + \kappa_{j+1}(s) H_1(s) -
    H_{j+2}'(s) + H_{j+2}(s)(H_{n+2}(s) - \tau_1(s) H_3(s) - \kappa_1(s) H_1(s))\bigr) V_j(s) +
  \frac{\kappa_n(s)}{\tau_{n-1}(s)} H_1(s) V_{n-1}(s) + H_{n+1}(s) V_n(s) \Bigr).$$ -/
theorem axis_eq_harmonicCurv_of_three_le (hn3 : 3 ≤ n) {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    H.W = lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W •
      (H.harmonicCurv (n + 2) s • C.x s + H.harmonicCurv 1 s • C.y s +
        (∑ i : Fin (n - 2),
          ((1 / C.τ ⟨i.1, by omega⟩ s) *
            (C.τ ⟨i.1 + 1, by omega⟩ s * H.harmonicCurv (i.1 + 4) s +
              C.κ ⟨i.1 + 1, by omega⟩ s * H.harmonicCurv 1 s -
              deriv (H.harmonicCurv (i.1 + 3)) s +
              H.harmonicCurv (i.1 + 3) s *
                (H.harmonicCurv (n + 2) s -
                  C.τ ⟨0, by have := C.dim_ge_two; omega⟩ s * H.harmonicCurv 3 s -
                  C.κ ⟨0, by have := C.dim_ge_two; omega⟩ s * H.harmonicCurv 1 s))) •
            C.V ⟨i.1, by omega⟩ s) +
        ((C.κ ⟨n - 1, by omega⟩ s / C.τ ⟨n - 2, by omega⟩ s) * H.harmonicCurv 1 s) •
          C.V ⟨n - 2, by omega⟩ s +
        H.harmonicCurv (n + 1) s • C.V ⟨n - 1, by omega⟩ s) := by
  conv_lhs => rw [H.axis_eq_harmonicCurv hη₂]
  have hsum :
      (∑ i : Fin n, H.harmonicCurv (i.1 + 2) s • C.V i s) =
        ∑ i : Fin ((n - 2) + 1 + 1),
          H.harmonicCurv (i.1 + 2) s • C.V ⟨i.1, by omega⟩ s := by
    symm
    refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro b _
      exact ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _
      rfl
  rw [hsum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hidx_mid :
      (∑ i : Fin (n - 2), H.harmonicCurv (i.1 + 2) s • C.V ⟨i.1, by omega⟩ s) =
        ∑ i : Fin (n - 2),
          ((1 / C.τ ⟨i.1, by omega⟩ s) *
            (C.τ ⟨i.1 + 1, by omega⟩ s * H.harmonicCurv (i.1 + 4) s +
              C.κ ⟨i.1 + 1, by omega⟩ s * H.harmonicCurv 1 s -
              deriv (H.harmonicCurv (i.1 + 3)) s +
              H.harmonicCurv (i.1 + 3) s *
                (H.harmonicCurv (n + 2) s -
                  C.τ ⟨0, by have := C.dim_ge_two; omega⟩ s * H.harmonicCurv 3 s -
                  C.κ ⟨0, by have := C.dim_ge_two; omega⟩ s * H.harmonicCurv 1 s))) •
            C.V ⟨i.1, by omega⟩ s := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact H.axis_eq_harmonicCurv_recurrence i.1 (by omega) hs hη₂
  have hpred : H.harmonicCurv (n - 2 + 2) s • C.V ⟨n - 2, by omega⟩ s =
      ((C.κ ⟨n - 1, by omega⟩ s / C.τ ⟨n - 2, by omega⟩ s) * H.harmonicCurv 1 s) •
        C.V ⟨n - 2, by omega⟩ s := by
    have hidx : n - 2 + 2 = n := by omega
    rw [hidx, H.harmonicCurv_n_eq hs]
  have hlast : H.harmonicCurv (n - 2 + 1 + 2) s • C.V ⟨n - 2 + 1, by omega⟩ s =
      H.harmonicCurv (n + 1) s • C.V ⟨n - 1, by omega⟩ s := by
    have hidx1 : n - 2 + 1 + 2 = n + 1 := by omega
    have hidx2 : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx1, hidx2]
  rw [hidx_mid, hpred, hlast]
  simp only [add_assoc]

end VnSlantHelix

end Papers.arxiv_2510_20396
