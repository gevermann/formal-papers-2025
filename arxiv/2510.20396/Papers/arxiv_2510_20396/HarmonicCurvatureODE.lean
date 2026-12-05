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

public import Papers.arxiv_2510_20396.SlantHelixAxis
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Norm-Square Identity and Differential Equations for Harmonic Curvatures

This module builds on `VnSlantHelix.harmonicLogDeriv` and `VnSlantHelix.normalizedHarmonicCurv`
from `Papers.arxiv_2510_20396.Defs` and `SlantHelixAxis` to formalize Theorems 2 and 3
(eqs. (3.26)–(3.40)) from Section 3 of Almaz and Öztekin (`arXiv:2510.20396`): the Lorentzian
norm-square identity relating the harmonic curvature functions $H_1, \dots, H_{n+2}$ and slant
constant $\eta_{n+1}$, the differential equations satisfied by $H_1, \dots, H_{n+2}$, and the
normalized functions $G_i = H_i / H_2$.

## Main declarations

* `VnSlantHelix.normSq_W_eq_harmonicCurv`,
  `VnSlantHelix.one_eq_eta2_sq_mul_harmonicCurv_of_spacelike`,
  `VnSlantHelix.neg_one_eq_eta2_sq_mul_harmonicCurv_of_timelike`,
  `VnSlantHelix.harmonicCurv_normSq_identity`,
  `VnSlantHelix.harmonicCurv_normSq_identity_spacelike`,
  `VnSlantHelix.harmonicCurv_normSq_identity_timelike`: Lorentzian norm-square identity
  (Theorem 2, eqs. (3.26)–(3.28)).
* `VnSlantHelix.deriv_eta2_div_eta2_eq_harmonicLogDeriv`,
  `VnSlantHelix.harmonicLogDeriv_eq_zero_of_const_eta2`: logarithmic derivative
  $\mu = \eta_2' / \eta_2 = \kappa_1 H_1 - H_{n+2} + \tau_1 H_3$ and its vanishing when $\eta_2$
  is constant.
* `VnSlantHelix.deriv_harmonicCurv_one`, `VnSlantHelix.deriv_harmonicCurv_two`,
  `VnSlantHelix.deriv_harmonicCurv_mid`, `VnSlantHelix.deriv_harmonicCurv_V_last`,
  `VnSlantHelix.deriv_harmonicCurv_last`, `VnSlantHelix.deriv_harmonicCurv_of_const_eta2`,
  `VnSlantHelix.harmonicCurv_three_eq`, `VnSlantHelix.harmonicCurv_three_eq_of_const_eta2`:
  general differential equations for $H_1, \dots, H_{n+2}$, eq. (3.33) for $H_3$, and their
  specializations when $\eta_2 = \langle V_1, W \rangle$ is constant ($\mu = 0$)
  (Theorem 3, eqs. (3.30)–(3.33)).
* `VnSlantHelix.normalizedHarmonicCurv_eq_self`, `VnSlantHelix.normalizedHarmonicCurv_two`,
  `VnSlantHelix.normalizedHarmonicCurv_three_eq_of_const_eta2`,
  `VnSlantHelix.normalizedHarmonicCurv_one_linear_of_const_eta2`,
  `VnSlantHelix.normalizedHarmonicCurv_one_exists_add_const`,
  `VnSlantHelix.normalizedHarmonicCurv_mid_integral`,
  `VnSlantHelix.normalizedHarmonicCurv_V_last_integral`,
  `VnSlantHelix.normalizedHarmonicCurv_last_integral`,
  `VnSlantHelix.normalizedHarmonicCurv_last_integral_split`: normalized functions $G_i = H_i / H_2$
  and their algebraic and integral relations (Theorem 3, eqs. (3.34)–(3.40)).

## Source correspondence

* Section 3, Theorem 2 (eqs. (3.26)–(3.28)) and Theorem 3 (eqs. (3.29)–(3.40))
  (`Vn_slant_helices_Curves_in_Lightlike_Cone_n-Space.tex`).

## Formalization notes

* In Theorem 2 (eq. (3.26)), the source sets $\langle W, W \rangle = 1$ (unit spacelike axis);
  for a unit timelike axis ($\langle W, W \rangle = -1$), the leading sign is negated, and both
  follow from the general identity $\langle W, W \rangle (H_{n+1}^2 / \eta_{n+1}^2) - 2 H_1
  H_{n+2} = \sum_{i=1}^n H_{i+1}^2$.
* In Theorem 3 (eqs. (3.30)–(3.35), (3.38)–(3.40)), differentiating $\eta_k = H_k \eta_2$
  requires the product rule $\eta_k' = H_k' \eta_2 + H_k \eta_2'$; when $\eta_2 = \langle V_1,
  W \rangle$ is non-constant, each ODE acquires the $-\mu H_k$ term ($\mu = \eta_2'/\eta_2$),
  while $H_2 \equiv 1$ always gives $H_2' = 0$. Furthermore, in Case 3 (line 787) the source
  omits the factor $1/\tau_1$ present in eq. (3.36), and in Case 5 (line 790) writes $G_{n+1}$
  for $G_{n+2}$ (eq. (3.40)). See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2510_20396

open Finset intervalIntegral

namespace VnSlantHelix

variable {n : ℕ} {I : Set ℝ} {C : LightlikeConeFrenetCurve n I} (H : VnSlantHelix C)

/-- Relation $\eta_{n+1} = H_{n+1}(s) \langle V_1(s), W \rangle$ (eq. (3.27)). -/
theorem harmonicCurv_V_last_mul {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    H.harmonicCurv (n + 1) s * lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W =
      H.η_last := by
  have hn := C.dim_ge_two
  have hidx : n - 1 + 2 = n + 1 := by omega
  have h := H.inner_V_W_eq ⟨n - 1, by omega⟩ hη₂
  rw [hidx] at h
  rw [← h, H.V_last_inner_W s hs]

theorem harmonicCurv_V_last_ne_zero {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    H.harmonicCurv (n + 1) s ≠ 0 := by
  intro h0
  have h := H.harmonicCurv_V_last_mul hs hη₂
  rw [h0, zero_mul] at h
  exact H.η_last_ne_zero h.symm

/-- **Theorem 2 (eq. (3.26) in general Lorentzian form)**:
$$\langle W, W \rangle = \langle V_1(s), W \rangle^2 \left(2 H_{n+2}(s) H_1(s) +
  \sum_{i=1}^n H_{i+1}(s)^2\right).$$ -/
theorem normSq_W_eq_harmonicCurv {s : ℝ}
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    lorentzNormSq n H.W =
      lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ^ 2 *
        (2 * H.harmonicCurv (n + 2) s * H.harmonicCurv 1 s +
          ∑ i : Fin n, H.harmonicCurv (i.1 + 2) s ^ 2) := by
  have hn := C.dim_ge_two
  have hnorm := (C.frame s).normSq_eq H.W
  change lorentzNormSq n H.W =
    2 * lorentzInner n H.W (C.x s) * lorentzInner n H.W (C.y s) +
      ∑ i : Fin n, lorentzInner n H.W (C.V i s) ^ 2 at hnorm
  have hx : lorentzInner n H.W (C.x s) =
      H.harmonicCurv 1 s * lorentzInner n (C.V ⟨0, by omega⟩ s) H.W := by
    rw [lorentzInner_symm, H.inner_x_W_eq hη₂]
  have hy : lorentzInner n H.W (C.y s) =
      H.harmonicCurv (n + 2) s * lorentzInner n (C.V ⟨0, by omega⟩ s) H.W := by
    rw [lorentzInner_symm, H.inner_y_W_eq hη₂]
  have hV : ∀ i : Fin n, lorentzInner n H.W (C.V i s) =
      H.harmonicCurv (i.1 + 2) s * lorentzInner n (C.V ⟨0, by omega⟩ s) H.W := by
    intro i
    rw [lorentzInner_symm, H.inner_V_W_eq i hη₂]
  rw [hx, hy] at hnorm
  simp only [hV] at hnorm
  have hsum_factor :
      ∑ i : Fin n,
        (H.harmonicCurv (i.1 + 2) s * lorentzInner n (C.V ⟨0, by omega⟩ s) H.W) ^ 2 =
      lorentzInner n (C.V ⟨0, by omega⟩ s) H.W ^ 2 *
        ∑ i : Fin n, H.harmonicCurv (i.1 + 2) s ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum_factor] at hnorm
  rw [hnorm]
  ring

/-- **Theorem 2 (eq. (3.26), unit spacelike axis $\langle W, W \rangle = 1$)**:
$$1 = \langle V_1(s), W \rangle^2 \left(2 H_{n+2}(s) H_1(s) +
  \sum_{i=1}^n H_{i+1}(s)^2\right).$$ -/
theorem one_eq_eta2_sq_mul_harmonicCurv_of_spacelike {s : ℝ}
    (hW : lorentzNormSq n H.W = 1)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    (1 : ℝ) =
      lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ^ 2 *
        (2 * H.harmonicCurv (n + 2) s * H.harmonicCurv 1 s +
          ∑ i : Fin n, H.harmonicCurv (i.1 + 2) s ^ 2) := by
  rw [← hW]
  exact H.normSq_W_eq_harmonicCurv hη₂

/-- **Theorem 2 (eq. (3.26), unit timelike axis $\langle W, W \rangle = -1$)**:
$$-1 = \langle V_1(s), W \rangle^2 \left(2 H_{n+2}(s) H_1(s) +
  \sum_{i=1}^n H_{i+1}(s)^2\right).$$ -/
theorem neg_one_eq_eta2_sq_mul_harmonicCurv_of_timelike {s : ℝ}
    (hW : lorentzNormSq n H.W = -1)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    (-1 : ℝ) =
      lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ^ 2 *
        (2 * H.harmonicCurv (n + 2) s * H.harmonicCurv 1 s +
          ∑ i : Fin n, H.harmonicCurv (i.1 + 2) s ^ 2) := by
  rw [← hW]
  exact H.normSq_W_eq_harmonicCurv hη₂

/-- **Theorem 2 (general unit causal character, eqs. (3.26)–(3.28))**:
$$\langle W, W \rangle \frac{H_{n+1}(s)^2}{\eta_{n+1}^2} - 2 H_1(s) H_{n+2}(s) =
  \sum_{i=1}^n H_{i+1}(s)^2.$$ -/
theorem harmonicCurv_normSq_identity {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    lorentzNormSq n H.W * (H.harmonicCurv (n + 1) s ^ 2 / H.η_last ^ 2) -
      2 * H.harmonicCurv 1 s * H.harmonicCurv (n + 2) s =
        ∑ i : Fin n, H.harmonicCurv (i.1 + 2) s ^ 2 := by
  have hn := C.dim_ge_two
  have hnorm_fac := H.normSq_W_eq_harmonicCurv hη₂
  have hlast := H.harmonicCurv_V_last_mul hs hη₂
  have hη_last := H.η_last_ne_zero
  have hη2_sq : lorentzInner n (C.V ⟨0, by omega⟩ s) H.W ^ 2 *
      H.harmonicCurv (n + 1) s ^ 2 = H.η_last ^ 2 := by
    calc lorentzInner n (C.V ⟨0, by omega⟩ s) H.W ^ 2 * H.harmonicCurv (n + 1) s ^ 2
        = (H.harmonicCurv (n + 1) s * lorentzInner n (C.V ⟨0, by omega⟩ s) H.W) ^ 2 := by ring
      _ = H.η_last ^ 2 := by rw [hlast]
  rw [hnorm_fac]
  field_simp [hη_last]
  linear_combination
    (2 * H.harmonicCurv (n + 2) s * H.harmonicCurv 1 s +
      ∑ i : Fin n, H.harmonicCurv (i.1 + 2) s ^ 2) * hη2_sq

/-- **Theorem 2 (eq. (3.28), unit spacelike axis $\langle W, W \rangle = 1$)**:
$$\frac{H_{n+1}(s)^2}{\eta_{n+1}^2} - 2 H_1(s) H_{n+2}(s) = \sum_{i=1}^n H_{i+1}(s)^2.$$ -/
theorem harmonicCurv_normSq_identity_spacelike {s : ℝ} (hs : s ∈ I)
    (hW : lorentzNormSq n H.W = 1)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    H.harmonicCurv (n + 1) s ^ 2 / H.η_last ^ 2 -
      2 * H.harmonicCurv 1 s * H.harmonicCurv (n + 2) s =
        ∑ i : Fin n, H.harmonicCurv (i.1 + 2) s ^ 2 := by
  have h := H.harmonicCurv_normSq_identity hs hη₂
  rw [hW, one_mul] at h
  exact h

/-- **Theorem 2 (unit timelike axis $\langle W, W \rangle = -1$)**:
$$-\frac{H_{n+1}(s)^2}{\eta_{n+1}^2} - 2 H_1(s) H_{n+2}(s) = \sum_{i=1}^n H_{i+1}(s)^2.$$ -/
theorem harmonicCurv_normSq_identity_timelike {s : ℝ} (hs : s ∈ I)
    (hW : lorentzNormSq n H.W = -1)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    -(H.harmonicCurv (n + 1) s ^ 2 / H.η_last ^ 2) -
      2 * H.harmonicCurv 1 s * H.harmonicCurv (n + 2) s =
        ∑ i : Fin n, H.harmonicCurv (i.1 + 2) s ^ 2 := by
  have h := H.harmonicCurv_normSq_identity hs hη₂
  rw [hW, neg_one_mul] at h
  exact h

/-- Identity $\eta_2'(s) / \eta_2(s) = \mu(s)$ at every $s \in I$ with $\eta_2(s) \ne 0$. -/
theorem deriv_eta2_div_eta2_eq_harmonicLogDeriv {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    deriv (fun t ↦ lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ t) H.W) s /
      lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W =
        H.harmonicLogDeriv s := by
  have hn := C.dim_ge_two
  have hd : deriv (fun t ↦ lorentzInner n (C.V ⟨0, by omega⟩ t) H.W) s =
      C.κ ⟨0, by omega⟩ s * lorentzInner n (C.x s) H.W -
        lorentzInner n (C.y s) H.W +
        C.τ ⟨0, by omega⟩ s * lorentzInner n (C.V ⟨1, by omega⟩ s) H.W := by
    simpa only [lorentzInner_symm] using C.deriv_inner_W_V_first H.W hs
  have hH3 : H.harmonicCurv 3 s =
      lorentzInner n (C.V ⟨1, by omega⟩ s) H.W / lorentzInner n (C.V ⟨0, by omega⟩ s) H.W := by
    simpa using H.harmonicCurv_V ⟨1, by omega⟩ s
  rw [hd, harmonicLogDeriv_def, H.harmonicCurv_one, H.harmonicCurv_last, hH3]
  field_simp [hη₂]

/-- When $\eta_2(t) = \langle V_1(t), W \rangle = c \ne 0$ is constant on $I$,
$\mu(s) = \eta_2'(s) / \eta_2(s) = 0$ at every $s \in I$. -/
theorem harmonicLogDeriv_eq_zero_of_const_eta2 {c : ℝ} (hc : c ≠ 0)
    (hconst : ∀ t ∈ I, lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ t) H.W = c)
    {s : ℝ} (hs : s ∈ I) :
    H.harmonicLogDeriv s = 0 := by
  have hn := C.dim_ge_two
  have hη₂ : lorentzInner n (C.V ⟨0, by omega⟩ s) H.W ≠ 0 := by
    rw [hconst s hs]
    exact hc
  have hev : (fun t ↦ lorentzInner n (C.V ⟨0, by omega⟩ t) H.W) =ᶠ[nhds s] fun _ ↦ c := by
    filter_upwards [H.hI.mem_nhds hs] with t ht
    exact hconst t ht
  have hder : deriv (fun t ↦ lorentzInner n (C.V ⟨0, by omega⟩ t) H.W) s = 0 := by
    rw [hev.deriv_eq, deriv_const]
  rw [← H.deriv_eta2_div_eta2_eq_harmonicLogDeriv hs hη₂, hder, zero_div]

/-- General differential equation for $H_1$ (repaired Theorem 3, eq. (3.31)):
$H_1'(s) = H_2(s) - \mu(s) H_1(s) = 1 - \mu(s) H_1(s)$. -/
theorem deriv_harmonicCurv_one {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    deriv (H.harmonicCurv 1) s =
      H.harmonicCurv 2 s - H.harmonicLogDeriv s * H.harmonicCurv 1 s := by
  have hn := C.dim_ge_two
  let f : ℝ → ℝ := fun t ↦ lorentzInner n (C.x t) H.W
  let g : ℝ → ℝ := fun t ↦ lorentzInner n (C.V ⟨0, by omega⟩ t) H.W
  have hf_diff : DifferentiableAt ℝ f s :=
    (hasDerivAt_lorentzInner_left H.W (C.x_differentiableAt hs)).differentiableAt
  have hg_diff : DifferentiableAt ℝ g s :=
    (hasDerivAt_lorentzInner_left H.W (C.V_differentiableAt ⟨0, by omega⟩ hs)).differentiableAt
  have hquot : H.harmonicCurv 1 = fun t ↦ f t / g t := by
    ext t; exact H.harmonicCurv_one t
  have hqd : deriv (H.harmonicCurv 1) s = (deriv f s * g s - f s * deriv g s) / g s ^ 2 := by
    rw [hquot]
    exact (hf_diff.hasDerivAt.div hg_diff.hasDerivAt hη₂).deriv
  have hfd : deriv f s = g s := by
    simpa [f, g, lorentzInner_symm] using C.deriv_inner_W_x H.W hs
  rw [hqd, hfd, H.harmonicCurv_two hη₂, ← H.deriv_eta2_div_eta2_eq_harmonicLogDeriv hs hη₂,
    H.harmonicCurv_one]
  dsimp only [f, g]
  field_simp [hη₂]

/-- Since $H_2(t) = 1$ in a neighborhood of any $s \in I$ where $\eta_2(s) \ne 0$,
$H_2'(s) = 0$ identically (whereas $-H_{n+2} + \kappa_1 H_1 + \tau_1 H_3 = \mu = \eta_2'/\eta_2$).
-/
theorem deriv_harmonicCurv_two {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    deriv (H.harmonicCurv 2) s = 0 := by
  have hn := C.dim_ge_two
  have hg_cont : ContinuousAt (fun t ↦ lorentzInner n (C.V ⟨0, by omega⟩ t) H.W) s :=
    (hasDerivAt_lorentzInner_left H.W (C.V_differentiableAt ⟨0, by omega⟩ hs)).continuousAt
  have hev : H.harmonicCurv 2 =ᶠ[nhds s] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hg_cont.eventually_ne hη₂] with t ht
    exact H.harmonicCurv_two ht
  rw [hev.deriv_eq, deriv_const]

/-- General differential equation for $H_3$ (repaired Theorem 3, eq. (3.33)):
$$H_3(s) = \frac{1}{\tau_1(s)}\bigl(H_2'(s) + \mu(s) + H_{n+2}(s) - \kappa_1(s) H_1(s)\bigr).$$
-/
theorem harmonicCurv_three_eq {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    H.harmonicCurv 3 s =
      (1 / C.τ ⟨0, by have := C.dim_ge_two; omega⟩ s) *
        (deriv (H.harmonicCurv 2) s + H.harmonicLogDeriv s +
          H.harmonicCurv (n + 2) s -
          C.κ ⟨0, by have := C.dim_ge_two; omega⟩ s * H.harmonicCurv 1 s) := by
  have hn := C.dim_ge_two
  have hτ := H.τ_ne_zero ⟨0, by omega⟩ hs
  rw [H.deriv_harmonicCurv_two hs hη₂, zero_add, harmonicLogDeriv_def]
  field_simp [hτ]
  ring

/-- **Theorem 3 (eq. (3.33), constant-$\eta_2$ specialization)**: when $\mu(s) = 0$,
$$H_3(s) = \frac{1}{\tau_1(s)}\bigl(H_{n+2}(s) - \kappa_1(s) H_1(s)\bigr).$$ -/
theorem harmonicCurv_three_eq_of_const_eta2 {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0)
    (hμ : H.harmonicLogDeriv s = 0) :
    H.harmonicCurv 3 s =
      (1 / C.τ ⟨0, by have := C.dim_ge_two; omega⟩ s) *
        (H.harmonicCurv (n + 2) s -
          C.κ ⟨0, by have := C.dim_ge_two; omega⟩ s * H.harmonicCurv 1 s) := by
  have h3 := H.harmonicCurv_three_eq hs hη₂
  rw [H.deriv_harmonicCurv_two hs hη₂, hμ, zero_add, zero_add] at h3
  exact h3

/-- General differential equation for $H_{i+2}$ ($1 \le i < n - 1$, repaired Theorem 3, eq. (3.32)):
$H_{i+2}' = \kappa_{i+1} H_1 - \tau_i H_{i+1} + \tau_{i+1} H_{i+3} - \mu H_{i+2}$. -/
theorem deriv_harmonicCurv_mid (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    deriv (H.harmonicCurv (i + 2)) s =
      C.κ ⟨i, by omega⟩ s * H.harmonicCurv 1 s -
        C.τ ⟨i - 1, by omega⟩ s * H.harmonicCurv (i + 1) s +
        C.τ ⟨i, by omega⟩ s * H.harmonicCurv (i + 3) s -
        H.harmonicLogDeriv s * H.harmonicCurv (i + 2) s := by
  have hn := C.dim_ge_two
  let f : ℝ → ℝ := fun t ↦ lorentzInner n (C.V ⟨i, by omega⟩ t) H.W
  let g : ℝ → ℝ := fun t ↦ lorentzInner n (C.V ⟨0, by omega⟩ t) H.W
  have hf_diff : DifferentiableAt ℝ f s :=
    (hasDerivAt_lorentzInner_left H.W (C.V_differentiableAt ⟨i, by omega⟩ hs)).differentiableAt
  have hg_diff : DifferentiableAt ℝ g s :=
    (hasDerivAt_lorentzInner_left H.W (C.V_differentiableAt ⟨0, by omega⟩ hs)).differentiableAt
  have hquot : H.harmonicCurv (i + 2) = fun t ↦ f t / g t := by
    ext t; exact H.harmonicCurv_V ⟨i, by omega⟩ t
  have hqd : deriv (H.harmonicCurv (i + 2)) s =
      (deriv f s * g s - f s * deriv g s) / g s ^ 2 := by
    rw [hquot]
    exact (hf_diff.hasDerivAt.div hg_diff.hasDerivAt hη₂).deriv
  have hfd : deriv f s =
      C.κ ⟨i, by omega⟩ s * lorentzInner n (C.x s) H.W -
        C.τ ⟨i - 1, by omega⟩ s * lorentzInner n (C.V ⟨i - 1, by omega⟩ s) H.W +
        C.τ ⟨i, by omega⟩ s * lorentzInner n (C.V ⟨i + 1, by omega⟩ s) H.W := by
    simpa [f, lorentzInner_symm] using C.deriv_inner_W_V_mid H.W i hi1 hi2 hs
  have hprev : H.harmonicCurv (i + 1) s =
      lorentzInner n (C.V ⟨i - 1, by omega⟩ s) H.W / g s := by
    have hidx : i - 1 + 2 = i + 1 := by omega
    simpa [g, hidx] using H.harmonicCurv_V ⟨i - 1, by omega⟩ s
  have hnext : H.harmonicCurv (i + 3) s =
      lorentzInner n (C.V ⟨i + 1, by omega⟩ s) H.W / g s := by
    have hidx : i + 1 + 2 = i + 3 := by omega
    simpa [g, hidx] using H.harmonicCurv_V ⟨i + 1, by omega⟩ s
  rw [hqd, hfd, hprev, hnext, ← H.deriv_eta2_div_eta2_eq_harmonicLogDeriv hs hη₂,
    H.harmonicCurv_one, H.harmonicCurv_V ⟨i, by omega⟩ s]
  dsimp only [f, g]
  field_simp [hη₂]

/-- General differential equation for $H_{n+1}$ (repaired Theorem 3):
$H_{n+1}' = \kappa_n H_1 - \tau_{n-1} H_n - \mu H_{n+1}$. -/
theorem deriv_harmonicCurv_V_last {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    deriv (H.harmonicCurv (n + 1)) s =
      C.κ ⟨n - 1, by have := C.dim_ge_two; omega⟩ s * H.harmonicCurv 1 s -
        C.τ ⟨n - 2, by have := C.dim_ge_two; omega⟩ s * H.harmonicCurv n s -
        H.harmonicLogDeriv s * H.harmonicCurv (n + 1) s := by
  have hn := C.dim_ge_two
  let f : ℝ → ℝ := fun t ↦ lorentzInner n (C.V ⟨n - 1, by omega⟩ t) H.W
  let g : ℝ → ℝ := fun t ↦ lorentzInner n (C.V ⟨0, by omega⟩ t) H.W
  have hf_diff : DifferentiableAt ℝ f s :=
    (hasDerivAt_lorentzInner_left H.W (C.V_differentiableAt ⟨n - 1, by omega⟩ hs)).differentiableAt
  have hg_diff : DifferentiableAt ℝ g s :=
    (hasDerivAt_lorentzInner_left H.W (C.V_differentiableAt ⟨0, by omega⟩ hs)).differentiableAt
  have hquot : H.harmonicCurv (n + 1) = fun t ↦ f t / g t := by
    ext t
    have hidx : n - 1 + 2 = n + 1 := by omega
    simpa [f, g, hidx] using H.harmonicCurv_V ⟨n - 1, by omega⟩ t
  have hqd : deriv (H.harmonicCurv (n + 1)) s =
      (deriv f s * g s - f s * deriv g s) / g s ^ 2 := by
    rw [hquot]
    exact (hf_diff.hasDerivAt.div hg_diff.hasDerivAt hη₂).deriv
  have hfd : deriv f s =
      C.κ ⟨n - 1, by omega⟩ s * lorentzInner n (C.x s) H.W -
        C.τ ⟨n - 2, by omega⟩ s * lorentzInner n (C.V ⟨n - 2, by omega⟩ s) H.W := by
    simpa [f, lorentzInner_symm] using C.deriv_inner_W_V_last H.W hs
  have hprev : H.harmonicCurv n s = lorentzInner n (C.V ⟨n - 2, by omega⟩ s) H.W / g s := by
    have hidx : n - 2 + 2 = n := by omega
    simpa [g, hidx] using H.harmonicCurv_V ⟨n - 2, by omega⟩ s
  have hcurr : H.harmonicCurv (n + 1) s = f s / g s := by
    rw [hquot]
  rw [hqd, hfd, hprev, hcurr, ← H.deriv_eta2_div_eta2_eq_harmonicLogDeriv hs hη₂,
    H.harmonicCurv_one]
  dsimp only [f, g]
  field_simp [hη₂]

/-- General differential equation for $H_{n+2}$ (repaired Theorem 3, eq. (3.30)):
$H_{n+2}' = -\sum_{i=1}^n \kappa_i H_{i+1} - \mu H_{n+2}$. -/
theorem deriv_harmonicCurv_last {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    deriv (H.harmonicCurv (n + 2)) s =
      -∑ i : Fin n, C.κ i s * H.harmonicCurv (i.1 + 2) s -
        H.harmonicLogDeriv s * H.harmonicCurv (n + 2) s := by
  have hn := C.dim_ge_two
  let f : ℝ → ℝ := fun t ↦ lorentzInner n (C.y t) H.W
  let g : ℝ → ℝ := fun t ↦ lorentzInner n (C.V ⟨0, by omega⟩ t) H.W
  have hf_diff : DifferentiableAt ℝ f s :=
    (hasDerivAt_lorentzInner_left H.W (C.y_differentiableAt hs)).differentiableAt
  have hg_diff : DifferentiableAt ℝ g s :=
    (hasDerivAt_lorentzInner_left H.W (C.V_differentiableAt ⟨0, by omega⟩ hs)).differentiableAt
  have hquot : H.harmonicCurv (n + 2) = fun t ↦ f t / g t := by
    ext t; exact H.harmonicCurv_last t
  have hqd : deriv (H.harmonicCurv (n + 2)) s =
      (deriv f s * g s - f s * deriv g s) / g s ^ 2 := by
    rw [hquot]
    exact (hf_diff.hasDerivAt.div hg_diff.hasDerivAt hη₂).deriv
  have hfd : deriv f s = -∑ i : Fin n, C.κ i s * lorentzInner n (C.V i s) H.W := by
    simpa [f, lorentzInner_symm] using C.deriv_inner_W_y H.W hs
  rw [hqd, hfd, ← H.deriv_eta2_div_eta2_eq_harmonicLogDeriv hs hη₂, H.harmonicCurv_last]
  simp only [H.harmonicCurv_V]
  have hsum_div :
      (∑ i : Fin n, C.κ i s * (lorentzInner n (C.V i s) H.W / g s)) =
      (∑ i : Fin n, C.κ i s * lorentzInner n (C.V i s) H.W) / g s := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum_div]
  dsimp only [f, g]
  field_simp [hη₂]

/-- **Theorem 3 (constant-$\eta_2$ specialization, eqs. (3.30)–(3.32))**: when $\eta_2 =
\langle V_1, W \rangle$ is constant ($\mu(s) = 0$), $H_1'(s) = H_2(s) = 1$,
$H_{i+2}' = \kappa_{i+1} H_1 - \tau_i H_{i+1} + \tau_{i+1} H_{i+3}$ ($1 \le i < n - 1$),
$H_{n+1}' = \kappa_n H_1 - \tau_{n-1} H_n$, and $H_{n+2}' = -\sum_{i=1}^n \kappa_i H_{i+1}$. -/
theorem deriv_harmonicCurv_of_const_eta2 {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0)
    (hμ : H.harmonicLogDeriv s = 0) :
    deriv (H.harmonicCurv 1) s = H.harmonicCurv 2 s ∧
      deriv (H.harmonicCurv 2) s = 0 ∧
      (∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n),
        deriv (H.harmonicCurv (i + 2)) s =
          C.κ ⟨i, by omega⟩ s * H.harmonicCurv 1 s -
            C.τ ⟨i - 1, by omega⟩ s * H.harmonicCurv (i + 1) s +
            C.τ ⟨i, by omega⟩ s * H.harmonicCurv (i + 3) s) ∧
      deriv (H.harmonicCurv (n + 1)) s =
        C.κ ⟨n - 1, by have := C.dim_ge_two; omega⟩ s * H.harmonicCurv 1 s -
          C.τ ⟨n - 2, by have := C.dim_ge_two; omega⟩ s * H.harmonicCurv n s ∧
      deriv (H.harmonicCurv (n + 2)) s =
        -∑ i : Fin n, C.κ i s * H.harmonicCurv (i.1 + 2) s := by
  refine ⟨?_, H.deriv_harmonicCurv_two hs hη₂, fun i hi1 hi2 ↦ ?_, ?_, ?_⟩
  · simpa [hμ] using H.deriv_harmonicCurv_one hs hη₂
  · simpa [hμ] using H.deriv_harmonicCurv_mid i hi1 hi2 hs hη₂
  · simpa [hμ] using H.deriv_harmonicCurv_V_last hs hη₂
  · simpa [hμ] using H.deriv_harmonicCurv_last hs hη₂

/-- Since $H_2(s) = 1$, $G_k(s) = H_k(s)$ whenever $\langle V_1(s), W \rangle \ne 0$. -/
theorem normalizedHarmonicCurv_eq_self (k : ℕ) {s : ℝ}
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    H.normalizedHarmonicCurv k s = H.harmonicCurv k s := by
  rw [normalizedHarmonicCurv_def, H.harmonicCurv_two hη₂, div_one]

/-- **Theorem 3, Case 2**: $G_2(s) = 1$. -/
theorem normalizedHarmonicCurv_two {s : ℝ}
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0) :
    H.normalizedHarmonicCurv 2 s = 1 := by
  rw [H.normalizedHarmonicCurv_eq_self 2 hη₂, H.harmonicCurv_two hη₂]

/-- **Theorem 3, Case 3 (constant-$\eta_2$ form for all $n \ge 2$, eq. (3.36))**:
when $\mu(s) = 0$, $G_3(s) = \frac{1}{\tau_1(s)}\bigl(G_{n+2}(s) - \kappa_1(s) G_1(s)\bigr)$. -/
theorem normalizedHarmonicCurv_three_eq_of_const_eta2 {s : ℝ} (hs : s ∈ I)
    (hη₂ : lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) H.W ≠ 0)
    (hμ : H.harmonicLogDeriv s = 0) :
    H.normalizedHarmonicCurv 3 s =
      (1 / C.τ ⟨0, by have := C.dim_ge_two; omega⟩ s) *
        (H.normalizedHarmonicCurv (n + 2) s -
          C.κ ⟨0, by have := C.dim_ge_two; omega⟩ s * H.normalizedHarmonicCurv 1 s) := by
  rw [H.normalizedHarmonicCurv_eq_self 3 hη₂, H.normalizedHarmonicCurv_eq_self (n + 2) hη₂,
    H.normalizedHarmonicCurv_eq_self 1 hη₂]
  exact H.harmonicCurv_three_eq_of_const_eta2 hs hη₂ hμ

/-- **Theorem 3, Case 1 (eq. (3.35))**: when $\eta_2(t) = \langle V_1(t), W \rangle$ is constant
and nonvanishing on $[a, s] \subseteq I$, $G_1(s) - G_1(a) = s - a$ (so $G_1(s) = s + c$). -/
theorem normalizedHarmonicCurv_one_linear_of_const_eta2 {a s : ℝ} (has : Set.uIcc a s ⊆ I)
    (hη₂ : ∀ t ∈ Set.uIcc a s,
      lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ t) H.W ≠ 0)
    (hμ : ∀ t ∈ Set.uIcc a s, H.harmonicLogDeriv t = 0) :
    H.normalizedHarmonicCurv 1 s - H.normalizedHarmonicCurv 1 a = s - a := by
  have hn := C.dim_ge_two
  have ha : a ∈ Set.uIcc a s := Set.left_mem_uIcc
  have hs_mem : s ∈ Set.uIcc a s := Set.right_mem_uIcc
  rw [H.normalizedHarmonicCurv_eq_self 1 (hη₂ s hs_mem),
    H.normalizedHarmonicCurv_eq_self 1 (hη₂ a ha)]
  have hint : (∫ _t in a..s, (1 : ℝ)) = H.harmonicCurv 1 s - H.harmonicCurv 1 a := by
    refine integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) intervalIntegrable_const
    have htI : t ∈ I := has ht
    have hη₂_t := hη₂ t ht
    have hdiff : DifferentiableAt ℝ (H.harmonicCurv 1) t := by
      have hquot : H.harmonicCurv 1 = fun u ↦
          lorentzInner n (C.x u) H.W / lorentzInner n (C.V ⟨0, by omega⟩ u) H.W := by
        ext u; exact H.harmonicCurv_one u
      rw [hquot]
      exact ((hasDerivAt_lorentzInner_left H.W (C.x_differentiableAt htI)).differentiableAt.div
        (hasDerivAt_lorentzInner_left H.W
          (C.V_differentiableAt ⟨0, by omega⟩ htI)).differentiableAt hη₂_t)
    have hd1 : deriv (H.harmonicCurv 1) t = 1 := by
      have h := H.deriv_harmonicCurv_one htI hη₂_t
      rw [H.harmonicCurv_two hη₂_t, hμ t ht] at h
      linarith
    rw [← hd1]
    exact hdiff.hasDerivAt
  rw [← hint, integral_const, smul_eq_mul, mul_one]

/-- **Theorem 3, Case 1 (affine form, eq. (3.35))**: when $\eta_2(t) = \langle V_1(t), W \rangle$
is constant and nonvanishing on $[a, b] \subseteq I$, there exists $c \in \mathbb{R}$ such that
$G_1(s) = s + c$ for all $s \in [a, b]$. -/
theorem normalizedHarmonicCurv_one_exists_add_const {a b : ℝ} (hab : Set.uIcc a b ⊆ I)
    (hη₂ : ∀ t ∈ Set.uIcc a b,
      lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ t) H.W ≠ 0)
    (hμ : ∀ t ∈ Set.uIcc a b, H.harmonicLogDeriv t = 0) :
    ∃ c : ℝ, ∀ s ∈ Set.uIcc a b, H.normalizedHarmonicCurv 1 s = s + c := by
  refine ⟨H.normalizedHarmonicCurv 1 a - a, fun s hs ↦ ?_⟩
  have has : Set.uIcc a s ⊆ Set.uIcc a b := Set.uIcc_subset_uIcc Set.left_mem_uIcc hs
  have hlin := H.normalizedHarmonicCurv_one_linear_of_const_eta2 (has.trans hab)
    (fun t ht ↦ hη₂ t (has ht)) (fun t ht ↦ hμ t (has ht))
  linarith

/-- **Theorem 3, Case 4 (interior indices $1 \le i < n - 1$, eqs. (3.38)–(3.39))**: when
$\eta_2(t) = \langle V_1(t), W \rangle$ is constant and nonvanishing on $[a, s] \subseteq I$,
$$G_{i+2}(s) - G_{i+2}(a) = \int_a^s \bigl(\kappa_{i+1}(t) G_1(t) - \tau_i(t) G_{i+1}(t) +
  \tau_{i+1}(t) G_{i+3}(t)\bigr)\,dt.$$ -/
theorem normalizedHarmonicCurv_mid_integral (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n)
    {a s : ℝ} (has : Set.uIcc a s ⊆ I)
    (hη₂ : ∀ t ∈ Set.uIcc a s,
      lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ t) H.W ≠ 0)
    (hμ : ∀ t ∈ Set.uIcc a s, H.harmonicLogDeriv t = 0)
    (hint : IntervalIntegrable (fun t ↦
      C.κ ⟨i, by have := C.dim_ge_two; omega⟩ t * H.normalizedHarmonicCurv 1 t -
        C.τ ⟨i - 1, by have := C.dim_ge_two; omega⟩ t * H.normalizedHarmonicCurv (i + 1) t +
        C.τ ⟨i, by have := C.dim_ge_two; omega⟩ t * H.normalizedHarmonicCurv (i + 3) t)
      MeasureTheory.volume a s) :
    H.normalizedHarmonicCurv (i + 2) s - H.normalizedHarmonicCurv (i + 2) a =
      ∫ t in a..s,
        (C.κ ⟨i, by have := C.dim_ge_two; omega⟩ t * H.normalizedHarmonicCurv 1 t -
          C.τ ⟨i - 1, by have := C.dim_ge_two; omega⟩ t * H.normalizedHarmonicCurv (i + 1) t +
          C.τ ⟨i, by have := C.dim_ge_two; omega⟩ t * H.normalizedHarmonicCurv (i + 3) t) := by
  have hn := C.dim_ge_two
  have ha : a ∈ Set.uIcc a s := Set.left_mem_uIcc
  have hs_mem : s ∈ Set.uIcc a s := Set.right_mem_uIcc
  rw [H.normalizedHarmonicCurv_eq_self (i + 2) (hη₂ s hs_mem),
    H.normalizedHarmonicCurv_eq_self (i + 2) (hη₂ a ha)]
  symm
  refine integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) hint
  have htI : t ∈ I := has ht
  have hη₂_t := hη₂ t ht
  have hdiff : DifferentiableAt ℝ (H.harmonicCurv (i + 2)) t := by
    have hquot : H.harmonicCurv (i + 2) = fun u ↦
        lorentzInner n (C.V ⟨i, by omega⟩ u) H.W /
          lorentzInner n (C.V ⟨0, by omega⟩ u) H.W := by
      ext u; exact H.harmonicCurv_V ⟨i, by omega⟩ u
    rw [hquot]
    exact ((hasDerivAt_lorentzInner_left H.W
      (C.V_differentiableAt ⟨i, by omega⟩ htI)).differentiableAt.div
      (hasDerivAt_lorentzInner_left H.W
        (C.V_differentiableAt ⟨0, by omega⟩ htI)).differentiableAt hη₂_t)
  have hder : deriv (H.harmonicCurv (i + 2)) t =
      C.κ ⟨i, by omega⟩ t * H.normalizedHarmonicCurv 1 t -
        C.τ ⟨i - 1, by omega⟩ t * H.normalizedHarmonicCurv (i + 1) t +
        C.τ ⟨i, by omega⟩ t * H.normalizedHarmonicCurv (i + 3) t := by
    have h := H.deriv_harmonicCurv_mid i hi1 hi2 htI hη₂_t
    rw [hμ t ht, zero_mul, sub_zero] at h
    rw [H.normalizedHarmonicCurv_eq_self 1 hη₂_t,
      H.normalizedHarmonicCurv_eq_self (i + 1) hη₂_t,
      H.normalizedHarmonicCurv_eq_self (i + 3) hη₂_t]
    exact h
  rw [← hder]
  exact hdiff.hasDerivAt

/-- **Theorem 3, Case 4 (terminal index $i = n - 1$, eqs. (3.38)–(3.39))**: when
$\eta_2(t) = \langle V_1(t), W \rangle$ is constant and nonvanishing on $[a, s] \subseteq I$,
$$G_{n+1}(s) - G_{n+1}(a) = \int_a^s \bigl(\kappa_n(t) G_1(t) - \tau_{n-1}(t) G_n(t)\bigr)\,dt.$$ -/
theorem normalizedHarmonicCurv_V_last_integral {a s : ℝ} (has : Set.uIcc a s ⊆ I)
    (hη₂ : ∀ t ∈ Set.uIcc a s,
      lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ t) H.W ≠ 0)
    (hμ : ∀ t ∈ Set.uIcc a s, H.harmonicLogDeriv t = 0)
    (hint : IntervalIntegrable (fun t ↦
      C.κ ⟨n - 1, by have := C.dim_ge_two; omega⟩ t * H.normalizedHarmonicCurv 1 t -
        C.τ ⟨n - 2, by have := C.dim_ge_two; omega⟩ t * H.normalizedHarmonicCurv n t)
      MeasureTheory.volume a s) :
    H.normalizedHarmonicCurv (n + 1) s - H.normalizedHarmonicCurv (n + 1) a =
      ∫ t in a..s,
        (C.κ ⟨n - 1, by have := C.dim_ge_two; omega⟩ t * H.normalizedHarmonicCurv 1 t -
          C.τ ⟨n - 2, by have := C.dim_ge_two; omega⟩ t * H.normalizedHarmonicCurv n t) := by
  have hn := C.dim_ge_two
  have ha : a ∈ Set.uIcc a s := Set.left_mem_uIcc
  have hs_mem : s ∈ Set.uIcc a s := Set.right_mem_uIcc
  rw [H.normalizedHarmonicCurv_eq_self (n + 1) (hη₂ s hs_mem),
    H.normalizedHarmonicCurv_eq_self (n + 1) (hη₂ a ha)]
  symm
  refine integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) hint
  have htI : t ∈ I := has ht
  have hη₂_t := hη₂ t ht
  have hdiff : DifferentiableAt ℝ (H.harmonicCurv (n + 1)) t := by
    have hquot : H.harmonicCurv (n + 1) = fun u ↦
        lorentzInner n (C.V ⟨n - 1, by omega⟩ u) H.W /
          lorentzInner n (C.V ⟨0, by omega⟩ u) H.W := by
      ext u
      have hidx : n - 1 + 2 = n + 1 := by omega
      simpa [hidx] using H.harmonicCurv_V ⟨n - 1, by omega⟩ u
    rw [hquot]
    exact ((hasDerivAt_lorentzInner_left H.W
      (C.V_differentiableAt ⟨n - 1, by omega⟩ htI)).differentiableAt.div
      (hasDerivAt_lorentzInner_left H.W
        (C.V_differentiableAt ⟨0, by omega⟩ htI)).differentiableAt hη₂_t)
  have hder : deriv (H.harmonicCurv (n + 1)) t =
      C.κ ⟨n - 1, by omega⟩ t * H.normalizedHarmonicCurv 1 t -
        C.τ ⟨n - 2, by omega⟩ t * H.normalizedHarmonicCurv n t := by
    have h := H.deriv_harmonicCurv_V_last htI hη₂_t
    rw [hμ t ht, zero_mul, sub_zero] at h
    rw [H.normalizedHarmonicCurv_eq_self 1 hη₂_t,
      H.normalizedHarmonicCurv_eq_self n hη₂_t]
    exact h
  rw [← hder]
  exact hdiff.hasDerivAt

/-- **Theorem 3, Case 5 (eq. (3.40))**: when $\eta_2(t) = \langle V_1(t), W \rangle$ is constant
and nonvanishing on $[a, s] \subseteq I$,
$$G_{n+2}(s) - G_{n+2}(a) = -\int_a^s \sum_{i=1}^n \kappa_i(t) G_{i+1}(t)\,dt.$$ -/
theorem normalizedHarmonicCurv_last_integral {a s : ℝ} (has : Set.uIcc a s ⊆ I)
    (hη₂ : ∀ t ∈ Set.uIcc a s,
      lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ t) H.W ≠ 0)
    (hμ : ∀ t ∈ Set.uIcc a s, H.harmonicLogDeriv t = 0)
    (hint : IntervalIntegrable (fun t ↦
      -∑ i : Fin n, C.κ i t * H.normalizedHarmonicCurv (i.1 + 2) t)
      MeasureTheory.volume a s) :
    H.normalizedHarmonicCurv (n + 2) s - H.normalizedHarmonicCurv (n + 2) a =
      ∫ t in a..s,
        (-∑ i : Fin n, C.κ i t * H.normalizedHarmonicCurv (i.1 + 2) t) := by
  have hn := C.dim_ge_two
  have ha : a ∈ Set.uIcc a s := Set.left_mem_uIcc
  have hs_mem : s ∈ Set.uIcc a s := Set.right_mem_uIcc
  rw [H.normalizedHarmonicCurv_eq_self (n + 2) (hη₂ s hs_mem),
    H.normalizedHarmonicCurv_eq_self (n + 2) (hη₂ a ha)]
  symm
  refine integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) hint
  have htI : t ∈ I := has ht
  have hη₂_t := hη₂ t ht
  have hdiff : DifferentiableAt ℝ (H.harmonicCurv (n + 2)) t := by
    have hquot : H.harmonicCurv (n + 2) = fun u ↦
        lorentzInner n (C.y u) H.W / lorentzInner n (C.V ⟨0, by omega⟩ u) H.W := by
      ext u; exact H.harmonicCurv_last u
    rw [hquot]
    exact ((hasDerivAt_lorentzInner_left H.W (C.y_differentiableAt htI)).differentiableAt.div
      (hasDerivAt_lorentzInner_left H.W
        (C.V_differentiableAt ⟨0, by omega⟩ htI)).differentiableAt hη₂_t)
  have hder : deriv (H.harmonicCurv (n + 2)) t =
      -∑ i : Fin n, C.κ i t * H.normalizedHarmonicCurv (i.1 + 2) t := by
    have h := H.deriv_harmonicCurv_last htI hη₂_t
    rw [hμ t ht, zero_mul, sub_zero] at h
    have hsum :
        (∑ i : Fin n, C.κ i t * H.normalizedHarmonicCurv (i.1 + 2) t) =
        ∑ i : Fin n, C.κ i t * H.harmonicCurv (i.1 + 2) t := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [H.normalizedHarmonicCurv_eq_self (i.1 + 2) hη₂_t]
    rw [hsum]
    exact h
  rw [← hder]
  exact hdiff.hasDerivAt

/-- **Theorem 3, Case 5 (split-sum form, eq. (3.40))**: isolating the $i = 1$ term using
$G_2(t) = 1$,
$$G_{n+2}(s) - G_{n+2}(a) = -\int_a^s \left(\kappa_1(t) +
  \sum_{j=1}^{n-1} \kappa_{j+1}(t) G_{j+2}(t)\right)\,dt.$$ -/
theorem normalizedHarmonicCurv_last_integral_split {a s : ℝ} (has : Set.uIcc a s ⊆ I)
    (hη₂ : ∀ t ∈ Set.uIcc a s,
      lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ t) H.W ≠ 0)
    (hμ : ∀ t ∈ Set.uIcc a s, H.harmonicLogDeriv t = 0)
    (hint : IntervalIntegrable (fun t ↦
      -∑ i : Fin n, C.κ i t * H.normalizedHarmonicCurv (i.1 + 2) t)
      MeasureTheory.volume a s) :
    H.normalizedHarmonicCurv (n + 2) s - H.normalizedHarmonicCurv (n + 2) a =
      ∫ t in a..s,
        -(C.κ ⟨0, by have := C.dim_ge_two; omega⟩ t +
          ∑ j : Fin (n - 1),
            C.κ ⟨j.1 + 1, by have := C.dim_ge_two; omega⟩ t *
              H.normalizedHarmonicCurv (j.1 + 3) t) := by
  have hn := C.dim_ge_two
  rw [H.normalizedHarmonicCurv_last_integral has hη₂ hμ hint]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  congr 1
  have hsum :
      (∑ i : Fin n, C.κ i t * H.normalizedHarmonicCurv (i.1 + 2) t) =
      ∑ i : Fin ((n - 1) + 1),
        C.κ ⟨i.1, by omega⟩ t * H.normalizedHarmonicCurv (i.1 + 2) t := by
    refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro b _
      exact ⟨⟨b.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro i _
      rfl
  rw [hsum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, zero_add, Fin.val_succ, H.normalizedHarmonicCurv_two (hη₂ t ht),
    mul_one]

end VnSlantHelix

end Papers.arxiv_2510_20396
