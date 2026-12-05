module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Giblin, Alexander Wettig, "Envelopes
   of lines, unfoldings and breaking symmetry", arXiv:2506.16547,
   https://arxiv.org/abs/2506.16547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2506_16547.GeneralEnvelope
public import Papers.arxiv_2506_16547.TwoCircleEnvelope

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Higher Singularities: Swallowtails and Butterflies (`HigherSingularities`)

Formalization of Section 5 (`\S\ref{s:higher}`, "Swallowtails and Butterflies") of Giblin and
Wettig, *Envelopes of lines, unfoldings and breaking symmetry* (`arXiv:2506.16547`), covering:
- Taylor expansions at $t = 0$ and $t = 4\pi$ for $m = 3/4, r = 5/2$;
- the standard swallowtail family $G(t,x,y,z)$ and its discriminant slices;
- Proposition 5.2 ruling out $(3, 4)$ swallowtails on symmetric
  two-circle envelopes;
- the standard butterfly family $H(t,w,x,y,z)$;
- the symmetry-breaking two-parameter family $\mathcal{F}(t,x,y,r,d)$
  and the emergence of genuine swallowtail points when $d \ne 0$;
- the Bruce--Giblin versality 3-jet criterion (`\S\ref{ss:tech}`) showing that
  $(r, d)$ versally unfolds the $(4, 5)$ butterfly at $m = 3/4, r = 5/2$ whereas the symmetric
  family ($d = 0$) does not.

## Source correspondence

* `Wettig-Giblin.tex` (`arXiv:2506.16547`):
  * Equations `\label{eq:taylor}`, Proposition `\label{prop:higher}`, Figure
    `\label{fig:2circles-m=1}`,
    and `\S\ref{ss:tech}`.

## Formalization notes

The Case-1 typographical constant $G_{tttt}(0,0,0,0) = 120$ (vs $4! = 24$) in
`\label{ss:standard-swallowtail}` is documented with a counterexample and exact theorem in
`Papers/arxiv_2506_16547/README.md`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2506_16547

/-! ### 1. Differential helpers and the symmetric two-circle family -/

private lemma deriv_cos_mul (c α : ℝ) :
    deriv (fun u ↦ c * Real.cos (α * u)) = fun u ↦ -c * α * Real.sin (α * u) := by
  ext u; exact (((Real.hasDerivAt_cos (α * u)).comp u
    ((hasDerivAt_id u).const_mul α)).const_mul c).deriv.trans (by ring)

private lemma deriv_sin_mul (c α : ℝ) :
    deriv (fun u ↦ c * Real.sin (α * u)) = fun u ↦ c * α * Real.cos (α * u) := by
  ext u; exact (((Real.hasDerivAt_sin (α * u)).comp u
    ((hasDerivAt_id u).const_mul α)).const_mul c).deriv.trans (by ring)

private lemma iteratedDeriv_add_cd {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun u ↦ f u + g u) t = iteratedDeriv n f t + iteratedDeriv n g t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
    exact deriv_fun_add (hf.differentiable_iteratedDeriv n (by simp)).differentiableAt
      (hg.differentiable_iteratedDeriv n (by simp)).differentiableAt

private lemma iteratedDeriv_const_mul_cd (c : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ f) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun u ↦ c * f u) t = c * iteratedDeriv n f t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
    exact deriv_const_mul c (hf.differentiable_iteratedDeriv n (by simp)).differentiableAt

private lemma iteratedDeriv_sub_cd {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun u ↦ f u - g u) t = iteratedDeriv n f t - iteratedDeriv n g t := by
  simpa [sub_eq_add_neg, neg_one_mul] using
    (iteratedDeriv_add_cd hf (hg.const_smul (-1 : ℝ)) n t).trans
      (congrArg (iteratedDeriv n f t + ·) (iteratedDeriv_const_mul_cd (-1) hg n t))

private lemma iteratedDeriv_succ_add_const (c : ℝ) (f : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    iteratedDeriv (n + 1) (fun u ↦ f u + c) t = iteratedDeriv (n + 1) f t := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ']; congr 1; ext u; exact deriv_add_const c

private lemma iteratedDeriv_cos_sin_mul (α t : ℝ) :
    (deriv (fun u ↦ Real.cos (α * u)) t = -α * Real.sin (α * t) ∧
      iteratedDeriv 2 (fun u ↦ Real.cos (α * u)) t = -(α ^ 2) * Real.cos (α * t) ∧
      iteratedDeriv 3 (fun u ↦ Real.cos (α * u)) t = α ^ 3 * Real.sin (α * t) ∧
      iteratedDeriv 4 (fun u ↦ Real.cos (α * u)) t = α ^ 4 * Real.cos (α * t) ∧
      iteratedDeriv 5 (fun u ↦ Real.cos (α * u)) t = -(α ^ 5) * Real.sin (α * t)) ∧
    (deriv (fun u ↦ Real.sin (α * u)) t = α * Real.cos (α * t) ∧
      iteratedDeriv 2 (fun u ↦ Real.sin (α * u)) t = -(α ^ 2) * Real.sin (α * t) ∧
      iteratedDeriv 3 (fun u ↦ Real.sin (α * u)) t = -(α ^ 3) * Real.cos (α * t) ∧
      iteratedDeriv 4 (fun u ↦ Real.sin (α * u)) t = α ^ 4 * Real.sin (α * t) ∧
      iteratedDeriv 5 (fun u ↦ Real.sin (α * u)) t = α ^ 5 * Real.cos (α * t)) := by
  have hc1 : deriv (fun u ↦ Real.cos (α * u)) = fun u ↦ -α * Real.sin (α * u) := by
    simpa using deriv_cos_mul 1 α
  have hs1 : deriv (fun u ↦ Real.sin (α * u)) = fun u ↦ α * Real.cos (α * u) := by
    simpa using deriv_sin_mul 1 α
  have hc2 : iteratedDeriv 2 (fun u ↦ Real.cos (α * u)) = fun u ↦ -(α ^ 2) * Real.cos (α * u) := by
    ext u; rw [iteratedDeriv_succ, iteratedDeriv_one, hc1, deriv_sin_mul]; ring
  have hs2 : iteratedDeriv 2 (fun u ↦ Real.sin (α * u)) = fun u ↦ -(α ^ 2) * Real.sin (α * u) := by
    ext u; rw [iteratedDeriv_succ, iteratedDeriv_one, hs1, deriv_cos_mul]; ring
  have hc3 : iteratedDeriv 3 (fun u ↦ Real.cos (α * u)) = fun u ↦ α ^ 3 * Real.sin (α * u) := by
    ext u; rw [iteratedDeriv_succ, hc2, deriv_cos_mul]; ring
  have hs3 : iteratedDeriv 3 (fun u ↦ Real.sin (α * u)) = fun u ↦ -(α ^ 3) * Real.cos (α * u) := by
    ext u; rw [iteratedDeriv_succ, hs2, deriv_sin_mul]; ring
  have hc4 : iteratedDeriv 4 (fun u ↦ Real.cos (α * u)) = fun u ↦ α ^ 4 * Real.cos (α * u) := by
    ext u; rw [iteratedDeriv_succ, hc3, deriv_sin_mul]; ring
  have hs4 : iteratedDeriv 4 (fun u ↦ Real.sin (α * u)) = fun u ↦ α ^ 4 * Real.sin (α * u) := by
    ext u; rw [iteratedDeriv_succ, hs3, deriv_cos_mul]; ring
  refine ⟨⟨congrFun hc1 t, congrFun hc2 t, congrFun hc3 t, congrFun hc4 t, ?_⟩,
    ⟨congrFun hs1 t, congrFun hs2 t, congrFun hs3 t, congrFun hs4 t, ?_⟩⟩
  · rw [iteratedDeriv_succ, hc4, deriv_cos_mul]; ring
  · rw [iteratedDeriv_succ, hs4, deriv_sin_mul]; ring

/-- First coordinate $X(t)$ of the symmetric two-circle envelope. -/
noncomputable abbrev twoCircleEnvX (m r t : ℝ) : ℝ := twoCircleEnvelopeX m r t
/-- Second coordinate $Y(t)$ of the symmetric two-circle envelope. -/
noncomputable abbrev twoCircleEnvY (m r t : ℝ) : ℝ := twoCircleEnvelopeY m r t

private lemma cos_sub_mul_eq (m t : ℝ) :
    Real.cos ((m - 1) * t) = Real.cos (m * t) * Real.cos t + Real.sin (m * t) * Real.sin t := by
  rw [show (m - 1) * t = m * t - t from by ring, Real.cos_sub]

private lemma sin_sub_mul_eq (m t : ℝ) :
    Real.sin ((m - 1) * t) = Real.sin (m * t) * Real.cos t - Real.cos (m * t) * Real.sin t := by
  rw [show (m - 1) * t = m * t - t from by ring, Real.sin_sub]

/-! ### 2. Taylor expansions at `t = 0` and `t = 4π` (`eq:taylor`, lines 540–543) -/

private noncomputable def numX34 (t : ℝ) : ℝ :=
  -(25 / 16 : ℝ) * Real.cos (1 * t) + (25 / 8 : ℝ) * Real.cos ((1 / 2 : ℝ) * t) +
    (-25 / 16 : ℝ) * Real.cos ((3 / 4 : ℝ) * t) + (15 / 16 : ℝ) * Real.cos ((-5 / 4 : ℝ) * t)
private noncomputable def numY34 (t : ℝ) : ℝ :=
  -(25 / 16 : ℝ) * Real.sin (1 * t) + (25 / 8 : ℝ) * Real.sin ((1 / 2 : ℝ) * t) +
    (-25 / 16 : ℝ) * Real.sin ((3 / 4 : ℝ) * t) + (-15 / 16 : ℝ) * Real.sin ((-5 / 4 : ℝ) * t)
private noncomputable def den34 (t : ℝ) : ℝ :=
  (35 / 8 : ℝ) * Real.cos ((-1 / 4 : ℝ) * t) - (91 / 16 : ℝ)

private lemma den34_ne_zero (t : ℝ) : den34 t ≠ 0 := by
  rw [den34]; have hc := Real.cos_le_one ((-1 / 4 : ℝ) * t); linarith

private lemma numXY34_eq (t : ℝ) :
    den34 t * twoCircleEnvX (3 / 4) (5 / 2) t = numX34 t ∧
      den34 t * twoCircleEnvY (3 / 4) (5 / 2) t = numY34 t := by
  have hdeq : twoCircleDenom (3 / 4) (5 / 2) t = den34 t := by
    rw [twoCircleDenom_apply, den34]; ring_nf
  have ha1 : ((1 / 2 : ℝ) * t + t) / 2 = (3 / 4 : ℝ) * t := by ring
  have ha2 : ((1 / 2 : ℝ) * t - t) / 2 = ((3 / 4 : ℝ) - 1) * t := by ring
  have hb1 : ((3 / 4 : ℝ) * t + (-5 / 4 : ℝ) * t) / 2 = ((3 / 4 : ℝ) - 1) * t := by ring
  have hb2 : ((3 / 4 : ℝ) * t - (-5 / 4 : ℝ) * t) / 2 = t := by ring
  refine ⟨?_, ?_⟩
  · rw [twoCircleEnvX, twoCircleEnvelopeX_apply, twoCircleNumX_apply, hdeq,
      mul_div_cancel₀ _ (den34_ne_zero t), numX34]
    simp only [one_mul]
    have h1 := Real.cos_add_cos ((1 / 2 : ℝ) * t) t
    have h2 := Real.cos_add_cos ((3 / 4 : ℝ) * t) ((-5 / 4 : ℝ) * t)
    rw [ha1, ha2] at h1; rw [hb1, hb2] at h2
    linear_combination -(25 / 8 : ℝ) * h1 - (15 / 16 : ℝ) * h2
  · rw [twoCircleEnvY, twoCircleEnvelopeY_apply, twoCircleNumY_apply, hdeq,
      mul_div_cancel₀ _ (den34_ne_zero t), numY34]
    simp only [one_mul]
    have h1 := Real.sin_add_sin ((1 / 2 : ℝ) * t) t
    have h2 := Real.sin_sub_sin ((3 / 4 : ℝ) * t) ((-5 / 4 : ℝ) * t)
    rw [ha1, ha2] at h1; rw [hb2, hb1] at h2
    linear_combination -(25 / 8 : ℝ) * h1 - (15 / 16 : ℝ) * h2

private lemma leibniz_den34 {f g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g)
    (hfg : ∀ u, den34 u * f u = g u) (n : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
      iteratedDeriv k den34 t * iteratedDeriv (n - k) f t = iteratedDeriv n g t := by
  have hd : ContDiff ℝ ⊤ den34 := by unfold den34; fun_prop
  have hfe : f = fun u ↦ g u / den34 u := by
    ext u; rw [← hfg u, mul_div_cancel_left₀ _ (den34_ne_zero u)]
  rw [← funext hfg, iteratedDeriv_fun_mul (hd.of_le le_top).contDiffAt
    (hfe ▸ ((hg.div hd den34_ne_zero).of_le le_top).contDiffAt)]

private lemma iteratedDeriv_succ_den34 (n : ℕ) (t : ℝ) :
    iteratedDeriv (n + 1) den34 t =
      (35 / 8 : ℝ) * iteratedDeriv (n + 1) (fun u ↦ Real.cos ((-1 / 4 : ℝ) * u)) t := by
  rw [show den34 = fun u ↦ (35 / 8 : ℝ) * Real.cos ((-1 / 4 : ℝ) * u) + (-91 / 16 : ℝ) by
      ext u; simp [den34]; ring,
    iteratedDeriv_succ_add_const, iteratedDeriv_const_mul_cd _ (by fun_prop)]

private lemma iteratedDeriv_numX34 (n : ℕ) (t : ℝ) :
    iteratedDeriv n numX34 t =
      -(25 / 16 : ℝ) * iteratedDeriv n (fun u ↦ Real.cos (1 * u)) t +
      (25 / 8 : ℝ) * iteratedDeriv n (fun u ↦ Real.cos ((1 / 2 : ℝ) * u)) t +
      (-25 / 16 : ℝ) * iteratedDeriv n (fun u ↦ Real.cos ((3 / 4 : ℝ) * u)) t +
      (15 / 16 : ℝ) * iteratedDeriv n (fun u ↦ Real.cos ((-5 / 4 : ℝ) * u)) t := by
  unfold numX34; repeat rw [iteratedDeriv_add_cd (by fun_prop) (by fun_prop)]
  repeat rw [iteratedDeriv_const_mul_cd _ (by fun_prop)]

private lemma iteratedDeriv_numY34 (n : ℕ) (t : ℝ) :
    iteratedDeriv n numY34 t =
      -(25 / 16 : ℝ) * iteratedDeriv n (fun u ↦ Real.sin (1 * u)) t +
      (25 / 8 : ℝ) * iteratedDeriv n (fun u ↦ Real.sin ((1 / 2 : ℝ) * u)) t +
      (-25 / 16 : ℝ) * iteratedDeriv n (fun u ↦ Real.sin ((3 / 4 : ℝ) * u)) t +
      (-15 / 16 : ℝ) * iteratedDeriv n (fun u ↦ Real.sin ((-5 / 4 : ℝ) * u)) t := by
  unfold numY34; repeat rw [iteratedDeriv_add_cd (by fun_prop) (by fun_prop)]
  repeat rw [iteratedDeriv_const_mul_cd _ (by fun_prop)]

private lemma leibniz_X34 (n : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
      iteratedDeriv k den34 t * iteratedDeriv (n - k) (twoCircleEnvX (3 / 4) (5 / 2)) t =
      iteratedDeriv n numX34 t :=
  leibniz_den34 (by unfold numX34; fun_prop) (fun u ↦ (numXY34_eq u).1) n t

private lemma leibniz_Y34 (n : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
      iteratedDeriv k den34 t * iteratedDeriv (n - k) (twoCircleEnvY (3 / 4) (5 / 2)) t =
      iteratedDeriv n numY34 t :=
  leibniz_den34 (by unfold numY34; fun_prop) (fun u ↦ (numXY34_eq u).2) n t

/-- Left cusp (`t = 0`) Taylor expansion for $X(t)$ at $m = 3/4, r = 5/2$. -/
theorem twoCircleEnvX_taylor_zero :
    twoCircleEnvX (3 / 4) (5 / 2) 0 = -5 / 7 ∧ deriv (twoCircleEnvX (3 / 4) (5 / 2)) 0 = 0 ∧
      iteratedDeriv 2 (twoCircleEnvX (3 / 4) (5 / 2)) 0 = 0 ∧
      iteratedDeriv 3 (twoCircleEnvX (3 / 4) (5 / 2)) 0 = 0 ∧
      iteratedDeriv 4 (twoCircleEnvX (3 / 4) (5 / 2)) 0 / 24 = -25 / 1792 := by
  have e0 := (numXY34_eq 0).1; have e1 := leibniz_X34 1 0; have e2 := leibniz_X34 2 0
  have e3 := leibniz_X34 3 0; have e4 := leibniz_X34 4 0
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, iteratedDeriv_succ_den34, iteratedDeriv_numX34,
    den34, numX34, iteratedDeriv_cos_sin_mul 1 0, iteratedDeriv_cos_sin_mul (1 / 2) 0,
    iteratedDeriv_cos_sin_mul (3 / 4) 0, iteratedDeriv_cos_sin_mul (-5 / 4) 0,
    iteratedDeriv_cos_sin_mul (-1 / 4) 0, mul_zero, Real.sin_zero, Real.cos_zero] at e0 e1 e2 e3 e4
  norm_num at e0 e1 e2 e3 e4
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Left cusp (`t = 0`) Taylor expansion for $Y(t)$ at $m = 3/4, r = 5/2$. -/
theorem twoCircleEnvY_taylor_zero :
    twoCircleEnvY (3 / 4) (5 / 2) 0 = 0 ∧ deriv (twoCircleEnvY (3 / 4) (5 / 2)) 0 = 0 ∧
      iteratedDeriv 2 (twoCircleEnvY (3 / 4) (5 / 2)) 0 = 0 ∧
      iteratedDeriv 3 (twoCircleEnvY (3 / 4) (5 / 2)) 0 = 0 ∧
      iteratedDeriv 4 (twoCircleEnvY (3 / 4) (5 / 2)) 0 = 0 ∧
      iteratedDeriv 5 (twoCircleEnvY (3 / 4) (5 / 2)) 0 / 120 = -5 / 768 := by
  have e0 := (numXY34_eq 0).2; have e1 := leibniz_Y34 1 0; have e2 := leibniz_Y34 2 0
  have e3 := leibniz_Y34 3 0; have e4 := leibniz_Y34 4 0; have e5 := leibniz_Y34 5 0
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, iteratedDeriv_succ_den34, iteratedDeriv_numY34,
    den34, numY34, iteratedDeriv_cos_sin_mul 1 0, iteratedDeriv_cos_sin_mul (1 / 2) 0,
    iteratedDeriv_cos_sin_mul (3 / 4) 0, iteratedDeriv_cos_sin_mul (-5 / 4) 0,
    iteratedDeriv_cos_sin_mul (-1 / 4) 0, mul_zero, Real.sin_zero,
    Real.cos_zero] at e0 e1 e2 e3 e4 e5
  norm_num at e0 e1 e2 e3 e4 e5
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma trig_four_pi :
    Real.cos (1 * (4 * Real.pi)) = 1 ∧ Real.sin (1 * (4 * Real.pi)) = 0 ∧
      Real.cos ((1 / 2 : ℝ) * (4 * Real.pi)) = 1 ∧ Real.sin ((1 / 2 : ℝ) * (4 * Real.pi)) = 0 ∧
      Real.cos ((3 / 4 : ℝ) * (4 * Real.pi)) = -1 ∧
      Real.sin ((3 / 4 : ℝ) * (4 * Real.pi)) = 0 ∧
      Real.cos ((-5 / 4 : ℝ) * (4 * Real.pi)) = -1 ∧
      Real.sin ((-5 / 4 : ℝ) * (4 * Real.pi)) = 0 ∧
      Real.cos ((-1 / 4 : ℝ) * (4 * Real.pi)) = -1 ∧
      Real.sin ((-1 / 4 : ℝ) * (4 * Real.pi)) = 0 := by
  have h3p : Real.cos (3 * Real.pi) = -1 ∧ Real.sin (3 * Real.pi) = 0 := by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_pi, Real.sin_pi]; exact ⟨rfl, rfl⟩
  have h5p : Real.cos (5 * Real.pi) = -1 ∧ Real.sin (5 * Real.pi) = 0 := by
    rw [show 5 * Real.pi = 3 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi, h3p.1, h3p.2]; exact ⟨rfl, rfl⟩
  refine ⟨by rw [show 1 * (4 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_two_pi],
    by rw [show 1 * (4 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_two_pi],
    by rw [show (1 / 2 : ℝ) * (4 * Real.pi) = 2 * Real.pi by ring, Real.cos_two_pi],
    by rw [show (1 / 2 : ℝ) * (4 * Real.pi) = 2 * Real.pi by ring, Real.sin_two_pi],
    by rw [show (3 / 4 : ℝ) * (4 * Real.pi) = 3 * Real.pi by ring]; exact h3p.1,
    by rw [show (3 / 4 : ℝ) * (4 * Real.pi) = 3 * Real.pi by ring]; exact h3p.2,
    by rw [show (-5 / 4 : ℝ) * (4 * Real.pi) = -(5 * Real.pi) by ring, Real.cos_neg]; exact h5p.1,
    by rw [show (-5 / 4 : ℝ) * (4 * Real.pi) = -(5 * Real.pi) by ring, Real.sin_neg,
      h5p.2, neg_zero],
    by rw [show (-1 / 4 : ℝ) * (4 * Real.pi) = -Real.pi by ring, Real.cos_neg, Real.cos_pi],
    by rw [show (-1 / 4 : ℝ) * (4 * Real.pi) = -Real.pi by ring, Real.sin_neg,
      Real.sin_pi, neg_zero]⟩

/-- Right cusp (`t = 4π`) Taylor expansion for $X(t)$ at $m = 3/4, r = 5/2$. -/
theorem twoCircleEnvX_taylor_four_pi :
    twoCircleEnvX (3 / 4) (5 / 2) (4 * Real.pi) = -5 / 23 ∧
      deriv (twoCircleEnvX (3 / 4) (5 / 2)) (4 * Real.pi) = 0 ∧
      iteratedDeriv 2 (twoCircleEnvX (3 / 4) (5 / 2)) (4 * Real.pi) / 2 = -75 / 1058 := by
  have e0 := (numXY34_eq (4 * Real.pi)).1; have e1 := leibniz_X34 1 (4 * Real.pi)
  have e2 := leibniz_X34 2 (4 * Real.pi)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, iteratedDeriv_succ_den34, iteratedDeriv_numX34,
    den34, numX34, iteratedDeriv_cos_sin_mul 1 (4 * Real.pi),
    iteratedDeriv_cos_sin_mul (1 / 2) (4 * Real.pi),
    iteratedDeriv_cos_sin_mul (3 / 4) (4 * Real.pi),
    iteratedDeriv_cos_sin_mul (-5 / 4) (4 * Real.pi),
    iteratedDeriv_cos_sin_mul (-1 / 4) (4 * Real.pi), trig_four_pi] at e0 e1 e2
  norm_num at e0 e1 e2; exact ⟨by linarith, by linarith, by linarith⟩

/-- Right cusp (`t = 4π`) Taylor expansion for $Y(t)$ at $m = 3/4, r = 5/2$. -/
theorem twoCircleEnvY_taylor_four_pi :
    twoCircleEnvY (3 / 4) (5 / 2) (4 * Real.pi) = 0 ∧
      deriv (twoCircleEnvY (3 / 4) (5 / 2)) (4 * Real.pi) = 0 ∧
      iteratedDeriv 2 (twoCircleEnvY (3 / 4) (5 / 2)) (4 * Real.pi) = 0 ∧
      iteratedDeriv 3 (twoCircleEnvY (3 / 4) (5 / 2)) (4 * Real.pi) / 6 = -25 / 644 := by
  have e0 := (numXY34_eq (4 * Real.pi)).2; have e1 := leibniz_Y34 1 (4 * Real.pi)
  have e2 := leibniz_Y34 2 (4 * Real.pi); have e3 := leibniz_Y34 3 (4 * Real.pi)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, iteratedDeriv_succ_den34, iteratedDeriv_numY34,
    den34, numY34, iteratedDeriv_cos_sin_mul 1 (4 * Real.pi),
    iteratedDeriv_cos_sin_mul (1 / 2) (4 * Real.pi),
    iteratedDeriv_cos_sin_mul (3 / 4) (4 * Real.pi),
    iteratedDeriv_cos_sin_mul (-5 / 4) (4 * Real.pi),
    iteratedDeriv_cos_sin_mul (-1 / 4) (4 * Real.pi), trig_four_pi] at e0 e1 e2 e3
  norm_num at e0 e1 e2 e3; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### 3. Standard swallowtail (`ss:standard-swallowtail`, `eq:G`, lines 561–585) -/

/-- Standard swallowtail family $G(t, x, y, z) = t^4 + x + y t + z t^2$. -/
noncomputable def standardSwallowtailG (t x y z : ℝ) : ℝ :=
  lineFamily (fun _ ↦ 1) (fun u ↦ u) (fun u ↦ u ^ 4 + z * u ^ 2) t x y
/-- First coordinate $x(t) = 3t^4 + z t^2$ of the $z$-slice of the swallowtail discriminant. -/
def swallowtailSliceX (z t : ℝ) : ℝ := 3 * t ^ 4 + z * t ^ 2
/-- Second coordinate $y(t) = -4t^3 - 2 z t$ of the $z$-slice of the swallowtail discriminant. -/
def swallowtailSliceY (z t : ℝ) : ℝ := -4 * t ^ 3 - 2 * z * t

/-- Discriminant characterization $G = G_t = 0 \iff x = 3t^4 + zt^2 \wedge y = -4t^3 - 2zt$. -/
theorem standardSwallowtail_discriminant_iff (t x y z : ℝ) :
    standardSwallowtailG t x y z = 0 ∧
      lineFamilyDt (fun _ ↦ 1) (fun u ↦ u) (fun u ↦ u ^ 4 + z * u ^ 2) t x y = 0 ↔
      x = swallowtailSliceX z t ∧ y = swallowtailSliceY z t := by
  have hdt : deriv (fun u : ℝ ↦ u ^ 4 + z * u ^ 2) t = 4 * t ^ 3 + 2 * z * t := by
    rw [deriv_fun_add (by fun_prop) (by fun_prop), (hasDerivAt_pow 4 t).deriv,
      ((hasDerivAt_pow 2 t).const_mul z).deriv]; ring
  simp only [standardSwallowtailG, lineFamily_apply, lineFamilyDt_apply, deriv_const', deriv_id'',
    hdt, swallowtailSliceX, swallowtailSliceY]
  exact ⟨fun ⟨hG, hGt⟩ ↦ ⟨by linear_combination hG - t * hGt, by linear_combination hGt⟩,
    fun ⟨hx, hy⟩ ↦ ⟨by rw [hx, hy]; ring, by rw [hy]; ring⟩⟩

/-- At $z = 0, t = 0$, the swallowtail discriminant has the $(3, 4)$ cusp parametrization
$(3t^4, -4t^3)$ and $G_{tttt}(0, 0, 0, 0) = 24 \ne 0$ (correcting $120$ for $4! = 24$). -/
theorem standardSwallowtail_origin_singularity (t : ℝ) :
    (swallowtailSliceX 0 t, swallowtailSliceY 0 t) = (3 * t ^ 4, -4 * t ^ 3) ∧
      lineFamilyDtt (fun _ ↦ 1) (fun u ↦ u) (fun u ↦ u ^ 4) 0 0 0 = 0 ∧
      lineFamilyDttt (fun _ ↦ 1) (fun u ↦ u) (fun u ↦ u ^ 4) 0 0 0 = 0 ∧
      lineFamilyDtttt (fun _ ↦ 1) (fun u ↦ u) (fun u ↦ u ^ 4) 0 0 0 = 24 := by
  have hd1 : deriv (fun u : ℝ ↦ u ^ 4) = fun u ↦ 4 * u ^ 3 := by
    ext u; simp [(hasDerivAt_pow 4 u).deriv]
  have hd2 : iteratedDeriv 2 (fun u : ℝ ↦ u ^ 4) = fun u ↦ 12 * u ^ 2 := by
    ext u; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, ((hasDerivAt_pow 3 u).const_mul 4).deriv]
    ring
  have hd3 : iteratedDeriv 3 (fun u : ℝ ↦ u ^ 4) = fun u ↦ 24 * u := by
    ext u; rw [iteratedDeriv_succ, hd2, ((hasDerivAt_pow 2 u).const_mul 12).deriv]; ring
  have hd4 : iteratedDeriv 4 (fun u : ℝ ↦ u ^ 4) = fun _ ↦ 24 := by
    ext u; rw [iteratedDeriv_succ, hd3]; simp
  refine ⟨by simp [swallowtailSliceX, swallowtailSliceY],
    by rw [lineFamilyDtt_apply, hd2]; norm_num,
    by rw [lineFamilyDttt_apply, hd3]; norm_num, by rw [lineFamilyDtttt_apply, hd4]; norm_num⟩

/-- Source discrepancy counterexample: for $G(t, x, y, z) = t^4 + x + y t + z t^2$ at $z = 0$,
the fourth derivative at the origin is $G_{tttt}(0, 0, 0, 0) = 4! = 24 \ne 120$. -/
theorem erratum_swallowtail_Gtttt_ne_120 :
    lineFamilyDtttt (fun _ ↦ 1) (fun u ↦ u) (fun u ↦ u ^ 4) 0 0 0 = 24 ∧
      lineFamilyDtttt (fun _ ↦ 1) (fun u ↦ u) (fun u ↦ u ^ 4) 0 0 0 ≠ 120 := by
  have h := (standardSwallowtail_origin_singularity 0).2.2.2
  exact ⟨h, by rw [h]; norm_num⟩

private lemma deriv_swallowtailSlice (z t : ℝ) :
    deriv (swallowtailSliceX z) t = 12 * t ^ 3 + 2 * z * t ∧
      deriv (swallowtailSliceY z) t = -12 * t ^ 2 - 2 * z :=
  ⟨by unfold swallowtailSliceX; rw [deriv_fun_add (by fun_prop) (by fun_prop),
      ((hasDerivAt_pow 4 t).const_mul 3).deriv, ((hasDerivAt_pow 2 t).const_mul z).deriv]; ring,
    by unfold swallowtailSliceY; rw [deriv_fun_sub (by fun_prop) (by fun_prop),
      ((hasDerivAt_pow 3 t).const_mul (-4 : ℝ)).deriv, deriv_const_mul (2 * z) (by fun_prop),
      deriv_id'']; ring⟩

/-- For $z > 0$, the swallowtail slice $(x(t), y(t))$ is regular and injective. -/
theorem swallowtailSlice_smooth_of_pos {z : ℝ} (hz : 0 < z) :
    (∀ t : ℝ, ¬ (deriv (swallowtailSliceX z) t = 0 ∧ deriv (swallowtailSliceY z) t = 0)) ∧
      (∀ t₁ t₂ : ℝ, swallowtailSliceX z t₁ = swallowtailSliceX z t₂ ∧
        swallowtailSliceY z t₁ = swallowtailSliceY z t₂ → t₁ = t₂) := by
  refine ⟨fun t ⟨_, hY⟩ ↦ by rw [(deriv_swallowtailSlice z t).2] at hY; nlinarith [sq_nonneg t],
    fun t₁ t₂ ⟨_, hY⟩ ↦ ?_⟩
  simp only [swallowtailSliceY] at hY; by_contra hne
  have hfac : 2 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) + z = 0 :=
    (mul_eq_zero.mp (by linarith :
      -2 * (t₁ - t₂) * (2 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) + z) = 0)).resolve_left
      fun h1 ↦ hne (by linarith)
  nlinarith [sq_nonneg (t₁ + t₂), sq_nonneg t₁, sq_nonneg t₂]

/-- For $z < 0$, the swallowtail slice has two simple ($A_2$) cusps at $t = \pm\sqrt{-z/6}$. -/
theorem swallowtailSlice_cusps_of_neg {z : ℝ} (hz : z < 0) :
    (∀ t : ℝ, deriv (swallowtailSliceX z) t = 0 ∧ deriv (swallowtailSliceY z) t = 0 ↔
      t = Real.sqrt (-z / 6) ∨ t = -Real.sqrt (-z / 6)) ∧
      Real.sqrt (-z / 6) ≠ -Real.sqrt (-z / 6) ∧
      (∀ t : ℝ, t = Real.sqrt (-z / 6) ∨ t = -Real.sqrt (-z / 6) →
        higherCuspDet (swallowtailSliceX z) (swallowtailSliceY z) t ≠ 0) := by
  have hsq : Real.sqrt (-z / 6) ^ 2 = -z / 6 := Real.sq_sqrt (by linarith)
  have hd2X : iteratedDeriv 2 (swallowtailSliceX z) = fun t ↦ 36 * t ^ 2 + 2 * z := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun u ↦ (deriv_swallowtailSlice z u).1,
      deriv_fun_add (by fun_prop) (by fun_prop), ((hasDerivAt_pow 3 t).const_mul 12).deriv,
      deriv_const_mul (2 * z) (by fun_prop), deriv_id'']; ring
  have hd3X : iteratedDeriv 3 (swallowtailSliceX z) = fun t ↦ 72 * t := by
    ext t; rw [iteratedDeriv_succ, hd2X, deriv_add_const, ((hasDerivAt_pow 2 t).const_mul 36).deriv]
    ring
  have hd2Y : iteratedDeriv 2 (swallowtailSliceY z) = fun t ↦ -24 * t := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun u ↦ (deriv_swallowtailSlice z u).2,
      (((hasDerivAt_pow 2 t).const_mul (-12 : ℝ)).sub_const (2 * z)).deriv]; ring
  have hd3Y : iteratedDeriv 3 (swallowtailSliceY z) = fun _ ↦ -24 := by
    ext t; rw [iteratedDeriv_succ, hd2Y]; simp
  refine ⟨fun t ↦ ?_, fun heq ↦ by
      have h0 : Real.sqrt (-z / 6) = 0 := by linarith only [heq]
      rw [h0] at hsq; linarith, fun t ht ↦ ?_⟩
  · rw [(deriv_swallowtailSlice z t).1, (deriv_swallowtailSlice z t).2]
    refine ⟨fun ⟨_, hY⟩ ↦
      sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : t ^ 2 = Real.sqrt (-z / 6) ^ 2), ?_⟩
    rintro (rfl | rfl)
    · exact ⟨by linear_combination (12 * Real.sqrt (-z / 6)) * hsq, by linear_combination -12 * hsq⟩
    · exact ⟨by linear_combination (-12 * Real.sqrt (-z / 6)) * hsq,
        by linear_combination -12 * hsq⟩
  · simp only [higherCuspDet_apply, hd2X, hd3X, hd2Y, hd3Y]
    rcases ht with rfl | rfl <;>
      linarith [show (36 * Real.sqrt (-z / 6) ^ 2 + 2 * z) * (-24) -
        72 * Real.sqrt (-z / 6) * (-24 * Real.sqrt (-z / 6)) = -192 * z by
          linear_combination 864 * hsq]

/-- For $z < 0$, the swallowtail slice has a unique self-crossing at $t = \pm\sqrt{-z/2}$. -/
theorem swallowtailSlice_selfCrossing_of_neg {z t₁ t₂ : ℝ} (hz : z < 0) :
    t₁ ≠ t₂ ∧ swallowtailSliceX z t₁ = swallowtailSliceX z t₂ ∧
      swallowtailSliceY z t₁ = swallowtailSliceY z t₂ ↔
      (t₁ = Real.sqrt (-z / 2) ∧ t₂ = -Real.sqrt (-z / 2)) ∨
        (t₁ = -Real.sqrt (-z / 2) ∧ t₂ = Real.sqrt (-z / 2)) := by
  have hsq : Real.sqrt (-z / 2) ^ 2 = -z / 2 := Real.sq_sqrt (by linarith)
  simp only [swallowtailSliceX, swallowtailSliceY]
  refine ⟨fun ⟨hne, hX, hY⟩ ↦ ?_, ?_⟩
  · have hY0 : 2 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) + z = 0 :=
      (mul_eq_zero.mp (by linarith :
        -2 * (t₁ - t₂) * (2 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) + z) = 0)).resolve_left
        fun h1 ↦ hne (by linarith)
    have hsum : t₁ + t₂ = 0 := by
      rcases mul_eq_zero.mp (by linarith :
          (t₁ - t₂) * (t₁ + t₂) * (3 * (t₁ ^ 2 + t₂ ^ 2) + z) = 0) with h12 | h3
      · exact (mul_eq_zero.mp h12).resolve_left fun h1 ↦ hne (by linarith)
      · exfalso; exact hne (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (t₁ - t₂) ^ 2 = 0)))
    have ht2 : t₂ = -t₁ := by linarith
    rw [ht2] at hY0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (by linarith : t₁ ^ 2 = Real.sqrt (-z / 2) ^ 2) with rfl | rfl
    · exact Or.inl ⟨rfl, ht2⟩
    · exact Or.inr ⟨rfl, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      refine ⟨fun h ↦ by have h0 : Real.sqrt (-z / 2) = 0 := by linarith only [h]
                         rw [h0] at hsq; linarith, by ring, ?_⟩
    · linear_combination -8 * Real.sqrt (-z / 2) * hsq
    · linear_combination 8 * Real.sqrt (-z / 2) * hsq

/-! ### 4. Higher derivatives on symmetric two-circle envelopes (`prop:higher`, lines 645–660) -/

private lemma twoCircleDenom_mul_line {m r t a b c : ℝ} (hD : twoCircleDenom m r t ≠ 0) :
    twoCircleDenom m r t * (a * twoCircleEnvX m r t + b * twoCircleEnvY m r t + c) =
      a * (r * (Real.cos (m * t) * (r * Real.cos ((m - 1) * t) - 1) +
        m * Real.cos t * (Real.cos ((m - 1) * t) - r))) +
      b * (r * (Real.sin (m * t) * (r * Real.cos ((m - 1) * t) - 1) +
        m * Real.sin t * (Real.cos ((m - 1) * t) - r))) + twoCircleDenom m r t * c := by
  rw [twoCircleEnvX, twoCircleEnvY, twoCircleEnvelopeX_apply, twoCircleEnvelopeY_apply,
    twoCircleNumX_apply, twoCircleNumY_apply]
  field_simp [hD]

private lemma iteratedDeriv_twoCircle_split (m r t : ℝ) (k : ℕ) :
    iteratedDeriv k (twoCircleA m r) t =
      r * iteratedDeriv k (fun u ↦ Real.sin (m * u)) t -
        iteratedDeriv k (fun u ↦ Real.sin (1 * u)) t ∧
      iteratedDeriv k (twoCircleB m r) t =
        iteratedDeriv k (fun u ↦ Real.cos (1 * u)) t -
          r * iteratedDeriv k (fun u ↦ Real.cos (m * u)) t ∧
      iteratedDeriv k (twoCircleC m r) t =
        -r * iteratedDeriv k (fun u ↦ Real.sin ((m - 1) * u)) t := by
  refine ⟨?_, ?_, iteratedDeriv_const_mul_cd (-r) (by fun_prop) k t⟩
  · rw [show twoCircleA m r = fun u ↦ r * Real.sin (m * u) - Real.sin (1 * u) by
        ext u; simp [twoCircleA_apply],
      iteratedDeriv_sub_cd (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_cd r (by fun_prop)]
  · rw [show twoCircleB m r = fun u ↦ Real.cos (1 * u) - r * Real.cos (m * u) by
        ext u; simp [twoCircleB_apply],
      iteratedDeriv_sub_cd (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_cd r (by fun_prop)]

private lemma iteratedDeriv_twoCircle_all (m r t : ℝ) :
    (iteratedDeriv 2 (twoCircleA m r) t = -m ^ 2 * r * Real.sin (m * t) + Real.sin t ∧
      iteratedDeriv 2 (twoCircleB m r) t = m ^ 2 * r * Real.cos (m * t) - Real.cos t ∧
      iteratedDeriv 2 (twoCircleC m r) t = r * (m - 1) ^ 2 * Real.sin ((m - 1) * t)) ∧
    (iteratedDeriv 3 (twoCircleA m r) t = -m ^ 3 * r * Real.cos (m * t) + Real.cos t ∧
      iteratedDeriv 3 (twoCircleB m r) t = -m ^ 3 * r * Real.sin (m * t) + Real.sin t ∧
      iteratedDeriv 3 (twoCircleC m r) t = r * (m - 1) ^ 3 * Real.cos ((m - 1) * t)) ∧
    (iteratedDeriv 4 (twoCircleA m r) t = m ^ 4 * r * Real.sin (m * t) - Real.sin t ∧
      iteratedDeriv 4 (twoCircleB m r) t = -m ^ 4 * r * Real.cos (m * t) + Real.cos t ∧
      iteratedDeriv 4 (twoCircleC m r) t = -r * (m - 1) ^ 4 * Real.sin ((m - 1) * t)) ∧
    (iteratedDeriv 5 (twoCircleA m r) t = m ^ 5 * r * Real.cos (m * t) - Real.cos t ∧
      iteratedDeriv 5 (twoCircleB m r) t = m ^ 5 * r * Real.sin (m * t) - Real.sin t ∧
      iteratedDeriv 5 (twoCircleC m r) t = -r * (m - 1) ^ 5 * Real.cos ((m - 1) * t)) := by
  have p2 := iteratedDeriv_twoCircle_split m r t 2; have p3 := iteratedDeriv_twoCircle_split m r t 3
  have p4 := iteratedDeriv_twoCircle_split m r t 4; have p5 := iteratedDeriv_twoCircle_split m r t 5
  simp only [iteratedDeriv_cos_sin_mul 1 t] at p2 p3 p4 p5
  simp only [iteratedDeriv_cos_sin_mul m t, iteratedDeriv_cos_sin_mul (m - 1) t, one_mul]
    at p2 p3 p4 p5
  exact ⟨⟨by linarith [p2.1], by linarith [p2.2.1], by linarith [p2.2.2]⟩,
    ⟨by linarith [p3.1], by linarith [p3.2.1], by linarith [p3.2.2]⟩,
    ⟨by linarith [p4.1], by linarith [p4.2.1], by linarith [p4.2.2]⟩,
    ⟨by linarith [p5.1], by linarith [p5.2.1], by linarith [p5.2.2]⟩⟩

private lemma trig_reduce_mt (m t : ℝ) :
    Real.sin (m * t) ^ 2 = 1 - Real.cos (m * t) ^ 2 ∧ Real.sin t ^ 2 = 1 - Real.cos t ^ 2 ∧
      Real.sin (m * t) ^ 3 = Real.sin (m * t) * (1 - Real.cos (m * t) ^ 2) ∧
      Real.sin t ^ 3 = Real.sin t * (1 - Real.cos t ^ 2) := by
  have h1 : Real.sin (m * t) ^ 2 = 1 - Real.cos (m * t) ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq (m * t)
  have h2 : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linear_combination Real.sin_sq_add_cos_sq t
  exact ⟨h1, h2, by linear_combination Real.sin (m * t) * h1, by linear_combination Real.sin t * h2⟩

/-- Closed-form formula for $D(t) F_{tt}(t, X(t), Y(t))$ on the symmetric two-circle envelope. -/
theorem twoCircleDenom_mul_lineFamilyDtt {m r t : ℝ} (hD : twoCircleDenom m r t ≠ 0) :
    twoCircleDenom m r t * lineFamilyDtt (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t
        (twoCircleEnvX m r t) (twoCircleEnvY m r t) =
      -r * m * Real.sin ((m - 1) * t) *
        (r * (m + 1) * Real.cos ((m - 1) * t) - ((2 * m - 1) * r ^ 2 + (2 - m))) := by
  have h := (iteratedDeriv_twoCircle_all m r t).1
  rw [lineFamilyDtt_apply, h.1, h.2.1, h.2.2, twoCircleDenom_mul_line hD, twoCircleDenom_apply,
    cos_sub_mul_eq, sin_sub_mul_eq]; ring_nf

/-- Closed-form formula for $D(t) F_{ttt}(t, X(t), Y(t))$ on the symmetric two-circle envelope. -/
theorem twoCircleDenom_mul_lineFamilyDttt {m r t : ℝ} (hD : twoCircleDenom m r t ≠ 0) :
    twoCircleDenom m r t * lineFamilyDttt (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t
        (twoCircleEnvX m r t) (twoCircleEnvY m r t) =
      r * m * (m - 1) * (-2 * r * (m + 1) * Real.cos ((m - 1) * t) ^ 2 +
        ((2 * m - 1) * r ^ 2 + (2 - m)) * Real.cos ((m - 1) * t) + r * (m + 1)) := by
  have h := (iteratedDeriv_twoCircle_all m r t).2.1
  obtain ⟨hsm2, hst2, hsm3, hst3⟩ := trig_reduce_mt m t
  rw [lineFamilyDttt_apply, h.1, h.2.1, h.2.2, twoCircleDenom_mul_line hD, twoCircleDenom_apply,
    cos_sub_mul_eq]; ring_nf; rw [hsm3, hsm2, hst3, hst2]; ring

/-- Closed-form formula for $D(t) F_{tttt}(t, X(t), Y(t))$ on the symmetric two-circle envelope. -/
theorem twoCircleDenom_mul_lineFamilyDtttt {m r t : ℝ} (hD : twoCircleDenom m r t ≠ 0) :
    twoCircleDenom m r t * lineFamilyDtttt (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t
        (twoCircleEnvX m r t) (twoCircleEnvY m r t) =
      r * Real.sin ((m - 1) * t) *
        ((m ^ 5 + 1 - (m - 1) ^ 4 * (m + 1)) * r * Real.cos ((m - 1) * t) +
          (-m ^ 5 + m * (m - 1) ^ 4) * r ^ 2 + (-1 + (m - 1) ^ 4)) := by
  have h := (iteratedDeriv_twoCircle_all m r t).2.2.1
  rw [lineFamilyDtttt_apply, h.1, h.2.1, h.2.2, twoCircleDenom_mul_line hD, twoCircleDenom_apply,
    cos_sub_mul_eq, sin_sub_mul_eq]; ring

/-- Closed-form formula for $D(t) F_{ttttt}(t, X(t), Y(t))$ on the symmetric two-circle envelope.
-/
theorem twoCircleDenom_mul_lineFamilyDttttt {m r t : ℝ} (hD : twoCircleDenom m r t ≠ 0) :
    twoCircleDenom m r t * lineFamilyDttttt (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t
        (twoCircleEnvX m r t) (twoCircleEnvY m r t) =
      r * ((m ^ 5 * r - Real.cos ((m - 1) * t)) * (r * Real.cos ((m - 1) * t) - 1) +
        m * (m ^ 5 * r * Real.cos ((m - 1) * t) - 1) * (Real.cos ((m - 1) * t) - r) -
        (m - 1) ^ 5 * Real.cos ((m - 1) * t) *
          (r * (m + 1) * Real.cos ((m - 1) * t) - (m * r ^ 2 + 1))) := by
  have h := (iteratedDeriv_twoCircle_all m r t).2.2.2
  obtain ⟨hsm2, hst2, hsm3, hst3⟩ := trig_reduce_mt m t
  rw [lineFamilyDttttt_apply, h.1, h.2.1, h.2.2, twoCircleDenom_mul_line hD, twoCircleDenom_apply,
    cos_sub_mul_eq]; ring_nf; rw [hsm3, hsm2, hst3, hst2]; ring

/-- When $r > 1$, $m \notin \{0, 1\}$, `twoCircleDenom m r t ≠ 0`, and $\sin((m-1)t) = 0$,
$F_{ttt} = 0$ iff $\cos((m-1)t) = 1 \wedge r = (2-m)/(2m-1)$ or
$\cos((m-1)t) = -1 \wedge r = (m-2)/(2m-1)$. -/
theorem twoCircle_prop_higher_i {m r t : ℝ}
    (hr : 1 < r) (hm0 : m ≠ 0) (hm2 : m ≠ 1)
    (hD : twoCircleDenom m r t ≠ 0) (hsin : Real.sin ((m - 1) * t) = 0) :
    lineFamilyDttt (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t
        (twoCircleEnvX m r t) (twoCircleEnvY m r t) = 0 ↔
      (Real.cos ((m - 1) * t) = 1 ∧ r = (2 - m) / (2 * m - 1)) ∨
        (Real.cos ((m - 1) * t) = -1 ∧ r = (m - 2) / (2 * m - 1)) := by
  have hcsq : Real.cos ((m - 1) * t) ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq ((m - 1) * t), hsin]
  have hf := twoCircleDenom_mul_lineFamilyDttt hD
  have hpre : r * m * (m - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by linarith) hm0) (sub_ne_zero.mpr hm2)
  rcases sq_eq_one_iff.mp hcsq with hc | hc
  · rw [hc, show -2 * r * (m + 1) * 1 ^ 2 + ((2 * m - 1) * r ^ 2 + (2 - m)) * 1 +
      r * (m + 1) = (r - 1) * ((2 * m - 1) * r - (2 - m)) from by ring] at hf
    refine ⟨fun hF3 ↦ ?_, ?_⟩
    · rw [hF3, mul_zero] at hf
      have hlin : (2 * m - 1) * r - (2 - m) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_left hpre)).resolve_left (by linarith)
      have hmhalf : 2 * m - 1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul, zero_sub] at hlin; linarith
      exact Or.inl ⟨hc, eq_div_of_mul_eq hmhalf (by linarith)⟩
    · rintro (⟨_, rfl⟩ | ⟨_, _⟩)
      · have hmhalf : 2 * m - 1 ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hr; linarith
        rw [mul_div_cancel₀ _ hmhalf, sub_self, mul_zero, mul_zero] at hf
        exact (mul_eq_zero.mp hf).resolve_left hD
      · linarith
  · rw [hc, show -2 * r * (m + 1) * (-1) ^ 2 + ((2 * m - 1) * r ^ 2 + (2 - m)) * (-1) +
      r * (m + 1) = -(r + 1) * ((2 * m - 1) * r - (m - 2)) from by ring] at hf
    refine ⟨fun hF3 ↦ ?_, ?_⟩
    · rw [hF3, mul_zero] at hf
      have hlin : (2 * m - 1) * r - (m - 2) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_left hpre)).resolve_left (by linarith)
      have hmhalf : 2 * m - 1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul, zero_sub] at hlin; linarith
      exact Or.inr ⟨hc, eq_div_of_mul_eq hmhalf (by linarith)⟩
    · rintro (⟨_, _⟩ | ⟨_, rfl⟩)
      · linarith
      · have hmhalf : 2 * m - 1 ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hr; linarith
        rw [mul_div_cancel₀ _ hmhalf, sub_self, mul_zero, mul_zero] at hf
        exact (mul_eq_zero.mp hf).resolve_left hD

/-- When $r > 1$, $m \notin \{0, 1\}$, `twoCircleDenom m r t ≠ 0`, $\sin((m-1)t) = 0$, and
$F_{ttt} = 0$, then $F_{tttt} = 0$ and $F_{ttttt} \ne 0$, raising the singular type to $(4, 5)$. -/
theorem twoCircle_prop_higher_ii {m r t : ℝ}
    (hr : 1 < r) (hm0 : m ≠ 0) (hm2 : m ≠ 1)
    (hD : twoCircleDenom m r t ≠ 0) (hsin : Real.sin ((m - 1) * t) = 0)
    (hF3 : lineFamilyDttt (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t
      (twoCircleEnvX m r t) (twoCircleEnvY m r t) = 0) :
    lineFamilyDtttt (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t
        (twoCircleEnvX m r t) (twoCircleEnvY m r t) = 0 ∧
      lineFamilyDttttt (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t
        (twoCircleEnvX m r t) (twoCircleEnvY m r t) ≠ 0 := by
  have h4 := twoCircleDenom_mul_lineFamilyDtttt hD; rw [hsin, mul_zero, zero_mul] at h4
  refine ⟨(mul_eq_zero.mp h4).resolve_left hD, fun hF5 ↦ ?_⟩
  have h5 := twoCircleDenom_mul_lineFamilyDttttt hD; rw [hF5, mul_zero] at h5
  rcases (twoCircle_prop_higher_i hr hm0 hm2 hD hsin).mp hF3 with ⟨he, hr'⟩ | ⟨he, hr'⟩ <;>
    · have hmhalf : 2 * m - 1 ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hr'; linarith
      have hmhalf' : m * 2 - 1 ≠ 0 := by rwa [mul_comm]
      have hm1' : m + 1 ≠ 0 := fun h0 ↦ by
        rw [show m = -1 by linarith] at hr'; norm_num at hr'; linarith
      have hm2' : m - 2 ≠ 0 := fun h0 ↦ by
        rw [show m = 2 by linarith] at hr'; norm_num at hr'; linarith
      rw [he, hr'] at h5; field_simp [hmhalf, hmhalf'] at h5
      have hzero : 3 * m * (m + 1) * (m - 2) ^ 2 * (m - 1) ^ 3 * (2 * m - 1) = 0 := by
        linear_combination -h5
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm0)
        hm1') (pow_ne_zero 2 hm2')) (pow_ne_zero 3 (sub_ne_zero.mpr hm2))) hmhalf hzero

/-- For $r > 1$ and $m \notin \{-1, 0, 1\}$ with `twoCircleDenom m r t ≠ 0`, on the extra-cusp
branch $\cos((m-1)t) = \frac{(2m-1)r^2 + (2-m)}{r(m+1)}$, $F_{ttt} = 0$ forces $m \ne 1/2$,
$r = |(m-2)/(2m-1)|$, and $\sin((m-1)t) = 0$. -/
theorem twoCircle_prop_higher_iii {m r t : ℝ}
    (hr : 1 < r) (hm1 : m ≠ -1) (hm0 : m ≠ 0) (hm2 : m ≠ 1)
    (hD : twoCircleDenom m r t ≠ 0)
    (hcos : Real.cos ((m - 1) * t) = ((2 * m - 1) * r ^ 2 + (2 - m)) / (r * (m + 1)))
    (hF3 : lineFamilyDttt (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t
      (twoCircleEnvX m r t) (twoCircleEnvY m r t) = 0) :
    m ≠ 1 / 2 ∧ r = |(m - 2) / (2 * m - 1)| ∧ Real.sin ((m - 1) * t) = 0 := by
  have hrm1 : r * (m + 1) ≠ 0 := mul_ne_zero (by linarith) fun h ↦ hm1 (by linarith)
  have h3 := twoCircleDenom_mul_lineFamilyDttt hD; rw [hF3, mul_zero] at h3
  have hquad : (2 * m - 1) * r ^ 2 + (2 - m) = r * (m + 1) * Real.cos ((m - 1) * t) := by
    rw [hcos, mul_div_cancel₀ _ hrm1]
  have hsimp : r * m * (m - 1) * (-2 * r * (m + 1) * Real.cos ((m - 1) * t) ^ 2 +
      ((2 * m - 1) * r ^ 2 + (2 - m)) * Real.cos ((m - 1) * t) + r * (m + 1)) =
      r ^ 2 * m * (m - 1) * (m + 1) * Real.sin ((m - 1) * t) ^ 2 := by
    linear_combination (r * m * (m - 1) * Real.cos ((m - 1) * t)) * hquad -
      (r ^ 2 * m * (m - 1) * (m + 1)) * Real.sin_sq_add_cos_sq ((m - 1) * t)
  rw [hsimp] at h3
  have hpre : r ^ 2 * m * (m - 1) * (m + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (by linarith)) hm0)
      (sub_ne_zero.mpr hm2)) fun h ↦ hm1 (by linarith)
  have hsin : Real.sin ((m - 1) * t) = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp h3.symm).resolve_left hpre)
  rcases (twoCircle_prop_higher_i hr hm0 hm2 hD hsin).mp hF3 with ⟨_, hrval⟩ | ⟨_, hrval⟩
  · have hmhalf : m ≠ 1 / 2 := fun h ↦ by rw [h] at hrval; norm_num at hrval; linarith
    have hneg : (m - 2) / (2 * m - 1) = -r := by rw [hrval]; ring
    exact ⟨hmhalf, by rw [hneg, abs_of_neg (by linarith), neg_neg], hsin⟩
  · have hmhalf : m ≠ 1 / 2 := fun h ↦ by rw [h] at hrval; norm_num at hrval; linarith
    exact ⟨hmhalf, by rw [hrval, abs_of_pos (by linarith)], hsin⟩

/-- At any cusp ($F_{tt} = 0$) of a symmetric two-circle envelope ($r > 1$,
$m \notin \{-1, 0, 1\}$, `twoCircleDenom m r t ≠ 0`), $F_{ttt} = 0$ implies $F_{tttt} = 0$, so
no $(3, 4)$ swallowtail singularity occurs. -/
theorem twoCircle_no_swallowtail {m r t : ℝ}
    (hr : 1 < r) (hm1 : m ≠ -1) (hm0 : m ≠ 0) (hm2 : m ≠ 1)
    (hD : twoCircleDenom m r t ≠ 0)
    (hF2 : lineFamilyDtt (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t
      (twoCircleEnvX m r t) (twoCircleEnvY m r t) = 0)
    (hF3 : lineFamilyDttt (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t
      (twoCircleEnvX m r t) (twoCircleEnvY m r t) = 0) :
    lineFamilyDtttt (twoCircleA m r) (twoCircleB m r) (twoCircleC m r) t
      (twoCircleEnvX m r t) (twoCircleEnvY m r t) = 0 := by
  have h2 := twoCircleDenom_mul_lineFamilyDtt hD; rw [hF2, mul_zero] at h2
  have hrm : -r * m ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by linarith)) hm0
  have hrm1 : r * (m + 1) ≠ 0 := mul_ne_zero (by linarith) fun h ↦ hm1 (by linarith)
  have hsin : Real.sin ((m - 1) * t) = 0 := by
    rcases mul_eq_zero.mp h2.symm with h1 | hc
    · exact (mul_eq_zero.mp h1).resolve_left hrm
    · exact (twoCircle_prop_higher_iii hr hm1 hm0 hm2 hD
        (eq_div_of_mul_eq hrm1 (by linarith)) hF3).2.2
  have h4 := twoCircleDenom_mul_lineFamilyDtttt hD
  rw [hsin, mul_zero, zero_mul] at h4; exact (mul_eq_zero.mp h4).resolve_left hD

/-- Distinction of the two cusps for $m = 3/4, r = 5/2$: at $t = 0$ the cusp is a higher
$(4, 5)$ butterfly singularity ($F_{tt} = F_{ttt} = F_{tttt} = 0$, $F_{ttttt} \ne 0$), whereas at
$t = 4\pi$ it is an ordinary simple cusp ($F_{tt} = 0$, $F_{ttt} \ne 0$). -/
theorem twoCircle_m3over4_cusps_distinguished :
    (twoCircleDenom (3 / 4) (5 / 2) 0 ≠ 0 ∧
      lineFamilyDtt (twoCircleA (3 / 4) (5 / 2)) (twoCircleB (3 / 4) (5 / 2))
        (twoCircleC (3 / 4) (5 / 2)) 0 (twoCircleEnvX (3 / 4) (5 / 2) 0)
        (twoCircleEnvY (3 / 4) (5 / 2) 0) = 0 ∧
      lineFamilyDttt (twoCircleA (3 / 4) (5 / 2)) (twoCircleB (3 / 4) (5 / 2))
        (twoCircleC (3 / 4) (5 / 2)) 0 (twoCircleEnvX (3 / 4) (5 / 2) 0)
        (twoCircleEnvY (3 / 4) (5 / 2) 0) = 0 ∧
      lineFamilyDtttt (twoCircleA (3 / 4) (5 / 2)) (twoCircleB (3 / 4) (5 / 2))
        (twoCircleC (3 / 4) (5 / 2)) 0 (twoCircleEnvX (3 / 4) (5 / 2) 0)
        (twoCircleEnvY (3 / 4) (5 / 2) 0) = 0 ∧
      lineFamilyDttttt (twoCircleA (3 / 4) (5 / 2)) (twoCircleB (3 / 4) (5 / 2))
        (twoCircleC (3 / 4) (5 / 2)) 0 (twoCircleEnvX (3 / 4) (5 / 2) 0)
        (twoCircleEnvY (3 / 4) (5 / 2) 0) ≠ 0) ∧
    (twoCircleDenom (3 / 4) (5 / 2) (4 * Real.pi) ≠ 0 ∧
      lineFamilyDtt (twoCircleA (3 / 4) (5 / 2)) (twoCircleB (3 / 4) (5 / 2))
        (twoCircleC (3 / 4) (5 / 2)) (4 * Real.pi) (twoCircleEnvX (3 / 4) (5 / 2) (4 * Real.pi))
        (twoCircleEnvY (3 / 4) (5 / 2) (4 * Real.pi)) = 0 ∧
      lineFamilyDttt (twoCircleA (3 / 4) (5 / 2)) (twoCircleB (3 / 4) (5 / 2))
        (twoCircleC (3 / 4) (5 / 2)) (4 * Real.pi) (twoCircleEnvX (3 / 4) (5 / 2) (4 * Real.pi))
        (twoCircleEnvY (3 / 4) (5 / 2) (4 * Real.pi)) ≠ 0) := by
  have hr : (1 : ℝ) < 5 / 2 := by norm_num
  have hm0 : (3 / 4 : ℝ) ≠ 0 := by norm_num
  have hm2 : (3 / 4 : ℝ) ≠ 1 := by norm_num
  have hD0 : twoCircleDenom (3 / 4) (5 / 2) 0 ≠ 0 := by
    rw [twoCircleDenom_apply]; norm_num
  have hsin0 : Real.sin (((3 / 4 : ℝ) - 1) * 0) = 0 := by simp
  have hcos0 : Real.cos (((3 / 4 : ℝ) - 1) * 0) = 1 := by simp
  have hF2_0 : lineFamilyDtt (twoCircleA (3 / 4) (5 / 2)) (twoCircleB (3 / 4) (5 / 2))
      (twoCircleC (3 / 4) (5 / 2)) 0 (twoCircleEnvX (3 / 4) (5 / 2) 0)
      (twoCircleEnvY (3 / 4) (5 / 2) 0) = 0 := by
    have h := twoCircleDenom_mul_lineFamilyDtt hD0
    rw [hsin0, mul_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hD0
  have hF3_0 : lineFamilyDttt (twoCircleA (3 / 4) (5 / 2)) (twoCircleB (3 / 4) (5 / 2))
      (twoCircleC (3 / 4) (5 / 2)) 0 (twoCircleEnvX (3 / 4) (5 / 2) 0)
      (twoCircleEnvY (3 / 4) (5 / 2) 0) = 0 :=
    (twoCircle_prop_higher_i hr hm0 hm2 hD0 hsin0).mpr (Or.inl ⟨hcos0, by norm_num⟩)
  obtain ⟨hF4_0, hF5_0⟩ := twoCircle_prop_higher_ii hr hm0 hm2 hD0 hsin0 hF3_0
  have hang4 : ((3 / 4 : ℝ) - 1) * (4 * Real.pi) = -Real.pi := by ring
  have hsin4 : Real.sin (((3 / 4 : ℝ) - 1) * (4 * Real.pi)) = 0 := by
    rw [hang4, Real.sin_neg, Real.sin_pi, neg_zero]
  have hcos4 : Real.cos (((3 / 4 : ℝ) - 1) * (4 * Real.pi)) = -1 := by
    rw [hang4, Real.cos_neg, Real.cos_pi]
  have hD4 : twoCircleDenom (3 / 4) (5 / 2) (4 * Real.pi) ≠ 0 := by
    rw [twoCircleDenom_apply, hcos4]; norm_num
  have hF2_4 : lineFamilyDtt (twoCircleA (3 / 4) (5 / 2)) (twoCircleB (3 / 4) (5 / 2))
      (twoCircleC (3 / 4) (5 / 2)) (4 * Real.pi) (twoCircleEnvX (3 / 4) (5 / 2) (4 * Real.pi))
      (twoCircleEnvY (3 / 4) (5 / 2) (4 * Real.pi)) = 0 := by
    have h := twoCircleDenom_mul_lineFamilyDtt hD4
    rw [hsin4, mul_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hD4
  have hF3_4 : lineFamilyDttt (twoCircleA (3 / 4) (5 / 2)) (twoCircleB (3 / 4) (5 / 2))
      (twoCircleC (3 / 4) (5 / 2)) (4 * Real.pi) (twoCircleEnvX (3 / 4) (5 / 2) (4 * Real.pi))
      (twoCircleEnvY (3 / 4) (5 / 2) (4 * Real.pi)) ≠ 0 := by
    intro hF3
    rcases (twoCircle_prop_higher_i hr hm0 hm2 hD4 hsin4).mp hF3 with
      ⟨hc, _⟩ | ⟨_, hrval⟩
    · rw [hcos4] at hc; norm_num at hc
    · norm_num at hrval
  exact ⟨⟨hD0, hF2_0, hF3_0, hF4_0, hF5_0⟩, ⟨hD4, hF2_4, hF3_4⟩⟩

private lemma m1over4_butterfly_at {t : ℝ} (ht0 : 0 ≤ t) (ht8 : t < 8 * Real.pi)
    (hsin : Real.sin (((1 / 4 : ℝ) - 1) * t) = 0)
    (hcos : Real.cos (((1 / 4 : ℝ) - 1) * t) = -1) :
    t ∈ Set.Ico (0 : ℝ) (8 * Real.pi) ∧
      twoCircleDenom (1 / 4) (7 / 2) t ≠ 0 ∧
      lineFamilyDtt (twoCircleA (1 / 4) (7 / 2)) (twoCircleB (1 / 4) (7 / 2))
        (twoCircleC (1 / 4) (7 / 2)) t (twoCircleEnvX (1 / 4) (7 / 2) t)
        (twoCircleEnvY (1 / 4) (7 / 2) t) = 0 ∧
      lineFamilyDttt (twoCircleA (1 / 4) (7 / 2)) (twoCircleB (1 / 4) (7 / 2))
        (twoCircleC (1 / 4) (7 / 2)) t (twoCircleEnvX (1 / 4) (7 / 2) t)
        (twoCircleEnvY (1 / 4) (7 / 2) t) = 0 ∧
      lineFamilyDtttt (twoCircleA (1 / 4) (7 / 2)) (twoCircleB (1 / 4) (7 / 2))
        (twoCircleC (1 / 4) (7 / 2)) t (twoCircleEnvX (1 / 4) (7 / 2) t)
        (twoCircleEnvY (1 / 4) (7 / 2) t) = 0 ∧
      lineFamilyDttttt (twoCircleA (1 / 4) (7 / 2)) (twoCircleB (1 / 4) (7 / 2))
        (twoCircleC (1 / 4) (7 / 2)) t (twoCircleEnvX (1 / 4) (7 / 2) t)
        (twoCircleEnvY (1 / 4) (7 / 2) t) ≠ 0 := by
  have hr : (1 : ℝ) < 7 / 2 := by norm_num
  have hm0 : (1 / 4 : ℝ) ≠ 0 := by norm_num
  have hm1 : (1 / 4 : ℝ) ≠ 1 := by norm_num
  have hD : twoCircleDenom (1 / 4) (7 / 2) t ≠ 0 := by
    rw [twoCircleDenom_apply, hcos]; norm_num
  have hF2 : lineFamilyDtt (twoCircleA (1 / 4) (7 / 2)) (twoCircleB (1 / 4) (7 / 2))
      (twoCircleC (1 / 4) (7 / 2)) t (twoCircleEnvX (1 / 4) (7 / 2) t)
      (twoCircleEnvY (1 / 4) (7 / 2) t) = 0 := by
    have h := twoCircleDenom_mul_lineFamilyDtt hD
    rw [hsin, mul_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hD
  have hF3 : lineFamilyDttt (twoCircleA (1 / 4) (7 / 2)) (twoCircleB (1 / 4) (7 / 2))
      (twoCircleC (1 / 4) (7 / 2)) t (twoCircleEnvX (1 / 4) (7 / 2) t)
      (twoCircleEnvY (1 / 4) (7 / 2) t) = 0 :=
    (twoCircle_prop_higher_i hr hm0 hm1 hD hsin).mpr (Or.inr ⟨hcos, by norm_num⟩)
  obtain ⟨hF4, hF5⟩ := twoCircle_prop_higher_ii hr hm0 hm1 hD hsin hF3
  exact ⟨⟨ht0, ht8⟩, hD, hF2, hF3, hF4, hF5⟩

private lemma m1over4_simple_at {t : ℝ} (ht0 : 0 ≤ t) (ht8 : t < 8 * Real.pi)
    (hsin : Real.sin (((1 / 4 : ℝ) - 1) * t) = 0)
    (hcos : Real.cos (((1 / 4 : ℝ) - 1) * t) = 1) :
    t ∈ Set.Ico (0 : ℝ) (8 * Real.pi) ∧
      twoCircleDenom (1 / 4) (7 / 2) t ≠ 0 ∧
      lineFamilyDtt (twoCircleA (1 / 4) (7 / 2)) (twoCircleB (1 / 4) (7 / 2))
        (twoCircleC (1 / 4) (7 / 2)) t (twoCircleEnvX (1 / 4) (7 / 2) t)
        (twoCircleEnvY (1 / 4) (7 / 2) t) = 0 ∧
      lineFamilyDttt (twoCircleA (1 / 4) (7 / 2)) (twoCircleB (1 / 4) (7 / 2))
        (twoCircleC (1 / 4) (7 / 2)) t (twoCircleEnvX (1 / 4) (7 / 2) t)
        (twoCircleEnvY (1 / 4) (7 / 2) t) ≠ 0 := by
  have hr : (1 : ℝ) < 7 / 2 := by norm_num
  have hm0 : (1 / 4 : ℝ) ≠ 0 := by norm_num
  have hm1 : (1 / 4 : ℝ) ≠ 1 := by norm_num
  have hD : twoCircleDenom (1 / 4) (7 / 2) t ≠ 0 := by
    rw [twoCircleDenom_apply, hcos]; norm_num
  have hF2 : lineFamilyDtt (twoCircleA (1 / 4) (7 / 2)) (twoCircleB (1 / 4) (7 / 2))
      (twoCircleC (1 / 4) (7 / 2)) t (twoCircleEnvX (1 / 4) (7 / 2) t)
      (twoCircleEnvY (1 / 4) (7 / 2) t) = 0 := by
    have h := twoCircleDenom_mul_lineFamilyDtt hD
    rw [hsin, mul_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hD
  have hF3 : lineFamilyDttt (twoCircleA (1 / 4) (7 / 2)) (twoCircleB (1 / 4) (7 / 2))
      (twoCircleC (1 / 4) (7 / 2)) t (twoCircleEnvX (1 / 4) (7 / 2) t)
      (twoCircleEnvY (1 / 4) (7 / 2) t) ≠ 0 := by
    intro h3
    rcases (twoCircle_prop_higher_i hr hm0 hm1 hD hsin).mp h3 with ⟨_, hrval⟩ | ⟨hc, _⟩
    · norm_num at hrval
    · rw [hcos] at hc; norm_num at hc
  exact ⟨⟨ht0, ht8⟩, hD, hF2, hF3⟩

/-- For $m = 1/4$ ($a = 1, b = 4$) on $[0, 8\pi)$, the two-circle envelope has $12$ finite
singular parameters at $r = 11/10$ and $r = 8/5$ and $6$ at $r = 7/2$; at $r = 7/2$, three
parameters $\{4\pi/3, 4\pi, 20\pi/3\}$ are $(4, 5)$ butterfly cusps and three
$\{0, 8\pi/3, 16\pi/3\}$ are simple cusps. -/
theorem twoCircle_figure4_m1over4 :
    Set.ncard {t ∈ Set.Ico (0 : ℝ) (8 * Real.pi) |
      twoCircleDenom (1 / 4) (11 / 10) t ≠ 0 ∧
        deriv (twoCircleEnvelopeX (1 / 4) (11 / 10)) t = 0 ∧
        deriv (twoCircleEnvelopeY (1 / 4) (11 / 10)) t = 0} = 12 ∧
    Set.ncard {t ∈ Set.Ico (0 : ℝ) (8 * Real.pi) |
      twoCircleDenom (1 / 4) (8 / 5) t ≠ 0 ∧
        deriv (twoCircleEnvelopeX (1 / 4) (8 / 5)) t = 0 ∧
        deriv (twoCircleEnvelopeY (1 / 4) (8 / 5)) t = 0} = 12 ∧
    Set.ncard {t ∈ Set.Ico (0 : ℝ) (8 * Real.pi) |
      twoCircleDenom (1 / 4) (7 / 2) t ≠ 0 ∧
        deriv (twoCircleEnvelopeX (1 / 4) (7 / 2)) t = 0 ∧
        deriv (twoCircleEnvelopeY (1 / 4) (7 / 2)) t = 0} = 6 ∧
    (∀ t ∈ ({4 * Real.pi / 3, 4 * Real.pi, 20 * Real.pi / 3} : Set ℝ),
      t ∈ Set.Ico (0 : ℝ) (8 * Real.pi) ∧
      twoCircleDenom (1 / 4) (7 / 2) t ≠ 0 ∧
      lineFamilyDtt (twoCircleA (1 / 4) (7 / 2)) (twoCircleB (1 / 4) (7 / 2))
        (twoCircleC (1 / 4) (7 / 2)) t (twoCircleEnvX (1 / 4) (7 / 2) t)
        (twoCircleEnvY (1 / 4) (7 / 2) t) = 0 ∧
      lineFamilyDttt (twoCircleA (1 / 4) (7 / 2)) (twoCircleB (1 / 4) (7 / 2))
        (twoCircleC (1 / 4) (7 / 2)) t (twoCircleEnvX (1 / 4) (7 / 2) t)
        (twoCircleEnvY (1 / 4) (7 / 2) t) = 0 ∧
      lineFamilyDtttt (twoCircleA (1 / 4) (7 / 2)) (twoCircleB (1 / 4) (7 / 2))
        (twoCircleC (1 / 4) (7 / 2)) t (twoCircleEnvX (1 / 4) (7 / 2) t)
        (twoCircleEnvY (1 / 4) (7 / 2) t) = 0 ∧
      lineFamilyDttttt (twoCircleA (1 / 4) (7 / 2)) (twoCircleB (1 / 4) (7 / 2))
        (twoCircleC (1 / 4) (7 / 2)) t (twoCircleEnvX (1 / 4) (7 / 2) t)
        (twoCircleEnvY (1 / 4) (7 / 2) t) ≠ 0) ∧
    (∀ t ∈ ({0, 8 * Real.pi / 3, 16 * Real.pi / 3} : Set ℝ),
      t ∈ Set.Ico (0 : ℝ) (8 * Real.pi) ∧
      twoCircleDenom (1 / 4) (7 / 2) t ≠ 0 ∧
      lineFamilyDtt (twoCircleA (1 / 4) (7 / 2)) (twoCircleB (1 / 4) (7 / 2))
        (twoCircleC (1 / 4) (7 / 2)) t (twoCircleEnvX (1 / 4) (7 / 2) t)
        (twoCircleEnvY (1 / 4) (7 / 2) t) = 0 ∧
      lineFamilyDttt (twoCircleA (1 / 4) (7 / 2)) (twoCircleB (1 / 4) (7 / 2))
        (twoCircleC (1 / 4) (7 / 2)) t (twoCircleEnvX (1 / 4) (7 / 2) t)
        (twoCircleEnvY (1 / 4) (7 / 2) t) ≠ 0) := by
  have hpi := Real.pi_pos
  have h8 : (2 * ((4 : ℤ) : ℝ) * Real.pi) = 8 * Real.pi := by push_cast; ring
  have hc11 := ncard_twoCircleSingular (m := 1 / 4) (r := 11 / 10) (a := 1) (b := 4)
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc8 := ncard_twoCircleSingular (m := 1 / 4) (r := 8 / 5) (a := 1) (b := 4)
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc7 := ncard_twoCircleSingular (m := 1 / 4) (r := 7 / 2) (a := 1) (b := 4)
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h8] at hc11 hc8 hc7
  refine ⟨hc11.trans (by norm_num), hc8.trans (by norm_num), hc7.trans (by norm_num), ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro t (rfl | rfl | rfl)
    · exact m1over4_butterfly_at (by positivity) (by linarith)
        (by rw [show ((1 / 4 : ℝ) - 1) * (4 * Real.pi / 3) = -Real.pi by ring,
          Real.sin_neg, Real.sin_pi, neg_zero])
        (by rw [show ((1 / 4 : ℝ) - 1) * (4 * Real.pi / 3) = -Real.pi by ring,
          Real.cos_neg, Real.cos_pi])
    · exact m1over4_butterfly_at (by positivity) (by linarith)
        (by rw [show ((1 / 4 : ℝ) - 1) * (4 * Real.pi) = -(Real.pi + 2 * Real.pi) by ring,
          Real.sin_neg, Real.sin_add_two_pi, Real.sin_pi, neg_zero])
        (by rw [show ((1 / 4 : ℝ) - 1) * (4 * Real.pi) = -(Real.pi + 2 * Real.pi) by ring,
          Real.cos_neg, Real.cos_add_two_pi, Real.cos_pi])
    · exact m1over4_butterfly_at (by positivity) (by linarith)
        (by rw [show ((1 / 4 : ℝ) - 1) * (20 * Real.pi / 3) =
            -((Real.pi + 2 * Real.pi) + 2 * Real.pi) by ring,
          Real.sin_neg, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_pi, neg_zero])
        (by rw [show ((1 / 4 : ℝ) - 1) * (20 * Real.pi / 3) =
            -((Real.pi + 2 * Real.pi) + 2 * Real.pi) by ring,
          Real.cos_neg, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_pi])
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro t (rfl | rfl | rfl)
    · exact m1over4_simple_at le_rfl (by linarith) (by simp) (by simp)
    · exact m1over4_simple_at (by positivity) (by linarith)
        (by rw [show ((1 / 4 : ℝ) - 1) * (8 * Real.pi / 3) = -(2 * Real.pi) by ring,
          Real.sin_neg, Real.sin_two_pi, neg_zero])
        (by rw [show ((1 / 4 : ℝ) - 1) * (8 * Real.pi / 3) = -(2 * Real.pi) by ring,
          Real.cos_neg, Real.cos_two_pi])
    · exact m1over4_simple_at (by positivity) (by linarith)
        (by rw [show ((1 / 4 : ℝ) - 1) * (16 * Real.pi / 3) =
            -(2 * Real.pi + 2 * Real.pi) by ring,
          Real.sin_neg, Real.sin_add_two_pi, Real.sin_two_pi, neg_zero])
        (by rw [show ((1 / 4 : ℝ) - 1) * (16 * Real.pi / 3) =
            -(2 * Real.pi + 2 * Real.pi) by ring,
          Real.cos_neg, Real.cos_add_two_pi, Real.cos_two_pi])

/-! ### 5. Standard butterfly (`ss:H`, `eq:H`, `eq:butterfly-param`, lines 686–740) -/

/-- Standard butterfly family $H(t, w, x, y, z) = t^5 + w + x t + y t^2 + z t^3$. -/
noncomputable def standardButterflyH (t w x y z : ℝ) : ℝ :=
  lineFamily (fun _ ↦ 1) (fun u ↦ u) (fun u ↦ u ^ 5 + y * u ^ 2 + z * u ^ 3) t w x
/-- First coordinate $w(t) = 4t^5 + 2 z t^3 + y t^2$ of the butterfly discriminant. -/
def butterflySliceW (y z t : ℝ) : ℝ := 4 * t ^ 5 + 2 * z * t ^ 3 + y * t ^ 2
/-- Second coordinate $x(t) = -5t^4 - 2 y t - 3 z t^2$ of the butterfly discriminant. -/
def butterflySliceX (y z t : ℝ) : ℝ := -5 * t ^ 4 - 2 * y * t - 3 * z * t ^ 2

/-- Discriminant characterization
$H = H_t = 0 \iff w = 4t^5 + 2zt^3 + yt^2 \wedge x = -5t^4 - 2yt - 3zt^2$. -/
theorem standardButterfly_discriminant_iff (t w x y z : ℝ) :
    standardButterflyH t w x y z = 0 ∧
      lineFamilyDt (fun _ ↦ 1) (fun u ↦ u)
        (fun u ↦ u ^ 5 + y * u ^ 2 + z * u ^ 3) t w x = 0 ↔
      w = butterflySliceW y z t ∧ x = butterflySliceX y z t := by
  have hdt : deriv (fun u : ℝ ↦ u ^ 5 + y * u ^ 2 + z * u ^ 3) t =
      5 * t ^ 4 + 2 * y * t + 3 * z * t ^ 2 := by
    rw [deriv_fun_add (by fun_prop) (by fun_prop), deriv_fun_add (by fun_prop) (by fun_prop)]
    simp [(hasDerivAt_pow 5 t).deriv, ((hasDerivAt_pow 2 t).const_mul y).deriv,
      ((hasDerivAt_pow 3 t).const_mul z).deriv]; ring
  simp only [standardButterflyH, lineFamily_apply, lineFamilyDt_apply, deriv_const', deriv_id'',
    hdt, butterflySliceW, butterflySliceX]
  exact ⟨fun ⟨hH, hHt⟩ ↦ ⟨by linear_combination hH - t * hHt, by linear_combination hHt⟩,
    fun ⟨hw, hx⟩ ↦ ⟨by rw [hw, hx]; ring, by rw [hx]; ring⟩⟩

/-- At $y = z = 0, t = 0$, the butterfly discriminant has the $(4, 5)$ parametrization
$(4t^5, -5t^4)$ and vanishing derivatives up to order $4$ with $H_{ttttt}(0, 0, 0, 0, 0) = 120$.
-/
theorem standardButterfly_origin_singularity (t : ℝ) :
    (butterflySliceW 0 0 t, butterflySliceX 0 0 t) = (4 * t ^ 5, -5 * t ^ 4) ∧
      lineFamilyDtt (fun _ ↦ 1) (fun u ↦ u) (fun u ↦ u ^ 5) 0 0 0 = 0 ∧
      lineFamilyDttt (fun _ ↦ 1) (fun u ↦ u) (fun u ↦ u ^ 5) 0 0 0 = 0 ∧
      lineFamilyDtttt (fun _ ↦ 1) (fun u ↦ u) (fun u ↦ u ^ 5) 0 0 0 = 0 ∧
      lineFamilyDttttt (fun _ ↦ 1) (fun u ↦ u) (fun u ↦ u ^ 5) 0 0 0 = 120 := by
  have hd1 : deriv (fun u : ℝ ↦ u ^ 5) = fun u ↦ 5 * u ^ 4 := by
    ext u; simp [(hasDerivAt_pow 5 u).deriv]
  have hd2 : iteratedDeriv 2 (fun u : ℝ ↦ u ^ 5) = fun u ↦ 20 * u ^ 3 := by
    ext u; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, ((hasDerivAt_pow 4 u).const_mul 5).deriv]
    ring
  have hd3 : iteratedDeriv 3 (fun u : ℝ ↦ u ^ 5) = fun u ↦ 60 * u ^ 2 := by
    ext u; rw [iteratedDeriv_succ, hd2, ((hasDerivAt_pow 3 u).const_mul 20).deriv]; ring
  have hd4 : iteratedDeriv 4 (fun u : ℝ ↦ u ^ 5) = fun u ↦ 120 * u := by
    ext u; rw [iteratedDeriv_succ, hd3, ((hasDerivAt_pow 2 u).const_mul 60).deriv]; ring
  have hd5 : iteratedDeriv 5 (fun u : ℝ ↦ u ^ 5) = fun _ ↦ 120 := by
    ext u; rw [iteratedDeriv_succ, hd4]; simp
  refine ⟨by simp [butterflySliceW, butterflySliceX], by rw [lineFamilyDtt_apply, hd2]; norm_num,
    by rw [lineFamilyDttt_apply, hd3]; norm_num, by rw [lineFamilyDtttt_apply, hd4]; norm_num,
    by rw [lineFamilyDttttt_apply, hd5]; norm_num⟩

/-! ### 6. Symmetry-breaking 2-parameter family (`ss:unf`, `eq:Ftxyrd`, lines 744–818) -/

/-- Coefficient $A(t) = r\sin(mt) - \sin t + d$ of the shifted two-circle line family. -/
noncomputable def shiftedTwoCircleA (m r d t : ℝ) : ℝ := r * Real.sin (m * t) - Real.sin t + d
/-- Coefficient $B(t) = -(r\cos(mt) - \cos t + c)$ of the shifted two-circle line family. -/
noncomputable def shiftedTwoCircleB (m r c t : ℝ) : ℝ := -(r * Real.cos (m * t) - Real.cos t + c)
/-- Constant term $C(t) = -r\sin((m-1)t) + c\sin t - d\cos t$ of the shifted family. -/
noncomputable def shiftedTwoCircleC (m r c d t : ℝ) : ℝ :=
  -r * Real.sin ((m - 1) * t) + c * Real.sin t - d * Real.cos t
/-- General two-circle line family with second circle centered at $(c, d)$ and radius $r$. -/
noncomputable def shiftedTwoCircleLineFamily (m r c d t x y : ℝ) : ℝ :=
  x * (r * Real.sin (m * t) - Real.sin t + d) -
    y * (r * Real.cos (m * t) - Real.cos t + c) -
    r * Real.sin ((m - 1) * t) + c * Real.sin t - d * Real.cos t

/-- Expression of `shiftedTwoCircleLineFamily` as a `lineFamily`. -/
theorem shiftedTwoCircleLineFamily_eq_lineFamily (m r c d t x y : ℝ) :
    shiftedTwoCircleLineFamily m r c d t x y =
      lineFamily (shiftedTwoCircleA m r d) (shiftedTwoCircleB m r c)
        (shiftedTwoCircleC m r c d) t x y := by
  simp only [shiftedTwoCircleLineFamily, lineFamily_apply, shiftedTwoCircleA,
    shiftedTwoCircleB, shiftedTwoCircleC]; ring

/-- The shifted line passes through $(\cos t, \sin t)$ on the unit circle. -/
theorem shiftedTwoCircleLineFamily_first_point (m r c d t : ℝ) :
    shiftedTwoCircleLineFamily m r c d t (Real.cos t) (Real.sin t) = 0 := by
  simp only [shiftedTwoCircleLineFamily, sin_sub_mul_eq]; ring

/-- The shifted line passes through $(c + r\cos(mt), d + r\sin(mt))$ on the shifted circle. -/
theorem shiftedTwoCircleLineFamily_second_point (m r c d t : ℝ) :
    shiftedTwoCircleLineFamily m r c d t
      (c + r * Real.cos (m * t)) (d + r * Real.sin (m * t)) = 0 := by
  simp only [shiftedTwoCircleLineFamily, sin_sub_mul_eq]; ring

/-- Symmetry-breaking two-parameter family $\mathcal{F}(t, x, y, r, d)$. -/
noncomputable def brokenSymmetryLineFamily (m r d t x y : ℝ) : ℝ :=
  x * (r * Real.sin (m * t) - Real.sin t + d) -
    y * (r * Real.cos (m * t) - Real.cos t) -
    r * Real.cos t * Real.sin (m * t) + r * Real.sin t * Real.cos (m * t) - d * Real.cos t

/-- Agreement of `brokenSymmetryLineFamily` with `shiftedTwoCircleLineFamily` at $c = 0$. -/
theorem brokenSymmetryLineFamily_eq_shifted (m r d t x y : ℝ) :
    brokenSymmetryLineFamily m r d t x y = shiftedTwoCircleLineFamily m r 0 d t x y := by
  simp only [brokenSymmetryLineFamily, shiftedTwoCircleLineFamily, sin_sub_mul_eq]; ring

/-- Expression of `brokenSymmetryLineFamily` as a `lineFamily`. -/
theorem brokenSymmetryLineFamily_eq_lineFamily (m r d t x y : ℝ) :
    brokenSymmetryLineFamily m r d t x y =
      lineFamily (shiftedTwoCircleA m r d) (shiftedTwoCircleB m r 0)
        (shiftedTwoCircleC m r 0 d) t x y := by
  rw [brokenSymmetryLineFamily_eq_shifted, shiftedTwoCircleLineFamily_eq_lineFamily]

/-- The symmetry-breaking line joins $(\cos t, \sin t)$ to $(r\cos(mt), d + r\sin(mt))$. -/
theorem brokenSymmetryLineFamily_endpoints (m r d t : ℝ) :
    brokenSymmetryLineFamily m r d t (Real.cos t) (Real.sin t) = 0 ∧
      brokenSymmetryLineFamily m r d t (r * Real.cos (m * t)) (d + r * Real.sin (m * t)) = 0 := by
  rw [brokenSymmetryLineFamily_eq_shifted, brokenSymmetryLineFamily_eq_shifted]
  exact ⟨shiftedTwoCircleLineFamily_first_point m r 0 d t,
    by simpa using shiftedTwoCircleLineFamily_second_point m r 0 d t⟩

/-- Setting $d = 0$ recovers the symmetric two-circle line family `twoCircleLineFamily`. -/
theorem brokenSymmetryLineFamily_zero_eq_twoCircle (m r t x y : ℝ) :
    brokenSymmetryLineFamily m r 0 t x y = twoCircleLineFamily m r t x y := by
  simp only [brokenSymmetryLineFamily, twoCircleLineFamily_apply, sin_sub_mul_eq]; ring

private lemma twoCircleC_eq_fun (m r : ℝ) :
    twoCircleC m r = fun u ↦ -r * Real.sin ((m - 1) * u) :=
  funext (twoCircleC_apply m r)

private lemma shiftedTwoCircle_eq_twoCircle (m r d : ℝ) :
    shiftedTwoCircleA m r d = (fun u ↦ twoCircleA m r u + d) ∧
      shiftedTwoCircleB m r 0 = twoCircleB m r ∧
      shiftedTwoCircleC m r 0 d = (fun u ↦ twoCircleC m r u - d * Real.cos (1 * u)) :=
  ⟨funext fun u ↦ by simp [shiftedTwoCircleA, twoCircleA_apply],
    funext fun u ↦ by simp [shiftedTwoCircleB, twoCircleB_apply],
    funext fun u ↦ by simp [shiftedTwoCircleC, twoCircleC_apply]⟩

private lemma deriv_twoCircle_local (m r t : ℝ) :
    deriv (twoCircleA m r) t = m * r * Real.cos (m * t) - Real.cos t ∧
      deriv (twoCircleB m r) t = m * r * Real.sin (m * t) - Real.sin t ∧
      deriv (twoCircleC m r) t = -r * (m - 1) * Real.cos ((m - 1) * t) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show twoCircleA m r = fun u ↦ r * Real.sin (m * u) - 1 * Real.sin (1 * u) by
        ext u; simp [twoCircleA_apply],
      deriv_fun_sub ((by fun_prop : ContDiff ℝ ⊤ (fun u ↦ r * Real.sin (m * u))).differentiable
        (by simp)).differentiableAt
        ((by fun_prop : ContDiff ℝ ⊤ (fun u ↦ 1 * Real.sin (1 * u))).differentiable
        (by simp)).differentiableAt,
      deriv_sin_mul, deriv_sin_mul]; simp only [one_mul]; ring
  · rw [show twoCircleB m r = fun u ↦ 1 * Real.cos (1 * u) - r * Real.cos (m * u) by
        ext u; simp [twoCircleB_apply],
      deriv_fun_sub ((by fun_prop : ContDiff ℝ ⊤ (fun u ↦ 1 * Real.cos (1 * u))).differentiable
        (by simp)).differentiableAt
        ((by fun_prop : ContDiff ℝ ⊤ (fun u ↦ r * Real.cos (m * u))).differentiable
        (by simp)).differentiableAt,
      deriv_cos_mul, deriv_cos_mul]; simp only [one_mul]; ring
  · rw [twoCircleC_eq_fun, deriv_sin_mul]

private lemma deriv_shifted (m r d t : ℝ) :
    deriv (shiftedTwoCircleA m r d) t = m * r * Real.cos (m * t) - Real.cos t ∧
      deriv (shiftedTwoCircleB m r 0) t = m * r * Real.sin (m * t) - Real.sin t ∧
      deriv (shiftedTwoCircleC m r 0 d) t =
        -r * (m - 1) * Real.cos ((m - 1) * t) + d * Real.sin t := by
  obtain ⟨hA, hB, hC⟩ := shiftedTwoCircle_eq_twoCircle m r d
  have hd := deriv_twoCircle_local m r t
  have hcdC : ContDiff ℝ ⊤ (twoCircleC m r) := by rw [twoCircleC_eq_fun]; fun_prop
  refine ⟨by rw [hA, deriv_add_const, hd.1], by rw [hB, hd.2.1], ?_⟩
  rw [hC, deriv_fun_sub (hcdC.differentiable (by simp)).differentiableAt
    ((by fun_prop : ContDiff ℝ ⊤ (fun u ↦ d * Real.cos (1 * u))).differentiable
      (by simp)).differentiableAt, hd.2.2, deriv_cos_mul]; simp only [one_mul]; ring

private lemma iteratedDeriv_shifted_split (m r d t : ℝ) (k : ℕ) :
    iteratedDeriv (k + 2) (shiftedTwoCircleA m r d) t =
      iteratedDeriv (k + 2) (twoCircleA m r) t ∧
      iteratedDeriv (k + 2) (shiftedTwoCircleB m r 0) t =
        iteratedDeriv (k + 2) (twoCircleB m r) t ∧
      iteratedDeriv (k + 2) (shiftedTwoCircleC m r 0 d) t =
        iteratedDeriv (k + 2) (twoCircleC m r) t -
          d * iteratedDeriv (k + 2) (fun u ↦ Real.cos (1 * u)) t := by
  obtain ⟨hA, hB, hC⟩ := shiftedTwoCircle_eq_twoCircle m r d
  have hcdC : ContDiff ℝ ⊤ (twoCircleC m r) := by rw [twoCircleC_eq_fun]; fun_prop
  refine ⟨by rw [hA, iteratedDeriv_succ_add_const], by rw [hB], ?_⟩
  rw [hC, iteratedDeriv_sub_cd hcdC (by fun_prop), iteratedDeriv_const_mul_cd d (by fun_prop)]

private lemma iteratedDeriv_shifted_all (m r d t : ℝ) :
    (iteratedDeriv 2 (shiftedTwoCircleA m r d) t = -m ^ 2 * r * Real.sin (m * t) + Real.sin t ∧
      iteratedDeriv 2 (shiftedTwoCircleB m r 0) t = m ^ 2 * r * Real.cos (m * t) - Real.cos t ∧
      iteratedDeriv 2 (shiftedTwoCircleC m r 0 d) t =
        r * (m - 1) ^ 2 * Real.sin ((m - 1) * t) + d * Real.cos t) ∧
    (iteratedDeriv 3 (shiftedTwoCircleA m r d) t = -m ^ 3 * r * Real.cos (m * t) + Real.cos t ∧
      iteratedDeriv 3 (shiftedTwoCircleB m r 0) t = -m ^ 3 * r * Real.sin (m * t) + Real.sin t ∧
      iteratedDeriv 3 (shiftedTwoCircleC m r 0 d) t =
        r * (m - 1) ^ 3 * Real.cos ((m - 1) * t) - d * Real.sin t) ∧
    (iteratedDeriv 4 (shiftedTwoCircleA m r d) t = m ^ 4 * r * Real.sin (m * t) - Real.sin t ∧
      iteratedDeriv 4 (shiftedTwoCircleB m r 0) t = -m ^ 4 * r * Real.cos (m * t) + Real.cos t ∧
      iteratedDeriv 4 (shiftedTwoCircleC m r 0 d) t =
        -r * (m - 1) ^ 4 * Real.sin ((m - 1) * t) - d * Real.cos t) ∧
    (iteratedDeriv 5 (shiftedTwoCircleA m r d) t = m ^ 5 * r * Real.cos (m * t) - Real.cos t ∧
      iteratedDeriv 5 (shiftedTwoCircleB m r 0) t = m ^ 5 * r * Real.sin (m * t) - Real.sin t ∧
      iteratedDeriv 5 (shiftedTwoCircleC m r 0 d) t =
        -r * (m - 1) ^ 5 * Real.cos ((m - 1) * t) + d * Real.sin t) := by
  have s2 := iteratedDeriv_shifted_split m r d t 0; have s3 := iteratedDeriv_shifted_split m r d t 1
  have s4 := iteratedDeriv_shifted_split m r d t 2; have s5 := iteratedDeriv_shifted_split m r d t 3
  simp only [iteratedDeriv_cos_sin_mul 1 t] at s2 s3 s4 s5
  simp only [iteratedDeriv_twoCircle_all m r t, one_mul] at s2 s3 s4 s5
  exact ⟨⟨s2.1, s2.2.1, by linarith [s2.2.2]⟩, ⟨s3.1, s3.2.1, by linarith [s3.2.2]⟩,
    ⟨s4.1, s4.2.1, by linarith [s4.2.2]⟩, ⟨s5.1, s5.2.1, by linarith [s5.2.2]⟩⟩

/-- At $m = 3/4, r = 5/2, d = 0, t = 0$, the point $(x, y) = (-5/7, 0)$ is a $(4, 5)$ butterfly
point of $\mathcal{F}$. -/
theorem brokenSymmetry_butterfly_point :
    brokenSymmetryLineFamily (3 / 4) (5 / 2) 0 0 (-5 / 7) 0 = 0 ∧
      lineFamilyDt (shiftedTwoCircleA (3 / 4) (5 / 2) 0) (shiftedTwoCircleB (3 / 4) (5 / 2) 0)
        (shiftedTwoCircleC (3 / 4) (5 / 2) 0 0) 0 (-5 / 7) 0 = 0 ∧
      lineFamilyDtt (shiftedTwoCircleA (3 / 4) (5 / 2) 0) (shiftedTwoCircleB (3 / 4) (5 / 2) 0)
        (shiftedTwoCircleC (3 / 4) (5 / 2) 0 0) 0 (-5 / 7) 0 = 0 ∧
      lineFamilyDttt (shiftedTwoCircleA (3 / 4) (5 / 2) 0) (shiftedTwoCircleB (3 / 4) (5 / 2) 0)
        (shiftedTwoCircleC (3 / 4) (5 / 2) 0 0) 0 (-5 / 7) 0 = 0 ∧
      lineFamilyDtttt (shiftedTwoCircleA (3 / 4) (5 / 2) 0) (shiftedTwoCircleB (3 / 4) (5 / 2) 0)
        (shiftedTwoCircleC (3 / 4) (5 / 2) 0 0) 0 (-5 / 7) 0 = 0 ∧
      lineFamilyDttttt (shiftedTwoCircleA (3 / 4) (5 / 2) 0) (shiftedTwoCircleB (3 / 4) (5 / 2) 0)
        (shiftedTwoCircleC (3 / 4) (5 / 2) 0 0) 0 (-5 / 7) 0 ≠ 0 := by
  have d1 := deriv_shifted (3 / 4) (5 / 2) 0 0
  have da := iteratedDeriv_shifted_all (3 / 4) (5 / 2) 0 0
  refine ⟨by simp [brokenSymmetryLineFamily],
    by rw [lineFamilyDt_apply, d1.1, d1.2.1, d1.2.2]; simp; norm_num,
    by rw [lineFamilyDtt_apply, da.1.1, da.1.2.1, da.1.2.2]; simp,
    by rw [lineFamilyDttt_apply, da.2.1.1, da.2.1.2.1, da.2.1.2.2]; simp; norm_num,
    by rw [lineFamilyDtttt_apply, da.2.2.1.1, da.2.2.1.2.1, da.2.2.1.2.2]; simp,
    by rw [lineFamilyDttttt_apply, da.2.2.2.1, da.2.2.2.2.1, da.2.2.2.2.2]; simp; norm_num⟩

/-- Breaking symmetry with $d \ne 0$ produces genuine $(3, 4)$ swallowtail points for $m = 3/4$. -/
theorem brokenSymmetry_exists_swallowtail :
    ∃ r d t x y : ℝ,
      1 < r ∧ d ≠ 0 ∧ brokenSymmetryLineFamily (3 / 4) r d t x y = 0 ∧
      lineFamilyDt (shiftedTwoCircleA (3 / 4) r d) (shiftedTwoCircleB (3 / 4) r 0)
        (shiftedTwoCircleC (3 / 4) r 0 d) t x y = 0 ∧
      lineFamilyDtt (shiftedTwoCircleA (3 / 4) r d) (shiftedTwoCircleB (3 / 4) r 0)
        (shiftedTwoCircleC (3 / 4) r 0 d) t x y = 0 ∧
      lineFamilyDttt (shiftedTwoCircleA (3 / 4) r d) (shiftedTwoCircleB (3 / 4) r 0)
        (shiftedTwoCircleC (3 / 4) r 0 d) t x y = 0 ∧
      lineFamilyDtttt (shiftedTwoCircleA (3 / 4) r d) (shiftedTwoCircleB (3 / 4) r 0)
        (shiftedTwoCircleC (3 / 4) r 0 d) t x y ≠ 0 := by
  let θ := Real.arccos (4 / 5); let t := 4 * θ
  have hc1 : Real.cos θ = 4 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hs1 : Real.sin θ = 3 / 5 := by
    have hsq : Real.sin θ ^ 2 = (3 / 5 : ℝ) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ, hc1]
    have hnn : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    nlinarith
  have hc3 : Real.cos ((3 / 4 : ℝ) * t) = -44 / 125 := by
    rw [show (3 / 4 : ℝ) * t = 3 * θ from by dsimp [t]; ring, Real.cos_three_mul, hc1]; norm_num
  have hs3 : Real.sin ((3 / 4 : ℝ) * t) = 117 / 125 := by
    rw [show (3 / 4 : ℝ) * t = 3 * θ from by dsimp [t]; ring, Real.sin_three_mul, hs1]; norm_num
  have hc4 : Real.cos t = -527 / 625 := by
    rw [show t = 2 * (2 * θ) from by dsimp [t]; ring, Real.cos_two_mul, Real.cos_two_mul, hc1]
    norm_num
  have hs4 : Real.sin t = 336 / 625 := by
    rw [show t = 2 * (2 * θ) from by dsimp [t]; ring, Real.sin_two_mul, Real.sin_two_mul,
      Real.cos_two_mul, hc1, hs1]; norm_num
  have hcm1 : Real.cos (((3 / 4 : ℝ) - 1) * t) = 4 / 5 := by
    rw [show ((3 / 4 : ℝ) - 1) * t = -θ from by dsimp [t]; ring, Real.cos_neg, hc1]
  have hsm1 : Real.sin (((3 / 4 : ℝ) - 1) * t) = -3 / 5 := by
    rw [show ((3 / 4 : ℝ) - 1) * t = -θ from by dsimp [t]; ring, Real.sin_neg, hs1]; norm_num
  let dFn : ℝ → ℝ := fun r ↦ (9000 * r ^ 2 - 29225 * r + 40000) / (1008 * (21 * r - 65))
  let f0Fn : ℝ → ℝ := fun r ↦ 20 / 21 - 7 / 15 * r + 131 / 125 * dFn r +
    8 / 21 * r ^ 2 - 472 / 875 * r * dFn r - 13104 / 15625 * dFn r ^ 2
  have hd_cont : ContinuousOn dFn (Set.Icc 2 (5 / 2)) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ by linarith [hx.2]
  have hcont : ContinuousOn f0Fn (Set.Icc 2 (5 / 2)) :=
    (((((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).add
      (continuousOn_const.mul hd_cont)).add (continuousOn_const.mul (continuousOn_id.pow 2))).sub
      ((continuousOn_const.mul continuousOn_id).mul hd_cont)).sub
      (continuousOn_const.mul (hd_cont.pow 2)))
  obtain ⟨r, hrIcc, hfr⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 5 / 2) hcont
    ⟨(by dsimp [f0Fn, dFn]; norm_num : f0Fn (5 / 2) < 0).le,
      (by dsimp [f0Fn, dFn]; norm_num : (0 : ℝ) < f0Fn 2).le⟩
  let d := dFn r
  have hd_rel : 1008 * (21 * r - 65) * d = 9000 * r ^ 2 - 29225 * r + 40000 :=
    mul_div_cancel₀ _ (by linarith [hrIcc.2] : 1008 * (21 * r - 65) ≠ 0)
  have hd_le : d ≤ -3 / 4 := by
    have hnum_ge : 17550 ≤ 9000 * r ^ 2 - 29225 * r + 40000 := by
      nlinarith only [hrIcc.1, sq_nonneg (r - 2)]
    nlinarith only [hrIcc.1, hrIcc.2, hd_rel, hnum_ge]
  let u := (-8 / 35 : ℝ) * r + (336 / 625 : ℝ) * d
  let v := (-32 / 105 : ℝ) * r + (448 / 625 : ℝ) * d + (20 / 21 : ℝ)
  let x := (-527 / 625 : ℝ) * u - (336 / 625 : ℝ) * v
  let y := (336 / 625 : ℝ) * u + (-527 / 625 : ℝ) * v
  have d1 := deriv_shifted (3 / 4) r d t; have da := iteratedDeriv_shifted_all (3 / 4) r d t
  refine ⟨r, d, t, x, y, by linarith [hrIcc.1], by linarith,
    by simp only [brokenSymmetryLineFamily, hc3, hs3, hc4, hs4]; linear_combination (1 : ℝ) * hfr,
    by rw [lineFamilyDt_apply, d1.1, d1.2.1, d1.2.2, hc3, hs3, hc4, hs4, hcm1]
       dsimp [x, y, u, v]; ring,
    by rw [lineFamilyDtt_apply, da.1.1, da.1.2.1, da.1.2.2, hc3, hs3, hc4, hs4, hsm1]
       dsimp [x, y, u, v]; linear_combination (1 / 42000 : ℝ) * hd_rel,
    by rw [lineFamilyDttt_apply, da.2.1.1, da.2.1.2.1, da.2.1.2.2, hc3, hs3, hc4, hs4, hcm1]
       dsimp [x, y, u, v]; ring, ?_⟩
  rw [lineFamilyDtttt_apply, da.2.2.1.1, da.2.2.1.2.1, da.2.2.1.2.2, hc3, hs3, hc4, hs4, hsm1]
  have hlin : ((3 / 4) ^ 4 * r * (117 / 125) - 336 / 625) * x +
        (-(3 / 4) ^ 4 * r * (-44 / 125) + -527 / 625) * y +
        (-r * (3 / 4 - 1) ^ 4 * (-3 / 5) - d * (-527 / 625)) =
      20 / 21 - 2087 / 3840 * r + 27 / 224 * r ^ 2 + (39 / 25 - 567 / 2000 * r) * d := by
    dsimp [x, y, u, v]; ring
  rw [hlin]
  have : 20 / 21 - 2087 / 3840 * r + 27 / 224 * r ^ 2 < 5 / 8 := by
    nlinarith only [hrIcc.1, hrIcc.2]
  have : (39 / 25 - 567 / 2000 * r) * d < -5 / 8 := by nlinarith only [hrIcc.2, hd_le]
  linarith

/-! ### 7. Bruce--Giblin versality criterion (`ss:tech`, lines 822–839) -/

/-- Partial derivative $\partial_x \mathcal{F}(t, x, y, r, d) = r\sin(mt) - \sin t + d$. -/
noncomputable def brokenSymmetryDx (m r d : ℝ) (t : ℝ) : ℝ :=
  r * Real.sin (m * t) - Real.sin t + d

/-- Partial derivative $\partial_y \mathcal{F}(t, x, y, r, d) = -(r\cos(mt) - \cos t)$. -/
noncomputable def brokenSymmetryDy (m r : ℝ) (t : ℝ) : ℝ :=
  -(r * Real.cos (m * t) - Real.cos t)

/-- Partial derivative
$\partial_r \mathcal{F}(t, x, y, r, d) = x\sin(mt) - y\cos(mt) - \sin((m - 1)t)$. -/
noncomputable def brokenSymmetryDr (m x y : ℝ) (t : ℝ) : ℝ :=
  x * Real.sin (m * t) - y * Real.cos (m * t) - Real.sin ((m - 1) * t)

/-- Partial derivative $\partial_d \mathcal{F}(t, x, y, r, d) = x - \cos t$. -/
noncomputable def brokenSymmetryDd (x : ℝ) (t : ℝ) : ℝ :=
  x - Real.cos t

/-- The functions `brokenSymmetryDx`, `brokenSymmetryDy`, `brokenSymmetryDr`, and
`brokenSymmetryDd` are the partial derivatives of `brokenSymmetryLineFamily` with respect to
`x`, `y`, `r`, and `d`. -/
theorem brokenSymmetry_paramDerivs (m r d t x y : ℝ) :
    deriv (fun u ↦ brokenSymmetryLineFamily m r d t u y) x = brokenSymmetryDx m r d t ∧
      deriv (fun u ↦ brokenSymmetryLineFamily m r d t x u) y = brokenSymmetryDy m r t ∧
      deriv (fun u ↦ brokenSymmetryLineFamily m u d t x y) r = brokenSymmetryDr m x y t ∧
      deriv (fun u ↦ brokenSymmetryLineFamily m r u t x y) d = brokenSymmetryDd x t := by
  have hx : (fun u ↦ brokenSymmetryLineFamily m r d t u y) =
      fun u ↦ brokenSymmetryDx m r d t * u +
        (-y * (r * Real.cos (m * t) - Real.cos t) -
          r * Real.cos t * Real.sin (m * t) + r * Real.sin t * Real.cos (m * t) -
          d * Real.cos t) := by
    ext u; simp only [brokenSymmetryLineFamily, brokenSymmetryDx]; ring
  have hy : (fun u ↦ brokenSymmetryLineFamily m r d t x u) =
      fun u ↦ brokenSymmetryDy m r t * u +
        (x * (r * Real.sin (m * t) - Real.sin t + d) -
          r * Real.cos t * Real.sin (m * t) + r * Real.sin t * Real.cos (m * t) -
          d * Real.cos t) := by
    ext u; simp only [brokenSymmetryLineFamily, brokenSymmetryDy]; ring
  have hr : (fun u ↦ brokenSymmetryLineFamily m u d t x y) =
      fun u ↦ brokenSymmetryDr m x y t * u +
        (-x * Real.sin t + x * d + y * Real.cos t - d * Real.cos t) := by
    ext u; simp only [brokenSymmetryLineFamily, brokenSymmetryDr, sin_sub_mul_eq]; ring
  have hd : (fun u ↦ brokenSymmetryLineFamily m r u t x y) =
      fun u ↦ brokenSymmetryDd x t * u +
        (x * (r * Real.sin (m * t) - Real.sin t) -
          y * (r * Real.cos (m * t) - Real.cos t) -
          r * Real.cos t * Real.sin (m * t) + r * Real.sin t * Real.cos (m * t)) := by
    ext u; simp only [brokenSymmetryLineFamily, brokenSymmetryDd]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hx]
    exact (((hasDerivAt_id x).const_mul (brokenSymmetryDx m r d t)).add_const _).deriv.trans
      (mul_one _)
  · rw [hy]
    exact (((hasDerivAt_id y).const_mul (brokenSymmetryDy m r t)).add_const _).deriv.trans
      (mul_one _)
  · rw [hr]
    exact (((hasDerivAt_id r).const_mul (brokenSymmetryDr m x y t)).add_const _).deriv.trans
      (mul_one _)
  · rw [hd]
    exact (((hasDerivAt_id d).const_mul (brokenSymmetryDd x t)).add_const _).deriv.trans
      (mul_one _)

/-- The $4 \times 4$ Bruce--Giblin 3-jet versality matrix of $\mathcal{F}(t, x, y, r, d)$
with respect to the unfolding parameters $(x, y, r, d)$, whose $(k, j)$-entry is
$\partial_t^k (\partial_{p_j} \mathcal{F})(t)$ for $k \in \{0, 1, 2, 3\}$. -/
noncomputable def brokenSymmetryVersalityMatrix (m r d t x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun k j : Fin 4 ↦
    iteratedDeriv k.val
      (![brokenSymmetryDx m r d, brokenSymmetryDy m r,
        brokenSymmetryDr m x y, brokenSymmetryDd x] j) t

private lemma iteratedDeriv_sin_diff_zero (a b α β : ℝ) :
    let f : ℝ → ℝ := fun u ↦ a * Real.sin (α * u) - b * Real.sin (β * u)
    f 0 = 0 ∧ deriv f 0 = a * α - b * β ∧
      iteratedDeriv 2 f 0 = 0 ∧ iteratedDeriv 3 f 0 = -(a * α ^ 3 - b * β ^ 3) := by
  intro f
  have hsub : ∀ n, iteratedDeriv n f 0 =
      a * iteratedDeriv n (fun u ↦ Real.sin (α * u)) 0 -
        b * iteratedDeriv n (fun u ↦ Real.sin (β * u)) 0 := fun n ↦ by
    rw [show f = fun u ↦ a * Real.sin (α * u) - b * Real.sin (β * u) from rfl,
      iteratedDeriv_sub_cd (by fun_prop) (by fun_prop),
      iteratedDeriv_const_mul_cd a (by fun_prop), iteratedDeriv_const_mul_cd b (by fun_prop)]
  have h1 := hsub 1; have h2 := hsub 2; have h3 := hsub 3
  simp only [iteratedDeriv_one, (iteratedDeriv_cos_sin_mul α 0).2,
    (iteratedDeriv_cos_sin_mul β 0).2, mul_zero, Real.sin_zero, Real.cos_zero] at h1 h2 h3
  exact ⟨by simp [f], by linarith, by linarith, by linarith⟩

private lemma iteratedDeriv_cos_diff_zero (a b α β : ℝ) :
    let g : ℝ → ℝ := fun u ↦ a * Real.cos (α * u) - b * Real.cos (β * u)
    g 0 = a - b ∧ deriv g 0 = 0 ∧
      iteratedDeriv 2 g 0 = -(a * α ^ 2 - b * β ^ 2) ∧ iteratedDeriv 3 g 0 = 0 := by
  intro g
  have hsub : ∀ n, iteratedDeriv n g 0 =
      a * iteratedDeriv n (fun u ↦ Real.cos (α * u)) 0 -
        b * iteratedDeriv n (fun u ↦ Real.cos (β * u)) 0 := fun n ↦ by
    rw [show g = fun u ↦ a * Real.cos (α * u) - b * Real.cos (β * u) from rfl,
      iteratedDeriv_sub_cd (by fun_prop) (by fun_prop),
      iteratedDeriv_const_mul_cd a (by fun_prop), iteratedDeriv_const_mul_cd b (by fun_prop)]
  have h1 := hsub 1; have h2 := hsub 2; have h3 := hsub 3
  simp only [iteratedDeriv_one, (iteratedDeriv_cos_sin_mul α 0).1,
    (iteratedDeriv_cos_sin_mul β 0).1, mul_zero, Real.sin_zero, Real.cos_zero] at h1 h2 h3
  exact ⟨by simp [g], by linarith, by linarith, by linarith⟩

private lemma det_fin_four_checkerboard (A : Matrix (Fin 4) (Fin 4) ℝ)
    (h00 : A 0 0 = 0) (h02 : A 0 2 = 0) (h11 : A 1 1 = 0) (h13 : A 1 3 = 0)
    (h20 : A 2 0 = 0) (h22 : A 2 2 = 0) (h31 : A 3 1 = 0) (h33 : A 3 3 = 0) :
    A.det = (A 0 1 * A 2 3 - A 0 3 * A 2 1) * (A 1 0 * A 3 2 - A 1 2 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change (-1 : ℝ) ^ 0 * A 0 0 *
      (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) +
    (-1 : ℝ) ^ 1 * A 0 1 *
      (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
    (-1 : ℝ) ^ 2 * A 0 2 *
      (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) +
    (-1 : ℝ) ^ 3 * A 0 3 *
      (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) =
    (A 0 1 * A 2 3 - A 0 3 * A 2 1) * (A 1 0 * A 3 2 - A 1 2 * A 3 0)
  rw [h00, h02, h11, h13, h20, h22, h31, h33]
  ring

private lemma brokenSymmetryVersalityMatrix_entries_at_zero (m r x : ℝ) :
    let M := brokenSymmetryVersalityMatrix m r 0 0 x 0
    (M 0 0 = 0 ∧ M 0 2 = 0 ∧ M 1 1 = 0 ∧ M 1 3 = 0 ∧
      M 2 0 = 0 ∧ M 2 2 = 0 ∧ M 3 1 = 0 ∧ M 3 3 = 0) ∧
    (M 0 1 = -(r - 1) ∧ M 0 3 = x - 1 ∧ M 2 1 = r * m ^ 2 - 1 ∧ M 2 3 = 1 ∧
      M 1 0 = r * m - 1 ∧ M 1 2 = x * m - (m - 1) ∧
      M 3 0 = -(r * m ^ 3 - 1) ∧ M 3 2 = -(x * m ^ 3 - (m - 1) ^ 3)) := by
  intro M
  have hc0 : brokenSymmetryDx m r 0 = fun u ↦ r * Real.sin (m * u) - 1 * Real.sin (1 * u) := by
    ext u; simp [brokenSymmetryDx]
  have hc1 : brokenSymmetryDy m r = fun u ↦ 1 * Real.cos (1 * u) - r * Real.cos (m * u) := by
    ext u; simp [brokenSymmetryDy]
  have hc2 : brokenSymmetryDr m x 0 =
      fun u ↦ x * Real.sin (m * u) - 1 * Real.sin ((m - 1) * u) := by
    ext u; simp [brokenSymmetryDr]
  have hc3 : brokenSymmetryDd x = fun u ↦ -1 * Real.cos (1 * u) + x := by
    ext u; simp [brokenSymmetryDd]; ring
  have s0 := iteratedDeriv_sin_diff_zero r 1 m 1
  have s1 := iteratedDeriv_cos_diff_zero 1 r 1 m
  have s2 := iteratedDeriv_sin_diff_zero x 1 m (m - 1)
  have hd3_1 : deriv (brokenSymmetryDd x) 0 = 0 := by
    rw [hc3, deriv_add_const, deriv_cos_mul]; simp
  have hd3_2 : iteratedDeriv 2 (brokenSymmetryDd x) 0 = 1 := by
    rw [hc3, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ_add_const,
      iteratedDeriv_const_mul_cd (-1) (by fun_prop), (iteratedDeriv_cos_sin_mul 1 0).1.2.1]
    simp
  have hd3_3 : iteratedDeriv 3 (brokenSymmetryDd x) 0 = 0 := by
    rw [hc3, show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ_add_const,
      iteratedDeriv_const_mul_cd (-1) (by fun_prop), (iteratedDeriv_cos_sin_mul 1 0).1.2.2.1]
    simp
  simp only [M, brokenSymmetryVersalityMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, iteratedDeriv_zero, iteratedDeriv_one]
  have hv3 : (3 : Fin 4).val = 3 := rfl
  rw [hv3]
  change (brokenSymmetryDx m r 0 0 = 0 ∧ brokenSymmetryDr m x 0 0 = 0 ∧
      deriv (brokenSymmetryDy m r) 0 = 0 ∧ deriv (brokenSymmetryDd x) 0 = 0 ∧
      iteratedDeriv 2 (brokenSymmetryDx m r 0) 0 = 0 ∧
      iteratedDeriv 2 (brokenSymmetryDr m x 0) 0 = 0 ∧
      iteratedDeriv 3 (brokenSymmetryDy m r) 0 = 0 ∧
      iteratedDeriv 3 (brokenSymmetryDd x) 0 = 0) ∧
    (brokenSymmetryDy m r 0 = -(r - 1) ∧ brokenSymmetryDd x 0 = x - 1 ∧
      iteratedDeriv 2 (brokenSymmetryDy m r) 0 = r * m ^ 2 - 1 ∧
      iteratedDeriv 2 (brokenSymmetryDd x) 0 = 1 ∧
      deriv (brokenSymmetryDx m r 0) 0 = r * m - 1 ∧
      deriv (brokenSymmetryDr m x 0) 0 = x * m - (m - 1) ∧
      iteratedDeriv 3 (brokenSymmetryDx m r 0) 0 = -(r * m ^ 3 - 1) ∧
      iteratedDeriv 3 (brokenSymmetryDr m x 0) 0 = -(x * m ^ 3 - (m - 1) ^ 3))
  rw [hc0, hc1, hc2]
  refine ⟨⟨s0.1, s2.1, s1.2.1, hd3_1, s0.2.2.1, s2.2.2.1, s1.2.2.2, hd3_3⟩,
    ⟨by linarith [s1.1], by simp [brokenSymmetryDd], by linarith [s1.2.2.1], hd3_2,
      by linarith [s0.2.1], by linarith [s2.2.1], by linear_combination s0.2.2.2,
      by linear_combination s2.2.2.2⟩⟩

/-- Bruce--Giblin 3-jet versality determinant at the butterfly locus: for every
$m \notin \{-1, 0, 1/2, 1, 2\}$, with $r = (2 - m)/(2m - 1)$ and $x = -(2 - m)/(m + 1)$, the
versality matrix is invertible with determinant
$-\frac{3m^2(m - 1)^2(2 - m)^2}{(2m - 1)(m + 1)} \ne 0$. -/
theorem brokenSymmetryVersalityMatrix_det_at_butterfly {m : ℝ}
    (hm1 : m ≠ -1) (hm0 : m ≠ 0) (hmhalf : m ≠ 1 / 2) (hm2 : m ≠ 1) (hm3 : m ≠ 2) :
    let r := (2 - m) / (2 * m - 1)
    let x := -(2 - m) / (m + 1)
    (brokenSymmetryVersalityMatrix m r 0 0 x 0).det =
      -(3 * m ^ 2 * (m - 1) ^ 2 * (2 - m) ^ 2) / ((2 * m - 1) * (m + 1)) ∧
      (brokenSymmetryVersalityMatrix m r 0 0 x 0).det ≠ 0 := by
  intro r x
  obtain ⟨hz, hv⟩ := brokenSymmetryVersalityMatrix_entries_at_zero m r x
  have hdet := det_fin_four_checkerboard (brokenSymmetryVersalityMatrix m r 0 0 x 0)
    hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2.1 hz.2.2.2.2.2.2.1
    hz.2.2.2.2.2.2.2
  rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
    hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2] at hdet
  have h2m1 : 2 * m - 1 ≠ 0 := fun h ↦ hmhalf (by linarith)
  have hm1' : m + 1 ≠ 0 := fun h ↦ hm1 (by linarith)
  have heq : (brokenSymmetryVersalityMatrix m r 0 0 x 0).det =
      -(3 * m ^ 2 * (m - 1) ^ 2 * (2 - m) ^ 2) / ((2 * m - 1) * (m + 1)) := by
    rw [hdet]
    dsimp [r, x]
    field_simp [h2m1, hm1']
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnum : -(3 * m ^ 2 * (m - 1) ^ 2 * (2 - m) ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hm0))
      (pow_ne_zero 2 (sub_ne_zero.mpr hm2))) (pow_ne_zero 2 (sub_ne_zero.mpr hm3.symm)))
  exact div_ne_zero hnum (mul_ne_zero h2m1 hm1')

/-- At $(m, r, d, t, x, y) = (3/4, 5/2, 0, 0, -5/7, 0)$, the versality determinant equals
$-675 / 3584 \ne 0$. -/
theorem brokenSymmetry_versal_at_m3over4 :
    (brokenSymmetryVersalityMatrix (3 / 4) (5 / 2) 0 0 (-5 / 7) 0).det = -675 / 3584 ∧
      (brokenSymmetryVersalityMatrix (3 / 4) (5 / 2) 0 0 (-5 / 7) 0).det ≠ 0 := by
  have h := brokenSymmetryVersalityMatrix_det_at_butterfly (m := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-- Non-versality of the 3-parameter symmetric family ($d = 0$): for any $m, r, x$ with $r \ne 1$,
the three symmetric parameter-derivative jet columns ($j = 0, 1, 2$) cannot span $\mathbb{R}^4$. -/
theorem symmetricTwoCircle_not_versal_at_butterfly {m r x : ℝ} (hr : r ≠ 1) :
    ∀ c₀ c₁ c₂ : ℝ,
      ¬ (∀ k : Fin 4,
        c₀ * brokenSymmetryVersalityMatrix m r 0 0 x 0 k 0 +
          c₁ * brokenSymmetryVersalityMatrix m r 0 0 x 0 k 1 +
          c₂ * brokenSymmetryVersalityMatrix m r 0 0 x 0 k 2 =
        (![0, 0, 1, 0] : Fin 4 → ℝ) k) := by
  intro c₀ c₁ c₂ h
  obtain ⟨hz, hv⟩ := brokenSymmetryVersalityMatrix_entries_at_zero m r x
  have h0 := h 0
  have h2 := h 2
  rw [hz.1, hv.1, hz.2.1] at h0
  rw [hz.2.2.2.2.1, hv.2.2.1, hz.2.2.2.2.2.1] at h2
  change c₀ * 0 + c₁ * -(r - 1) + c₂ * 0 = 0 at h0
  change c₀ * 0 + c₁ * (r * m ^ 2 - 1) + c₂ * 0 = 1 at h2
  have hc1 : c₁ = 0 :=
    (mul_eq_zero.mp (by linear_combination h0)).resolve_right (neg_ne_zero.mpr (sub_ne_zero.mpr hr))
  rw [hc1] at h2
  norm_num at h2

end Papers.arxiv_2506_16547
