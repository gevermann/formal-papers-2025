module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02096.ResonanceAsymptotics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.LeftRight
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Coupled Resonance Modes, Uniqueness, and Radiation Damping

Explicit piecewise construction (`coupledMode`) of solutions to the coupled one-dimensional
Sturm--Liouville resonance problem `IsCoupledResonanceSolution` by
forward propagation from $x_0^{\mathsf{L}}$, continuity and piecewise-$C^2$ regularity, solution
uniqueness, and radiation damping $\mathrm{Im}\,\omega_k(\delta) < 0$ for modes $k \ge 1$ for
Section 2.1 of Ammari, Barandun, Thalhammer, and Uhlmann, *Competing edge
and bulk localisation in non-reciprocal disordered systems* (`arXiv:2507.02096v2`). Formalized
under standard Lean axioms.

## Main declarations

- `coupledMode`, `coupledMode_def`, `coupledMode_of_le_leftEndpoint_zero`,
  `coupledMode_of_mem_Icc`, `coupledMode_of_mem_gap`, `coupledMode_of_rightEndpoint_last_le`,
  `coupledMode_smul`: piecewise resonance mode propagated from $x_0^{\mathsf{L}}$.
- `contDiff_coupledMode_param`, `continuous_coupledMode`, `contDiffOn_coupledMode`:
  joint $C^\infty$ smoothness in $(\varepsilon, \tilde{w})$ and spatial piecewise-$C^2$
  regularity.
- `isCoupledResonanceSolution_coupledMode`, `isCoupledResonanceSolution_const_zero`,
  `eq_coupledMode_of_isCoupledResonanceSolution`: exact PDE solving and forward uniqueness.
- `eventually_resonanceFreq_im_neg`: radiation damping $\mathrm{Im}\,\omega_k(\delta) < 0$ for
  $k \ge 1$ as $\delta \to 0^+$.

## Source correspondence

- `\label{eq:coupled ods}`, `\label{thm:gauge}` (`main.tex:136-197`): Section 2.1.
- Radiation damping nonexistence of nonzero real resonances:
  `Papers.arxiv_2507_02096.RadiationDamping`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ContDiff

namespace Papers.arxiv_2507_02096

/-! ### Coupled Resonance Mode Construction and Branch Identities -/

private noncomputable def leftRayMode {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ)
    (a0 : ℂ) (eps : ℝ) (w : ℂ) (x : ℝ) : ℂ :=
  a0 * Complex.exp (-Complex.I * ((eps : ℂ) * w / (v : ℂ)) *
    ((x - c.leftEndpoint ⟨0, hN⟩ : ℝ) : ℂ))

private noncomputable def resonatorMode {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) (i : Fin N) (x : ℝ) : ℂ :=
  let t := x - c.leftEndpoint i
  let g := (c.gamma i : ℂ)
  let mu := (g / 2) ^ 2 - ((eps : ℂ) ^ 2 * w ^ 2) / ((c.speed i : ℂ) ^ 2)
  let stL := effStateL c v a0 eps w i
  Complex.exp (-g * (t : ℂ) / 2) *
    ((odeCos t mu + (g / 2) * odeSin t mu) * stL 0 + (eps : ℂ) ^ 2 * odeSin t mu * stL 1)

private noncomputable def gapMode {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (eps : ℝ)
    (w : ℂ) (r : Fin (N - 1)) (x : ℝ) : ℂ :=
  let i : Fin N := ⟨r, by have := r.2; omega⟩
  let t := x - c.rightEndpoint i
  let q := ((eps : ℂ) ^ 2 * w ^ 2) / ((v : ℂ) ^ 2)
  let stR := effStateR c v a0 eps w i
  stR 0 * odeCos t (-q) + stR 1 * odeSin t (-q)

private noncomputable def rightRayMode {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ)
    (a0 : ℂ) (eps : ℝ) (w : ℂ) (x : ℝ) : ℂ :=
  let ilast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  (effStateR c v a0 eps w ilast 0) * Complex.exp (Complex.I * ((eps : ℂ) * w / (v : ℂ)) *
    ((x - c.rightEndpoint ilast : ℝ) : ℂ))

/-- Piecewise coupled resonance mode propagated from initial amplitude $a_0$ at
$x_0^{\mathsf{L}}$, with branch selection depending solely on the spatial geometry
`(hN, c, x)`. -/
def coupledMode {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (eps : ℝ)
    (w : ℂ) (x : ℝ) : ℂ :=
  if _hxL : x ≤ c.leftEndpoint ⟨0, hN⟩ then
    leftRayMode hN c v a0 eps w x
  else if hI : ∃ i : Fin N, x ∈ Icc (c.leftEndpoint i) (c.rightEndpoint i) then
    resonatorMode c v a0 eps w (Classical.choose hI) x
  else if hG : ∃ r : Fin (N - 1),
      x ∈ Ioo (c.rightEndpoint ⟨r, by have := r.2; omega⟩)
        (c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩) then
    gapMode c v a0 eps w (Classical.choose hG) x
  else
    rightRayMode hN c v a0 eps w x

/-- Definitional formula for `coupledMode`. -/
lemma coupledMode_def {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) (x : ℝ) :
    coupledMode hN c v a0 eps w x =
      if _hxL : x ≤ c.leftEndpoint ⟨0, hN⟩ then
        a0 * Complex.exp (-Complex.I * ((eps : ℂ) * w / (v : ℂ)) *
          ((x - c.leftEndpoint ⟨0, hN⟩ : ℝ) : ℂ))
      else if hI : ∃ i : Fin N, x ∈ Icc (c.leftEndpoint i) (c.rightEndpoint i) then
        let i := Classical.choose hI
        let t := x - c.leftEndpoint i
        let g := (c.gamma i : ℂ)
        let mu := (g / 2) ^ 2 - ((eps : ℂ) ^ 2 * w ^ 2) / ((c.speed i : ℂ) ^ 2)
        let stL := effStateL c v a0 eps w i
        Complex.exp (-g * (t : ℂ) / 2) *
          ((odeCos t mu + (g / 2) * odeSin t mu) * stL 0 + (eps : ℂ) ^ 2 * odeSin t mu * stL 1)
      else if hG : ∃ r : Fin (N - 1),
          x ∈ Ioo (c.rightEndpoint ⟨r, by have := r.2; omega⟩)
            (c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩) then
        let r := Classical.choose hG
        let t := x - c.rightEndpoint ⟨r, by have := r.2; omega⟩
        let q := ((eps : ℂ) ^ 2 * w ^ 2) / ((v : ℂ) ^ 2)
        let stR := effStateR c v a0 eps w ⟨r, by have := r.2; omega⟩
        stR 0 * odeCos t (-q) + stR 1 * odeSin t (-q)
      else
        let ilast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
        (effStateR c v a0 eps w ilast 0) * Complex.exp (Complex.I * ((eps : ℂ) * w / (v : ℂ)) *
          ((x - c.rightEndpoint ilast : ℝ) : ℂ)) := by rfl

private lemma mem_Icc_resonator_unique {N : ℕ} (c : ResonatorChain N) {i j : Fin N} {x : ℝ}
    (hi : x ∈ Icc (c.leftEndpoint i) (c.rightEndpoint i))
    (hj : x ∈ Icc (c.leftEndpoint j) (c.rightEndpoint j)) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have := rightEndpoint_lt_leftEndpoint_of_lt c hij; linarith [hi.2, hj.1]
  · rfl
  · have := rightEndpoint_lt_leftEndpoint_of_lt c hji; linarith [hj.2, hi.1]

private lemma mem_Icc_gap_unique {N : ℕ} (c : ResonatorChain N) {r s : Fin (N - 1)} {x : ℝ}
    (hr : x ∈ Ioo (c.rightEndpoint ⟨r, by have := r.2; omega⟩)
      (c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩))
    (hs : x ∈ Ioo (c.rightEndpoint ⟨s, by have := s.2; omega⟩)
      (c.leftEndpoint ⟨(s : ℕ) + 1, by have := s.2; omega⟩)) : r = s := by
  rcases lt_trichotomy (r : ℕ) (s : ℕ) with hrs | hrs | hsr
  · have hle : (⟨(r : ℕ) + 1, by have := r.2; omega⟩ : Fin N) ≤ ⟨s, by have := s.2; omega⟩ :=
      Fin.mk_le_mk.mpr (by omega)
    have hlt := (c.leftEndpoint_lt_rightEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩).trans_le
      ((rightEndpoint_strictMono c).monotone hle)
    linarith [hr.2, hs.1]
  · exact Fin.ext hrs
  · have hle : (⟨(s : ℕ) + 1, by have := s.2; omega⟩ : Fin N) ≤ ⟨r, by have := r.2; omega⟩ :=
      Fin.mk_le_mk.mpr (by omega)
    have hlt := (c.leftEndpoint_lt_rightEndpoint ⟨(s : ℕ) + 1, by have := s.2; omega⟩).trans_le
      ((rightEndpoint_strictMono c).monotone hle)
    linarith [hs.2, hr.1]

private lemma effStateL_zero_vec {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) :
    effStateL c v a0 eps w ⟨0, hN⟩ = ![a0, a0 * (-Complex.I * ((eps : ℂ) * w / (v : ℂ)))] := by
  rw [effStateL_def, Fin.val_mk, effPropPrefix_zero, Matrix.one_mulVec]
  ext j; fin_cases j <;> simp

private lemma gap_state_transition {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (eps : ℝ)
    (w : ℂ) (r : ℕ) (hr : r < N) (hr1 : r + 1 < N) :
    effStateL c v a0 eps w ⟨r + 1, hr1⟩ =
      (effGapMat c v ⟨r, hr⟩ eps w).mulVec (effStateR c v a0 eps w ⟨r, hr⟩) := by
  rw [effStateL_def, effStateR_def, effStateL_def, Fin.val_mk, effPropPrefix_succ,
    dite_eq_left hr, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

private lemma resonatorMode_at_left {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) (i : Fin N) :
    resonatorMode c v a0 eps w i (c.leftEndpoint i) = effStateL c v a0 eps w i 0 := by
  simp [resonatorMode]

private lemma resonatorMode_at_right {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) (i : Fin N) :
    resonatorMode c v a0 eps w i (c.rightEndpoint i) = effStateR c v a0 eps w i 0 := by
  have hlen : c.rightEndpoint i - c.leftEndpoint i = c.ell i := by rw [c.rightEndpoint_def]; ring
  simp only [resonatorMode, hlen, effStateR_def, effResMat_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  ring

private lemma gapMode_at_left {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (eps : ℝ)
    (w : ℂ) (r : Fin (N - 1)) :
    gapMode c v a0 eps w r (c.rightEndpoint ⟨r, by have := r.2; omega⟩) =
      effStateR c v a0 eps w ⟨r, by have := r.2; omega⟩ 0 := by
  simp [gapMode]

private lemma gapMode_at_right {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (eps : ℝ)
    (w : ℂ) (r : Fin (N - 1)) :
    gapMode c v a0 eps w r (c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩) =
      effStateL c v a0 eps w ⟨(r : ℕ) + 1, by have := r.2; omega⟩ 0 := by
  have hrN : (r : ℕ) < N := by have := r.2; omega
  have hsp : c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩ -
      c.rightEndpoint ⟨r, hrN⟩ = c.spacing ⟨r, hrN⟩ := by
    rw [c.leftEndpoint_succ_eq r (by have := r.2; omega)]; ring
  rw [gap_state_transition c v a0 eps w r hrN (by have := r.2; omega)]
  simp only [gapMode, hsp, effGapMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Evaluation of `coupledMode` on $(-\infty, x_0^{\mathsf{L}}]$. -/
theorem coupledMode_of_le_leftEndpoint_zero {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (v : ℝ) (a0 : ℂ) (eps : ℝ) (w : ℂ) {x : ℝ} (hx : x ≤ c.leftEndpoint ⟨0, hN⟩) :
    coupledMode hN c v a0 eps w x =
      a0 * Complex.exp (-Complex.I * ((eps : ℂ) * w / (v : ℂ)) *
        ((x - c.leftEndpoint ⟨0, hN⟩ : ℝ) : ℂ)) := by
  rw [coupledMode_def, dite_eq_left hx]

/-- Evaluation of `coupledMode` on the closed $i$-th resonator
$[x_i^{\mathsf{L}}, x_i^{\mathsf{R}}]$. -/
theorem coupledMode_of_mem_Icc {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) (i : Fin N) {x : ℝ}
    (hx : x ∈ Icc (c.leftEndpoint i) (c.rightEndpoint i)) :
    coupledMode hN c v a0 eps w x =
      let t := x - c.leftEndpoint i
      let g := (c.gamma i : ℂ)
      let mu := (g / 2) ^ 2 - ((eps : ℂ) ^ 2 * w ^ 2) / ((c.speed i : ℂ) ^ 2)
      let stL := effStateL c v a0 eps w i
      Complex.exp (-g * (t : ℂ) / 2) *
        ((odeCos t mu + (g / 2) * odeSin t mu) * stL 0 +
          (eps : ℂ) ^ 2 * odeSin t mu * stL 1) := by
  change coupledMode hN c v a0 eps w x = resonatorMode c v a0 eps w i x
  by_cases hxL : x ≤ c.leftEndpoint ⟨0, hN⟩
  · have h0le : c.leftEndpoint ⟨0, hN⟩ ≤ c.leftEndpoint i :=
      (leftEndpoint_strictMono c).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hx_eq : x = c.leftEndpoint ⟨0, hN⟩ := le_antisymm hxL (h0le.trans hx.1)
    have hi0 : i = ⟨0, hN⟩ :=
      (leftEndpoint_strictMono c).injective (le_antisymm (hx_eq ▸ hx.1) h0le)
    subst hi0
    rw [coupledMode_of_le_leftEndpoint_zero hN c v a0 eps w hxL, hx_eq, resonatorMode_at_left,
      effStateL_zero_vec]
    simp
  · have hI : ∃ j : Fin N, x ∈ Icc (c.leftEndpoint j) (c.rightEndpoint j) := ⟨i, hx⟩
    have hch : Classical.choose hI = i := mem_Icc_resonator_unique c (Classical.choose_spec hI) hx
    rw [coupledMode, dite_eq_right hxL, dite_eq_left hI, hch]

private lemma not_le_zero_and_not_Icc_of_compl {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    {x : ℝ} (hxc : x ∈ (closure c.domain)ᶜ) (hgt0 : c.leftEndpoint ⟨0, hN⟩ < x) :
    ¬x ≤ c.leftEndpoint ⟨0, hN⟩ ∧ ¬∃ i : Fin N, x ∈ Icc (c.leftEndpoint i) (c.rightEndpoint i) :=
  ⟨not_le.mpr hgt0, fun ⟨i, hi⟩ ↦ hxc (by rw [closure_domain_eq]; exact mem_iUnion.mpr ⟨i, hi⟩)⟩

/-- Evaluation of `coupledMode` on the closed inter-resonator gap
$[x_r^{\mathsf{R}}, x_{r+1}^{\mathsf{L}}]$. -/
theorem coupledMode_of_mem_gap {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) (r : Fin (N - 1)) {x : ℝ}
    (hx : x ∈ Icc (c.rightEndpoint ⟨r, by have := r.2; omega⟩)
      (c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩)) :
    coupledMode hN c v a0 eps w x =
      let t := x - c.rightEndpoint ⟨r, by have := r.2; omega⟩
      let q := ((eps : ℂ) ^ 2 * w ^ 2) / ((v : ℂ) ^ 2)
      let stR := effStateR c v a0 eps w ⟨r, by have := r.2; omega⟩
      stR 0 * odeCos t (-q) + stR 1 * odeSin t (-q) := by
  change coupledMode hN c v a0 eps w x = gapMode c v a0 eps w r x
  rcases eq_or_lt_of_le hx.1 with hxl | hxl
  · rw [← hxl, coupledMode_of_mem_Icc hN c v a0 eps w ⟨r, by have := r.2; omega⟩
      (right_mem_Icc.mpr (c.leftEndpoint_lt_rightEndpoint _).le)]
    change resonatorMode c v a0 eps w ⟨r, by have := r.2; omega⟩ _ = _
    rw [resonatorMode_at_right, gapMode_at_left]
  · rcases eq_or_lt_of_le hx.2 with hxr | hxr
    · rw [hxr, coupledMode_of_mem_Icc hN c v a0 eps w ⟨(r : ℕ) + 1, by have := r.2; omega⟩
        (left_mem_Icc.mpr (c.leftEndpoint_lt_rightEndpoint _).le)]
      change resonatorMode c v a0 eps w ⟨(r : ℕ) + 1, by have := r.2; omega⟩ _ = _
      rw [resonatorMode_at_left, gapMode_at_right]
    · have hxc : x ∈ (closure c.domain)ᶜ :=
        (mem_compl_closure_domain_iff hN c x).mpr (Or.inr (Or.inr ⟨r, hxl, hxr⟩))
      have h0 : c.leftEndpoint ⟨0, hN⟩ < x :=
        ((c.leftEndpoint_lt_rightEndpoint ⟨0, hN⟩).trans_le
          ((rightEndpoint_strictMono c).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))).trans hxl
      obtain ⟨hxL, hI⟩ := not_le_zero_and_not_Icc_of_compl hN c hxc h0
      have hG : ∃ s : Fin (N - 1), x ∈ Ioo (c.rightEndpoint ⟨s, by have := s.2; omega⟩)
          (c.leftEndpoint ⟨(s : ℕ) + 1, by have := s.2; omega⟩) := ⟨r, hxl, hxr⟩
      have hch : Classical.choose hG = r :=
        mem_Icc_gap_unique c (Classical.choose_spec hG) ⟨hxl, hxr⟩
      rw [coupledMode, dite_eq_right hxL, dite_eq_right hI, dite_eq_left hG, hch]

/-- Evaluation of `coupledMode` on $[x_{N-1}^{\mathsf{R}}, \infty)$. -/
theorem coupledMode_of_rightEndpoint_last_le {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (v : ℝ) (a0 : ℂ) (eps : ℝ) (w : ℂ) {x : ℝ}
    (hx : c.rightEndpoint ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ≤ x) :
    coupledMode hN c v a0 eps w x =
      (effStateR c v a0 eps w ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ 0) *
        Complex.exp (Complex.I * ((eps : ℂ) * w / (v : ℂ)) *
          ((x - c.rightEndpoint ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : ℝ) : ℂ)) := by
  change coupledMode hN c v a0 eps w x = rightRayMode hN c v a0 eps w x
  set ilast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  rcases eq_or_lt_of_le hx with hxeq | hxgt
  · rw [← hxeq, coupledMode_of_mem_Icc hN c v a0 eps w ilast
      (right_mem_Icc.mpr (c.leftEndpoint_lt_rightEndpoint ilast).le)]
    change resonatorMode c v a0 eps w ilast _ = _
    rw [resonatorMode_at_right]
    simp [rightRayMode, ilast]
  · have hxc : x ∈ (closure c.domain)ᶜ :=
      (mem_compl_closure_domain_iff hN c x).mpr (Or.inr (Or.inl hxgt))
    have h0 : c.leftEndpoint ⟨0, hN⟩ < x :=
      ((c.leftEndpoint_lt_rightEndpoint ⟨0, hN⟩).trans_le
        ((rightEndpoint_strictMono c).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))).trans hxgt
    obtain ⟨hxL, hI⟩ := not_le_zero_and_not_Icc_of_compl hN c hxc h0
    have hG : ¬∃ r : Fin (N - 1), x ∈ Ioo (c.rightEndpoint ⟨r, by have := r.2; omega⟩)
        (c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩) := by
      intro ⟨r, hr⟩
      have hle : c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩ ≤ c.rightEndpoint ilast :=
        (c.leftEndpoint_lt_rightEndpoint _).le.trans ((rightEndpoint_strictMono c).monotone
          (Fin.mk_le_mk.mpr (by have := r.2; omega)))
      linarith [hr.2]
    rw [coupledMode, dite_eq_right hxL, dite_eq_right hI, dite_eq_right hG]

/-- Homogeneity of `coupledMode` in the initial amplitude $a_0$. -/
theorem coupledMode_smul {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) (x : ℝ) :
    coupledMode hN c v a0 eps w x = a0 * coupledMode hN c v 1 eps w x := by
  simp only [coupledMode, leftRayMode, resonatorMode, gapMode, rightRayMode]
  split_ifs
  · ring
  · rw [effStateL_smul]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · rw [effStateR_smul]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · rw [effStateR_smul]; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-! ### Parameter Smoothness and Spatial Regularity -/

/-- Joint $C^\infty$ smoothness of `coupledMode` in the parameters $(\varepsilon, \tilde{w})$ for
every fixed spatial point $x \in \mathbb{R}$. -/
theorem contDiff_coupledMode_param {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ)
    (a0 : ℂ) (x : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℂ ↦ coupledMode hN c v a0 p.1 p.2 x) := by
  by_cases hxL : x ≤ c.leftEndpoint ⟨0, hN⟩
  · simp_rw [coupledMode, dite_eq_left hxL, leftRayMode]
    have hcoef : ContDiff ℝ ⊤ (fun p : ℝ × ℂ ↦
        -Complex.I * ((p.1 : ℂ) * p.2 / (v : ℂ)) *
          ((x - c.leftEndpoint ⟨0, hN⟩ : ℝ) : ℂ)) :=
      (contDiff_const.mul
        (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd).div_const _)).mul
          contDiff_const
    exact contDiff_const.mul hcoef.cexp
  · by_cases hI : ∃ i : Fin N, x ∈ Icc (c.leftEndpoint i) (c.rightEndpoint i)
    · simp_rw [coupledMode, dite_eq_right hxL, dite_eq_left hI, resonatorMode]
      set i := Classical.choose hI
      let mu : ℝ × ℂ → ℂ := fun p ↦
        ((c.gamma i : ℂ) / 2) ^ 2 - ((p.1 : ℂ) ^ 2 * p.2 ^ 2) / ((c.speed i : ℂ) ^ 2)
      have hmu : ContDiff ℝ ⊤ mu := (contDiff_const (c := ((c.gamma i : ℂ) / 2) ^ 2)).sub
        ((((Complex.ofRealCLM.contDiff.comp contDiff_fst).pow 2).mul
          (contDiff_snd.pow 2)).div_const _)
      have hcos := contDiff_odeCos.comp ((contDiff_const (c := x - c.leftEndpoint i)).prodMk hmu)
      have hsin := contDiff_odeSin.comp ((contDiff_const (c := x - c.leftEndpoint i)).prodMk hmu)
      have hstL := contDiff_effStateL c v a0 i
      exact contDiff_const.mul (((hcos.add (contDiff_const.mul hsin)).mul
        (contDiff_pi.mp hstL 0)).add
          ((((Complex.ofRealCLM.contDiff.comp contDiff_fst).pow 2).mul hsin).mul
            (contDiff_pi.mp hstL 1)))
    · by_cases hG : ∃ r : Fin (N - 1),
          x ∈ Ioo (c.rightEndpoint ⟨r, by have := r.2; omega⟩)
            (c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩)
      · simp_rw [coupledMode, dite_eq_right hxL, dite_eq_right hI, dite_eq_left hG, gapMode]
        set r := Classical.choose hG
        set i : Fin N := ⟨r, by have := r.2; omega⟩
        let q : ℝ × ℂ → ℂ := fun p ↦ ((p.1 : ℂ) ^ 2 * p.2 ^ 2) / ((v : ℂ) ^ 2)
        have hq : ContDiff ℝ ⊤ q :=
          (((Complex.ofRealCLM.contDiff.comp contDiff_fst).pow 2).mul
            (contDiff_snd.pow 2)).div_const _
        have hcos := contDiff_odeCos.comp ((contDiff_const (c := x - c.rightEndpoint i)).prodMk
          hq.neg)
        have hsin := contDiff_odeSin.comp ((contDiff_const (c := x - c.rightEndpoint i)).prodMk
          hq.neg)
        have hstR := contDiff_effStateR c v a0 i
        exact ((contDiff_pi.mp hstR 0).mul hcos).add ((contDiff_pi.mp hstR 1).mul hsin)
      · simp_rw [coupledMode, dite_eq_right hxL, dite_eq_right hI, dite_eq_right hG, rightRayMode]
        set ilast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
        have hstR := contDiff_effStateR c v a0 ilast
        have hcoef : ContDiff ℝ ⊤ (fun p : ℝ × ℂ ↦
            Complex.I * ((p.1 : ℂ) * p.2 / (v : ℂ)) *
              ((x - c.rightEndpoint ilast : ℝ) : ℂ)) :=
          (contDiff_const.mul
            (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
              contDiff_snd).div_const _)).mul contDiff_const
        exact (contDiff_pi.mp hstR 0).mul hcoef.cexp

private lemma contDiff_leftRayMode {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ)
    (a0 : ℂ) (eps : ℝ) (w : ℂ) : ContDiff ℝ ⊤ (leftRayMode hN c v a0 eps w) :=
  contDiff_const.mul ((contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const))).cexp)

private lemma contDiff_resonatorMode {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) (i : Fin N) : ContDiff ℝ ⊤ (resonatorMode c v a0 eps w i) := by
  set g : ℂ := (c.gamma i : ℂ)
  set mu : ℂ := (g / 2) ^ 2 - ((eps : ℂ) ^ 2 * w ^ 2) / ((c.speed i : ℂ) ^ 2)
  have ht : ContDiff ℝ ⊤ (fun x : ℝ ↦ x - c.leftEndpoint i) := contDiff_id.sub contDiff_const
  have hexp :
      ContDiff ℝ ⊤ (fun x : ℝ ↦ Complex.exp (-g * ((x - c.leftEndpoint i : ℝ) : ℂ) / 2)) :=
    (((contDiff_const (c := -g)).mul (Complex.ofRealCLM.contDiff.comp ht)).div_const 2).cexp
  have hcos : ContDiff ℝ ⊤ (fun x : ℝ ↦ odeCos (x - c.leftEndpoint i) mu) :=
    contDiff_odeCos.comp (ht.prodMk contDiff_const)
  have hsin : ContDiff ℝ ⊤ (fun x : ℝ ↦ odeSin (x - c.leftEndpoint i) mu) :=
    contDiff_odeSin.comp (ht.prodMk contDiff_const)
  exact hexp.mul (((hcos.add (contDiff_const.mul hsin)).mul contDiff_const).add
    ((contDiff_const.mul hsin).mul contDiff_const))

private lemma contDiff_gapMode {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (eps : ℝ)
    (w : ℂ) (r : Fin (N - 1)) : ContDiff ℝ ⊤ (gapMode c v a0 eps w r) := by
  set i : Fin N := ⟨r, by have := r.2; omega⟩
  set q : ℂ := ((eps : ℂ) ^ 2 * w ^ 2) / ((v : ℂ) ^ 2)
  have ht : ContDiff ℝ ⊤ (fun x : ℝ ↦ x - c.rightEndpoint i) := contDiff_id.sub contDiff_const
  exact (contDiff_const.mul (contDiff_odeCos.comp (ht.prodMk contDiff_const))).add
    (contDiff_const.mul (contDiff_odeSin.comp (ht.prodMk contDiff_const)))

private lemma contDiff_rightRayMode {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ)
    (a0 : ℂ) (eps : ℝ) (w : ℂ) : ContDiff ℝ ⊤ (rightRayMode hN c v a0 eps w) :=
  contDiff_const.mul ((contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const))).cexp)

private lemma continuousOn_biUnion_isClosed {ι α E : Type*} [TopologicalSpace α]
    [TopologicalSpace E] {f : α → E} {S : ι → Set α} (s : Finset ι)
    (hS : ∀ i ∈ s, IsClosed (S i) ∧ ContinuousOn f (S i)) :
    IsClosed (⋃ i ∈ s, S i) ∧ ContinuousOn f (⋃ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_empty]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    obtain ⟨hSa, hCa⟩ := hS a (Finset.mem_insert_self a s)
    obtain ⟨hSs, hCs⟩ := ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)
    exact ⟨hSa.union hSs, hCa.union_of_isClosed hCs hSa hSs⟩

/-- Global continuity of `coupledMode` across $\mathbb{R}$. -/
theorem continuous_coupledMode {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) : Continuous (coupledMode hN c v a0 eps w) := by
  set u := coupledMode hN c v a0 eps w
  set S1 : Set ℝ := Iic (c.leftEndpoint ⟨0, hN⟩)
  set S2 : Set ℝ := ⋃ i ∈ (Finset.univ : Finset (Fin N)),
    Icc (c.leftEndpoint i) (c.rightEndpoint i)
  set S3 : Set ℝ := ⋃ r ∈ (Finset.univ : Finset (Fin (N - 1))),
    Icc (c.rightEndpoint ⟨r, by have := r.2; omega⟩)
      (c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩)
  set S4 : Set ℝ := Ici (c.rightEndpoint ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)
  have h1 : IsClosed S1 ∧ ContinuousOn u S1 := ⟨isClosed_Iic,
    (contDiff_leftRayMode hN c v a0 eps w).continuous.continuousOn.congr fun x hx ↦
      coupledMode_of_le_leftEndpoint_zero hN c v a0 eps w hx⟩
  have h2 : IsClosed S2 ∧ ContinuousOn u S2 := continuousOn_biUnion_isClosed _ fun i _ ↦
    ⟨isClosed_Icc, (contDiff_resonatorMode c v a0 eps w i).continuous.continuousOn.congr
      fun x hx ↦ coupledMode_of_mem_Icc hN c v a0 eps w i hx⟩
  have h3 : IsClosed S3 ∧ ContinuousOn u S3 := continuousOn_biUnion_isClosed _ fun r _ ↦
    ⟨isClosed_Icc, (contDiff_gapMode c v a0 eps w r).continuous.continuousOn.congr
      fun x hx ↦ coupledMode_of_mem_gap hN c v a0 eps w r hx⟩
  have h4 : IsClosed S4 ∧ ContinuousOn u S4 := ⟨isClosed_Ici,
    (contDiff_rightRayMode hN c v a0 eps w).continuous.continuousOn.congr fun x hx ↦
      coupledMode_of_rightEndpoint_last_le hN c v a0 eps w hx⟩
  have huniv : S1 ∪ S2 ∪ S3 ∪ S4 = univ := by
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    by_cases hxc : x ∈ closure c.domain
    · rw [closure_domain_eq, mem_iUnion] at hxc
      rcases hxc with ⟨i, hxi⟩
      exact Or.inl (Or.inl (Or.inr (mem_biUnion (Finset.mem_univ i) hxi)))
    · rcases (mem_compl_closure_domain_iff hN c x).mp hxc with hlt | hgt | ⟨r, hr⟩
      · exact Or.inl (Or.inl (Or.inl hlt.le))
      · exact Or.inr hgt.le
      · exact Or.inl (Or.inr (mem_biUnion (Finset.mem_univ r) ⟨hr.1.le, hr.2.le⟩))
  rw [← continuousOn_univ, ← huniv]
  exact ((h1.2.union_of_isClosed h2.2 h1.1 h2.1).union_of_isClosed
    h3.2 (h1.1.union h2.1) h3.1).union_of_isClosed h4.2 ((h1.1.union h2.1).union h3.1) h4.1

private lemma coupledMode_eventuallyEq_resonator {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (v : ℝ) (a0 : ℂ) (eps : ℝ) (w : ℂ) (i : Fin N) {x : ℝ} (hx : x ∈ c.resonatorInterval i) :
    coupledMode hN c v a0 eps w =ᶠ[𝓝 x] resonatorMode c v a0 eps w i := by
  rw [c.resonatorInterval_def] at hx
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact coupledMode_of_mem_Icc hN c v a0 eps w i ⟨hy.1.le, hy.2.le⟩

private lemma coupledMode_eventuallyEq_gap {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (v : ℝ) (a0 : ℂ) (eps : ℝ) (w : ℂ) (r : Fin (N - 1)) {x : ℝ}
    (hx : x ∈ Ioo (c.rightEndpoint ⟨r, by have := r.2; omega⟩)
      (c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩)) :
    coupledMode hN c v a0 eps w =ᶠ[𝓝 x] gapMode c v a0 eps w r := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact coupledMode_of_mem_gap hN c v a0 eps w r ⟨hy.1.le, hy.2.le⟩

private lemma coupledMode_eventuallyEq_leftRay {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (v : ℝ) (a0 : ℂ) (eps : ℝ) (w : ℂ) {x : ℝ} (hx : x < c.leftEndpoint ⟨0, hN⟩) :
    coupledMode hN c v a0 eps w =ᶠ[𝓝 x] leftRayMode hN c v a0 eps w := by
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact coupledMode_of_le_leftEndpoint_zero hN c v a0 eps w hy.le

private lemma coupledMode_eventuallyEq_rightRay {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (v : ℝ) (a0 : ℂ) (eps : ℝ) (w : ℂ) {x : ℝ}
    (hx : c.rightEndpoint ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ < x) :
    coupledMode hN c v a0 eps w =ᶠ[𝓝 x] rightRayMode hN c v a0 eps w := by
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact coupledMode_of_rightEndpoint_last_le hN c v a0 eps w hy.le

/-- Piecewise-$C^2$ regularity of `coupledMode` on $\mathcal{D} \cup (\overline{\mathcal{D}})^c$.
-/
theorem contDiffOn_coupledMode {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) :
    ContDiffOn ℝ 2 (coupledMode hN c v a0 eps w) (c.domain ∪ (closure c.domain)ᶜ) := by
  intro x hx
  refine ContDiffWithinAt.of_le ?_ le_top
  rcases hx with hdom | hcomp
  · rw [c.domain_def, mem_iUnion] at hdom
    rcases hdom with ⟨i, hi⟩
    exact ((contDiff_resonatorMode c v a0 eps w i).contDiffAt.congr_of_eventuallyEq
      (coupledMode_eventuallyEq_resonator hN c v a0 eps w i hi)).contDiffWithinAt
  · rcases (mem_compl_closure_domain_iff hN c x).mp hcomp with hlt | hgt | ⟨r, hr⟩
    · exact ((contDiff_leftRayMode hN c v a0 eps w).contDiffAt.congr_of_eventuallyEq
        (coupledMode_eventuallyEq_leftRay hN c v a0 eps w hlt)).contDiffWithinAt
    · exact ((contDiff_rightRayMode hN c v a0 eps w).contDiffAt.congr_of_eventuallyEq
        (coupledMode_eventuallyEq_rightRay hN c v a0 eps w hgt)).contDiffWithinAt
    · exact ((contDiff_gapMode c v a0 eps w r).contDiffAt.congr_of_eventuallyEq
        (coupledMode_eventuallyEq_gap hN c v a0 eps w r hr)).contDiffWithinAt

/-! ### Coupled ODE Verification and Interface Transmission -/

private lemma hasDerivAt_leftRayMode {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ)
    (a0 : ℂ) (eps : ℝ) (w : ℂ) (x : ℝ) :
    HasDerivAt (leftRayMode hN c v a0 eps w)
      (-Complex.I * ((eps : ℂ) * w / (v : ℂ)) * leftRayMode hN c v a0 eps w x) x := by
  set k : ℂ := -Complex.I * ((eps : ℂ) * w / (v : ℂ))
  have hsub : HasDerivAt (fun y : ℝ ↦ ((y - c.leftEndpoint ⟨0, hN⟩ : ℝ) : ℂ)) 1 x :=
    ((hasDerivAt_id x).sub_const _).ofReal_comp
  have hlin : HasDerivAt (fun y : ℝ ↦ k * ((y - c.leftEndpoint ⟨0, hN⟩ : ℝ) : ℂ)) k x := by
    simpa only [mul_one] using hsub.const_mul k
  refine (hlin.cexp.const_mul a0).congr_deriv ?_
  dsimp [leftRayMode, k]; ring

private noncomputable def resonatorDerivFn {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) (i : Fin N) (x : ℝ) : ℂ :=
  let t := x - c.leftEndpoint i
  let g := (c.gamma i : ℂ)
  let mu := (g / 2) ^ 2 - ((eps : ℂ) ^ 2 * w ^ 2) / ((c.speed i : ℂ) ^ 2)
  let stL := effStateL c v a0 eps w i
  (eps : ℂ) ^ 2 * Complex.exp (-g * (t : ℂ) / 2) *
    (-(w ^ 2 / ((c.speed i : ℂ) ^ 2)) * odeSin t mu * stL 0 +
      (odeCos t mu - (g / 2) * odeSin t mu) * stL 1)

private lemma hasDerivAt_res_pieces (x0 : ℝ) (g mu : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (-g * ((y - x0 : ℝ) : ℂ) / 2))
        (-(g / 2) * Complex.exp (-g * ((x - x0 : ℝ) : ℂ) / 2)) x ∧
      HasDerivAt (fun y : ℝ ↦ odeCos (y - x0) mu) (mu * odeSin (x - x0) mu) x ∧
      HasDerivAt (fun y : ℝ ↦ odeSin (y - x0) mu) (odeCos (x - x0) mu) x := by
  have ht : HasDerivAt (fun y : ℝ ↦ y - x0) 1 x := (hasDerivAt_id x).sub_const x0
  have htc : HasDerivAt (fun y : ℝ ↦ ((y - x0 : ℝ) : ℂ)) 1 x := ht.ofReal_comp
  have hlin : HasDerivAt (fun y : ℝ ↦ -g * ((y - x0 : ℝ) : ℂ) / 2) (-(g / 2)) x := by
    simpa only [mul_one, neg_div] using (htc.const_mul (-g)).div_const 2
  refine ⟨hlin.cexp.congr_deriv (by ring), ?_, ?_⟩
  · simpa only [Function.comp_def, one_smul] using (hasDerivAt_odeCos (x - x0) mu).scomp x ht
  · simpa only [Function.comp_def, one_smul] using (hasDerivAt_odeSin (x - x0) mu).scomp x ht

private lemma hasDerivAt_resonatorMode {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) (i : Fin N) (x : ℝ) :
    HasDerivAt (resonatorMode c v a0 eps w i) (resonatorDerivFn c v a0 eps w i x) x := by
  set g : ℂ := (c.gamma i : ℂ)
  set mu : ℂ := (g / 2) ^ 2 - ((eps : ℂ) ^ 2 * w ^ 2) / ((c.speed i : ℂ) ^ 2)
  set stL := effStateL c v a0 eps w i
  obtain ⟨hexp, hcos, hsin⟩ := hasDerivAt_res_pieces (c.leftEndpoint i) g mu x
  have hP := ((hcos.add (hsin.const_mul (g / 2))).mul_const (stL 0)).add
    ((hsin.const_mul ((eps : ℂ) ^ 2)).mul_const (stL 1))
  refine (hexp.mul hP).congr_deriv ?_
  dsimp [resonatorDerivFn, g, mu, stL]; ring

private lemma hasDerivAt_resonatorDerivFn {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) (i : Fin N) (x : ℝ) :
    HasDerivAt (resonatorDerivFn c v a0 eps w i)
      (-(c.gamma i : ℂ) * resonatorDerivFn c v a0 eps w i x -
        (((eps : ℂ) * w) ^ 2 / ((c.speed i : ℂ) ^ 2)) * resonatorMode c v a0 eps w i x) x := by
  set g : ℂ := (c.gamma i : ℂ)
  set mu : ℂ := (g / 2) ^ 2 - ((eps : ℂ) ^ 2 * w ^ 2) / ((c.speed i : ℂ) ^ 2)
  set stL := effStateL c v a0 eps w i
  obtain ⟨hexp, hcos, hsin⟩ := hasDerivAt_res_pieces (c.leftEndpoint i) g mu x
  have hQ := ((hsin.const_mul (-(w ^ 2 / ((c.speed i : ℂ) ^ 2)))).mul_const (stL 0)).add
    ((hcos.sub (hsin.const_mul (g / 2))).mul_const (stL 1))
  have hd : HasDerivAt (resonatorDerivFn c v a0 eps w i) _ x :=
    ((hexp.const_mul ((eps : ℂ) ^ 2)).mul hQ).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp [resonatorDerivFn, g, mu, stL])
  refine hd.congr_deriv ?_
  dsimp [resonatorDerivFn, resonatorMode, g, mu, stL]; ring

private noncomputable def gapDerivFn {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (eps : ℝ)
    (w : ℂ) (r : Fin (N - 1)) (x : ℝ) : ℂ :=
  let i : Fin N := ⟨r, by have := r.2; omega⟩
  let t := x - c.rightEndpoint i
  let q := ((eps : ℂ) ^ 2 * w ^ 2) / ((v : ℂ) ^ 2)
  let stR := effStateR c v a0 eps w i
  stR 0 * (-q * odeSin t (-q)) + stR 1 * odeCos t (-q)

private lemma hasDerivAt_gapMode {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (eps : ℝ)
    (w : ℂ) (r : Fin (N - 1)) (x : ℝ) :
    HasDerivAt (gapMode c v a0 eps w r) (gapDerivFn c v a0 eps w r x) x := by
  set i : Fin N := ⟨r, by have := r.2; omega⟩
  set q : ℂ := ((eps : ℂ) ^ 2 * w ^ 2) / ((v : ℂ) ^ 2)
  set stR := effStateR c v a0 eps w i
  obtain ⟨_, hcos, hsin⟩ := hasDerivAt_res_pieces (c.rightEndpoint i) 0 (-q) x
  exact ((hcos.const_mul (stR 0)).add (hsin.const_mul (stR 1))).congr_deriv (by
    dsimp [gapDerivFn, i, q, stR])

private lemma hasDerivAt_gapDerivFn {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (eps : ℝ)
    (w : ℂ) (r : Fin (N - 1)) (x : ℝ) :
    HasDerivAt (gapDerivFn c v a0 eps w r)
      (-(((eps : ℂ) * w) ^ 2 / ((v : ℂ) ^ 2)) * gapMode c v a0 eps w r x) x := by
  set i : Fin N := ⟨r, by have := r.2; omega⟩
  set q : ℂ := ((eps : ℂ) ^ 2 * w ^ 2) / ((v : ℂ) ^ 2)
  set stR := effStateR c v a0 eps w i
  obtain ⟨_, hcos, hsin⟩ := hasDerivAt_res_pieces (c.rightEndpoint i) 0 (-q) x
  refine (((hsin.const_mul (-q)).const_mul (stR 0)).add
    (hcos.const_mul (stR 1))).congr_deriv ?_
  dsimp [gapMode, i, q, stR]; ring

private lemma hasDerivAt_rightRayMode {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ)
    (a0 : ℂ) (eps : ℝ) (w : ℂ) (x : ℝ) :
    HasDerivAt (rightRayMode hN c v a0 eps w)
      (Complex.I * ((eps : ℂ) * w / (v : ℂ)) * rightRayMode hN c v a0 eps w x) x := by
  set ilast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  set k : ℂ := Complex.I * ((eps : ℂ) * w / (v : ℂ))
  have hsub : HasDerivAt (fun y : ℝ ↦ ((y - c.rightEndpoint ilast : ℝ) : ℂ)) 1 x :=
    ((hasDerivAt_id x).sub_const _).ofReal_comp
  have hlin : HasDerivAt (fun y : ℝ ↦ k * ((y - c.rightEndpoint ilast : ℝ) : ℂ)) k x := by
    simpa only [mul_one] using hsub.const_mul k
  refine (hlin.cexp.const_mul (effStateR c v a0 eps w ilast 0)).congr_deriv ?_
  dsimp [rightRayMode, ilast, k]; ring

private lemma continuous_resonatorDerivFn {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) (i : Fin N) : Continuous (resonatorDerivFn c v a0 eps w i) := by
  unfold resonatorDerivFn; dsimp only
  have ht : Continuous (fun y : ℝ ↦ y - c.leftEndpoint i) := continuous_id.sub continuous_const
  have hexp : Continuous fun y : ℝ ↦
      Complex.exp (-(c.gamma i : ℂ) * ((y - c.leftEndpoint i : ℝ) : ℂ) / 2) :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp ht)).div_const 2).cexp
  have hcos : Continuous fun y : ℝ ↦ odeCos (y - c.leftEndpoint i)
      (((c.gamma i : ℂ) / 2) ^ 2 - ((eps : ℂ) ^ 2 * w ^ 2) / ((c.speed i : ℂ) ^ 2)) :=
    contDiff_odeCos.continuous.comp (ht.prodMk continuous_const)
  have hsin : Continuous fun y : ℝ ↦ odeSin (y - c.leftEndpoint i)
      (((c.gamma i : ℂ) / 2) ^ 2 - ((eps : ℂ) ^ 2 * w ^ 2) / ((c.speed i : ℂ) ^ 2)) :=
    contDiff_odeSin.continuous.comp (ht.prodMk continuous_const)
  exact (continuous_const.mul hexp).mul
    (((continuous_const.mul hsin).mul continuous_const).add
      ((hcos.sub (continuous_const.mul hsin)).mul continuous_const))

private lemma continuous_gapDerivFn {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (eps : ℝ)
    (w : ℂ) (r : Fin (N - 1)) : Continuous (gapDerivFn c v a0 eps w r) := by
  unfold gapDerivFn; dsimp only
  have ht : Continuous (fun y : ℝ ↦ y - c.rightEndpoint ⟨r, by have := r.2; omega⟩) :=
    continuous_id.sub continuous_const
  have hcos : Continuous fun y : ℝ ↦ odeCos (y - c.rightEndpoint ⟨r, by have := r.2; omega⟩)
      (-(((eps : ℂ) ^ 2 * w ^ 2) / ((v : ℂ) ^ 2))) :=
    contDiff_odeCos.continuous.comp (ht.prodMk continuous_const)
  have hsin : Continuous fun y : ℝ ↦ odeSin (y - c.rightEndpoint ⟨r, by have := r.2; omega⟩)
      (-(((eps : ℂ) ^ 2 * w ^ 2) / ((v : ℂ) ^ 2))) :=
    contDiff_odeSin.continuous.comp (ht.prodMk continuous_const)
  exact (continuous_const.mul (continuous_const.mul hsin)).add (continuous_const.mul hcos)

private lemma tendsto_deriv_coupledMode_left_of_zero {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (v : ℝ) (a0 : ℂ) (eps : ℝ) (w : ℂ) :
    Tendsto (deriv (coupledMode hN c v a0 eps w)) (𝓝[<] (c.leftEndpoint ⟨0, hN⟩))
      (𝓝 (effStateL c v a0 eps w ⟨0, hN⟩ 1)) := by
  have heq : deriv (coupledMode hN c v a0 eps w) =ᶠ[𝓝[<] (c.leftEndpoint ⟨0, hN⟩)]
      fun x ↦ -Complex.I * ((eps : ℂ) * w / (v : ℂ)) * leftRayMode hN c v a0 eps w x := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [(coupledMode_eventuallyEq_leftRay hN c v a0 eps w hy).deriv_eq]
    exact (hasDerivAt_leftRayMode hN c v a0 eps w y).deriv
  refine Tendsto.congr' heq.symm ?_
  simpa [leftRayMode, effStateL_zero_vec, mul_comm] using
    ((contDiff_leftRayMode hN c v a0 eps w).continuous.continuousWithinAt
      (x := c.leftEndpoint ⟨0, hN⟩) (s := Iio (c.leftEndpoint ⟨0, hN⟩))).tendsto.const_mul
      (-Complex.I * ((eps : ℂ) * w / (v : ℂ)))

private lemma tendsto_deriv_coupledMode_right_of_res {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (v : ℝ) (a0 : ℂ) (eps : ℝ) (w : ℂ) (i : Fin N) :
    Tendsto (deriv (coupledMode hN c v a0 eps w)) (𝓝[>] (c.leftEndpoint i))
      (𝓝 ((eps : ℂ) ^ 2 * effStateL c v a0 eps w i 1)) := by
  have heq : deriv (coupledMode hN c v a0 eps w) =ᶠ[𝓝[>] (c.leftEndpoint i)]
      resonatorDerivFn c v a0 eps w i := by
    filter_upwards [inter_mem_nhdsWithin (Ioi _)
      (isOpen_Iio.mem_nhds (c.leftEndpoint_lt_rightEndpoint i))] with y hy
    rw [(coupledMode_eventuallyEq_resonator hN c v a0 eps w i
      (by rw [c.resonatorInterval_def]; exact ⟨hy.1, hy.2⟩)).deriv_eq]
    exact (hasDerivAt_resonatorMode c v a0 eps w i y).deriv
  refine Tendsto.congr' heq.symm ?_
  simpa [resonatorDerivFn] using
    ((continuous_resonatorDerivFn c v a0 eps w i).continuousWithinAt
      (x := c.leftEndpoint i) (s := Ioi (c.leftEndpoint i))).tendsto

private lemma tendsto_deriv_coupledMode_left_of_res {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (v : ℝ) (a0 : ℂ) (eps : ℝ) (w : ℂ) (i : Fin N) :
    Tendsto (deriv (coupledMode hN c v a0 eps w)) (𝓝[<] (c.rightEndpoint i))
      (𝓝 ((eps : ℂ) ^ 2 * effStateR c v a0 eps w i 1)) := by
  have heq : deriv (coupledMode hN c v a0 eps w) =ᶠ[𝓝[<] (c.rightEndpoint i)]
      resonatorDerivFn c v a0 eps w i := by
    filter_upwards [inter_mem_nhdsWithin (Iio _)
      (isOpen_Ioi.mem_nhds (c.leftEndpoint_lt_rightEndpoint i))] with y hy
    rw [(coupledMode_eventuallyEq_resonator hN c v a0 eps w i
      (by rw [c.resonatorInterval_def]; exact ⟨hy.2, hy.1⟩)).deriv_eq]
    exact (hasDerivAt_resonatorMode c v a0 eps w i y).deriv
  refine Tendsto.congr' heq.symm ?_
  have hlen : c.rightEndpoint i - c.leftEndpoint i = c.ell i := by rw [c.rightEndpoint_def]; ring
  have hval : resonatorDerivFn c v a0 eps w i (c.rightEndpoint i) =
      (eps : ℂ) ^ 2 * effStateR c v a0 eps w i 1 := by
    simp only [resonatorDerivFn, hlen, effStateR_def, effResMat_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    ring
  simpa [hval] using
    ((continuous_resonatorDerivFn c v a0 eps w i).continuousWithinAt
      (x := c.rightEndpoint i) (s := Iio (c.rightEndpoint i))).tendsto

private lemma tendsto_deriv_coupledMode_right_of_gap {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (v : ℝ) (a0 : ℂ) (eps : ℝ) (w : ℂ) (r : Fin (N - 1)) :
    Tendsto (deriv (coupledMode hN c v a0 eps w))
        (𝓝[>] (c.rightEndpoint ⟨r, by have := r.2; omega⟩))
      (𝓝 (effStateR c v a0 eps w ⟨r, by have := r.2; omega⟩ 1)) := by
  have hr := c.rightEndpoint_lt_leftEndpoint_succ r (by have := r.2; omega)
  have heq : deriv (coupledMode hN c v a0 eps w) =ᶠ[
        𝓝[>] (c.rightEndpoint ⟨r, by have := r.2; omega⟩)]
      gapDerivFn c v a0 eps w r := by
    filter_upwards [inter_mem_nhdsWithin (Ioi _) (isOpen_Iio.mem_nhds hr)] with y hy
    rw [(coupledMode_eventuallyEq_gap hN c v a0 eps w r ⟨hy.1, hy.2⟩).deriv_eq]
    exact (hasDerivAt_gapMode c v a0 eps w r y).deriv
  refine Tendsto.congr' heq.symm ?_
  simpa [gapDerivFn] using
    ((continuous_gapDerivFn c v a0 eps w r).continuousWithinAt
      (x := c.rightEndpoint ⟨r, by have := r.2; omega⟩)
      (s := Ioi (c.rightEndpoint ⟨r, by have := r.2; omega⟩))).tendsto

private lemma tendsto_deriv_coupledMode_left_of_gap {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (v : ℝ) (a0 : ℂ) (eps : ℝ) (w : ℂ) (r : Fin (N - 1)) :
    Tendsto (deriv (coupledMode hN c v a0 eps w))
        (𝓝[<] (c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩))
      (𝓝 (effStateL c v a0 eps w ⟨(r : ℕ) + 1, by have := r.2; omega⟩ 1)) := by
  have hr := c.rightEndpoint_lt_leftEndpoint_succ r (by have := r.2; omega)
  have heq : deriv (coupledMode hN c v a0 eps w) =ᶠ[
        𝓝[<] (c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩)]
      gapDerivFn c v a0 eps w r := by
    filter_upwards [inter_mem_nhdsWithin (Iio _) (isOpen_Ioi.mem_nhds hr)] with y hy
    rw [(coupledMode_eventuallyEq_gap hN c v a0 eps w r ⟨hy.2, hy.1⟩).deriv_eq]
    exact (hasDerivAt_gapMode c v a0 eps w r y).deriv
  refine Tendsto.congr' heq.symm ?_
  have hrN : (r : ℕ) < N := by have := r.2; omega
  have hsp : c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩ -
      c.rightEndpoint ⟨r, hrN⟩ = c.spacing ⟨r, hrN⟩ := by
    rw [c.leftEndpoint_succ_eq r (by have := r.2; omega)]; ring
  have hval : gapDerivFn c v a0 eps w r (c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩) =
      effStateL c v a0 eps w ⟨(r : ℕ) + 1, by have := r.2; omega⟩ 1 := by
    rw [gap_state_transition c v a0 eps w r hrN (by have := r.2; omega)]
    simp only [gapDerivFn, hsp, effGapMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  simpa [hval] using
    ((continuous_gapDerivFn c v a0 eps w r).continuousWithinAt
      (x := c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩)
      (s := Iio (c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩))).tendsto

private lemma coupledMode_res_ode {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) (i : Fin N) {x : ℝ} (hx : x ∈ c.resonatorInterval i) :
    deriv (deriv (coupledMode hN c v a0 eps w)) x +
      (c.gamma i : ℂ) * deriv (coupledMode hN c v a0 eps w) x +
      (((eps : ℂ) * w) ^ 2 / ((c.speed i : ℂ) ^ 2)) * coupledMode hN c v a0 eps w x = 0 := by
  have hloc := coupledMode_eventuallyEq_resonator hN c v a0 eps w i hx
  have hd1 : deriv (coupledMode hN c v a0 eps w) =ᶠ[𝓝 x] resonatorDerivFn c v a0 eps w i := by
    filter_upwards [hloc.eventually_nhds] with y hy
    rw [EventuallyEq.deriv_eq hy]
    exact (hasDerivAt_resonatorMode c v a0 eps w i y).deriv
  rw [hloc.eq_of_nhds, hd1.eq_of_nhds, hd1.deriv_eq,
    (hasDerivAt_resonatorDerivFn c v a0 eps w i x).deriv]
  ring

private lemma coupledMode_bg_ode {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) {x : ℝ} (hx : x ∈ (closure c.domain)ᶜ) :
    deriv (deriv (coupledMode hN c v a0 eps w)) x +
      (((eps : ℂ) * w) ^ 2 / ((v : ℂ) ^ 2)) * coupledMode hN c v a0 eps w x = 0 := by
  rcases (mem_compl_closure_domain_iff hN c x).mp hx with hlt | hgt | ⟨r, hr⟩
  · have hloc := coupledMode_eventuallyEq_leftRay hN c v a0 eps w hlt
    have hd1 : deriv (coupledMode hN c v a0 eps w) =ᶠ[𝓝 x]
        fun y ↦ -Complex.I * ((eps : ℂ) * w / (v : ℂ)) * leftRayMode hN c v a0 eps w y := by
      filter_upwards [hloc.eventually_nhds] with y hy
      rw [EventuallyEq.deriv_eq hy]
      exact (hasDerivAt_leftRayMode hN c v a0 eps w y).deriv
    have hd2 := ((hasDerivAt_leftRayMode hN c v a0 eps w x).const_mul
      (-Complex.I * ((eps : ℂ) * w / (v : ℂ)))).deriv
    rw [hloc.eq_of_nhds, hd1.deriv_eq, hd2]
    calc (-Complex.I) * ((eps : ℂ) * w / (v : ℂ)) *
          (-Complex.I * ((eps : ℂ) * w / (v : ℂ)) * leftRayMode hN c v a0 eps w x) +
          ((eps : ℂ) * w) ^ 2 / (v : ℂ) ^ 2 * leftRayMode hN c v a0 eps w x
        = (Complex.I * Complex.I * ((eps : ℂ) * w / (v : ℂ)) ^ 2 +
            ((eps : ℂ) * w) ^ 2 / (v : ℂ) ^ 2) * leftRayMode hN c v a0 eps w x := by ring
      _ = 0 := by rw [Complex.I_mul_I]; ring
  · have hloc := coupledMode_eventuallyEq_rightRay hN c v a0 eps w hgt
    have hd1 : deriv (coupledMode hN c v a0 eps w) =ᶠ[𝓝 x]
        fun y ↦ Complex.I * ((eps : ℂ) * w / (v : ℂ)) * rightRayMode hN c v a0 eps w y := by
      filter_upwards [hloc.eventually_nhds] with y hy
      rw [EventuallyEq.deriv_eq hy]
      exact (hasDerivAt_rightRayMode hN c v a0 eps w y).deriv
    have hd2 := ((hasDerivAt_rightRayMode hN c v a0 eps w x).const_mul
      (Complex.I * ((eps : ℂ) * w / (v : ℂ)))).deriv
    rw [hloc.eq_of_nhds, hd1.deriv_eq, hd2]
    calc Complex.I * ((eps : ℂ) * w / (v : ℂ)) *
          (Complex.I * ((eps : ℂ) * w / (v : ℂ)) * rightRayMode hN c v a0 eps w x) +
          ((eps : ℂ) * w) ^ 2 / (v : ℂ) ^ 2 * rightRayMode hN c v a0 eps w x
        = (Complex.I * Complex.I * ((eps : ℂ) * w / (v : ℂ)) ^ 2 +
            ((eps : ℂ) * w) ^ 2 / (v : ℂ) ^ 2) * rightRayMode hN c v a0 eps w x := by ring
      _ = 0 := by rw [Complex.I_mul_I]; ring
  · have hloc := coupledMode_eventuallyEq_gap hN c v a0 eps w r hr
    have hd1 : deriv (coupledMode hN c v a0 eps w) =ᶠ[𝓝 x] gapDerivFn c v a0 eps w r := by
      filter_upwards [hloc.eventually_nhds] with y hy
      rw [EventuallyEq.deriv_eq hy]
      exact (hasDerivAt_gapMode c v a0 eps w r y).deriv
    rw [hloc.eq_of_nhds, hd1.deriv_eq, (hasDerivAt_gapDerivFn c v a0 eps w r x).deriv]
    ring

private lemma coupledMode_radL {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) {x : ℝ} (hx : x < c.leftEndpoint ⟨0, hN⟩) :
    deriv (coupledMode hN c v a0 eps w) x +
      Complex.I * (((eps : ℂ) * w) / (v : ℂ)) * coupledMode hN c v a0 eps w x = 0 := by
  have hloc := coupledMode_eventuallyEq_leftRay hN c v a0 eps w hx
  rw [hloc.deriv_eq, hloc.eq_of_nhds, (hasDerivAt_leftRayMode hN c v a0 eps w x).deriv]
  ring

private lemma coupledMode_radR {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (a0 : ℂ)
    (eps : ℝ) (w : ℂ) {x : ℝ}
    (hx : c.rightEndpoint ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ < x) :
    deriv (coupledMode hN c v a0 eps w) x -
      Complex.I * (((eps : ℂ) * w) / (v : ℂ)) * coupledMode hN c v a0 eps w x = 0 := by
  have hloc := coupledMode_eventuallyEq_rightRay hN c v a0 eps w hx
  rw [hloc.deriv_eq, hloc.eq_of_nhds, (hasDerivAt_rightRayMode hN c v a0 eps w x).deriv]
  ring

/-- Exact solving of `IsCoupledResonanceSolution` by `coupledMode` whenever the characteristic
dispersion equation $F(\varepsilon, \tilde{w}) = 0$ holds. -/
theorem isCoupledResonanceSolution_coupledMode {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    {v : ℝ} (_hv : 0 < v) (a0 : ℂ) {eps : ℝ} {w : ℂ}
    (hdisp : dispersionFn hN c v (eps, w) = 0) :
    IsCoupledResonanceSolution hN c v (eps ^ 2) ((eps : ℂ) * w)
      (coupledMode hN c v a0 eps w) := by
  rw [isCoupledResonanceSolution_def]
  refine ⟨contDiffOn_coupledMode hN c v a0 eps w, fun i x hx ↦ ?_, fun x hx ↦ ?_,
    continuous_coupledMode hN c v a0 eps w, fun i ↦ ?_, fun i ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · simpa [Complex.ofReal_pow] using coupledMode_res_ode hN c v a0 eps w i hx
  · simpa using coupledMode_bg_ode hN c v a0 eps w hx
  · refine ⟨effStateL c v a0 eps w i 1, ?_, ?_⟩
    · by_cases hi0 : (i : ℕ) = 0
      · rw [show i = ⟨0, hN⟩ from Fin.ext hi0]
        exact tendsto_deriv_coupledMode_left_of_zero hN c v a0 eps w
      · let r : Fin (N - 1) := ⟨(i : ℕ) - 1, by omega⟩
        rw [show i = ⟨(r : ℕ) + 1, by have := r.2; omega⟩ from Fin.ext (by dsimp [r]; omega)]
        exact tendsto_deriv_coupledMode_left_of_gap hN c v a0 eps w r
    · simpa [Complex.ofReal_pow] using tendsto_deriv_coupledMode_right_of_res hN c v a0 eps w i
  · refine ⟨effStateR c v a0 eps w i 1, ?_, ?_⟩
    · by_cases hilast : (i : ℕ) = N - 1
      · set ilast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
        rw [show i = ilast from Fin.ext hilast]
        have hmatch : effStateR c v a0 eps w ilast 1 =
            Complex.I * ((eps : ℂ) * w / (v : ℂ)) * effStateR c v a0 eps w ilast 0 := by
          rw [effStateR_smul, dispersionFn_def] at *; dsimp only at *
          simp only [Pi.smul_apply, smul_eq_mul] at *
          linear_combination a0 * hdisp
        have heq_d : deriv (coupledMode hN c v a0 eps w) =ᶠ[𝓝[>] (c.rightEndpoint ilast)]
            fun x ↦ Complex.I * ((eps : ℂ) * w / (v : ℂ)) * rightRayMode hN c v a0 eps w x := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          rw [(coupledMode_eventuallyEq_rightRay hN c v a0 eps w hy).deriv_eq]
          exact (hasDerivAt_rightRayMode hN c v a0 eps w y).deriv
        refine Tendsto.congr' heq_d.symm ?_
        simpa [rightRayMode, ilast, hmatch, mul_assoc] using
          ((contDiff_rightRayMode hN c v a0 eps w).continuous.continuousWithinAt
            (x := c.rightEndpoint ilast) (s := Ioi (c.rightEndpoint ilast))).tendsto.const_mul
            (Complex.I * ((eps : ℂ) * w / (v : ℂ)))
      · let r : Fin (N - 1) := ⟨i, by omega⟩
        exact tendsto_deriv_coupledMode_right_of_gap hN c v a0 eps w r
    · simpa [Complex.ofReal_pow] using tendsto_deriv_coupledMode_left_of_res hN c v a0 eps w i
  · exact coupledMode_radL hN c v a0 eps w hx
  · exact coupledMode_radR hN c v a0 eps w hx

/-- The constant mode `fun _ ↦ (1 : ℂ)` solves `IsCoupledResonanceSolution` at the fundamental
resonant frequency $\omega_0(\delta) = 0$. -/
theorem isCoupledResonanceSolution_const_zero {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (v delta : ℝ) :
    IsCoupledResonanceSolution hN c v delta (resonanceFreq hN c v ⟨0, hN⟩ delta)
      (fun _ ↦ 1) := by
  rw [resonanceFreq_zero_index hN c v rfl delta, isCoupledResonanceSolution_def]
  exact ⟨contDiffOn_const, fun _ _ _ ↦ by simp, fun _ _ ↦ by simp, continuous_const,
    fun _ ↦ ⟨0, by simp, by simp⟩, fun _ ↦ ⟨0, by simp, by simp⟩,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-! ### Uniqueness of Coupled Resonance Modes and Radiation Damping -/

private lemma continuousOn_extend_Ioo {E : Type*} [TopologicalSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} {la lb : E} (hf : ContinuousOn f (Ioo a b))
    (ha : Tendsto f (𝓝[>] a) (𝓝 la)) (hb : Tendsto f (𝓝[<] b) (𝓝 lb)) :
    ContinuousOn (fun x ↦ if x ≤ a then la else if b ≤ x then lb else f x) (Icc a b) := by
  set g := fun x ↦ if x ≤ a then la else if b ≤ x then lb else f x
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hxa | hxa
  · rw [ContinuousWithinAt, show g x = la by simp [g, ← hxa], Filter.tendsto_def]
    intro U hU
    obtain ⟨V, hVo, haV, hVU⟩ := mem_nhdsWithin.mp (ha hU)
    refine mem_nhdsWithin.mpr
      ⟨V ∩ Iio b, hVo.inter isOpen_Iio, ⟨hxa ▸ haV, hxa ▸ hab⟩, fun y hy ↦ ?_⟩
    rcases eq_or_lt_of_le hy.2.1 with hya | hya
    · change g y ∈ U; rw [show g y = la by simp [g, ← hya]]; exact mem_of_mem_nhds hU
    · change g y ∈ U; rw [show g y = f y by simp [g, not_le.mpr hya, not_le.mpr hy.1.2]]
      exact hVU ⟨hy.1.1, hya⟩
  · rcases eq_or_lt_of_le hx.2 with hxb | hxb
    · rw [ContinuousWithinAt, show g x = lb by simp [g, hxb, not_le.mpr hab], Filter.tendsto_def]
      intro U hU
      obtain ⟨V, hVo, hbV, hVU⟩ := mem_nhdsWithin.mp (hb hU)
      refine mem_nhdsWithin.mpr
        ⟨V ∩ Ioi a, hVo.inter isOpen_Ioi, ⟨hxb.symm ▸ hbV, hxa⟩, fun y hy ↦ ?_⟩
      rcases eq_or_lt_of_le hy.2.2 with hyb | hyb
      · change g y ∈ U
        rw [show g y = lb by simp [g, hyb, not_le.mpr hab]]; exact mem_of_mem_nhds hU
      · change g y ∈ U; rw [show g y = f y by simp [g, not_le.mpr hy.1.2, not_le.mpr hyb]]
        exact hVU ⟨hy.1.1, hyb⟩
    · refine ((hf x ⟨hxa, hxb⟩).continuousAt (Ioo_mem_nhds hxa hxb) |>.congr_of_eventuallyEq
        ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds hxa hxb] with y hy
      simp [g, not_le.mpr hy.1, not_le.mpr hy.2]

private lemma ode2_eq_zero_on_Icc {a b : ℝ} (hab : a < b) {gamma q c_scale du_b st1 : ℂ}
    (hc : c_scale ≠ 0) {u : ℝ → ℂ} (hu_cont : Continuous u) (hu_reg : ContDiffOn ℝ 2 u (Ioo a b))
    (hode : ∀ x ∈ Ioo a b, deriv (deriv u) x + gamma * deriv u x + q * u x = 0)
    (hua : u a = 0) (hdua : Tendsto (deriv u) (𝓝[>] a) (𝓝 0))
    (hdub : Tendsto (deriv u) (𝓝[<] b) (𝓝 (c_scale * (du_b - st1)))) :
    (∀ x ∈ Icc a b, u x = 0) ∧ du_b = st1 := by
  let raw_end := c_scale * (du_b - st1)
  let g : ℝ → ℂ × ℂ := fun x ↦ (u x, if x ≤ a then 0 else if b ≤ x then raw_end else deriv u x)
  let g' : ℝ → ℂ × ℂ := fun x ↦ (deriv u x, -(gamma * deriv u x + q * u x))
  have hdu_cont : ContinuousOn (deriv u) (Ioo a b) := fun x hx ↦
    ((hu_reg.contDiffAt (Ioo_mem_nhds hx.1 hx.2)).differentiableAt_deriv_two).continuousAt
      |>.continuousWithinAt
  have hg_cont : ContinuousOn g (Icc a b) :=
    hu_cont.continuousOn.prodMk (continuousOn_extend_Ioo hab hdu_cont hdua hdub)
  have hg_deriv : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x := by
    intro x hx
    have hcx : ContDiffAt ℝ 2 u x := hu_reg.contDiffAt (Ioo_mem_nhds hx.1 hx.2)
    have hdd : deriv (deriv u) x = -(gamma * deriv u x + q * u x) := by
      linear_combination hode x hx
    have hg_eq : g =ᶠ[𝓝 x] fun y ↦ (u y, deriv u y) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      simp [g, not_le.mpr hy.1, not_le.mpr hy.2]
    exact (((hcx.differentiableAt (by norm_num)).hasDerivAt).prodMk
      (hdd ▸ hcx.differentiableAt_deriv_two.hasDerivAt)).congr_of_eventuallyEq hg_eq
  let K : ℝ := 1 + ‖gamma‖ + ‖q‖
  have hbound : ∀ x ∈ Ioo a b, ‖g' x‖ ≤ K * ‖g x‖ + 0 := by
    intro x hx
    have h1 : ‖u x‖ ≤ ‖g x‖ := norm_fst_le (g x)
    have h2 : ‖deriv u x‖ ≤ ‖g x‖ := by
      have hgx2 : (g x).2 = deriv u x := by simp [g, not_le.mpr hx.1, not_le.mpr hx.2]
      rw [← hgx2]; exact norm_snd_le (g x)
    rw [add_zero, Prod.norm_def]
    have hfst : ‖deriv u x‖ ≤ K * ‖g x‖ :=
      calc ‖deriv u x‖ ≤ 1 * ‖g x‖ := by linarith
        _ ≤ K * ‖g x‖ := mul_le_mul_of_nonneg_right
            (by dsimp [K]; linarith [norm_nonneg gamma, norm_nonneg q]) (norm_nonneg _)
    refine max_le hfst ?_
    calc ‖-(gamma * deriv u x + q * u x)‖
        = ‖gamma * deriv u x + q * u x‖ := norm_neg _
      _ ≤ ‖gamma‖ * ‖deriv u x‖ + ‖q‖ * ‖u x‖ := by
          simpa [norm_mul] using norm_add_le (gamma * deriv u x) (q * u x)
      _ ≤ ‖gamma‖ * ‖g x‖ + ‖q‖ * ‖g x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
            (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      _ ≤ K * ‖g x‖ := by dsimp [K]; nlinarith [norm_nonneg (g x)]
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (left_mem_Icc.mpr hab.le) hg_cont hg_deriv (by simp [g, hua] : ‖g a‖ ≤ 0) hbound
  have hg_zero : ∀ x ∈ Icc a b, g x = 0 := fun x hx ↦ by
    have hle := hgron x hx; rw [gronwallBound_ε0_δ0] at hle; exact norm_le_zero_iff.mp hle
  have hraw : raw_end = 0 := by
    simpa [g, not_le.mpr hab] using congrArg Prod.snd (hg_zero b (right_mem_Icc.mpr hab.le))
  exact ⟨fun x hx ↦ congrArg Prod.fst (hg_zero x hx),
    sub_eq_zero.mp ((mul_eq_zero.mp hraw).resolve_left hc)⟩

private lemma exp_ray_eq_zero_of_lt {a₀ : ℝ} (c_coef : ℂ) {u : ℝ → ℂ} (hu_cont : Continuous u)
    (hu_diff : ∀ x < a₀, DifferentiableAt ℝ u x)
    (hode : ∀ x < a₀, deriv u x + c_coef * u x = 0) (hua : u a₀ = 0) :
    ∀ x ≤ a₀, u x = 0 := by
  let f : ℝ → ℂ := fun x ↦ u x * Complex.exp (c_coef * ((x : ℂ) - (a₀ : ℂ)))
  have hf_diff : DifferentiableOn ℝ f (Iio a₀) := fun x hx ↦
    ((hu_diff x hx).mul (((Complex.ofRealCLM.differentiableAt.sub_const
      (a₀ : ℂ)).const_mul c_coef).cexp)).differentiableWithinAt
  have hf_const : ∀ x ∈ Iio a₀, f x = f (a₀ - 1) := fun x hx ↦ by
    refine (convex_Iio a₀).is_const_of_fderivWithin_eq_zero hf_diff (fun y hy ↦ ?_) hx (by simp)
    have hlin_d : HasDerivAt (fun z : ℝ ↦ c_coef * ((z : ℂ) - (a₀ : ℂ))) c_coef y := by
      simpa only [id_eq, Complex.ofReal_one, mul_one] using
        (((hasDerivAt_id y).ofReal_comp).sub_const (a₀ : ℂ)).const_mul c_coef
    have hd : HasDerivAt f
        ((deriv u y + c_coef * u y) * Complex.exp (c_coef * ((y : ℂ) - (a₀ : ℂ)))) y := by
      convert (hu_diff y hy).hasDerivAt.mul hlin_d.cexp using 1; ring
    rw [hode y hy, zero_mul] at hd
    rw [fderivWithin_eq_fderiv (isOpen_Iio.uniqueDiffWithinAt hy) hd.differentiableAt]
    ext1; simp [hd.deriv]
  have hf_cont : Continuous f :=
    hu_cont.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)))
  have hc0 : f (a₀ - 1) = 0 := by
    have hcl : a₀ ∈ closure (Iio a₀) := by rw [closure_Iio]; exact mem_Iic.mpr le_rfl
    have hfa₀ := closure_minimal (fun y hy ↦ hf_const y hy)
      (isClosed_eq hf_cont continuous_const) hcl
    simpa [f, hua] using hfa₀.symm
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact hua
  · exact (mul_eq_zero.mp ((hf_const x hlt).trans hc0)).resolve_right (Complex.exp_ne_zero _)

private lemma exp_ray_eq_zero_of_gt {b₀ : ℝ} (c_coef : ℂ) {u : ℝ → ℂ} (hu_cont : Continuous u)
    (hu_diff : ∀ x > b₀, DifferentiableAt ℝ u x)
    (hode : ∀ x > b₀, deriv u x - c_coef * u x = 0) (hub : u b₀ = 0) :
    ∀ x ≥ b₀, u x = 0 := by
  have href : ∀ y ≤ -b₀, u (-y) = 0 := by
    refine exp_ray_eq_zero_of_lt c_coef (hu_cont.comp continuous_neg)
      (fun y hy ↦ (hu_diff (-y) (by linarith)).comp y differentiableAt_id.neg) (fun y hy ↦ ?_)
      (by simpa using hub)
    have hcomp : HasDerivAt (fun z ↦ u (-z)) (-deriv u (-y)) y := by
      simpa [Function.comp_def, neg_one_smul] using
        ((hu_diff (-y) (by linarith)).hasDerivAt).scomp y (hasDerivAt_id y).neg
    rw [hcomp.deriv]; linear_combination -(hode (-y) (by linarith))
  intro x hx
  simpa using href (-x) (by linarith)

/-- Uniqueness of solutions to `IsCoupledResonanceSolution` at nonzero $\varepsilon$: every
solution $u$ coincides with `coupledMode` initialized at $u(x_0^{\mathsf{L}})$. -/
theorem eq_coupledMode_of_isCoupledResonanceSolution {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    {v : ℝ} (_hv : 0 < v) {eps : ℝ} (heps : eps ≠ 0) {w : ℂ} {u : ℝ → ℂ}
    (hsol : IsCoupledResonanceSolution hN c v (eps ^ 2) ((eps : ℂ) * w) u) :
    u = coupledMode hN c v (u (c.leftEndpoint ⟨0, hN⟩)) eps w := by
  set a0 := u (c.leftEndpoint ⟨0, hN⟩)
  set u0 := coupledMode hN c v a0 eps w
  set d : ℝ → ℂ := fun x ↦ u x - u0 x
  rcases (isCoupledResonanceSolution_def hN c v (eps ^ 2) ((eps : ℂ) * w) u).mp hsol with
    ⟨hreg, hres_ode, hbg_ode, hu_cont, hjumpL, hjumpR, hradL, hradR⟩
  choose duL hduL_left hduL_right using hjumpL
  choose duR hduR_right hduR_left using hjumpR
  have hd_cont : Continuous d := hu_cont.sub (continuous_coupledMode hN c v a0 eps w)
  have hu0_reg : ContDiffOn ℝ 2 u0 (c.domain ∪ (closure c.domain)ᶜ) :=
    contDiffOn_coupledMode hN c v a0 eps w
  have hd_reg : ContDiffOn ℝ 2 d (c.domain ∪ (closure c.domain)ᶜ) := hreg.sub hu0_reg
  have hopen_dom : IsOpen (c.domain ∪ (closure c.domain)ᶜ) :=
    (isOpen_domain c).union isClosed_closure.isOpen_compl
  have hd_diff_on : ∀ x ∈ c.domain ∪ (closure c.domain)ᶜ, DifferentiableAt ℝ d x := fun x hx ↦
    (hd_reg.contDiffAt (hopen_dom.mem_nhds hx)).differentiableAt (by norm_num)
  have hderiv_sub : ∀ x ∈ c.domain ∪ (closure c.domain)ᶜ,
      deriv d x = deriv u x - deriv u0 x ∧
        deriv (deriv d) x = deriv (deriv u) x - deriv (deriv u0) x := by
    intro x hx
    have hdu := (hreg.contDiffAt (hopen_dom.mem_nhds hx)).differentiableAt (by norm_num)
    have hdu0 := (hu0_reg.contDiffAt (hopen_dom.mem_nhds hx)).differentiableAt (by norm_num)
    have hd_ev : deriv d =ᶠ[𝓝 x] fun y ↦ deriv u y - deriv u0 y := by
      filter_upwards [hopen_dom.mem_nhds hx] with y hy
      exact deriv_sub ((hreg.contDiffAt (hopen_dom.mem_nhds hy)).differentiableAt (by norm_num))
        ((hu0_reg.contDiffAt (hopen_dom.mem_nhds hy)).differentiableAt (by norm_num))
    have hdd : deriv (deriv d) x = deriv (deriv u) x - deriv (deriv u0) x := by
      rw [hd_ev.deriv_eq]
      exact deriv_sub
        (hreg.contDiffAt (hopen_dom.mem_nhds hx)).differentiableAt_deriv_two
        (hu0_reg.contDiffAt (hopen_dom.mem_nhds hx)).differentiableAt_deriv_two
    exact ⟨deriv_sub hdu hdu0, hdd⟩
  have hda0 : d (c.leftEndpoint ⟨0, hN⟩) = 0 := by
    simp [d, a0, u0, coupledMode_of_le_leftEndpoint_zero hN c v a0 eps w le_rfl]
  have hd_left : ∀ x ≤ c.leftEndpoint ⟨0, hN⟩, d x = 0 := by
    refine exp_ray_eq_zero_of_lt (Complex.I * (((eps : ℂ) * w) / (v : ℂ))) hd_cont
      (fun x hx ↦ hd_diff_on x (Or.inr ((mem_compl_closure_domain_iff hN c x).mpr (Or.inl hx))))
      (fun x hx ↦ ?_) hda0
    have hxmem : x ∈ c.domain ∪ (closure c.domain)ᶜ :=
      Or.inr ((mem_compl_closure_domain_iff hN c x).mpr (Or.inl hx))
    rw [(hderiv_sub x hxmem).1]
    linear_combination hradL x hx - coupledMode_radL hN c v a0 eps w hx
  have hduL0 : duL ⟨0, hN⟩ = effStateL c v a0 eps w ⟨0, hN⟩ 1 := by
    have hd_lim : Tendsto (deriv d) (𝓝[<] (c.leftEndpoint ⟨0, hN⟩)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have h0 : deriv d =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
        have hx0 : d =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
          filter_upwards [Iio_mem_nhds hx] with y hy; exact hd_left y hy.le
        filter_upwards [hx0.eventually_nhds] with y hy
        rw [EventuallyEq.deriv_eq hy, deriv_const]
      exact h0.eq_of_nhds.symm
    have hsub_lim : Tendsto (deriv d) (𝓝[<] (c.leftEndpoint ⟨0, hN⟩))
        (𝓝 (duL ⟨0, hN⟩ - effStateL c v a0 eps w ⟨0, hN⟩ 1)) := by
      refine ((hduL_left ⟨0, hN⟩).sub
        (tendsto_deriv_coupledMode_left_of_zero hN c v a0 eps w)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hderiv_sub x (Or.inr ((mem_compl_closure_domain_iff hN c x).mpr
        (Or.inl hx)))).1.symm
    exact sub_eq_zero.mp (tendsto_nhds_unique hsub_lim hd_lim)
  have heps2 : ((eps ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 heps)
  have hres_step : ∀ (i : Fin N), d (c.leftEndpoint i) = 0 →
      duL i = effStateL c v a0 eps w i 1 →
      (∀ x ∈ Icc (c.leftEndpoint i) (c.rightEndpoint i), d x = 0) ∧
        duR i = effStateR c v a0 eps w i 1 := by
    intro i hai hduLi
    have hreg_i : ContDiffOn ℝ 2 d (Ioo (c.leftEndpoint i) (c.rightEndpoint i)) :=
      hd_reg.mono fun x hx ↦ Or.inl (by
        rw [c.domain_def, mem_iUnion]; exact ⟨i, by rwa [c.resonatorInterval_def]⟩)
    have hode_i : ∀ x ∈ Ioo (c.leftEndpoint i) (c.rightEndpoint i),
        deriv (deriv d) x + (c.gamma i : ℂ) * deriv d x +
          (((eps : ℂ) * w) ^ 2 / ((c.speed i : ℂ) ^ 2)) * d x = 0 := by
      intro x hx
      have hxres : x ∈ c.resonatorInterval i := by rwa [c.resonatorInterval_def]
      have hxmem : x ∈ c.domain ∪ (closure c.domain)ᶜ :=
        Or.inl (by rw [c.domain_def, mem_iUnion]; exact ⟨i, hxres⟩)
      rw [(hderiv_sub x hxmem).1, (hderiv_sub x hxmem).2]
      linear_combination hres_ode i x hxres - coupledMode_res_ode hN c v a0 eps w i hxres
    have hdua : Tendsto (deriv d) (𝓝[>] (c.leftEndpoint i)) (𝓝 0) := by
      have hsub :
          ((eps ^ 2 : ℝ) : ℂ) * duL i - (eps : ℂ) ^ 2 * effStateL c v a0 eps w i 1 = 0 := by
        rw [hduLi]; push_cast; ring
      refine (((hduL_right i).sub (tendsto_deriv_coupledMode_right_of_res hN c v a0 eps w
        i)).congr' ?_).trans (by rw [hsub])
      filter_upwards [inter_mem_nhdsWithin (Ioi _)
        (isOpen_Iio.mem_nhds (c.leftEndpoint_lt_rightEndpoint i))] with x hx
      exact (hderiv_sub x (Or.inl (by
        rw [c.domain_def, mem_iUnion]
        exact ⟨i, by rw [c.resonatorInterval_def]; exact ⟨hx.1, hx.2⟩⟩))).1.symm
    have hdub : Tendsto (deriv d) (𝓝[<] (c.rightEndpoint i))
        (𝓝 (((eps ^ 2 : ℝ) : ℂ) * (duR i - effStateR c v a0 eps w i 1))) := by
      have heq : ((eps ^ 2 : ℝ) : ℂ) * duR i - (eps : ℂ) ^ 2 * effStateR c v a0 eps w i 1 =
          ((eps ^ 2 : ℝ) : ℂ) * (duR i - effStateR c v a0 eps w i 1) := by push_cast; ring
      rw [← heq]
      refine ((hduR_left i).sub
        (tendsto_deriv_coupledMode_left_of_res hN c v a0 eps w i)).congr' ?_
      filter_upwards [inter_mem_nhdsWithin (Iio _)
        (isOpen_Ioi.mem_nhds (c.leftEndpoint_lt_rightEndpoint i))] with x hx
      exact (hderiv_sub x (Or.inl (by
        rw [c.domain_def, mem_iUnion]
        exact ⟨i, by rw [c.resonatorInterval_def]; exact ⟨hx.2, hx.1⟩⟩))).1.symm
    exact ode2_eq_zero_on_Icc (c.leftEndpoint_lt_rightEndpoint i) heps2 hd_cont hreg_i hode_i hai
      hdua hdub
  have hgap_step : ∀ (m : ℕ) (hm : m + 1 < N),
      d (c.rightEndpoint ⟨m, Nat.lt_of_succ_lt hm⟩) = 0 →
      duR ⟨m, Nat.lt_of_succ_lt hm⟩ = effStateR c v a0 eps w ⟨m, Nat.lt_of_succ_lt hm⟩ 1 →
      (∀ x ∈ Icc (c.rightEndpoint ⟨m, Nat.lt_of_succ_lt hm⟩) (c.leftEndpoint ⟨m + 1, hm⟩),
        d x = 0) ∧
        duL ⟨m + 1, hm⟩ = effStateL c v a0 eps w ⟨m + 1, hm⟩ 1 := by
    intro m hm hbm hduRm
    set im : Fin N := ⟨m, Nat.lt_of_succ_lt hm⟩
    set inext : Fin N := ⟨m + 1, hm⟩
    set rg : Fin (N - 1) := ⟨m, by omega⟩
    have hlt := c.rightEndpoint_lt_leftEndpoint_succ m hm
    have hreg_g : ContDiffOn ℝ 2 d (Ioo (c.rightEndpoint im) (c.leftEndpoint inext)) :=
      hd_reg.mono fun x hx ↦ Or.inr ((mem_compl_closure_domain_iff hN c x).mpr (Or.inr (Or.inr
        ⟨rg, hx⟩)))
    have hode_g : ∀ x ∈ Ioo (c.rightEndpoint im) (c.leftEndpoint inext),
        deriv (deriv d) x + 0 * deriv d x +
          (((eps : ℂ) * w) ^ 2 / ((v : ℂ) ^ 2)) * d x = 0 := by
      intro x hx
      have hxc : x ∈ (closure c.domain)ᶜ :=
        (mem_compl_closure_domain_iff hN c x).mpr (Or.inr (Or.inr ⟨rg, hx⟩))
      rw [(hderiv_sub x (Or.inr hxc)).2, zero_mul, add_zero]
      linear_combination hbg_ode x hxc - coupledMode_bg_ode hN c v a0 eps w hxc
    have hdua : Tendsto (deriv d) (𝓝[>] (c.rightEndpoint im)) (𝓝 0) := by
      have hsub : duR im - effStateR c v a0 eps w im 1 = 0 := sub_eq_zero.mpr hduRm
      refine (((hduR_right im).sub (tendsto_deriv_coupledMode_right_of_gap hN c v a0 eps w
        rg)).congr' ?_).trans (by rw [hsub])
      filter_upwards [inter_mem_nhdsWithin (Ioi _) (isOpen_Iio.mem_nhds hlt)] with x hx
      exact (hderiv_sub x (Or.inr ((mem_compl_closure_domain_iff hN c x).mpr (Or.inr (Or.inr
        ⟨rg, hx.1, hx.2⟩))))).1.symm
    have hdub : Tendsto (deriv d) (𝓝[<] (c.leftEndpoint inext))
        (𝓝 ((1 : ℂ) * (duL inext - effStateL c v a0 eps w inext 1))) := by
      rw [one_mul]
      refine ((hduL_left inext).sub (tendsto_deriv_coupledMode_left_of_gap hN c v a0 eps w
        rg)).congr' ?_
      filter_upwards [inter_mem_nhdsWithin (Iio _) (isOpen_Ioi.mem_nhds hlt)] with x hx
      exact (hderiv_sub x (Or.inr ((mem_compl_closure_domain_iff hN c x).mpr (Or.inr (Or.inr
        ⟨rg, hx.2, hx.1⟩))))).1.symm
    exact ode2_eq_zero_on_Icc hlt one_ne_zero hd_cont hreg_g hode_g hbm hdua hdub
  have hprop : ∀ (m : ℕ) (hm : m < N),
      (∀ x ∈ Icc (c.leftEndpoint ⟨m, hm⟩) (c.rightEndpoint ⟨m, hm⟩), d x = 0) ∧
        duR ⟨m, hm⟩ = effStateR c v a0 eps w ⟨m, hm⟩ 1 := by
    intro m; induction m with
    | zero => exact fun hm ↦ hres_step ⟨0, hm⟩ hda0 hduL0
    | succ m ih =>
      intro hm
      have hm_lt : m < N := Nat.lt_of_succ_lt hm
      obtain ⟨hIcc_m, hduR_m⟩ := ih hm_lt
      have hb_m := hIcc_m _ (right_mem_Icc.mpr (c.leftEndpoint_lt_rightEndpoint ⟨m, hm_lt⟩).le)
      obtain ⟨hgap_m, hduL_next⟩ := hgap_step m hm hb_m hduR_m
      have ha_next := hgap_m _ (right_mem_Icc.mpr (c.rightEndpoint_lt_leftEndpoint_succ m hm).le)
      exact hres_step ⟨m + 1, hm⟩ ha_next hduL_next
  ext x; refine sub_eq_zero.mp ?_; change d x = 0
  by_cases hxc : x ∈ closure c.domain
  · rw [closure_domain_eq, mem_iUnion] at hxc
    rcases hxc with ⟨i, hxi⟩
    exact (hprop i i.2).1 x hxi
  · rcases (mem_compl_closure_domain_iff hN c x).mp hxc with hlt | hgt | ⟨r, hr⟩
    · exact hd_left x hlt.le
    · set ilast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
      have hdb_last : d (c.rightEndpoint ilast) = 0 :=
        (hprop (N - 1) (Nat.sub_lt hN zero_lt_one)).1 _
          (right_mem_Icc.mpr (c.leftEndpoint_lt_rightEndpoint ilast).le)
      refine exp_ray_eq_zero_of_gt (Complex.I * (((eps : ℂ) * w) / (v : ℂ))) hd_cont
        (fun y hy ↦ hd_diff_on y (Or.inr ((mem_compl_closure_domain_iff hN c y).mpr
          (Or.inr (Or.inl hy))))) (fun y hy ↦ ?_) hdb_last x hgt.le
      have hymem : y ∈ c.domain ∪ (closure c.domain)ᶜ :=
        Or.inr ((mem_compl_closure_domain_iff hN c y).mpr (Or.inr (Or.inl hy)))
      rw [(hderiv_sub y hymem).1]
      linear_combination hradR y hy - coupledMode_radR hN c v a0 eps w hy
    · have hrN : (r : ℕ) < N := by have := r.2; omega
      have hr1 : (r : ℕ) + 1 < N := by have := r.2; omega
      obtain ⟨hIcc_r, hduR_r⟩ := hprop r hrN
      have hb_r := hIcc_r _ (right_mem_Icc.mpr (c.leftEndpoint_lt_rightEndpoint ⟨r, hrN⟩).le)
      exact (hgap_step r hr1 hb_r hduR_r).1 x ⟨hr.1.le, hr.2.le⟩

/-- Radiation damping for every non-fundamental mode $k \ge 1$: for sufficiently small
$\delta > 0$, $\mathrm{Im}\,\omega_k(\delta) < 0$. -/
theorem eventually_resonanceFreq_im_neg {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) {v : ℝ}
    (hv : 0 < v) {k : Fin N} (hk : 1 ≤ (k : ℕ)) :
    ∀ᶠ delta in 𝓝[>] (0 : ℝ), (resonanceFreq hN c v k delta).im < 0 := by
  have htend : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi _))
  have hdisp_ev : ∀ᶠ delta in 𝓝[>] (0 : ℝ),
      dispersionFn hN c v (Real.sqrt delta, scaledResonanceFreq hN c v k (Real.sqrt delta)) = 0 :=
    htend.eventually (eventually_dispersionFn_scaledResonanceFreq_eq_zero hN c v hk)
  have hlam_pos : 0 < capacitanceEigenvalue c k := capacitanceEigenvalue_pos hN c hk
  obtain ⟨C, hC_ev⟩ := (resonanceFreq_sub_sqrt_isBigO hN c v k).bound
  have hsqrt_ev : ∀ᶠ delta in 𝓝[>] (0 : ℝ),
      |C| * delta < Real.sqrt (delta * capacitanceEigenvalue c k) := by
    have hball : Ioo (0 : ℝ) (capacitanceEigenvalue c k / (|C| + 1) ^ 2) ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds (div_pos hlam_pos (by positivity)))
    filter_upwards [hball] with delta hdelta
    have hden_pos : 0 < |C| + 1 := by positivity
    have hlt_sq : Real.sqrt delta < Real.sqrt (capacitanceEigenvalue c k) / (|C| + 1) := by
      rw [← Real.sqrt_sq hden_pos.le, ← Real.sqrt_div hlam_pos.le]
      exact Real.sqrt_lt_sqrt hdelta.1.le hdelta.2
    have h1 : (|C| + 1) * Real.sqrt delta < Real.sqrt (capacitanceEigenvalue c k) :=
      (lt_div_iff₀' hden_pos).mp hlt_sq
    calc |C| * delta < (|C| + 1) * delta := by nlinarith [hdelta.1]
      _ = (|C| + 1) * Real.sqrt delta * Real.sqrt delta := by
          rw [mul_assoc, Real.mul_self_sqrt hdelta.1.le]
      _ < Real.sqrt (capacitanceEigenvalue c k) * Real.sqrt delta :=
          mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr hdelta.1)
      _ = Real.sqrt (delta * capacitanceEigenvalue c k) := by
          rw [mul_comm, Real.sqrt_mul hdelta.1.le]
  filter_upwards [self_mem_nhdsWithin, hdisp_ev, hC_ev, hsqrt_ev] with
    delta hdelta_lt hdisp hC hsqrt
  have hsol : IsCoupledResonanceSolution hN c v delta (resonanceFreq hN c v k delta)
      (coupledMode hN c v 1 (Real.sqrt delta)
        (scaledResonanceFreq hN c v k (Real.sqrt delta))) := by
    have hraw := isCoupledResonanceSolution_coupledMode hN c hv (1 : ℂ) hdisp
    rwa [Real.sq_sqrt hdelta_lt.le, ← resonanceFreq_def] at hraw
  have hre_pos : 0 < (resonanceFreq hN c v k delta).re := by
    have hnorm :
        |(resonanceFreq hN c v k delta).re - Real.sqrt (delta * capacitanceEigenvalue c k)| ≤
        ‖resonanceFreq hN c v k delta - (Real.sqrt (delta * capacitanceEigenvalue c k) : ℂ)‖ := by
      simpa [Complex.sub_re, Complex.ofReal_re] using
        Complex.abs_re_le_norm (resonanceFreq hN c v k delta -
          (Real.sqrt (delta * capacitanceEigenvalue c k) : ℂ))
    have hC' : ‖resonanceFreq hN c v k delta -
        (Real.sqrt (delta * capacitanceEigenvalue c k) : ℂ)‖ ≤ |C| * delta := by
      calc ‖resonanceFreq hN c v k delta - (Real.sqrt (delta * capacitanceEigenvalue c k) : ℂ)‖
          ≤ C * ‖id delta‖ := hC
        _ ≤ |C| * ‖id delta‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
        _ = |C| * delta := by simp [Real.norm_of_nonneg hdelta_lt.le]
    linarith [(abs_le.mp (hnorm.trans hC')).1]
  by_contra him_nonneg
  push Not at him_nonneg
  have hu0 := coupledResonance_eq_zero_of_re_ne_zero_im_nonneg hN c hv hdelta_lt hre_pos.ne'
    him_nonneg hsol
  have h1 := congrFun hu0 (c.leftEndpoint ⟨0, hN⟩)
  rw [coupledMode_of_le_leftEndpoint_zero hN c v 1 _ _ le_rfl] at h1
  simp at h1

/-- Unconditional nontrivial resonance-mode witness for every non-fundamental mode $k \ge 1$:
for sufficiently small $\delta > 0$, `coupledMode` solves the coupled ODE system at
`resonanceFreq hN c v k delta` and is nonzero. -/
theorem eventually_isCoupledResonanceSolution_coupledMode {N : ℕ} (hN : 0 < N)
    (c : ResonatorChain N) {v : ℝ} (hv : 0 < v) {k : Fin N} (hk : 1 ≤ (k : ℕ)) :
    ∀ᶠ delta in 𝓝[>] (0 : ℝ),
      let u := coupledMode hN c v 1 (Real.sqrt delta)
        (scaledResonanceFreq hN c v k (Real.sqrt delta))
      IsCoupledResonanceSolution hN c v delta (resonanceFreq hN c v k delta) u ∧ u ≠ 0 := by
  have htend : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi _))
  have hdisp_ev : ∀ᶠ delta in 𝓝[>] (0 : ℝ),
      dispersionFn hN c v (Real.sqrt delta, scaledResonanceFreq hN c v k (Real.sqrt delta)) = 0 :=
    htend.eventually (eventually_dispersionFn_scaledResonanceFreq_eq_zero hN c v hk)
  filter_upwards [self_mem_nhdsWithin, hdisp_ev] with delta hdelta_pos hdisp
  refine ⟨?_, ?_⟩
  · have hraw := isCoupledResonanceSolution_coupledMode hN c hv (1 : ℂ) hdisp
    rwa [Real.sq_sqrt hdelta_pos.le, ← resonanceFreq_def] at hraw
  · intro hu0
    have h1 := congrFun hu0 (c.leftEndpoint ⟨0, hN⟩)
    rw [coupledMode_of_le_leftEndpoint_zero hN c v 1 _ _ le_rfl] at h1
    simp at h1

end Papers.arxiv_2507_02096
