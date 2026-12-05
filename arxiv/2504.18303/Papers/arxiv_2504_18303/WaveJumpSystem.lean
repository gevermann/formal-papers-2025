module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binqiang Xie, Yueyang Feng, Ying Zhang,
   "The stability of current vortex sheets with transverse magnetic field", arXiv:2504.18303,
   https://arxiv.org/abs/2504.18303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18303.FrontEvolution

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Second-Order Nonlinear Wave-Jump System for Flattened 3D Compressible MHD

This module derives the second-order nonlinear wave-jump system `(1.29)`–`(1.33)` in
Subsection 1.3 of Binqiang Xie, Yueyang Feng, and Ying Zhang, *"The stability of current vortex
sheets with transverse magnetic field"*, `arXiv:2504.18303v1`, from the flattened compressible
MHD equations and Kelvin–Helmholtz boundary conditions under standard Lean axioms.

## Main declarations

- `waveForceF`, `printedWaveForceF`, `waveForceF_eq_expanded`: exact and printed lower-order
  right-hand sides for the wave equation of the log-density $h$ (including the magnetic-Jacobian
  commutator term omitted in `(1.29)`).
- `waveForceG`, `printedWaveForceG`: exact and printed lower-order right-hand sides for the wave
  equation of the magnetic field $B$ (with repaired signs in `(1.30)`).
- `flattened_logDensity_wave`: interior second-order wave equation `(1.29)` for the log-density $h$.
- `flattened_mag_wave`: interior second-order wave equation `(1.30)` for the magnetic field $B$.
- `flattened_normal_grad_jump`: normal-derivative jump `(1.32)` across $\Gamma$.
- `flattened_wave_jump_system`: coupled second-order wave-jump system `(1.33)` on $\Omega^\pm$
  and $\Gamma$.

## Source correspondence

All references are to `main.tex` (`arXiv:2504.18303v1`):
- Equations `(1.28)`–`(1.29)`: `waveForceF`, `printedWaveForceF`, `waveForceF_eq_expanded`,
  `flattened_logDensity_wave`.
- Equation `(1.30)`: `waveForceG`, `printedWaveForceG`, `flattened_mag_wave`.
- Equation `(1.31)`: total pressure continuity across $\Gamma$ (via `SatisfiesFlattenedKHBoundary`).
- Equations `(1.32)`–`(1.33)`: `flattened_normal_grad_jump`, `flattened_wave_jump_system`.

## Formalization Notes

- In Subsection 1.3 (`(1.29)`), expanding $\nabla^\psi \cdot (e^{-h}(\breve{B}\cdot \nabla) B)$
  for $\nabla^\psi \cdot B = 0$ yields both $\sum_j \nabla^\psi(e^{-h}\breve{B}_j)\cdot\partial_j B$
  and the Jacobian commutator $-\sum_{k,i} (e^{-h}\breve{B}\cdot\nabla A_{ki})\partial_k B_i$; the
  printed formula for $\mathcal{F}$ omits the commutator term.
- In Subsection 1.3 (`(1.30)`), the printed formula for $\mathcal{G}$ reverses the signs on
  $(\partial_t + \breve{v}\cdot\nabla)B(\nabla^\psi\cdot v)$,
  $(\breve{B}\cdot\nabla c^2)\nabla^\psi h$, $(\breve{B}\cdot\nabla e^{-h})(\breve{B}\cdot\nabla)B$,
  and $(\breve{B}\cdot\nabla e^{-h})\nabla^\psi(|B|^2/2)$ (and prints $\tilde{v}$, $\tilde{B}$, $u$
  for $\breve{v}$, $\breve{B}$, $v$).
- Smooth, strictly positive-density compressible MHD counterexamples witnessing both discrepancies
  are proved in `Papers/arxiv_2504_18303/WaveJumpCounterexamples.lean`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2504_18303

open Filter Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma vec3_eq_sum' (x : E3) :
    x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 +
      x 2 • EuclideanSpace.single 2 1 := by ext i; fin_cases i <;> simp

private lemma inner_eq_coord_sum' (u v : E3) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

private lemma hasDerivAt_line {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} {p v : E}
    (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun s : ℝ ↦ F (p + s • v)) (fderiv ℝ F p v) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hF0 : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • v) := by simpa using hF.hasFDerivAt
  exact hF0.comp_hasDerivAt 0 hline

private lemma hasDerivAt_time_of_uncurry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : ℝ → E → F} {t : ℝ} {x : E}
    (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (t, x)) :
    HasDerivAt (fun s ↦ Φ s x) (fderiv ℝ (Function.uncurry Φ) (t, x) (1, 0)) t := by
  have hp : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact HasFDerivAt.comp_hasDerivAt t hΦ.hasFDerivAt hp

private lemma hasFDerivAt_space_of_uncurry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : ℝ → E → F} {t : ℝ} {x : E}
    (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (t, x)) :
    HasFDerivAt (Φ t)
      ((fderiv ℝ (Function.uncurry Φ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
  hΦ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

private lemma sndFDeriv_directional_comm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} (hF : ContDiff ℝ 2 F) (p v w : E) :
    deriv (fun s : ℝ ↦ fderiv ℝ F (p + s • v) w) 0 =
      deriv (fun s : ℝ ↦ fderiv ℝ F (p + s • w) v) 0 := by
  have hF' : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p
  have hd : ∀ a b : E, HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (p + s • a) b)
      (fderiv ℝ (fderiv ℝ F) p a b) 0 := fun a b ↦ by
    have hev : HasFDerivAt (fun q : E ↦ fderiv ℝ F q b)
        ((ContinuousLinearMap.apply ℝ G b).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
      (ContinuousLinearMap.apply ℝ G b).hasFDerivAt.comp p hF'.hasFDerivAt
    simpa [hev.fderiv] using hasDerivAt_line (v := a) hev.differentiableAt
  rw [(hd v w).deriv, (hd w v).deriv, (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w]

private lemma contDiff_partialDeriv_space {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : ℝ → E3 → G} (k : Fin 3) {m : ℕ} (hΦ : ContDiff ℝ (m + 1) (Function.uncurry Φ)) :
    ContDiff ℝ m (Function.uncurry fun s y ↦ partialDeriv k (Φ s) y) := by
  have heq : (Function.uncurry fun s y ↦ partialDeriv k (Φ s) y) =
      fun p ↦ fderiv ℝ (Function.uncurry Φ) p ((0 : ℝ), EuclideanSpace.single k 1) := by
    ext ⟨s, y⟩; change partialDeriv k (Φ s) y = _
    have hsp := hasFDerivAt_space_of_uncurry ((hΦ.differentiable (by norm_cast)) (s, y))
    rw [partialDeriv_eq_fderiv hsp.differentiableAt, hsp.fderiv]; rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ G ((0 : ℝ), EuclideanSpace.single k (1 : ℝ))).contDiff.comp
    (hΦ.fderiv_right (by norm_cast))

private lemma contDiff_timeDeriv_space {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : ℝ → E3 → G} {m : ℕ} (hΦ : ContDiff ℝ (m + 1) (Function.uncurry Φ)) :
    ContDiff ℝ m (Function.uncurry fun s y ↦ deriv (fun r ↦ Φ r y) s) := by
  have heq : (Function.uncurry fun s y ↦ deriv (fun r ↦ Φ r y) s) =
      fun p ↦ fderiv ℝ (Function.uncurry Φ) p ((1 : ℝ), (0 : E3)) := by
    ext ⟨s, y⟩; change deriv (fun r ↦ Φ r y) s = _
    exact (hasDerivAt_time_of_uncurry ((hΦ.differentiable (by norm_cast)) (s, y))).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ G ((1 : ℝ), (0 : E3))).contDiff.comp
    (hΦ.fderiv_right (by norm_cast))

private lemma contDiffAt_invJacobianMatrix_entry {ψ : ℝ → E3 → ℝ} {t : ℝ} {x : E3}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hJ : flatteningJacobian ψ t x ≠ 0) (k i : Fin 3) :
    ContDiffAt ℝ 1 (Function.uncurry fun s y ↦ invJacobianMatrix ψ s y k i) (t, x) := by
  have hp0 : ContDiff ℝ 1 (Function.uncurry fun s y ↦ partialDeriv 0 (ψ s) y) :=
    contDiff_partialDeriv_space 0 hψ
  have hp1 : ContDiff ℝ 1 (Function.uncurry fun s y ↦ partialDeriv 1 (ψ s) y) :=
    contDiff_partialDeriv_space 1 hψ
  have hJc : ContDiff ℝ 1 (Function.uncurry fun s y ↦ flatteningJacobian ψ s y) := by
    have heq : (Function.uncurry fun s y ↦ flatteningJacobian ψ s y) =
        fun p ↦ 1 + partialDeriv 2 (ψ p.1) p.2 := by
      ext ⟨s, y⟩; change 1 + partialDeriv3 (ψ s) y = _; rw [partialDeriv3_def]
    rw [heq]; exact contDiff_const.add (contDiff_partialDeriv_space 2 hψ)
  fin_cases k <;> fin_cases i <;> simp only [invJacobianMatrix_def, Matrix.of_apply]
  any_goals exact contDiffAt_const
  · exact (hp0.neg.contDiffAt).div hJc.contDiffAt hJ
  · exact (hp1.neg.contDiffAt).div hJc.contDiffAt hJ
  · exact contDiffAt_const.div hJc.contDiffAt hJ

private lemma contDiffAt_modifiedMag {ψ : ℝ → E3 → ℝ} {B : ℝ → E3 → E3} {t : ℝ} {x : E3}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hB : ContDiff ℝ 1 (Function.uncurry B))
    (hJ : flatteningJacobian ψ t x ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry fun s y ↦ modifiedMag ψ s (B s) y) (t, x) := by
  refine contDiffAt_piLp' 2 fun i ↦ ?_
  have heq : (fun p : ℝ × E3 ↦ (modifiedMag ψ p.1 (B p.1) p.2) i) =
      fun p ↦ ∑ k : Fin 3, invJacobianMatrix ψ p.1 p.2 i k * B p.1 p.2 k := by
    ext ⟨s, y⟩; simp [modifiedMag_def, Matrix.mulVec, dotProduct]
  change ContDiffAt ℝ 1 (fun p : ℝ × E3 ↦ (modifiedMag ψ p.1 (B p.1) p.2) i) (t, x)
  rw [heq]
  exact ContDiffAt.sum fun k _ ↦ (contDiffAt_invJacobianMatrix_entry hψ hJ i k).mul
    ((contDiff_piLp_apply 2 (i := k)).comp hB).contDiffAt

private lemma contDiffAt_modifiedVel {ψ : ℝ → E3 → ℝ} {v : ℝ → E3 → E3} {t : ℝ} {x : E3}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hJ : flatteningJacobian ψ t x ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry fun s y ↦ modifiedVel ψ s (v s) y) (t, x) := by
  have hmod := contDiffAt_modifiedMag hψ hv hJ
  have hdtψ : ContDiff ℝ 1 (Function.uncurry fun s y ↦ deriv (fun r ↦ ψ r y) s) :=
    contDiff_timeDeriv_space hψ
  have hJc : ContDiff ℝ 1 (Function.uncurry fun s y ↦ flatteningJacobian ψ s y) := by
    have heq : (Function.uncurry fun s y ↦ flatteningJacobian ψ s y) =
        fun p ↦ 1 + partialDeriv 2 (ψ p.1) p.2 := by
      ext ⟨s, y⟩; change 1 + partialDeriv3 (ψ s) y = _; rw [partialDeriv3_def]
    rw [heq]; exact contDiff_const.add (contDiff_partialDeriv_space 2 hψ)
  have hvec : ContDiffAt ℝ 1 (Function.uncurry fun s y ↦
      vec3 0 0 (deriv (fun r ↦ ψ r y) s / flatteningJacobian ψ s y)) (t, x) := by
    refine contDiffAt_piLp' 2 fun i ↦ ?_; fin_cases i
    · simpa [Function.uncurry, vec3_def] using contDiffAt_const
    · simpa [Function.uncurry, vec3_def] using contDiffAt_const
    · change ContDiffAt ℝ 1 (fun p : ℝ × E3 ↦
        (vec3 0 0 (deriv (fun r ↦ ψ r p.2) p.1 / flatteningJacobian ψ p.1 p.2)) 2) (t, x)
      have heq3 : (fun p : ℝ × E3 ↦
          (vec3 0 0 (deriv (fun r ↦ ψ r p.2) p.1 / flatteningJacobian ψ p.1 p.2)) 2) =
          fun p ↦ deriv (fun r ↦ ψ r p.2) p.1 / flatteningJacobian ψ p.1 p.2 := by
        ext p; simp [vec3_two]
      rw [heq3]
      exact hdtψ.contDiffAt.div hJc.contDiffAt (by simpa [Function.uncurry] using hJ)
  have heq : (Function.uncurry fun s y ↦ modifiedVel ψ s (v s) y) =
      (Function.uncurry fun s y ↦ modifiedMag ψ s (v s) y) -
        (Function.uncurry fun s y ↦
          vec3 0 0 (deriv (fun r ↦ ψ r y) s / flatteningJacobian ψ s y)) := by
    ext ⟨s, y⟩ i; rfl
  rw [heq]; exact hmod.sub hvec

private lemma contDiffAt_flattenedGrad {ψ : ℝ → E3 → ℝ} {φ : ℝ → E3 → ℝ} {t : ℝ} {x : E3}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hJ : flatteningJacobian ψ t x ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry fun s y ↦ flattenedGrad ψ s (φ s) y) (t, x) := by
  refine contDiffAt_piLp' 2 fun i ↦ ?_
  have heq : (fun p : ℝ × E3 ↦ flattenedGrad ψ p.1 (φ p.1) p.2 i) =
      fun p ↦ ∑ k : Fin 3, invJacobianMatrix ψ p.1 p.2 k i * partialDeriv k (φ p.1) p.2 := by
    ext ⟨s, y⟩; rw [flattenedGrad_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsp := hasFDerivAt_space_of_uncurry (hφ.differentiable (by norm_num) (s, y))
    rw [spatialGrad_apply, ← partialDeriv_eq_fderiv hsp.differentiableAt]
  change ContDiffAt ℝ 1 (fun p : ℝ × E3 ↦ flattenedGrad ψ p.1 (φ p.1) p.2 i) (t, x)
  rw [heq]
  exact ContDiffAt.sum fun k _ ↦ (contDiffAt_invJacobianMatrix_entry hψ hJ k i).mul
    (contDiff_partialDeriv_space k hφ).contDiffAt

private lemma contDiffAt_flattenedConvective {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : ℝ → E3 → ℝ} {v : ℝ → E3 → E3} {Φ : ℝ → E3 → G} {t : ℝ} {x : E3}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (hJ : flatteningJacobian ψ t x ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry fun s y ↦ flattenedConvectiveOp ψ v Φ s y) (t, x) := by
  have hdt := (contDiff_timeDeriv_space hΦ).contDiffAt (x := (t, x))
  have hvBrev := contDiffAt_modifiedVel hψ hv hJ
  have hdir : ContDiffAt ℝ 1
      (fun p : ℝ × E3 ↦ directionalDeriv (modifiedVel ψ p.1 (v p.1) p.2) (Φ p.1) p.2) (t, x) := by
    have heq : (fun p : ℝ × E3 ↦
        directionalDeriv (modifiedVel ψ p.1 (v p.1) p.2) (Φ p.1) p.2) =
        fun p ↦ fderiv ℝ (Function.uncurry Φ) p ((0 : ℝ), modifiedVel ψ p.1 (v p.1) p.2) := by
      ext ⟨s, y⟩; rw [directionalDeriv_def,
        (hasFDerivAt_space_of_uncurry (hΦ.differentiable (by norm_num) (s, y))).fderiv]; rfl
    rw [heq]
    exact ((hΦ.fderiv_right (by norm_num)).contDiffAt).clm_apply
      (contDiffAt_const.prodMk hvBrev)
  have heq : (Function.uncurry fun s y ↦ flattenedConvectiveOp ψ v Φ s y) =
      (Function.uncurry fun s y ↦ deriv (fun r ↦ Φ r y) s) +
        fun p : ℝ × E3 ↦ directionalDeriv (modifiedVel ψ p.1 (v p.1) p.2) (Φ p.1) p.2 := by
    ext ⟨s, y⟩; rfl
  rw [heq]; exact hdt.add hdir

private lemma contDiffAt_directionalDeriv_modifiedMag {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {ψ : ℝ → E3 → ℝ} {B : ℝ → E3 → E3} {Φ : ℝ → E3 → G} {t : ℝ} {x : E3}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hB : ContDiff ℝ 1 (Function.uncurry B))
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (hJ : flatteningJacobian ψ t x ≠ 0) :
    ContDiffAt ℝ 1
      (Function.uncurry fun s y ↦ directionalDeriv (modifiedMag ψ s (B s) y) (Φ s) y) (t, x) := by
  have hmodB := contDiffAt_modifiedMag hψ hB hJ
  have heq : (Function.uncurry fun s y ↦ directionalDeriv (modifiedMag ψ s (B s) y) (Φ s) y) =
      fun p ↦ fderiv ℝ (Function.uncurry Φ) p ((0 : ℝ), modifiedMag ψ p.1 (B p.1) p.2) := by
    ext ⟨s, y⟩; change directionalDeriv (modifiedMag ψ s (B s) y) (Φ s) y = _
    rw [directionalDeriv_def,
      (hasFDerivAt_space_of_uncurry (hΦ.differentiable (by norm_num) (s, y))).fderiv]; rfl
  rw [heq]
  exact ((hΦ.fderiv_right (by norm_num)).contDiffAt).clm_apply (contDiffAt_const.prodMk hmodB)

private lemma contDiffAt_flattenedDiv_space {ψ : ℝ → E3 → ℝ} {W : ℝ → E3 → E3} {t : ℝ} {x : E3}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hW : ContDiff ℝ 2 (Function.uncurry W))
    (hJ : flatteningJacobian ψ t x ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry fun s y ↦ flattenedDiv ψ s (W s) y) (t, x) := by
  have heq : (Function.uncurry fun s y ↦ flattenedDiv ψ s (W s) y) =
      fun p ↦ ∑ k : Fin 3, ∑ i : Fin 3,
        invJacobianMatrix ψ p.1 p.2 k i * partialDeriv k (fun y ↦ W p.1 y i) p.2 := by
    ext ⟨s, y⟩; change flattenedDiv ψ s (W s) y = _
    exact flattenedDiv_eq_sum_invJacobianMatrix
      (hasFDerivAt_space_of_uncurry (hW.differentiable (by norm_num) (s, y))).differentiableAt
  rw [heq]
  refine ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun i _ ↦ ?_
  refine (contDiffAt_invJacobianMatrix_entry hψ hJ k i).mul ?_
  have hWi : ContDiff ℝ 2 (Function.uncurry fun s y ↦ W s y i) :=
    (contDiff_piLp_apply 2 (i := i)).comp hW
  exact (contDiff_partialDeriv_space k hWi).contDiffAt

private lemma contDiff_Bsq_half {B : ℝ → E3 → E3} {m : ℕ}
    (hB : ContDiff ℝ m (Function.uncurry B)) :
    ContDiff ℝ m (Function.uncurry fun s y ↦ ‖B s y‖ ^ 2 / 2) := by
  have heq : (Function.uncurry fun s y ↦ ‖B s y‖ ^ 2 / 2) =
      fun p ↦ (2 : ℝ)⁻¹ * ⟪Function.uncurry B p, Function.uncurry B p⟫_ℝ := by
    ext ⟨s, y⟩; change ‖B s y‖ ^ 2 / 2 = (2 : ℝ)⁻¹ * ⟪B s y, B s y⟫_ℝ
    rw [real_inner_self_eq_norm_sq]; ring
  rw [heq]; exact contDiff_const.mul (hB.inner ℝ hB)

private lemma flattenedDiv_smul_fun {ψ : ℝ → E3 → ℝ} {t : ℝ} {φ : E3 → ℝ} {W : E3 → E3} {x : E3}
    (hφ : DifferentiableAt ℝ φ x) (hW : DifferentiableAt ℝ W x) :
    flattenedDiv ψ t (fun y ↦ φ y • W y) x =
      ∑ i : Fin 3, flattenedGrad ψ t φ x i * W x i + φ x * flattenedDiv ψ t W x := by
  have hd : ∀ i : Fin 3,
      flattenedGrad ψ t (fun y ↦ φ y * W y i) x i =
        flattenedGrad ψ t φ x i * W x i + φ x * flattenedGrad ψ t (fun y ↦ W y i) x i :=
    fun i ↦ by
      have hWi : HasFDerivAt (fun y ↦ W y i) ((EuclideanSpace.proj i).comp (fderiv ℝ W x)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hW.hasFDerivAt
      simp only [flattenedGrad_apply, spatialGrad_apply]
      have hprod := (hφ.hasFDerivAt.mul hWi).fderiv
      have hsum : ∀ k : Fin 3,
          fderiv ℝ (fun y ↦ φ y * W y i) x (EuclideanSpace.single k 1) =
            fderiv ℝ φ x (EuclideanSpace.single k 1) * W x i +
            φ x * fderiv ℝ (fun y ↦ W y i) x (EuclideanSpace.single k 1) := fun k ↦ by
        have hk := DFunLike.congr_fun hprod (EuclideanSpace.single k 1)
        change fderiv ℝ (fun y ↦ φ y * W y i) x (EuclideanSpace.single k 1) =
          (φ x • ((EuclideanSpace.proj i).comp (fderiv ℝ W x)) +
            W x i • fderiv ℝ φ x) (EuclideanSpace.single k 1) at hk
        rw [hk]
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
        rw [hWi.fderiv]; simp [EuclideanSpace.proj]; ring
      simp_rw [hsum, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  rw [flattenedDiv_def]
  simp only [PiLp.smul_apply, smul_eq_mul, hd, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl

private lemma flattenedDiv_smul_grad {ψ : ℝ → E3 → ℝ} {t : ℝ} {α φ : E3 → ℝ} {x : E3}
    (hα : DifferentiableAt ℝ α x) (hφ : DifferentiableAt ℝ (flattenedGrad ψ t φ) x) :
    flattenedDiv ψ t (fun y ↦ α y • flattenedGrad ψ t φ y) x =
      ⟪flattenedGrad ψ t α x, flattenedGrad ψ t φ x⟫_ℝ + α x * flattenedLaplacian ψ t φ x := by
  rw [flattenedDiv_smul_fun hα hφ, flattenedLaplacian_def, inner_eq_coord_sum', Fin.sum_univ_three]

private lemma partialDeriv_space_differentiableAt {V : E3 → E3} {x : E3} (hV : ContDiffAt ℝ 2 V x)
    (j : Fin 3) : DifferentiableAt ℝ (partialDeriv j V) x := by
  have heq : partialDeriv j V =ᶠ[𝓝 x] fun y ↦ fderiv ℝ V y (EuclideanSpace.single j 1) := by
    have hloc : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ V y :=
      (hV.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    filter_upwards [hloc] with y hy using partialDeriv_eq_fderiv hy
  exact (((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j (1 : ℝ))).differentiableAt.comp
    x ((hV.fderiv_right (by norm_num)).differentiableAt one_ne_zero))).congr_of_eventuallyEq heq

private lemma partialDeriv_comm_at {F : E3 → ℝ} {x : E3} (hF : ContDiffAt ℝ 2 F x)
    (k j : Fin 3) :
    partialDeriv k (partialDeriv j F) x = partialDeriv j (partialDeriv k F) x := by
  have hloc : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y :=
    (hF.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hF' : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hd : ∀ a b : Fin 3,
      partialDeriv a (partialDeriv b F) x =
        fderiv ℝ (fderiv ℝ F) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) :=
    fun a b ↦ by
      have hev : HasFDerivAt (fun q : E3 ↦ fderiv ℝ F q (EuclideanSpace.single b 1))
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).comp
            (fderiv ℝ (fderiv ℝ F) x)) x :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt.comp
          x hF'.hasFDerivAt
      have hcont : ContinuousAt (fun s : ℝ ↦ x + s • EuclideanSpace.single a (1 : ℝ)) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hcont' : 𝓝 (x + (0 : ℝ) • EuclideanSpace.single a 1) = 𝓝 x := by simp
      have hloc0 : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ F (x + s • EuclideanSpace.single a 1) :=
        hcont.tendsto.eventually (by rwa [hcont'])
      have heqb : (fun s : ℝ ↦ partialDeriv b F (x + s • EuclideanSpace.single a 1)) =ᶠ[𝓝 0]
          fun s : ℝ ↦ fderiv ℝ F (x + s • EuclideanSpace.single a 1) (EuclideanSpace.single b 1) :=
        hloc0.mono fun s hs ↦ partialDeriv_eq_fderiv hs
      rw [partialDeriv_def, heqb.deriv_eq]
      have hline : HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (x + s • EuclideanSpace.single a 1)
          (EuclideanSpace.single b 1))
          (fderiv ℝ (fderiv ℝ F) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) 0 := by
        simpa [hev.fderiv] using
          hasDerivAt_line (v := EuclideanSpace.single a 1) hev.differentiableAt
      exact hline.deriv
  rw [hd k j, hd j k, (hF.isSymmSndFDerivAt (by simp)).eq]

private lemma partialDeriv_coord3_comm {V : E3 → E3} {x : E3} (hV : ContDiffAt ℝ 2 V x)
    (k j i : Fin 3) :
    partialDeriv k (fun y ↦ partialDeriv j V y i) x =
      partialDeriv j (fun y ↦ partialDeriv k V y) x i := by
  have hVi : ContDiffAt ℝ 2 (fun y ↦ V y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hV
  have hloc : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ V y :=
    (hV.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hpar_ev : ∀ a : Fin 3, (fun y ↦ partialDeriv a V y i) =ᶠ[𝓝 x]
      partialDeriv a (fun y ↦ V y i) := fun a ↦ by
    filter_upwards [hloc] with y hy
    have hcomp : HasFDerivAt (fun z ↦ V z i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ V y)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y hy.hasFDerivAt
    have h1 : partialDeriv a V y i =
        (EuclideanSpace.proj (𝕜 := ℝ) i ∘SL fderiv ℝ V y) (EuclideanSpace.single a 1) := by
      rw [partialDeriv_eq_fderiv hy]; rfl
    have h2 : partialDeriv a (fun z ↦ V z i) y =
        (EuclideanSpace.proj (𝕜 := ℝ) i ∘SL fderiv ℝ V y) (EuclideanSpace.single a 1) := by
      rw [partialDeriv_eq_fderiv hcomp.differentiableAt, hcomp.fderiv]
    exact h1.trans h2.symm
  have hpartV : DifferentiableAt ℝ (partialDeriv k V) x :=
    partialDeriv_space_differentiableAt hV k
  have hL : partialDeriv k (fun y ↦ partialDeriv j V y i) x =
      partialDeriv k (partialDeriv j (fun y ↦ V y i)) x := by
    have hcont : ContinuousAt (fun s : ℝ ↦ x + s • EuclideanSpace.single k (1 : ℝ)) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hcont' : 𝓝 (x + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) = 𝓝 x := by simp
    have hev : (fun s : ℝ ↦ partialDeriv j V (x + s • EuclideanSpace.single k (1 : ℝ)) i) =ᶠ[𝓝 0]
        fun s : ℝ ↦ partialDeriv j (fun y ↦ V y i) (x + s • EuclideanSpace.single k (1 : ℝ)) := by
      have hev0 := hpar_ev j
      rw [← hcont'] at hev0
      exact hcont.tendsto.eventually hev0
    rw [partialDeriv_def, partialDeriv_def, hev.deriv_eq]
  have hR : partialDeriv j (fun y ↦ partialDeriv k V y) x i =
      partialDeriv j (partialDeriv k (fun y ↦ V y i)) x := by
    have hcomp : HasFDerivAt (fun z ↦ partialDeriv k V z i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (partialDeriv k V) x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hpartV.hasFDerivAt
    have h1 : partialDeriv j (fun y ↦ partialDeriv k V y) x i =
        (EuclideanSpace.proj (𝕜 := ℝ) i ∘SL fderiv ℝ (partialDeriv k V) x)
          (EuclideanSpace.single j 1) := by
      rw [partialDeriv_eq_fderiv hpartV]; rfl
    have h2 : partialDeriv j (fun y ↦ partialDeriv k V y i) x =
        (EuclideanSpace.proj (𝕜 := ℝ) i ∘SL fderiv ℝ (partialDeriv k V) x)
          (EuclideanSpace.single j 1) := by
      rw [partialDeriv_eq_fderiv hcomp.differentiableAt, hcomp.fderiv]
    rw [h1, ← h2]
    have hcont : ContinuousAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j (1 : ℝ)) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hcont' : 𝓝 (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) = 𝓝 x := by simp
    have hev : (fun s : ℝ ↦ partialDeriv k V (x + s • EuclideanSpace.single j (1 : ℝ)) i) =ᶠ[𝓝 0]
        fun s : ℝ ↦ partialDeriv k (fun y ↦ V y i) (x + s • EuclideanSpace.single j (1 : ℝ)) := by
      have hev0 := hpar_ev k
      rw [← hcont'] at hev0
      exact hcont.tendsto.eventually hev0
    rw [partialDeriv_def]; dsimp only
    rw [partialDeriv_def, hev.deriv_eq]
  rw [hL, hR, partialDeriv_comm_at hVi k j]

private lemma flattenedDiv_directionalDeriv_eq {ψ : ℝ → E3 → ℝ} {t : ℝ} {W V : E3 → E3} {x : E3}
    (hW : DifferentiableAt ℝ W x) (hV : ContDiffAt ℝ 2 V x) :
    flattenedDiv ψ t (fun y ↦ directionalDeriv (W y) V y) x =
      ∑ i : Fin 3, ⟪flattenedGrad ψ t (fun y ↦ W y i) x, partialDeriv i V x⟫_ℝ +
      ∑ k : Fin 3, ∑ i : Fin 3, invJacobianMatrix ψ t x k i *
        directionalDeriv (W x) (fun y ↦ partialDeriv k V y) x i := by
  have hloc : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ V y :=
    (hV.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have heq : (fun y ↦ directionalDeriv (W y) V y) =ᶠ[𝓝 x]
      fun y ↦ ∑ j : Fin 3, W y j • partialDeriv j V y := by
    filter_upwards [hloc] with y hy
    rw [directionalDeriv_def]
    conv_lhs => rw [vec3_eq_sum' (W y)]
    simp only [map_add, map_smul, ← partialDeriv_eq_fderiv hy, Fin.sum_univ_three]
  have hpartV : ∀ j : Fin 3, DifferentiableAt ℝ (partialDeriv j V) x :=
    fun j ↦ partialDeriv_space_differentiableAt hV j
  rw [flattenedDiv_def]
  have hcoord : ∀ i : Fin 3,
      flattenedGrad ψ t (fun y ↦ directionalDeriv (W y) V y i) x i =
        ∑ j : Fin 3, flattenedGrad ψ t (fun y ↦ W y j * partialDeriv j V y i) x i := fun i ↦ by
    have hevi : (fun y ↦ directionalDeriv (W y) V y i) =ᶠ[𝓝 x]
        fun y ↦ ∑ j : Fin 3, W y j * partialDeriv j V y i := heq.mono fun y hy ↦ by
      have hyi : (directionalDeriv (W y) V y) i =
          (∑ j : Fin 3, W y j • partialDeriv j V y) i := congr_arg (fun v : E3 ↦ v i) hy
      change (directionalDeriv (W y) V y) i = ∑ j : Fin 3, W y j * partialDeriv j V y i
      rw [hyi]; simp [Finset.sum_apply, smul_eq_mul]
    simp only [flattenedGrad_apply, spatialGrad_apply, hevi.fderiv_eq]
    have hfsum : fderiv ℝ (fun y ↦ ∑ j : Fin 3, W y j * partialDeriv j V y i) x =
        ∑ j : Fin 3, fderiv ℝ (fun y ↦ W y j * partialDeriv j V y i) x :=
      fderiv_fun_sum fun j _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hW).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x (hpartV j))
    simp_rw [hfsum, sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [hcoord]; rw [Finset.sum_comm]
  have hsplit : ∀ j : Fin 3,
      (∑ i : Fin 3, flattenedGrad ψ t (fun y ↦ W y j * partialDeriv j V y i) x i) =
        ⟪flattenedGrad ψ t (fun y ↦ W y j) x, partialDeriv j V x⟫_ℝ +
        W x j * flattenedDiv ψ t (partialDeriv j V) x := fun j ↦ by
    have hsm : (∑ i : Fin 3, flattenedGrad ψ t (fun y ↦ W y j * partialDeriv j V y i) x i) =
        flattenedDiv ψ t (fun y ↦ W y j • partialDeriv j V y) x := rfl
    have hWj : DifferentiableAt ℝ (fun y ↦ W y j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hW
    rw [hsm]
    have hdiv := flattenedDiv_smul_fun (ψ := ψ) (t := t) hWj (hpartV j)
    rw [hdiv, inner_eq_coord_sum', Fin.sum_univ_three]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  simp_rw [flattenedDiv_eq_sum_invJacobianMatrix (hpartV _), Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdir : directionalDeriv (W x) (fun y ↦ partialDeriv k V y) x i =
      ∑ j : Fin 3, W x j * partialDeriv j (fun y ↦ partialDeriv k V y) x i := by
    rw [directionalDeriv_def]
    conv_lhs => rw [vec3_eq_sum' (W x)]
    simp only [map_add, map_smul, ← partialDeriv_eq_fderiv (hpartV k), PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  rw [hdir, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc := partialDeriv_coord3_comm hV k j i
  change W x j * (invJacobianMatrix ψ t x k i * partialDeriv k (fun y ↦ partialDeriv j V y i) x) =
    invJacobianMatrix ψ t x k i * (W x j * partialDeriv j (fun y ↦ partialDeriv k V y) x i)
  rw [hc]; ring

private lemma flattenedDiv_time_comm {ψ : ℝ → E3 → ℝ} {W : ℝ → E3 → E3} {t : ℝ} {x : E3}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hW : ContDiff ℝ 2 (Function.uncurry W))
    (hJ : flatteningJacobian ψ t x ≠ 0) :
    deriv (fun s ↦ flattenedDiv ψ s (W s) x) t -
        flattenedDiv ψ t (fun y ↦ deriv (fun s ↦ W s y) t) x =
      ∑ k : Fin 3, ∑ i : Fin 3,
        deriv (fun s ↦ invJacobianMatrix ψ s x k i) t * partialDeriv k (fun y ↦ W t y i) x := by
  have heq : (fun s ↦ flattenedDiv ψ s (W s) x) =
      fun s ↦ ∑ k : Fin 3, ∑ i : Fin 3,
        invJacobianMatrix ψ s x k i * partialDeriv k (fun y ↦ W s y i) x :=
    funext fun s ↦ flattenedDiv_eq_sum_invJacobianMatrix
      (hasFDerivAt_space_of_uncurry (hW.differentiable (by norm_num) (s, x))).differentiableAt
  have hprod : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x)) t :=
    differentiableAt_id.prodMk (differentiableAt_const x)
  have hA_d : ∀ k i : Fin 3, DifferentiableAt ℝ (fun s ↦ invJacobianMatrix ψ s x k i) t :=
    fun k i ↦ by
      change DifferentiableAt ℝ ((Function.uncurry fun s y ↦ invJacobianMatrix ψ s y k i) ∘
        fun s : ℝ ↦ (s, x)) t
      exact ((contDiffAt_invJacobianMatrix_entry hψ hJ k i).differentiableAt one_ne_zero).comp
        t hprod
  have hWk_d : ∀ k i : Fin 3,
      DifferentiableAt ℝ (fun s ↦ partialDeriv k (fun y ↦ W s y i) x) t := fun k i ↦ by
    have hWi : ContDiff ℝ 2 (Function.uncurry fun s y ↦ W s y i) :=
      (contDiff_piLp_apply 2 (i := i)).comp hW
    change DifferentiableAt ℝ ((Function.uncurry fun s y ↦ partialDeriv k (fun z ↦ W s z i) y) ∘
      fun s : ℝ ↦ (s, x)) t
    exact ((contDiff_partialDeriv_space k hWi).differentiable one_ne_zero (t, x)).comp t hprod
  have hdt_comm : ∀ k i : Fin 3,
      deriv (fun s ↦ partialDeriv k (fun y ↦ W s y i) x) t =
        partialDeriv k (fun y ↦ deriv (fun s ↦ W s y) t i) x := fun k i ↦ by
    let G := Function.uncurry fun s y ↦ W s y i
    have hG : ContDiff ℝ 2 G := (contDiff_piLp_apply 2 (i := i)).comp hW
    have hGd := hG.differentiable (by norm_num)
    have hG' : DifferentiableAt ℝ (fderiv ℝ G) (t, x) :=
      (hG.fderiv_right (by norm_num)).differentiable one_ne_zero (t, x)
    have h1 : deriv (fun s ↦ partialDeriv k (fun y ↦ W s y i) x) t =
        deriv (fun s : ℝ ↦ fderiv ℝ G ((t, x) + s • ((1 : ℝ), (0 : E3)))
          (0, EuclideanSpace.single k 1)) 0 := by
      have hshift : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add t
      have hr : ∀ r : ℝ, partialDeriv k (fun y ↦ W r y i) x =
          fderiv ℝ G (r, x) (0, EuclideanSpace.single k 1) := fun r ↦ by
        have hsp := hasFDerivAt_space_of_uncurry (hGd (r, x))
        rw [partialDeriv_eq_fderiv hsp.differentiableAt, hsp.fderiv]; rfl
      have hdiff : DifferentiableAt ℝ
          (fun r ↦ fderiv ℝ G (r, x) (0, EuclideanSpace.single k 1)) t := by
        change DifferentiableAt ℝ (((ContinuousLinearMap.apply ℝ ℝ
          ((0 : ℝ), EuclideanSpace.single k (1 : ℝ))) ∘ fderiv ℝ G) ∘ fun s : ℝ ↦ (s, x)) t
        exact ((ContinuousLinearMap.apply ℝ ℝ
          ((0 : ℝ), EuclideanSpace.single k (1 : ℝ))).differentiableAt.comp (t, x) hG').comp
          t hprod
      have hd0 : HasDerivAt (fun r ↦ fderiv ℝ G (r, x) (0, EuclideanSpace.single k 1))
          (deriv (fun r ↦ fderiv ℝ G (r, x) (0, EuclideanSpace.single k 1)) t) (t + 0) := by
        simpa using hdiff.hasDerivAt
      have hc := HasDerivAt.comp 0 hd0 hshift
      simp_rw [hr]
      have hfun : ((fun r ↦ fderiv ℝ G (r, x) (0, EuclideanSpace.single k 1)) ∘ fun s ↦ t + s) =
          fun s : ℝ ↦ fderiv ℝ G ((t, x) + s • ((1 : ℝ), (0 : E3)))
            (0, EuclideanSpace.single k 1) := by ext s; simp
      rw [← hfun, hc.deriv, mul_one]
    have h2 : partialDeriv k (fun y ↦ deriv (fun s ↦ W s y) t i) x =
        deriv (fun s : ℝ ↦ fderiv ℝ G ((t, x) + s • ((0 : ℝ), EuclideanSpace.single k (1 : ℝ)))
          (1, 0)) 0 := by
      rw [partialDeriv_def]; congr 1; ext s
      have hWdt : HasDerivAt (fun r ↦ W r (x + s • EuclideanSpace.single k 1))
          (deriv (fun r ↦ W r (x + s • EuclideanSpace.single k 1)) t) t :=
        (hasDerivAt_time_of_uncurry (hW.differentiable (by norm_num) _)).differentiableAt.hasDerivAt
      have hGt : HasDerivAt (fun r ↦ W r (x + s • EuclideanSpace.single k 1) i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i)
            (deriv (fun r ↦ W r (x + s • EuclideanSpace.single k 1)) t)) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hWdt
      change ((deriv (fun r ↦ W r (x + s • EuclideanSpace.single k 1)) t).ofLp i) = _
      have hev_i : ((EuclideanSpace.proj (𝕜 := ℝ) i)
            (deriv (fun r ↦ W r (x + s • EuclideanSpace.single k 1)) t)) =
          (deriv (fun r ↦ W r (x + s • EuclideanSpace.single k 1)) t) i := rfl
      rw [← hev_i, ← hGt.deriv]; simpa using (hasDerivAt_time_of_uncurry (hGd _)).deriv
    rw [h1, h2]; exact sndFDeriv_directional_comm hG (t, x) (1, 0) (0, EuclideanSpace.single k 1)
  have hdt_W : DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ W s y) t) x :=
    ((contDiff_timeDeriv_space hW).differentiable one_ne_zero (t, x)).comp x
      (hasFDerivAt_prodMk_right t x).differentiableAt
  rw [heq, flattenedDiv_eq_sum_invJacobianMatrix hdt_W]
  have hsum_d : deriv (fun s ↦ ∑ k : Fin 3, ∑ i : Fin 3,
      invJacobianMatrix ψ s x k i * partialDeriv k (fun y ↦ W s y i) x) t =
      ∑ k : Fin 3, ∑ i : Fin 3,
        (deriv (fun s ↦ invJacobianMatrix ψ s x k i) t * partialDeriv k (fun y ↦ W t y i) x +
         invJacobianMatrix ψ t x k i *
           deriv (fun s ↦ partialDeriv k (fun y ↦ W s y i) x) t) := by
    have h1 : HasDerivAt (fun s ↦ ∑ k : Fin 3, ∑ i : Fin 3,
        invJacobianMatrix ψ s x k i * partialDeriv k (fun y ↦ W s y i) x)
        (∑ k : Fin 3, ∑ i : Fin 3,
          (deriv (fun s ↦ invJacobianMatrix ψ s x k i) t * partialDeriv k (fun y ↦ W t y i) x +
           invJacobianMatrix ψ t x k i *
             deriv (fun s ↦ partialDeriv k (fun y ↦ W s y i) x) t)) t := by
      have hs1 := HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun k s ↦ ∑ i : Fin 3,
          invJacobianMatrix ψ s x k i * partialDeriv k (fun y ↦ W s y i) x)
        (fun k _ ↦ HasDerivAt.fun_sum (u := Finset.univ)
          (A := fun i s ↦ invJacobianMatrix ψ s x k i * partialDeriv k (fun y ↦ W s y i) x)
          fun i _ ↦ (hA_d k i).hasDerivAt.mul (hWk_d k i).hasDerivAt)
      exact hs1
    exact h1.deriv
  rw [hsum_d]; simp_rw [Finset.sum_add_distrib, hdt_comm]; ring

private lemma flattenedDiv_directionalDeriv_comm {ψ : ℝ → E3 → ℝ} {t : ℝ} {W V : E3 → E3} {x : E3}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hW : DifferentiableAt ℝ W x)
    (hV : ContDiffAt ℝ 2 V x) (hJ : flatteningJacobian ψ t x ≠ 0) :
    directionalDeriv (W x) (fun y ↦ flattenedDiv ψ t V y) x -
      flattenedDiv ψ t (fun y ↦ directionalDeriv (W y) V y) x =
      ∑ k : Fin 3, ∑ i : Fin 3,
        directionalDeriv (W x) (fun y ↦ invJacobianMatrix ψ t y k i) x *
          partialDeriv k (fun y ↦ V y i) x -
      ∑ i : Fin 3, ⟪flattenedGrad ψ t (fun y ↦ W y i) x, partialDeriv i V x⟫_ℝ := by
  have hlocV : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ V y :=
    (hV.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have heq : (fun y ↦ flattenedDiv ψ t V y) =ᶠ[𝓝 x]
      fun y ↦ ∑ k : Fin 3, ∑ i : Fin 3,
        invJacobianMatrix ψ t y k i * partialDeriv k (fun z ↦ V z i) y :=
    hlocV.mono fun y hy ↦ flattenedDiv_eq_sum_invJacobianMatrix hy
  have hA_d : ∀ k i : Fin 3, DifferentiableAt ℝ (fun y ↦ invJacobianMatrix ψ t y k i) x :=
    fun k i ↦ ((contDiffAt_invJacobianMatrix_entry hψ hJ k i).differentiableAt one_ne_zero).comp
      x (hasFDerivAt_prodMk_right t x).differentiableAt
  have hVk_d : ∀ k i : Fin 3, DifferentiableAt ℝ (fun y ↦ partialDeriv k (fun z ↦ V z i) y) x :=
    fun k i ↦ by
      have hVi : ContDiffAt ℝ 2 (fun z ↦ V z i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hV
      have hloc : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ V z i) y :=
        (hVi.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
      have hevq : (fun y ↦ partialDeriv k (fun z ↦ V z i) y) =ᶠ[𝓝 x]
          fun y ↦ fderiv ℝ (fun z ↦ V z i) y (EuclideanSpace.single k 1) :=
        hloc.mono fun y hy ↦ partialDeriv_eq_fderiv hy
      exact (((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single k (1 : ℝ))).differentiableAt.comp
        x ((hVi.fderiv_right (by norm_num)).differentiableAt one_ne_zero))).congr_of_eventuallyEq
          hevq
  have hdir_div : directionalDeriv (W x) (fun y ↦ flattenedDiv ψ t V y) x =
      ∑ k : Fin 3, ∑ i : Fin 3,
        (directionalDeriv (W x) (fun y ↦ invJacobianMatrix ψ t y k i) x *
          partialDeriv k (fun y ↦ V y i) x +
         invJacobianMatrix ψ t x k i *
          directionalDeriv (W x) (fun y ↦ partialDeriv k V y) x i) := by
    rw [directionalDeriv_def, heq.fderiv_eq]
    have hfd : fderiv ℝ (fun y ↦ ∑ k : Fin 3, ∑ i : Fin 3,
        invJacobianMatrix ψ t y k i * partialDeriv k (fun z ↦ V z i) y) x =
        ∑ k : Fin 3, ∑ i : Fin 3,
          (invJacobianMatrix ψ t x k i • fderiv ℝ (fun y ↦ partialDeriv k (fun z ↦ V z i) y) x +
           partialDeriv k (fun z ↦ V z i) x •
            fderiv ℝ (fun y ↦ invJacobianMatrix ψ t y k i) x) := by
      rw [fderiv_fun_sum]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [fderiv_fun_sum]
        · refine Finset.sum_congr rfl fun i _ ↦
            (hA_d k i).hasFDerivAt.mul (hVk_d k i).hasFDerivAt |>.fderiv
        · intro i _; exact (hA_d k i).mul (hVk_d k i)
      · intro k _; exact DifferentiableAt.fun_sum fun i _ ↦ (hA_d k i).mul (hVk_d k i)
    rw [hfd]; simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, directionalDeriv_def]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hpk := partialDeriv_space_differentiableAt hV k
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hpk.hasFDerivAt
    have heqv : (fun y ↦ partialDeriv k (fun z ↦ V z i) y) =ᶠ[𝓝 x]
        fun y ↦ partialDeriv k V y i := by
      filter_upwards [hlocV] with y hy
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y hy.hasFDerivAt
      have h1 : partialDeriv k V y i =
          (EuclideanSpace.proj (𝕜 := ℝ) i ∘SL fderiv ℝ V y) (EuclideanSpace.single k 1) := by
        rw [partialDeriv_eq_fderiv hy]; rfl
      have h2 : partialDeriv k (fun z ↦ V z i) y =
          (EuclideanSpace.proj (𝕜 := ℝ) i ∘SL fderiv ℝ V y) (EuclideanSpace.single k 1) := by
        change partialDeriv k (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ V) y = _
        rw [partialDeriv_eq_fderiv hc.differentiableAt, hc.fderiv]
      exact h2.trans h1.symm
    have hcomp_eq : (fderiv ℝ (fun y ↦ partialDeriv k V y i) x) (W x) =
        (fderiv ℝ (partialDeriv k V) x (W x)) i := by
      change (fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ partialDeriv k V) x) (W x) = _
      rw [hcomp.fderiv]; rfl
    rw [heqv.fderiv_eq, hcomp_eq]; ring
  rw [hdir_div, flattenedDiv_directionalDeriv_eq hW hV]
  have hs : ∑ k : Fin 3, ∑ i : Fin 3,
      (directionalDeriv (W x) (fun y ↦ invJacobianMatrix ψ t y k i) x *
        partialDeriv k (fun y ↦ V y i) x +
       invJacobianMatrix ψ t x k i *
        directionalDeriv (W x) (fun y ↦ partialDeriv k V y) x i) =
      (∑ k : Fin 3, ∑ i : Fin 3,
        directionalDeriv (W x) (fun y ↦ invJacobianMatrix ψ t y k i) x *
          partialDeriv k (fun y ↦ V y i) x) +
      ∑ k : Fin 3, ∑ i : Fin 3, invJacobianMatrix ψ t x k i *
        directionalDeriv (W x) (fun y ↦ partialDeriv k V y) x i := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
  rw [hs]; ring

private lemma flattenedConvective_add_comm_div {ψ : ℝ → E3 → ℝ} {v : ℝ → E3 → E3} {t : ℝ} {x : E3}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hv : ContDiff ℝ 2 (Function.uncurry v))
    (hJ : flatteningJacobian ψ t x ≠ 0) :
    flattenedConvectiveOp ψ v (fun s y ↦ flattenedDiv ψ s (v s) y) t x -
      flattenedDiv ψ t (fun y ↦ flattenedConvectiveOp ψ v v t y) x =
      (∑ k : Fin 3, ∑ i : Fin 3,
        (deriv (fun s ↦ invJacobianMatrix ψ s x k i) t +
          directionalDeriv (modifiedVel ψ t (v t) x) (fun y ↦ invJacobianMatrix ψ t y k i) x) *
        partialDeriv k (fun y ↦ v t y i) x) -
      ∑ i : Fin 3, ⟪flattenedGrad ψ t (fun y ↦ modifiedVel ψ t (v t) y i) x,
        partialDeriv i (v t) x⟫_ℝ := by
  have hv_c2 : ContDiffAt ℝ 2 (v t) x :=
    (hv.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hvBrev_d : DifferentiableAt ℝ (modifiedVel ψ t (v t)) x :=
    ((contDiffAt_modifiedVel hψ (hv.of_le (by norm_num)) hJ).differentiableAt one_ne_zero).comp
      x (hasFDerivAt_prodMk_right t x).differentiableAt
  have hdt_v_d : DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ v s y) t) x :=
    ((contDiff_timeDeriv_space hv).differentiable one_ne_zero (t, x)).comp x
      (hasFDerivAt_prodMk_right t x).differentiableAt
  have hdir_v_d : DifferentiableAt ℝ
      (fun y ↦ directionalDeriv (modifiedVel ψ t (v t) y) (v t) y) x :=
    ((hv_c2.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply hvBrev_d
  have hdiv_add : flattenedDiv ψ t (fun y ↦ flattenedConvectiveOp ψ v v t y) x =
      flattenedDiv ψ t (fun y ↦ deriv (fun s ↦ v s y) t) x +
      flattenedDiv ψ t (fun y ↦ directionalDeriv (modifiedVel ψ t (v t) y) (v t) y) x := by
    rw [show (fun y ↦ flattenedConvectiveOp ψ v v t y) =
        fun y ↦ deriv (fun s ↦ v s y) t +
          directionalDeriv (modifiedVel ψ t (v t) y) (v t) y from rfl,
      flattenedDiv_def, flattenedDiv_def, flattenedDiv_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hdt_v_d
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hdir_v_d
    simp only [flattenedGrad_apply, spatialGrad_apply]
    change ∑ k : Fin 3, invJacobianMatrix ψ t x k i *
      (fderiv ℝ (((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ fun y ↦ deriv (fun s ↦ v s y) t) +
        (EuclideanSpace.proj (𝕜 := ℝ) i) ∘
          fun y ↦ directionalDeriv (modifiedVel ψ t (v t) y) (v t) y) x)
        (EuclideanSpace.single k 1) = _
    rw [fderiv_add h1 h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by
      have ha : (fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ fun y ↦ deriv (fun s ↦ v s y) t) x +
          fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘
            fun y ↦ directionalDeriv (modifiedVel ψ t (v t) y) (v t) y) x)
          (EuclideanSpace.single k 1) =
          fderiv ℝ (fun y ↦ deriv (fun s ↦ v s y) t i) x (EuclideanSpace.single k 1) +
          fderiv ℝ (fun y ↦ directionalDeriv (modifiedVel ψ t (v t) y) (v t) y i) x
            (EuclideanSpace.single k 1) := by
        rw [add_apply]; rfl
      rw [ha]; ring
  have h1 := flattenedDiv_time_comm hψ hv hJ
  have h2 := flattenedDiv_directionalDeriv_comm hψ hvBrev_d hv_c2 hJ
  have hs : ∑ k : Fin 3, ∑ i : Fin 3,
      (deriv (fun s ↦ invJacobianMatrix ψ s x k i) t +
        directionalDeriv (modifiedVel ψ t (v t) x) (fun y ↦ invJacobianMatrix ψ t y k i) x) *
      partialDeriv k (fun y ↦ v t y i) x =
      (∑ k : Fin 3, ∑ i : Fin 3,
        deriv (fun s ↦ invJacobianMatrix ψ s x k i) t * partialDeriv k (fun y ↦ v t y i) x) +
      ∑ k : Fin 3, ∑ i : Fin 3,
        directionalDeriv (modifiedVel ψ t (v t) x) (fun y ↦ invJacobianMatrix ψ t y k i) x *
          partialDeriv k (fun y ↦ v t y i) x := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [flattenedConvectiveOp_apply, hdiv_add, hs]
  linarith

private lemma flattenedDiv_eq_of_eqOn {ψ : ℝ → E3 → ℝ} {t : ℝ} {U : Set E3} {V₁ V₂ : E3 → E3}
    {x : E3} (hU : IsOpen U) (hx : x ∈ U) (heq : ∀ y ∈ U, V₁ y = V₂ y) :
    flattenedDiv ψ t V₁ x = flattenedDiv ψ t V₂ x := by
  have hev : V₁ =ᶠ[𝓝 x] V₂ := Filter.eventually_of_mem (hU.mem_nhds hx) heq
  rw [flattenedDiv_def, flattenedDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hevi : (fun y ↦ V₁ y i) =ᶠ[𝓝 x] fun y ↦ V₂ y i :=
    hev.mono fun y hy ↦ congr_arg (fun w ↦ w i) hy
  simp only [flattenedGrad_apply, spatialGrad_apply, hevi.fderiv_eq]

private lemma directionalDeriv_eq_of_eqOn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E3} {w : E3} {Φ₁ Φ₂ : E3 → G} {x : E3}
    (hU : IsOpen U) (hx : x ∈ U) (heq : ∀ y ∈ U, Φ₁ y = Φ₂ y) :
    directionalDeriv w Φ₁ x = directionalDeriv w Φ₂ x := by
  have hev : Φ₁ =ᶠ[𝓝 x] Φ₂ := Filter.eventually_of_mem (hU.mem_nhds hx) heq
  rw [directionalDeriv_def, directionalDeriv_def, hev.fderiv_eq]

private lemma convectiveOp_eq_of_eqOn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : ℝ → E3 → ℝ} {v : ℝ → E3 → E3} {I : Set ℝ} {U : Set E3} {Φ₁ Φ₂ : ℝ → E3 → G}
    {t : ℝ} {x : E3} (hI : I ∈ 𝓝 t) (hU : IsOpen U) (hx : x ∈ U)
    (heq : ∀ s ∈ I, ∀ y ∈ U, Φ₁ s y = Φ₂ s y) (ht : t ∈ I) :
    flattenedConvectiveOp ψ v Φ₁ t x = flattenedConvectiveOp ψ v Φ₂ t x := by
  have hevt : (fun s ↦ Φ₁ s x) =ᶠ[𝓝 t] fun s ↦ Φ₂ s x :=
    Filter.eventually_of_mem hI fun s hs ↦ heq s hs x hx
  have hevx : Φ₁ t =ᶠ[𝓝 x] Φ₂ t :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ heq t ht y hy
  rw [flattenedConvectiveOp_apply, flattenedConvectiveOp_apply, hevt.deriv_eq,
    directionalDeriv_def, directionalDeriv_def, hevx.fderiv_eq]

/-- Lower-order right-hand side $\mathcal{F}$ of the flattened wave equation for the log-density $h$
(including the magnetic-Jacobian commutator term). -/
def waveForceF (γGas : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(flattenedConvectiveOp ψ v (fun s y ↦ flattenedDiv ψ s (v s) y) t x -
      flattenedDiv ψ t (fun y ↦ flattenedConvectiveOp ψ v v t y) x) +
    ⟪flattenedGrad ψ t (fun y ↦ logSoundSpeedSq γGas (h t y)) x,
      flattenedGrad ψ t (h t) x⟫_ℝ +
    ⟪flattenedGrad ψ t (fun y ↦ (Real.exp (h t y))⁻¹) x,
      flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2) x⟫_ℝ -
    (∑ i : Fin 3, ⟪flattenedGrad ψ t (fun y ↦ (Real.exp (h t y))⁻¹ *
        modifiedMag ψ t (B t) y i) x, partialDeriv i (B t) x⟫_ℝ -
      ∑ k : Fin 3, ∑ i : Fin 3,
        directionalDeriv ((Real.exp (h t x))⁻¹ • modifiedMag ψ t (B t) x)
          (fun y ↦ invJacobianMatrix ψ t y k i) x * partialDeriv k (fun y ↦ B t y i) x)

lemma waveForceF_def (γGas : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    waveForceF γGas ψ h v B t x =
      -(flattenedConvectiveOp ψ v (fun s y ↦ flattenedDiv ψ s (v s) y) t x -
          flattenedDiv ψ t (fun y ↦ flattenedConvectiveOp ψ v v t y) x) +
        ⟪flattenedGrad ψ t (fun y ↦ logSoundSpeedSq γGas (h t y)) x,
          flattenedGrad ψ t (h t) x⟫_ℝ +
        ⟪flattenedGrad ψ t (fun y ↦ (Real.exp (h t y))⁻¹) x,
          flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2) x⟫_ℝ -
        (∑ i : Fin 3, ⟪flattenedGrad ψ t (fun y ↦ (Real.exp (h t y))⁻¹ *
            modifiedMag ψ t (B t) y i) x, partialDeriv i (B t) x⟫_ℝ -
          ∑ k : Fin 3, ∑ i : Fin 3,
            directionalDeriv ((Real.exp (h t x))⁻¹ • modifiedMag ψ t (B t) x)
              (fun y ↦ invJacobianMatrix ψ t y k i) x * partialDeriv k (fun y ↦ B t y i) x) := rfl

/-- Printed right-hand side formula for $\mathcal{F}$ in the log-density wave equation (omitting
the magnetic-Jacobian commutator term). -/
def printedWaveForceF (γGas : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(flattenedConvectiveOp ψ v (fun s y ↦ flattenedDiv ψ s (v s) y) t x -
      flattenedDiv ψ t (fun y ↦ flattenedConvectiveOp ψ v v t y) x) +
    ⟪flattenedGrad ψ t (fun y ↦ logSoundSpeedSq γGas (h t y)) x,
      flattenedGrad ψ t (h t) x⟫_ℝ +
    ⟪flattenedGrad ψ t (fun y ↦ (Real.exp (h t y))⁻¹) x,
      flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2) x⟫_ℝ -
    ∑ i : Fin 3, ⟪flattenedGrad ψ t (fun y ↦ (Real.exp (h t y))⁻¹ *
      modifiedMag ψ t (B t) y i) x, partialDeriv i (B t) x⟫_ℝ

lemma printedWaveForceF_def (γGas : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    printedWaveForceF γGas ψ h v B t x =
      -(flattenedConvectiveOp ψ v (fun s y ↦ flattenedDiv ψ s (v s) y) t x -
          flattenedDiv ψ t (fun y ↦ flattenedConvectiveOp ψ v v t y) x) +
        ⟪flattenedGrad ψ t (fun y ↦ logSoundSpeedSq γGas (h t y)) x,
          flattenedGrad ψ t (h t) x⟫_ℝ +
        ⟪flattenedGrad ψ t (fun y ↦ (Real.exp (h t y))⁻¹) x,
          flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2) x⟫_ℝ -
        ∑ i : Fin 3, ⟪flattenedGrad ψ t (fun y ↦ (Real.exp (h t y))⁻¹ *
          modifiedMag ψ t (B t) y i) x, partialDeriv i (B t) x⟫_ℝ := rfl

/-- Lower-order right-hand side $\mathcal{G}$ of the flattened wave equation for the magnetic field
$B$ (with repaired signs on the divergence and scalar-gradient coupling terms). -/
def waveForceG (γGas : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(flattenedDiv ψ t (v t) x • flattenedConvectiveOp ψ v B t x) +
    (flattenedConvectiveOp ψ v (fun s y ↦ directionalDeriv (modifiedMag ψ s (B s) y) (v s) y) t x -
      directionalDeriv (modifiedMag ψ t (B t) x)
        (fun y ↦ flattenedConvectiveOp ψ v v t y) x) -
    directionalDeriv (modifiedMag ψ t (B t) x) (fun y ↦ logSoundSpeedSq γGas (h t y)) x •
      flattenedGrad ψ t (h t) x -
    directionalDeriv (modifiedMag ψ t (B t) x) (fun y ↦ (Real.exp (h t y))⁻¹) x •
      flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2) x +
    directionalDeriv (modifiedMag ψ t (B t) x) (fun y ↦ (Real.exp (h t y))⁻¹) x •
      directionalDeriv (modifiedMag ψ t (B t) x) (B t) x

lemma waveForceG_def (γGas : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    waveForceG γGas ψ h v B t x =
      -(flattenedDiv ψ t (v t) x • flattenedConvectiveOp ψ v B t x) +
        (flattenedConvectiveOp ψ v
            (fun s y ↦ directionalDeriv (modifiedMag ψ s (B s) y) (v s) y) t x -
          directionalDeriv (modifiedMag ψ t (B t) x)
            (fun y ↦ flattenedConvectiveOp ψ v v t y) x) -
        directionalDeriv (modifiedMag ψ t (B t) x) (fun y ↦ logSoundSpeedSq γGas (h t y)) x •
          flattenedGrad ψ t (h t) x -
        directionalDeriv (modifiedMag ψ t (B t) x) (fun y ↦ (Real.exp (h t y))⁻¹) x •
          flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2) x +
        directionalDeriv (modifiedMag ψ t (B t) x) (fun y ↦ (Real.exp (h t y))⁻¹) x •
          directionalDeriv (modifiedMag ψ t (B t) x) (B t) x := rfl

/-- Printed right-hand side formula for $\mathcal{G}$ in the magnetic-field wave equation. -/
def printedWaveForceG (γGas : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  flattenedDiv ψ t (v t) x • flattenedConvectiveOp ψ v B t x +
    (flattenedConvectiveOp ψ v (fun s y ↦ directionalDeriv (modifiedMag ψ s (B s) y) (v s) y) t x -
      directionalDeriv (modifiedMag ψ t (B t) x)
        (fun y ↦ flattenedConvectiveOp ψ v v t y) x) +
    directionalDeriv (modifiedMag ψ t (B t) x) (fun y ↦ logSoundSpeedSq γGas (h t y)) x •
      flattenedGrad ψ t (h t) x +
    directionalDeriv (modifiedMag ψ t (B t) x) (fun y ↦ (Real.exp (h t y))⁻¹) x •
      flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2) x -
    directionalDeriv (modifiedMag ψ t (B t) x) (fun y ↦ (Real.exp (h t y))⁻¹) x •
      directionalDeriv (modifiedMag ψ t (B t) x) (B t) x

lemma printedWaveForceG_def (γGas : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    printedWaveForceG γGas ψ h v B t x =
      flattenedDiv ψ t (v t) x • flattenedConvectiveOp ψ v B t x +
        (flattenedConvectiveOp ψ v
            (fun s y ↦ directionalDeriv (modifiedMag ψ s (B s) y) (v s) y) t x -
          directionalDeriv (modifiedMag ψ t (B t) x)
            (fun y ↦ flattenedConvectiveOp ψ v v t y) x) +
        directionalDeriv (modifiedMag ψ t (B t) x) (fun y ↦ logSoundSpeedSq γGas (h t y)) x •
          flattenedGrad ψ t (h t) x +
        directionalDeriv (modifiedMag ψ t (B t) x) (fun y ↦ (Real.exp (h t y))⁻¹) x •
          flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2) x -
        directionalDeriv (modifiedMag ψ t (B t) x) (fun y ↦ (Real.exp (h t y))⁻¹) x •
          directionalDeriv (modifiedMag ψ t (B t) x) (B t) x := rfl

/-- Expanded index commutator formula for `waveForceF`, including the magnetic-Jacobian commutator
term. -/
theorem waveForceF_eq_expanded {γGas : ℝ} {ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hv : ContDiff ℝ 2 (Function.uncurry v))
    (hJ : flatteningJacobian ψ t x ≠ 0) :
    waveForceF γGas ψ h v B t x =
      -(∑ k : Fin 3, ∑ i : Fin 3,
        (deriv (fun s ↦ invJacobianMatrix ψ s x k i) t +
          directionalDeriv (modifiedVel ψ t (v t) x) (fun y ↦ invJacobianMatrix ψ t y k i) x) *
        partialDeriv k (fun y ↦ v t y i) x) +
      ∑ i : Fin 3, ⟪flattenedGrad ψ t (fun y ↦ modifiedVel ψ t (v t) y i) x,
        partialDeriv i (v t) x⟫_ℝ +
      ⟪flattenedGrad ψ t (fun y ↦ logSoundSpeedSq γGas (h t y)) x,
        flattenedGrad ψ t (h t) x⟫_ℝ +
      ⟪flattenedGrad ψ t (fun y ↦ (Real.exp (h t y))⁻¹) x,
        flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2) x⟫_ℝ -
      (∑ i : Fin 3, ⟪flattenedGrad ψ t (fun y ↦ (Real.exp (h t y))⁻¹ *
          modifiedMag ψ t (B t) y i) x, partialDeriv i (B t) x⟫_ℝ -
        ∑ k : Fin 3, ∑ i : Fin 3,
          directionalDeriv ((Real.exp (h t x))⁻¹ • modifiedMag ψ t (B t) x)
            (fun y ↦ invJacobianMatrix ψ t y k i) x * partialDeriv k (fun y ↦ B t y i) x) := by
  rw [waveForceF_def, flattenedConvective_add_comm_div hψ hv hJ]; ring

/-- Flattened second-order nonlinear wave equation for the log-density $h$:
$(\partial_t + \breve{v} \cdot \nabla)^2 h - c^2(h)\Delta^\psi h - e^{-h} \Delta^\psi(|B|^2/2)
= \mathcal{F}$. -/
theorem flattened_logDensity_wave {γGas : ℝ} {ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin 3))}
    {h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hU : IsOpen U) {t : ℝ} (hI : I ∈ 𝓝 t) (ht : t ∈ I)
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hh : ContDiff ℝ 2 (Function.uncurry h))
    (hv : ContDiff ℝ 2 (Function.uncurry v)) (hB : ContDiff ℝ 2 (Function.uncurry B))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ U) (hJ : flatteningJacobian ψ t x ≠ 0)
    (hSol : IsFlattenedMHDSolutionOn γGas ψ I U h v B) :
    flattenedConvectiveOp ψ v (fun s y ↦ flattenedConvectiveOp ψ v h s y) t x -
      logSoundSpeedSq γGas (h t x) * flattenedLaplacian ψ t (h t) x -
      (Real.exp (h t x))⁻¹ * flattenedLaplacian ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2) x =
      waveForceF γGas ψ h v B t x := by
  have hh_grad_d : DifferentiableAt ℝ (flattenedGrad ψ t (h t)) x :=
    ((contDiffAt_flattenedGrad hψ hh hJ).differentiableAt one_ne_zero).comp x
      (hasFDerivAt_prodMk_right t x).differentiableAt
  have hBsq_c2 : ContDiff ℝ 2 (Function.uncurry fun s y ↦ ‖B s y‖ ^ 2 / 2) := contDiff_Bsq_half hB
  have hBsq_grad_d : DifferentiableAt ℝ (flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2)) x :=
    ((contDiffAt_flattenedGrad hψ hBsq_c2 hJ).differentiableAt one_ne_zero).comp x
      (hasFDerivAt_prodMk_right t x).differentiableAt
  have hh_d : DifferentiableAt ℝ (h t) x :=
    (hasFDerivAt_space_of_uncurry (hh.differentiable (by norm_num) (t, x))).differentiableAt
  have hc2_d : DifferentiableAt ℝ (fun y ↦ logSoundSpeedSq γGas (h t y)) x := by
    simp_rw [logSoundSpeedSq_def]; exact ((hh_d.mul (differentiableAt_const _)).exp).const_mul γGas
  have hexp_d : DifferentiableAt ℝ (fun y ↦ (Real.exp (h t y))⁻¹) x :=
    (hh_d.exp).inv (Real.exp_ne_zero _)
  have hB_c2 : ContDiffAt ℝ 2 (B t) x :=
    (hB.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hmodB_d : DifferentiableAt ℝ (modifiedMag ψ t (B t)) x :=
    ((contDiffAt_modifiedMag hψ (hB.of_le (by norm_num)) hJ).differentiableAt one_ne_zero).comp
      x (hasFDerivAt_prodMk_right t x).differentiableAt
  have heq1 : flattenedConvectiveOp ψ v (fun s y ↦ flattenedConvectiveOp ψ v h s y) t x +
      flattenedConvectiveOp ψ v (fun s y ↦ flattenedDiv ψ s (v s) y) t x = 0 := by
    have hz : flattenedConvectiveOp ψ v
        (fun s y ↦ flattenedConvectiveOp ψ v h s y + flattenedDiv ψ s (v s) y) t x = 0 := by
      have hcz := convectiveOp_eq_of_eqOn (ψ := ψ) (v := v) hI hU hx
        (Φ₁ := fun s y ↦ flattenedConvectiveOp ψ v h s y + flattenedDiv ψ s (v s) y)
        (Φ₂ := fun _ _ ↦ (0 : ℝ)) (fun s hs y hy ↦ (hSol s hs y hy).1) ht
      simpa [flattenedConvectiveOp_apply, directionalDeriv_def] using hcz
    have hA_d : DifferentiableAt ℝ (Function.uncurry fun s y ↦ flattenedConvectiveOp ψ v h s y)
        (t, x) :=
      (contDiffAt_flattenedConvective hψ (hv.of_le (by norm_num)) hh hJ).differentiableAt
        one_ne_zero
    have hB_d : DifferentiableAt ℝ (Function.uncurry fun s y ↦ flattenedDiv ψ s (v s) y) (t, x) :=
      (contDiffAt_flattenedDiv_space hψ hv hJ).differentiableAt one_ne_zero
    have hprod : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x)) t :=
      differentiableAt_id.prodMk (differentiableAt_const x)
    have ht_eq : deriv (fun s ↦ flattenedConvectiveOp ψ v h s x + flattenedDiv ψ s (v s) x) t =
        deriv (fun s ↦ flattenedConvectiveOp ψ v h s x) t +
          deriv (fun s ↦ flattenedDiv ψ s (v s) x) t :=
      deriv_add
        (by change DifferentiableAt ℝ ((Function.uncurry fun s y ↦
            flattenedConvectiveOp ψ v h s y) ∘ fun s ↦ (s, x)) t; exact hA_d.comp t hprod)
        (by change DifferentiableAt ℝ ((Function.uncurry fun s y ↦
            flattenedDiv ψ s (v s) y) ∘ fun s ↦ (s, x)) t; exact hB_d.comp t hprod)
    have hx_eq : directionalDeriv (modifiedVel ψ t (v t) x)
        (fun y ↦ flattenedConvectiveOp ψ v h t y + flattenedDiv ψ t (v t) y) x =
        directionalDeriv (modifiedVel ψ t (v t) x) (fun y ↦ flattenedConvectiveOp ψ v h t y) x +
          directionalDeriv (modifiedVel ψ t (v t) x) (fun y ↦ flattenedDiv ψ t (v t) y) x := by
      have ha : DifferentiableAt ℝ (fun y ↦ flattenedConvectiveOp ψ v h t y) x :=
        hA_d.comp x (hasFDerivAt_prodMk_right t x).differentiableAt
      have hb : DifferentiableAt ℝ (fun y ↦ flattenedDiv ψ t (v t) y) x :=
        hB_d.comp x (hasFDerivAt_prodMk_right t x).differentiableAt
      rw [directionalDeriv_def, directionalDeriv_def, directionalDeriv_def,
        show (fun y ↦ flattenedConvectiveOp ψ v h t y + flattenedDiv ψ t (v t) y) =
          (fun y ↦ flattenedConvectiveOp ψ v h t y) + fun y ↦ flattenedDiv ψ t (v t) y from rfl,
        fderiv_add ha hb, add_apply]
    rw [flattenedConvectiveOp_apply, ht_eq, hx_eq] at hz
    rw [flattenedConvectiveOp_apply, flattenedConvectiveOp_apply]; linarith
  have heq2 : flattenedDiv ψ t (fun y ↦ flattenedConvectiveOp ψ v v t y) x +
      flattenedDiv ψ t (fun y ↦ logSoundSpeedSq γGas (h t y) • flattenedGrad ψ t (h t) y) x +
      flattenedDiv ψ t (fun y ↦ (Real.exp (h t y))⁻¹ •
        flattenedGrad ψ t (fun z ↦ ‖B t z‖ ^ 2 / 2) y) x =
      flattenedDiv ψ t (fun y ↦ (Real.exp (h t y))⁻¹ •
        directionalDeriv (modifiedMag ψ t (B t) y) (B t) y) x := by
    have hmom_div := flattenedDiv_eq_of_eqOn (ψ := ψ) (t := t) hU hx
      (fun y hy ↦ (hSol t ht y hy).2.1)
    have ht1 : DifferentiableAt ℝ (fun y ↦ flattenedConvectiveOp ψ v v t y) x :=
      ((contDiffAt_flattenedConvective hψ (hv.of_le (by norm_num)) hv hJ).differentiableAt
        one_ne_zero).comp x (hasFDerivAt_prodMk_right t x).differentiableAt
    have ht2 : DifferentiableAt ℝ (fun y ↦ logSoundSpeedSq γGas (h t y) •
        flattenedGrad ψ t (h t) y) x := hc2_d.smul hh_grad_d
    have ht3 : DifferentiableAt ℝ (fun y ↦ (Real.exp (h t y))⁻¹ •
        flattenedGrad ψ t (fun z ↦ ‖B t z‖ ^ 2 / 2) y) x := hexp_d.smul hBsq_grad_d
    have hdiv3 : ∀ (f1 f2 f3 : E3 → E3),
        DifferentiableAt ℝ f1 x → DifferentiableAt ℝ f2 x → DifferentiableAt ℝ f3 x →
        flattenedDiv ψ t (fun y ↦ f1 y + f2 y + f3 y) x =
          flattenedDiv ψ t f1 x + flattenedDiv ψ t f2 x + flattenedDiv ψ t f3 x :=
      fun f1 f2 f3 h1 h2 h3 ↦ by
        rw [flattenedDiv_def, flattenedDiv_def, flattenedDiv_def, flattenedDiv_def,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have g1 := (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x h1
        have g2 := (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x h2
        have g3 := (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x h3
        simp only [flattenedGrad_apply, spatialGrad_apply]
        change ∑ k : Fin 3, invJacobianMatrix ψ t x k i *
          (fderiv ℝ (((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ f1 +
            (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ f2) +
            (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ f3) x) (EuclideanSpace.single k 1) = _
        rw [fderiv_add (g1.add g2) g3, fderiv_add g1 g2, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by
          have ha : (fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ f1) x +
              fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ f2) x +
              fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ f3) x)
              (EuclideanSpace.single k 1) =
              fderiv ℝ (fun y ↦ f1 y i) x (EuclideanSpace.single k 1) +
              fderiv ℝ (fun y ↦ f2 y i) x (EuclideanSpace.single k 1) +
              fderiv ℝ (fun y ↦ f3 y i) x (EuclideanSpace.single k 1) := by
            simp only [add_apply]; rfl
          rw [ha]; ring
    change flattenedDiv ψ t (fun y ↦ flattenedConvectiveOp ψ v v t y +
      logSoundSpeedSq γGas (h t y) • flattenedGrad ψ t (h t) y +
      (Real.exp (h t y))⁻¹ • flattenedGrad ψ t (fun z ↦ ‖B t z‖ ^ 2 / 2) y) x = _ at hmom_div
    rw [hdiv3 _ _ _ ht1 ht2 ht3] at hmom_div
    exact hmom_div
  have hdiv_B_dir : directionalDeriv ((Real.exp (h t x))⁻¹ • modifiedMag ψ t (B t) x)
      (fun y ↦ flattenedDiv ψ t (B t) y) x = 0 := by
    have hdz := directionalDeriv_eq_of_eqOn hU hx
      (w := (Real.exp (h t x))⁻¹ • modifiedMag ψ t (B t) x)
      (Φ₁ := fun y ↦ flattenedDiv ψ t (B t) y) (Φ₂ := fun _ ↦ (0 : ℝ))
      (fun y hy ↦ (hSol t ht y hy).2.2.2)
    simpa using hdz
  have hdiv_mag_rhs : flattenedDiv ψ t (fun y ↦ (Real.exp (h t y))⁻¹ •
      directionalDeriv (modifiedMag ψ t (B t) y) (B t) y) x =
      ∑ i : Fin 3, ⟪flattenedGrad ψ t (fun y ↦ (Real.exp (h t y))⁻¹ *
        modifiedMag ψ t (B t) y i) x, partialDeriv i (B t) x⟫_ℝ -
      ∑ k : Fin 3, ∑ i : Fin 3,
        directionalDeriv ((Real.exp (h t x))⁻¹ • modifiedMag ψ t (B t) x)
          (fun y ↦ invJacobianMatrix ψ t y k i) x * partialDeriv k (fun y ↦ B t y i) x := by
    have hW_exp : DifferentiableAt ℝ (fun y ↦ (Real.exp (h t y))⁻¹ • modifiedMag ψ t (B t) y) x :=
      hexp_d.smul hmodB_d
    have hsm_dir : (fun y ↦ (Real.exp (h t y))⁻¹ •
        directionalDeriv (modifiedMag ψ t (B t) y) (B t) y) =
        fun y ↦ directionalDeriv ((Real.exp (h t y))⁻¹ • modifiedMag ψ t (B t) y) (B t) y :=
      funext fun y ↦ by rw [directionalDeriv_def, directionalDeriv_def, map_smul]
    rw [hsm_dir]
    have hc := flattenedDiv_directionalDeriv_comm hψ hW_exp hB_c2 hJ
    rw [hdiv_B_dir, zero_sub] at hc
    have heq_coord : ∀ i : Fin 3,
        (fun y ↦ ((Real.exp (h t y))⁻¹ • modifiedMag ψ t (B t) y) i) =
          fun y ↦ (Real.exp (h t y))⁻¹ * modifiedMag ψ t (B t) y i := fun _ ↦ rfl
    simp_rw [heq_coord] at hc
    linarith
  rw [flattenedDiv_smul_grad hc2_d hh_grad_d, flattenedDiv_smul_grad hexp_d hBsq_grad_d,
    hdiv_mag_rhs] at heq2
  dsimp only [waveForceF]
  linarith

/-- Flattened second-order nonlinear wave equation for the magnetic field $B$:
$(\partial_t + \breve{v} \cdot \nabla)^2 B - B (\partial_t + \breve{v} \cdot \nabla)^2 h +
c^2(h)(\breve{B}\cdot\nabla)\nabla^\psi h + e^{-h}(\breve{B}\cdot\nabla)\nabla^\psi(|B|^2/2) -
e^{-h}(\breve{B}\cdot\nabla)^2 B = \mathcal{G}$. -/
theorem flattened_mag_wave {γGas : ℝ} {ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin 3))}
    {h : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {v B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hU : IsOpen U) {t : ℝ} (hI : I ∈ 𝓝 t) (ht : t ∈ I)
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hh : ContDiff ℝ 2 (Function.uncurry h))
    (hv : ContDiff ℝ 2 (Function.uncurry v)) (hB : ContDiff ℝ 2 (Function.uncurry B))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ U) (hJ : flatteningJacobian ψ t x ≠ 0)
    (hSol : IsFlattenedMHDSolutionOn γGas ψ I U h v B) :
    flattenedConvectiveOp ψ v (fun s y ↦ flattenedConvectiveOp ψ v B s y) t x -
      flattenedConvectiveOp ψ v (fun s y ↦ flattenedConvectiveOp ψ v h s y) t x • B t x +
      logSoundSpeedSq γGas (h t x) •
        directionalDeriv (modifiedMag ψ t (B t) x) (flattenedGrad ψ t (h t)) x +
      (Real.exp (h t x))⁻¹ •
        directionalDeriv (modifiedMag ψ t (B t) x)
          (flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2)) x -
      (Real.exp (h t x))⁻¹ •
        directionalDeriv (modifiedMag ψ t (B t) x)
          (fun y ↦ directionalDeriv (modifiedMag ψ t (B t) y) (B t) y) x =
      waveForceG γGas ψ h v B t x := by
  let wB : E3 := modifiedMag ψ t (B t) x
  have hB_c2 : ContDiffAt ℝ 2 (B t) x :=
    (hB.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hB_d : DifferentiableAt ℝ (B t) x := hB_c2.differentiableAt (by norm_num)
  have hh_d : DifferentiableAt ℝ (h t) x :=
    (hasFDerivAt_space_of_uncurry (hh.differentiable (by norm_num) (t, x))).differentiableAt
  have hc2_d : DifferentiableAt ℝ (fun y ↦ logSoundSpeedSq γGas (h t y)) x := by
    simp_rw [logSoundSpeedSq_def]; exact ((hh_d.mul (differentiableAt_const _)).exp).const_mul γGas
  have hexp_d : DifferentiableAt ℝ (fun y ↦ (Real.exp (h t y))⁻¹) x :=
    (hh_d.exp).inv (Real.exp_ne_zero _)
  have hh_grad_d : DifferentiableAt ℝ (flattenedGrad ψ t (h t)) x :=
    ((contDiffAt_flattenedGrad hψ hh hJ).differentiableAt one_ne_zero).comp x
      (hasFDerivAt_prodMk_right t x).differentiableAt
  have hBsq_c2 : ContDiff ℝ 2 (Function.uncurry fun s y ↦ ‖B s y‖ ^ 2 / 2) := contDiff_Bsq_half hB
  have hBsq_grad_d : DifferentiableAt ℝ (flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2)) x :=
    ((contDiffAt_flattenedGrad hψ hBsq_c2 hJ).differentiableAt one_ne_zero).comp x
      (hasFDerivAt_prodMk_right t x).differentiableAt
  have hdirB_d : DifferentiableAt ℝ
      (fun y ↦ directionalDeriv (modifiedMag ψ t (B t) y) (B t) y) x :=
    ((contDiffAt_directionalDeriv_modifiedMag hψ (hB.of_le (by norm_num)) hB hJ).differentiableAt
      one_ne_zero).comp x (hasFDerivAt_prodMk_right t x).differentiableAt
  have hprod : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x)) t :=
    differentiableAt_id.prodMk (differentiableAt_const x)
  have hprodx : DifferentiableAt ℝ (fun y : E3 ↦ (t, y)) x :=
    (hasFDerivAt_prodMk_right t x).differentiableAt
  have heq_cont : flattenedConvectiveOp ψ v (fun s y ↦ flattenedConvectiveOp ψ v h s y) t x +
      flattenedConvectiveOp ψ v (fun s y ↦ flattenedDiv ψ s (v s) y) t x = 0 := by
    have hz := convectiveOp_eq_of_eqOn (ψ := ψ) (v := v) hI hU hx
      (Φ₁ := fun s y ↦ flattenedConvectiveOp ψ v h s y + flattenedDiv ψ s (v s) y)
      (Φ₂ := fun _ _ ↦ (0 : ℝ)) (fun s hs y hy ↦ (hSol s hs y hy).1) ht
    have hz0 : flattenedConvectiveOp ψ v
        (fun s y ↦ flattenedConvectiveOp ψ v h s y + flattenedDiv ψ s (v s) y) t x = 0 := by
      simpa using hz
    have hA_d : DifferentiableAt ℝ (Function.uncurry fun s y ↦ flattenedConvectiveOp ψ v h s y)
        (t, x) :=
      (contDiffAt_flattenedConvective hψ (hv.of_le (by norm_num)) hh hJ).differentiableAt
        one_ne_zero
    have hB_d' : DifferentiableAt ℝ (Function.uncurry fun s y ↦ flattenedDiv ψ s (v s) y) (t, x) :=
      (contDiffAt_flattenedDiv_space hψ hv hJ).differentiableAt one_ne_zero
    have ht_eq : deriv (fun s ↦ flattenedConvectiveOp ψ v h s x + flattenedDiv ψ s (v s) x) t =
        deriv (fun s ↦ flattenedConvectiveOp ψ v h s x) t +
          deriv (fun s ↦ flattenedDiv ψ s (v s) x) t :=
      deriv_add
        (by change DifferentiableAt ℝ ((Function.uncurry fun s y ↦
            flattenedConvectiveOp ψ v h s y) ∘ fun s ↦ (s, x)) t; exact hA_d.comp t hprod)
        (by change DifferentiableAt ℝ ((Function.uncurry fun s y ↦
            flattenedDiv ψ s (v s) y) ∘ fun s ↦ (s, x)) t; exact hB_d'.comp t hprod)
    have hx_eq : directionalDeriv (modifiedVel ψ t (v t) x)
        (fun y ↦ flattenedConvectiveOp ψ v h t y + flattenedDiv ψ t (v t) y) x =
        directionalDeriv (modifiedVel ψ t (v t) x) (fun y ↦ flattenedConvectiveOp ψ v h t y) x +
          directionalDeriv (modifiedVel ψ t (v t) x) (fun y ↦ flattenedDiv ψ t (v t) y) x := by
      have ha : DifferentiableAt ℝ (fun y ↦ flattenedConvectiveOp ψ v h t y) x := hA_d.comp x hprodx
      have hb : DifferentiableAt ℝ (fun y ↦ flattenedDiv ψ t (v t) y) x := hB_d'.comp x hprodx
      rw [directionalDeriv_def, directionalDeriv_def, directionalDeriv_def,
        show (fun y ↦ flattenedConvectiveOp ψ v h t y + flattenedDiv ψ t (v t) y) =
          (fun y ↦ flattenedConvectiveOp ψ v h t y) + fun y ↦ flattenedDiv ψ t (v t) y from rfl,
        fderiv_add ha hb, add_apply]
    rw [flattenedConvectiveOp_apply, ht_eq, hx_eq] at hz0
    rw [flattenedConvectiveOp_apply, flattenedConvectiveOp_apply]; linarith
  have heq_ind : flattenedConvectiveOp ψ v (fun s y ↦ flattenedConvectiveOp ψ v B s y) t x +
      (flattenedConvectiveOp ψ v (fun s y ↦ flattenedDiv ψ s (v s) y) t x • B t x +
        flattenedDiv ψ t (v t) x • flattenedConvectiveOp ψ v B t x) =
      flattenedConvectiveOp ψ v
        (fun s y ↦ directionalDeriv (modifiedMag ψ s (B s) y) (v s) y) t x := by
    have hcind := convectiveOp_eq_of_eqOn (ψ := ψ) (v := v) hI hU hx
      (Φ₁ := fun s y ↦ flattenedConvectiveOp ψ v B s y + flattenedDiv ψ s (v s) y • B s y)
      (Φ₂ := fun s y ↦ directionalDeriv (modifiedMag ψ s (B s) y) (v s) y)
      (fun s hs y hy ↦ (hSol s hs y hy).2.2.1) ht
    have hCB_d : DifferentiableAt ℝ (Function.uncurry fun s y ↦ flattenedConvectiveOp ψ v B s y)
        (t, x) :=
      (contDiffAt_flattenedConvective hψ (hv.of_le (by norm_num)) hB hJ).differentiableAt
        one_ne_zero
    have hdiv_d : DifferentiableAt ℝ (Function.uncurry fun s y ↦ flattenedDiv ψ s (v s) y) (t, x) :=
      (contDiffAt_flattenedDiv_space hψ hv hJ).differentiableAt one_ne_zero
    have hB_t : DifferentiableAt ℝ (fun s ↦ B s x) t := by
      change DifferentiableAt ℝ ((Function.uncurry B) ∘ fun s ↦ (s, x)) t
      exact (hB.differentiable (by norm_num) (t, x)).comp t hprod
    have hdiv_t : DifferentiableAt ℝ (fun s ↦ flattenedDiv ψ s (v s) x) t := by
      change DifferentiableAt ℝ ((Function.uncurry fun s y ↦ flattenedDiv ψ s (v s) y) ∘
        fun s ↦ (s, x)) t
      exact hdiv_d.comp t hprod
    have hCB_t : DifferentiableAt ℝ (fun s ↦ flattenedConvectiveOp ψ v B s x) t := by
      change DifferentiableAt ℝ ((Function.uncurry fun s y ↦ flattenedConvectiveOp ψ v B s y) ∘
        fun s ↦ (s, x)) t
      exact hCB_d.comp t hprod
    have hdiv_x : DifferentiableAt ℝ (fun y ↦ flattenedDiv ψ t (v t) y) x := hdiv_d.comp x hprodx
    have hCB_x : DifferentiableAt ℝ (fun y ↦ flattenedConvectiveOp ψ v B t y) x :=
      hCB_d.comp x hprodx
    have ht_eq : deriv (fun s ↦ flattenedConvectiveOp ψ v B s x +
          flattenedDiv ψ s (v s) x • B s x) t =
        deriv (fun s ↦ flattenedConvectiveOp ψ v B s x) t +
          (deriv (fun s ↦ flattenedDiv ψ s (v s) x) t • B t x +
            flattenedDiv ψ t (v t) x • deriv (fun s ↦ B s x) t) := by
      have hsm := (hdiv_t.hasDerivAt.smul hB_t.hasDerivAt).deriv
      have hadd := (hCB_t.hasDerivAt.add (hdiv_t.smul hB_t).hasDerivAt).deriv
      change deriv ((fun s ↦ flattenedConvectiveOp ψ v B s x) +
          (fun s ↦ flattenedDiv ψ s (v s) x) • fun s ↦ B s x) t = _
      rw [hadd, hsm]; abel
    have hx_eq : directionalDeriv (modifiedVel ψ t (v t) x)
        (fun y ↦ flattenedConvectiveOp ψ v B t y + flattenedDiv ψ t (v t) y • B t y) x =
        directionalDeriv (modifiedVel ψ t (v t) x) (fun y ↦ flattenedConvectiveOp ψ v B t y) x +
          (directionalDeriv (modifiedVel ψ t (v t) x) (fun y ↦ flattenedDiv ψ t (v t) y) x •
              B t x +
            flattenedDiv ψ t (v t) x •
              directionalDeriv (modifiedVel ψ t (v t) x) (B t) x) := by
      have hsm := (hdiv_x.hasFDerivAt.smul hB_d.hasFDerivAt).fderiv
      have hadd := (hCB_x.hasFDerivAt.add (hdiv_x.smul hB_d).hasFDerivAt).fderiv
      simp only [directionalDeriv_def]
      change (fderiv ℝ ((fun y ↦ flattenedConvectiveOp ψ v B t y) +
          (fun y ↦ flattenedDiv ψ t (v t) y) • B t) x) (modifiedVel ψ t (v t) x) = _
      rw [hadd, hsm]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply]
      abel
    rw [flattenedConvectiveOp_apply, ht_eq, hx_eq] at hcind
    rw [← hcind, flattenedConvectiveOp_apply, flattenedConvectiveOp_apply,
      flattenedConvectiveOp_apply]
    simp only [add_smul, smul_add]; abel
  have heq_mom : directionalDeriv wB (fun y ↦ flattenedConvectiveOp ψ v v t y) x +
      (directionalDeriv wB (fun y ↦ logSoundSpeedSq γGas (h t y)) x • flattenedGrad ψ t (h t) x +
        logSoundSpeedSq γGas (h t x) • directionalDeriv wB (flattenedGrad ψ t (h t)) x) +
      (directionalDeriv wB (fun y ↦ (Real.exp (h t y))⁻¹) x •
          flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2) x +
        (Real.exp (h t x))⁻¹ •
          directionalDeriv wB (flattenedGrad ψ t (fun y ↦ ‖B t y‖ ^ 2 / 2)) x) =
      directionalDeriv wB (fun y ↦ (Real.exp (h t y))⁻¹) x •
          directionalDeriv (modifiedMag ψ t (B t) x) (B t) x +
        (Real.exp (h t x))⁻¹ •
          directionalDeriv wB (fun y ↦ directionalDeriv (modifiedMag ψ t (B t) y) (B t) y) x := by
    have hdm := directionalDeriv_eq_of_eqOn hU hx (w := wB)
      (Φ₁ := fun y ↦ flattenedConvectiveOp ψ v v t y +
        logSoundSpeedSq γGas (h t y) • flattenedGrad ψ t (h t) y +
        (Real.exp (h t y))⁻¹ • flattenedGrad ψ t (fun z ↦ ‖B t z‖ ^ 2 / 2) y)
      (Φ₂ := fun y ↦ (Real.exp (h t y))⁻¹ • directionalDeriv (modifiedMag ψ t (B t) y) (B t) y)
      (fun y hy ↦ (hSol t ht y hy).2.1)
    have ht1 : DifferentiableAt ℝ (fun y ↦ flattenedConvectiveOp ψ v v t y) x :=
      ((contDiffAt_flattenedConvective hψ (hv.of_le (by norm_num)) hv hJ).differentiableAt
        one_ne_zero).comp x hprodx
    have hL := ((ht1.hasFDerivAt.add (hc2_d.hasFDerivAt.smul hh_grad_d.hasFDerivAt)).add
      (hexp_d.hasFDerivAt.smul hBsq_grad_d.hasFDerivAt)).fderiv
    have hR := (hexp_d.hasFDerivAt.smul hdirB_d.hasFDerivAt).fderiv
    rw [directionalDeriv_def, directionalDeriv_def] at hdm
    change (fderiv ℝ ((fun y ↦ flattenedConvectiveOp ψ v v t y) +
          (fun y ↦ logSoundSpeedSq γGas (h t y)) • flattenedGrad ψ t (h t) +
          (fun y ↦ (Real.exp (h t y))⁻¹) • flattenedGrad ψ t fun z ↦ ‖B t z‖ ^ 2 / 2) x) wB =
        (fderiv ℝ ((fun y ↦ (Real.exp (h t y))⁻¹) •
          fun y ↦ directionalDeriv (modifiedMag ψ t (B t) y) (B t) y) x) wB at hdm
    rw [hL, hR] at hdm
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ← directionalDeriv_def] at hdm
    ext i
    have hi := congr_arg (fun u : E3 ↦ u i) hdm
    simp only [PiLp.add_apply] at hi ⊢
    linarith
  have hdt2h : flattenedConvectiveOp ψ v (fun s y ↦ flattenedDiv ψ s (v s) y) t x =
      -flattenedConvectiveOp ψ v (fun s y ↦ flattenedConvectiveOp ψ v h s y) t x := by linarith
  rw [hdt2h, neg_smul] at heq_ind
  rw [waveForceG_def]
  ext i
  have hi1 := congr_arg (fun u : E3 ↦ u i) heq_ind
  have hi2 := congr_arg (fun u : E3 ↦ u i) heq_mom
  dsimp only [wB] at hi2
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul] at hi1 hi2 ⊢
  linarith

/-- Normal-derivative jump condition across the flat interface $\Gamma$, obtained by subtracting
the lower-side front-evolution identity from the upper-side front-evolution identity. -/
theorem flattened_normal_grad_jump {γGas : ℝ} {χ : ℝ → ℝ} {a : ℝ} {I : Set ℝ} {t : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) (hI : I ∈ 𝓝 t) (ht : t ∈ I)
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hhPos : ContDiff ℝ 1 (Function.uncurry hPos)) (hvPos : ContDiff ℝ 1 (Function.uncurry vPos))
    (hBPos : ContDiff ℝ 1 (Function.uncurry BPos))
    (hhNeg : ContDiff ℝ 1 (Function.uncurry hNeg)) (hvNeg : ContDiff ℝ 1 (Function.uncurry vNeg))
    (hBNeg : ContDiff ℝ 1 (Function.uncurry BNeg))
    (hUpper : IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) I upperHalfSpace hPos vPos BPos)
    (hLower : IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) I lowerHalfSpace hNeg vNeg BNeg)
    (hKH : ∀ s ∈ I, SatisfiesFlattenedKHBoundary γGas f s hPos hNeg vPos vNeg BPos BNeg)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ flatInterface) :
    let x' := tangentialProj x; let n := frontNormal f t x'; let ψ := frontExtension χ a f
    interfaceJump
      (fun y ↦ ⟪logSoundSpeedSq γGas (hPos t y) • flattenedGrad ψ t (hPos t) y +
        (Real.exp (hPos t y))⁻¹ • flattenedGrad ψ t (fun z ↦ ‖BPos t z‖ ^ 2 / 2) y, n⟫_ℝ)
      (fun y ↦ ⟪logSoundSpeedSq γGas (hNeg t y) • flattenedGrad ψ t (hNeg t) y +
        (Real.exp (hNeg t y))⁻¹ • flattenedGrad ψ t (fun z ↦ ‖BNeg t z‖ ^ 2 / 2) y, n⟫_ℝ) x =
      interfaceJump
        (fun y ↦ -2 * vPos t y 0 * vPos t y 1 * tangentialPartial2 0 1 (f t) x' -
          2 * vPos t y 0 * tangentialTimePartial 0 f t x' -
          2 * vPos t y 1 * tangentialTimePartial 1 f t x' -
          vPos t y 0 ^ 2 * tangentialPartial2 0 0 (f t) x' -
          vPos t y 1 ^ 2 * tangentialPartial2 1 1 (f t) x' +
          (Real.exp (hPos t y))⁻¹ * BPos t y 0 ^ 2 * tangentialPartial2 0 0 (f t) x' +
          (Real.exp (hPos t y))⁻¹ * BPos t y 1 ^ 2 * tangentialPartial2 1 1 (f t) x' +
          2 * (Real.exp (hPos t y))⁻¹ * BPos t y 0 * BPos t y 1 *
            tangentialPartial2 0 1 (f t) x')
        (fun y ↦ -2 * vNeg t y 0 * vNeg t y 1 * tangentialPartial2 0 1 (f t) x' -
          2 * vNeg t y 0 * tangentialTimePartial 0 f t x' -
          2 * vNeg t y 1 * tangentialTimePartial 1 f t x' -
          vNeg t y 0 ^ 2 * tangentialPartial2 0 0 (f t) x' -
          vNeg t y 1 ^ 2 * tangentialPartial2 1 1 (f t) x' +
          (Real.exp (hNeg t y))⁻¹ * BNeg t y 0 ^ 2 * tangentialPartial2 0 0 (f t) x' +
          (Real.exp (hNeg t y))⁻¹ * BNeg t y 1 ^ 2 * tangentialPartial2 1 1 (f t) x' +
          2 * (Real.exp (hNeg t y))⁻¹ * BNeg t y 0 * BNeg t y 1 *
            tangentialPartial2 0 1 (f t) x') x := by
  have hUp := flattened_front_evolution_upper hχ ha hI ht hf hhPos hvPos hBPos hUpper hKH hx
  have hLow := flattened_front_evolution_lower hχ ha hI ht hf hhNeg hvNeg hBNeg hLower hKH hx
  simp only [interfaceJump_def, Pi.sub_apply]
  dsimp only at hUp hLow ⊢
  rw [eq_neg_of_add_eq_zero_right hUp, eq_neg_of_add_eq_zero_right hLow]
  ring

/-- Full coupled second-order nonlinear wave-jump system on $\Omega^\pm$ and $\Gamma$. -/
theorem flattened_wave_jump_system {γGas : ℝ} {χ : ℝ → ℝ} {a : ℝ} {I : Set ℝ} {t : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {hPos hNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {vPos vNeg BPos BNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hχ : IsAdmissibleCutoff χ) (ha : 0 ≤ a) (hI : I ∈ 𝓝 t) (ht : t ∈ I)
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hhPos : ContDiff ℝ 2 (Function.uncurry hPos)) (hvPos : ContDiff ℝ 2 (Function.uncurry vPos))
    (hBPos : ContDiff ℝ 2 (Function.uncurry BPos))
    (hhNeg : ContDiff ℝ 2 (Function.uncurry hNeg)) (hvNeg : ContDiff ℝ 2 (Function.uncurry vNeg))
    (hBNeg : ContDiff ℝ 2 (Function.uncurry BNeg))
    (hUpper : IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) I upperHalfSpace hPos vPos BPos)
    (hLower : IsFlattenedMHDSolutionOn γGas (frontExtension χ a f) I lowerHalfSpace hNeg vNeg BNeg)
    (hKH : ∀ s ∈ I, SatisfiesFlattenedKHBoundary γGas f s hPos hNeg vPos vNeg BPos BNeg)
    (hJPos : ∀ x ∈ upperHalfSpace, flatteningJacobian (frontExtension χ a f) t x ≠ 0)
    (hJNeg : ∀ x ∈ lowerHalfSpace, flatteningJacobian (frontExtension χ a f) t x ≠ 0) :
    let ψ := frontExtension χ a f
    (∀ x ∈ upperHalfSpace,
      flattenedConvectiveOp ψ vPos (fun s y ↦ flattenedConvectiveOp ψ vPos hPos s y) t x -
        logSoundSpeedSq γGas (hPos t x) * flattenedLaplacian ψ t (hPos t) x -
        (Real.exp (hPos t x))⁻¹ * flattenedLaplacian ψ t (fun y ↦ ‖BPos t y‖ ^ 2 / 2) x =
        waveForceF γGas ψ hPos vPos BPos t x) ∧
    (∀ x ∈ lowerHalfSpace,
      flattenedConvectiveOp ψ vNeg (fun s y ↦ flattenedConvectiveOp ψ vNeg hNeg s y) t x -
        logSoundSpeedSq γGas (hNeg t x) * flattenedLaplacian ψ t (hNeg t) x -
        (Real.exp (hNeg t x))⁻¹ * flattenedLaplacian ψ t (fun y ↦ ‖BNeg t y‖ ^ 2 / 2) x =
        waveForceF γGas ψ hNeg vNeg BNeg t x) ∧
    (∀ x ∈ upperHalfSpace,
      flattenedConvectiveOp ψ vPos (fun s y ↦ flattenedConvectiveOp ψ vPos BPos s y) t x -
        flattenedConvectiveOp ψ vPos (fun s y ↦ flattenedConvectiveOp ψ vPos hPos s y) t x •
          BPos t x +
        logSoundSpeedSq γGas (hPos t x) •
          directionalDeriv (modifiedMag ψ t (BPos t) x) (flattenedGrad ψ t (hPos t)) x +
        (Real.exp (hPos t x))⁻¹ •
          directionalDeriv (modifiedMag ψ t (BPos t) x)
            (flattenedGrad ψ t (fun y ↦ ‖BPos t y‖ ^ 2 / 2)) x -
        (Real.exp (hPos t x))⁻¹ •
          directionalDeriv (modifiedMag ψ t (BPos t) x)
            (fun y ↦ directionalDeriv (modifiedMag ψ t (BPos t) y) (BPos t) y) x =
        waveForceG γGas ψ hPos vPos BPos t x) ∧
    (∀ x ∈ lowerHalfSpace,
      flattenedConvectiveOp ψ vNeg (fun s y ↦ flattenedConvectiveOp ψ vNeg BNeg s y) t x -
        flattenedConvectiveOp ψ vNeg (fun s y ↦ flattenedConvectiveOp ψ vNeg hNeg s y) t x •
          BNeg t x +
        logSoundSpeedSq γGas (hNeg t x) •
          directionalDeriv (modifiedMag ψ t (BNeg t) x) (flattenedGrad ψ t (hNeg t)) x +
        (Real.exp (hNeg t x))⁻¹ •
          directionalDeriv (modifiedMag ψ t (BNeg t) x)
            (flattenedGrad ψ t (fun y ↦ ‖BNeg t y‖ ^ 2 / 2)) x -
        (Real.exp (hNeg t x))⁻¹ •
          directionalDeriv (modifiedMag ψ t (BNeg t) x)
            (fun y ↦ directionalDeriv (modifiedMag ψ t (BNeg t) y) (BNeg t) y) x =
        waveForceG γGas ψ hNeg vNeg BNeg t x) ∧
    (∀ x ∈ flatInterface,
      interfaceJump (fun y ↦ Real.exp (γGas * hPos t y) + ‖BPos t y‖ ^ 2 / 2)
        (fun y ↦ Real.exp (γGas * hNeg t y) + ‖BNeg t y‖ ^ 2 / 2) x = 0) ∧
    (∀ x ∈ flatInterface,
      let x' := tangentialProj x; let n := frontNormal f t x'
      interfaceJump
        (fun y ↦ ⟪logSoundSpeedSq γGas (hPos t y) • flattenedGrad ψ t (hPos t) y +
          (Real.exp (hPos t y))⁻¹ • flattenedGrad ψ t (fun z ↦ ‖BPos t z‖ ^ 2 / 2) y, n⟫_ℝ)
        (fun y ↦ ⟪logSoundSpeedSq γGas (hNeg t y) • flattenedGrad ψ t (hNeg t) y +
          (Real.exp (hNeg t y))⁻¹ • flattenedGrad ψ t (fun z ↦ ‖BNeg t z‖ ^ 2 / 2) y, n⟫_ℝ) x =
        interfaceJump
          (fun y ↦ -2 * vPos t y 0 * vPos t y 1 * tangentialPartial2 0 1 (f t) x' -
            2 * vPos t y 0 * tangentialTimePartial 0 f t x' -
            2 * vPos t y 1 * tangentialTimePartial 1 f t x' -
            vPos t y 0 ^ 2 * tangentialPartial2 0 0 (f t) x' -
            vPos t y 1 ^ 2 * tangentialPartial2 1 1 (f t) x' +
            (Real.exp (hPos t y))⁻¹ * BPos t y 0 ^ 2 * tangentialPartial2 0 0 (f t) x' +
            (Real.exp (hPos t y))⁻¹ * BPos t y 1 ^ 2 * tangentialPartial2 1 1 (f t) x' +
            2 * (Real.exp (hPos t y))⁻¹ * BPos t y 0 * BPos t y 1 *
              tangentialPartial2 0 1 (f t) x')
          (fun y ↦ -2 * vNeg t y 0 * vNeg t y 1 * tangentialPartial2 0 1 (f t) x' -
            2 * vNeg t y 0 * tangentialTimePartial 0 f t x' -
            2 * vNeg t y 1 * tangentialTimePartial 1 f t x' -
            vNeg t y 0 ^ 2 * tangentialPartial2 0 0 (f t) x' -
            vNeg t y 1 ^ 2 * tangentialPartial2 1 1 (f t) x' +
            (Real.exp (hNeg t y))⁻¹ * BNeg t y 0 ^ 2 * tangentialPartial2 0 0 (f t) x' +
            (Real.exp (hNeg t y))⁻¹ * BNeg t y 1 ^ 2 * tangentialPartial2 1 1 (f t) x' +
            2 * (Real.exp (hNeg t y))⁻¹ * BNeg t y 0 * BNeg t y 1 *
              tangentialPartial2 0 1 (f t) x') x) := by
  have hψ : ContDiff ℝ 2 (Function.uncurry (frontExtension χ a f)) :=
    contDiff_uncurry_frontExtension hχ hf
  refine ⟨fun x hx ↦ flattened_logDensity_wave isOpen_upperHalfSpace hI ht hψ hhPos hvPos hBPos
      hx (hJPos x hx) hUpper,
    fun x hx ↦ flattened_logDensity_wave isOpen_lowerHalfSpace hI ht hψ hhNeg hvNeg hBNeg
      hx (hJNeg x hx) hLower,
    fun x hx ↦ flattened_mag_wave isOpen_upperHalfSpace hI ht hψ hhPos hvPos hBPos
      hx (hJPos x hx) hUpper,
    fun x hx ↦ flattened_mag_wave isOpen_lowerHalfSpace hI ht hψ hhNeg hvNeg hBNeg
      hx (hJNeg x hx) hLower,
    fun x hx ↦ by
      have hp := (hKH t ht x hx).2.1
      simp only [interfaceJump_def, Pi.sub_apply] at hp ⊢
      rwa [mul_comm γGas (hPos t x), mul_comm γGas (hNeg t x)],
    fun x hx ↦ flattened_normal_grad_jump hχ ha hI ht hf
      (hhPos.of_le (by norm_num)) (hvPos.of_le (by norm_num)) (hBPos.of_le (by norm_num))
      (hhNeg.of_le (by norm_num)) (hvNeg.of_le (by norm_num)) (hBNeg.of_le (by norm_num))
      hUpper hLower hKH hx⟩

end Papers.arxiv_2504_18303
