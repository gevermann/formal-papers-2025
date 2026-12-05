module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, "Improvement of
   Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and
   their theoretical analysis", arXiv:2503.11569 (v3), https://arxiv.org/abs/2503.11569v3, DOI:
   https://doi.org/10.1016/j.cam.2025.117055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11569.ShamlooMethod

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Existing DE-Sinc Collocation Method by John and Ogbonna (Section 3.2)

This module formalizes the double-exponential (`DE`) Sinc-collocation method of John and Ogbonna
described in Section 3.2 of Okayama (`arXiv:2503.11569v3`): the modified DE transformation
$\tilde{\psi}^{\mathrm{DE}}(x) = \frac{b-a}{2}\tanh\left(\frac{\pi}{4}\sinh x\right) +
\frac{b+a}{2}$, its inverse and derivative, the mesh step size $h = \log(4 d N / \alpha) / N$,
the discrete integral operators $\tilde{\mathcal{V}}_N^{\mathrm{DE}}$ and
$\tilde{\mathcal{K}}_N^{\mathrm{DE}}$, the approximate solution $u_N^{\mathrm{DE}}$ and
inconsistent collocation nodes $t_i^{\mathrm{DE}}$, the block-inconsistent matrices
$\tilde{E}_n^{\mathrm{DE}}$, $\tilde{V}_n^{\mathrm{DE}}$, $\tilde{K}_n^{\mathrm{DE}}$, and the
equivalence between the linear system and nodal collocation.

## Main declarations

* Modified DE transformation: `Papers.arxiv_2503_11569.tildeDEReal`,
  `Papers.arxiv_2503_11569.tildeDEInv`, `Papers.arxiv_2503_11569.tildeDEDeriv`,
  `Papers.arxiv_2503_11569.johnOgbonnaStepSize`.
* Discrete operators and basis: `Papers.arxiv_2503_11569.tildeVolDECLM`,
  `Papers.arxiv_2503_11569.tildeFredDECLM`, `Papers.arxiv_2503_11569.johnOgbonnaBasis`,
  `Papers.arxiv_2503_11569.johnOgbonnaDEApprox`, `Papers.arxiv_2503_11569.johnOgbonnaNode`.
* Block matrices and linear system: `Papers.arxiv_2503_11569.johnOgbonnaDEEMatrix`,
  `Papers.arxiv_2503_11569.johnOgbonnaDEVMatrix`,
  `Papers.arxiv_2503_11569.johnOgbonnaDEKMatrix`, `Papers.arxiv_2503_11569.johnOgbonnaDERHS`,
  `Papers.arxiv_2503_11569.johnOgbonnaDE_mulVec_apply`,
  `Papers.arxiv_2503_11569.johnOgbonnaDE_system_iff_collocation`.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* Section 3.2 (lines 775–919), approximate solution `\label{eq:uDEn}` (lines 803–807),
  inconsistent collocation nodes `\label{eq:inconsistent-points}` (lines 818–826), and linear
  system `\label{eq:linear-eq-JohnOgbo}` (lines 829–905).

## Formalization notes

In `VolterraFredholm.tex` (`arXiv:2503.11569v3`), Section 3.2:
* In the displayed definition of $\tilde{\mathcal{K}}_N^{\mathrm{DE}}$ (line 800), the kernel
  prints $k_1$ where $k_2$ (the Fredholm kernel) is intended; `tildeFredDECLM` and
  `johnOgbonnaDEKMatrix` use $k_2$ consistently.
* In the interior columns of $\tilde{V}_n^{\mathrm{DE}}$ and $\tilde{K}_n^{\mathrm{DE}}$
  (lines 857, 864, 868, 876, 882, 889, 895), the kernel subscripts print unsubscripted $k$ rather
  than $k_1$ (Volterra) and $k_2$ (Fredholm); `johnOgbonnaDEVMatrix` and `johnOgbonnaDEKMatrix`
  use $k_1$ and $k_2$ consistently.
-/

public section

namespace Papers.arxiv_2503_11569

open Filter Set Topology
open scoped Matrix

/-! ### 1. Modified Double-Exponential Transformation $\tilde{\psi}^{\mathrm{DE}}$ -/

/-- Modified real double-exponential transformation
$\tilde{\psi}^{\mathrm{DE}}(x) = \frac{b - a}{2}\tanh\left(\frac{\pi}{4}\sinh x\right) +
\frac{b + a}{2} = \psi^{\mathrm{SE}}\left(\frac{\pi}{2}\sinh x\right)$. -/
noncomputable def tildeDEReal (a b x : ℝ) : ℝ :=
  Sinc.seReal a b (Real.pi / 2 * Real.sinh x)

/-- Definitional expansion of `tildeDEReal`. -/
theorem tildeDEReal_def (a b x : ℝ) :
    tildeDEReal a b x = (b - a) / 2 * Real.tanh (Real.pi / 4 * Real.sinh x) + (b + a) / 2 := by
  unfold tildeDEReal; rw [Sinc.seReal_def]; ring_nf

/-- Real inverse $\{\tilde{\psi}^{\mathrm{DE}}\}^{-1}(t) =
\mathrm{arsinh}\left(\frac{2}{\pi}\log\frac{t - a}{b - t}\right)$ on $(a, b)$. -/
noncomputable def tildeDEInv (a b t : ℝ) : ℝ :=
  Real.arsinh (2 / Real.pi * Sinc.seInv a b t)

/-- Definitional expansion of `tildeDEInv`. -/
theorem tildeDEInv_def (a b t : ℝ) :
    tildeDEInv a b t = Real.arsinh (2 / Real.pi * Sinc.seInv a b t) := by rfl

/-- Real derivative $\{\tilde{\psi}^{\mathrm{DE}}\}'(x) =
\frac{\pi}{2}\cosh x \cdot (\psi^{\mathrm{SE}})'\left(\frac{\pi}{2}\sinh x\right)$. -/
noncomputable def tildeDEDeriv (a b x : ℝ) : ℝ :=
  Real.pi / 2 * Real.cosh x * Sinc.seDeriv a b (Real.pi / 2 * Real.sinh x)

/-- Definitional expansion of `tildeDEDeriv`. -/
theorem tildeDEDeriv_def (a b x : ℝ) :
    tildeDEDeriv a b x =
      Real.pi * (b - a) * Real.cosh x / (8 * Real.cosh (Real.pi / 4 * Real.sinh x) ^ 2) := by
  unfold tildeDEDeriv
  rw [Sinc.seDeriv_def, show Real.pi / 2 * Real.sinh x / 2 = Real.pi / 4 * Real.sinh x by ring]
  ring

/-- Real derivative `HasDerivAt` for `tildeDEReal`. -/
theorem hasDerivAt_tildeDEReal (a b x : ℝ) :
    HasDerivAt (tildeDEReal a b) (tildeDEDeriv a b x) x := by
  have hc : HasDerivAt (Sinc.seReal a b ∘ fun y : ℝ ↦ Real.pi / 2 * Real.sinh y)
      (tildeDEDeriv a b x) x :=
    ((Sinc.hasDerivAt_seReal a b (Real.pi / 2 * Real.sinh x)).comp x
      ((Real.hasDerivAt_sinh x).const_mul (Real.pi / 2))).congr_deriv
      (by unfold tildeDEDeriv; ring)
  rwa [show tildeDEReal a b = Sinc.seReal a b ∘ fun y : ℝ ↦ Real.pi / 2 * Real.sinh y from rfl]

/-- Continuity of `tildeDEReal` on `ℝ`. -/
theorem continuous_tildeDEReal (a b : ℝ) : Continuous (tildeDEReal a b) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_tildeDEReal a b x).continuousAt

/-- Mapping into `(a, b)`: `tildeDEReal a b x ∈ Set.Ioo a b` for `a < b`. -/
theorem tildeDEReal_mem_Ioo {a b : ℝ} (hab : a < b) (x : ℝ) :
    tildeDEReal a b x ∈ Set.Ioo a b :=
  Sinc.seReal_mem_Ioo hab (Real.pi / 2 * Real.sinh x)

/-- Right-inverse identity $\tilde{\psi}^{\mathrm{DE}}(\{\tilde{\psi}^{\mathrm{DE}}\}^{-1}(t)) = t$
on $(a, b)$. -/
theorem tildeDEReal_tildeDEInv {a b : ℝ} (hab : a < b) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    tildeDEReal a b (tildeDEInv a b t) = t := by
  rw [tildeDEReal, tildeDEInv_def, Real.sinh_arsinh,
    show Real.pi / 2 * (2 / Real.pi * Sinc.seInv a b t) = Sinc.seInv a b t by
      field_simp [Real.pi_ne_zero],
    Sinc.seReal_seInv hab ht]

/-- Left-inverse identity $\{\tilde{\psi}^{\mathrm{DE}}\}^{-1}(\tilde{\psi}^{\mathrm{DE}}(x)) = x$
on $\mathbb{R}$. -/
theorem tildeDEInv_tildeDEReal {a b : ℝ} (hab : a < b) (x : ℝ) :
    tildeDEInv a b (tildeDEReal a b x) = x := by
  rw [tildeDEInv_def, tildeDEReal, Sinc.seInv_seReal hab,
    show 2 / Real.pi * (Real.pi / 2 * Real.sinh x) = Real.sinh x by
      field_simp [Real.pi_ne_zero],
    Real.arsinh_sinh]

/-- Left-endpoint divergence $\lim_{t \to a^+} \{\tilde{\psi}^{\mathrm{DE}}\}^{-1}(t) = -\infty$. -/
theorem tendsto_tildeDEInv_nhdsGT {a b : ℝ} (hab : a < b) :
    Tendsto (tildeDEInv a b) (𝓝[>] a) atBot := by
  have h1 : Tendsto (fun t : ℝ ↦ 2 / Real.pi * Sinc.seInv a b t) (𝓝[>] a) atBot :=
    (Sinc.tendsto_seInv_nhdsGT hab).const_mul_atBot (div_pos two_pos Real.pi_pos)
  have h2 : Tendsto Real.arsinh atBot atBot :=
    (tendsto_neg_atTop_atBot.comp ((Real.arsinh_strictMono.monotone.tendsto_atTop_atTop
      fun M ↦ ⟨Real.sinh M, (Real.arsinh_sinh M).ge⟩).comp tendsto_neg_atBot_atTop)).congr
      fun x ↦ by simp [Real.arsinh_neg]
  exact (h2.comp h1).congr fun t ↦ (tildeDEInv_def a b t).symm

/-- Right-endpoint divergence
$\lim_{t \to b^-} \{\tilde{\psi}^{\mathrm{DE}}\}^{-1}(t) = +\infty$. -/
theorem tendsto_tildeDEInv_nhdsLT {a b : ℝ} (hab : a < b) :
    Tendsto (tildeDEInv a b) (𝓝[<] b) atTop := by
  have h1 : Tendsto (fun t : ℝ ↦ 2 / Real.pi * Sinc.seInv a b t) (𝓝[<] b) atTop :=
    (Sinc.tendsto_seInv_nhdsLT hab).const_mul_atTop (div_pos two_pos Real.pi_pos)
  have h2 : Tendsto Real.arsinh atTop atTop :=
    Real.arsinh_strictMono.monotone.tendsto_atTop_atTop
      fun M ↦ ⟨Real.sinh M, (Real.arsinh_sinh M).ge⟩
  exact (h2.comp h1).congr fun t ↦ (tildeDEInv_def a b t).symm

/-- Strict positivity of `tildeDEDeriv a b x` for `a < b`. -/
theorem tildeDEDeriv_pos {a b : ℝ} (hab : a < b) (x : ℝ) : 0 < tildeDEDeriv a b x := by
  unfold tildeDEDeriv
  exact mul_pos (mul_pos (div_pos Real.pi_pos two_pos) (Real.cosh_pos x))
    (Sinc.seDeriv_pos hab _)

/-- Mesh step size $h = \log(4 d N / \alpha) / N$ used by John and Ogbonna. -/
noncomputable def johnOgbonnaStepSize (d α : ℝ) (N : ℕ) : ℝ := Real.log (4 * d * N / α) / N

/-- Definitional expansion of `johnOgbonnaStepSize`. -/
theorem johnOgbonnaStepSize_def (d α : ℝ) (N : ℕ) :
    johnOgbonnaStepSize d α N = Real.log (4 * d * N / α) / N := by rfl

/-- Positivity of `johnOgbonnaStepSize` when `1 ≤ N` and `1 < 4 * d * N / α`. -/
theorem johnOgbonnaStepSize_pos {d α : ℝ} {N : ℕ} (hN : 1 ≤ N) (hlog : 1 < 4 * d * N / α) :
    0 < johnOgbonnaStepSize d α N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [johnOgbonnaStepSize_def]
  exact div_pos (Real.log_pos hlog) hNpos

/-! ### 2. Operators $\tilde{\mathcal{V}}_N^{\mathrm{DE}}$, $\tilde{\mathcal{K}}_N^{\mathrm{DE}}$,
Basis, Approximate Solution, and Inconsistent Nodes -/

/-- John–Ogbonna discrete DE-Sinc Volterra operator $\tilde{\mathcal{V}}_N^{\mathrm{DE}}$
on `C(Set.Icc a b, ℂ)`. -/
noncomputable def tildeVolDECLM {a b : ℝ} (hab : a < b) (k₁ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) : C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) :=
  discreteVolterraCLM hab (continuous_tildeDEReal a b) (tildeDEReal_mem_Ioo hab)
    (fun _ ht ↦ tildeDEReal_tildeDEInv hab ht) (tildeDEInv_tildeDEReal hab)
    (tendsto_tildeDEInv_nhdsGT hab) (tendsto_tildeDEInv_nhdsLT hab)
    (tildeDEDeriv a b) k₁ hk₁ N hh

/-- Definitional expansion of `tildeVolDECLM`. -/
theorem tildeVolDECLM_def {a b : ℝ} (hab : a < b) (k₁ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) :
    tildeVolDECLM hab k₁ hk₁ N hh =
      discreteVolterraCLM hab (continuous_tildeDEReal a b) (tildeDEReal_mem_Ioo hab)
        (fun _ ht ↦ tildeDEReal_tildeDEInv hab ht) (tildeDEInv_tildeDEReal hab)
        (tendsto_tildeDEInv_nhdsGT hab) (tendsto_tildeDEInv_nhdsLT hab)
        (tildeDEDeriv a b) k₁ hk₁ N hh := by rfl

@[simp, grind =] theorem tildeVolDECLM_apply_left {a b : ℝ} (hab : a < b) (k₁ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (f : C(Set.Icc a b, ℂ)) :
    tildeVolDECLM hab k₁ hk₁ N hh f ⟨a, le_rfl, hab.le⟩ = 0 := by
  rw [tildeVolDECLM_def, discreteVolterraCLM_apply_left]

@[simp, grind =] theorem tildeVolDECLM_apply_right {a b : ℝ} (hab : a < b) (k₁ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (f : C(Set.Icc a b, ℂ)) :
    tildeVolDECLM hab k₁ hk₁ N hh f ⟨b, hab.le, le_rfl⟩ =
      ∑ j : Finset.Icc (-(N : ℤ)) N,
        k₁ (b : ℂ) (tildeDEReal a b ((j : ℤ) * h)) *
          f (Sinc.genSincNode (tildeDEReal_mem_Ioo hab) N h j) *
          (tildeDEDeriv a b ((j : ℤ) * h) : ℂ) * (h : ℂ) := by
  rw [tildeVolDECLM_def, discreteVolterraCLM_apply_right]

@[simp, grind =] theorem tildeVolDECLM_apply_node {a b : ℝ} (hab : a < b) (k₁ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (f : C(Set.Icc a b, ℂ)) (i : Finset.Icc (-(N : ℤ)) N) :
    tildeVolDECLM hab k₁ hk₁ N hh f (Sinc.genSincNode (tildeDEReal_mem_Ioo hab) N h i) =
      ∑ j : Finset.Icc (-(N : ℤ)) N,
        k₁ (tildeDEReal a b ((i : ℤ) * h)) (tildeDEReal a b ((j : ℤ) * h)) *
          f (Sinc.genSincNode (tildeDEReal_mem_Ioo hab) N h j) *
          (tildeDEDeriv a b ((j : ℤ) * h) : ℂ) *
          (Sinc.indefBasis (j : ℤ) h ((i : ℤ) * h) : ℂ) := by
  rw [tildeVolDECLM_def, discreteVolterraCLM_apply_node]

/-- John–Ogbonna discrete DE-Sinc Fredholm operator $\tilde{\mathcal{K}}_N^{\mathrm{DE}}$
on `C(Set.Icc a b, ℂ)`. -/
noncomputable def tildeFredDECLM {a b : ℝ} (hab : a < b) (k₂ : ℂ → ℂ → ℂ)
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) (h : ℝ) : C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) :=
  discreteFredholmCLM (tildeDEReal_mem_Ioo hab) (tildeDEDeriv a b) k₂ hk₂ N h

/-- Definitional expansion of `tildeFredDECLM`. -/
theorem tildeFredDECLM_def {a b : ℝ} (hab : a < b) (k₂ : ℂ → ℂ → ℂ)
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) (h : ℝ) :
    tildeFredDECLM hab k₂ hk₂ N h =
      discreteFredholmCLM (tildeDEReal_mem_Ioo hab) (tildeDEDeriv a b) k₂ hk₂ N h := by rfl

@[simp, grind =] theorem tildeFredDECLM_apply {a b : ℝ} (hab : a < b) (k₂ : ℂ → ℂ → ℂ)
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) (h : ℝ) (f : C(Set.Icc a b, ℂ)) (t : Set.Icc a b) :
    tildeFredDECLM hab k₂ hk₂ N h f t =
      (h : ℂ) * ∑ j : Finset.Icc (-(N : ℤ)) N,
        k₂ (t : ℝ) (tildeDEReal a b ((j : ℤ) * h)) *
          f (Sinc.genSincNode (tildeDEReal_mem_Ioo hab) N h j) *
          (tildeDEDeriv a b ((j : ℤ) * h) : ℂ) := by
  rw [tildeFredDECLM_def, discreteFredholmCLM_apply]

/-- John–Ogbonna DE-Sinc basis on `[a, b]`: $\omega_a$ at $j = -N$, $\omega_b$ at $j = N$,
and $S(j, h) \circ \{\tilde{\psi}^{\mathrm{DE}}\}^{-1}$ for $-N < j < N$. -/
noncomputable def johnOgbonnaBasis {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (j : Finset.Icc (-(N : ℤ)) N) : C(Set.Icc a b, ℂ) :=
  if (j : ℤ) = -(N : ℤ) then omegaLeftIcc a b
  else if (j : ℤ) = (N : ℤ) then omegaRightIcc a b
  else Sinc.genSincBasis ℂ hab (continuous_tildeDEReal a b) (tildeDEReal_mem_Ioo hab)
    (fun _ ht ↦ tildeDEReal_tildeDEInv hab ht) (tildeDEInv_tildeDEReal hab)
    (tendsto_tildeDEInv_nhdsGT hab) (tendsto_tildeDEInv_nhdsLT hab) N hh j

/-- Definitional expansion of `johnOgbonnaBasis`. -/
theorem johnOgbonnaBasis_def {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (j : Finset.Icc (-(N : ℤ)) N) :
    johnOgbonnaBasis hab N hh j =
      if (j : ℤ) = -(N : ℤ) then omegaLeftIcc a b
      else if (j : ℤ) = (N : ℤ) then omegaRightIcc a b
      else Sinc.genSincBasis ℂ hab (continuous_tildeDEReal a b) (tildeDEReal_mem_Ioo hab)
        (fun _ ht ↦ tildeDEReal_tildeDEInv hab ht) (tildeDEInv_tildeDEReal hab)
        (tendsto_tildeDEInv_nhdsGT hab) (tendsto_tildeDEInv_nhdsLT hab) N hh j := by rfl

@[simp, grind =] theorem johnOgbonnaBasis_apply_left {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ}
    (hh : 0 < h) (j : Finset.Icc (-(N : ℤ)) N) :
    johnOgbonnaBasis hab N hh j ⟨a, le_rfl, hab.le⟩ =
      if (j : ℤ) = -(N : ℤ) then 1 else 0 := by
  rw [johnOgbonnaBasis_def]
  split_ifs with hL hR
  · exact omegaLeftIcc_apply_left hab
  · exact omegaRightIcc_apply_left hab
  · rw [Sinc.genSincBasis_apply_left]
    have hne : j ≠ ⟨-(N : ℤ), by simp⟩ := fun h' ↦ hL (congrArg Subtype.val h')
    simp [hne]

@[simp, grind =] theorem johnOgbonnaBasis_apply_right {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {h : ℝ} (hh : 0 < h) (j : Finset.Icc (-(N : ℤ)) N) :
    johnOgbonnaBasis hab N hh j ⟨b, hab.le, le_rfl⟩ =
      if (j : ℤ) = (N : ℤ) then 1 else 0 := by
  rw [johnOgbonnaBasis_def]
  have hneN : -(N : ℤ) ≠ (N : ℤ) := by omega
  by_cases hL : (j : ℤ) = -(N : ℤ)
  · simp only [hL, ↓reduceIte, omegaLeftIcc_apply_right hab, hneN]
  · by_cases hR : (j : ℤ) = (N : ℤ)
    · simp only [hL, ↓reduceIte]; simp only [hR, ↓reduceIte, omegaRightIcc_apply_right hab]
    · simp only [hL, ↓reduceIte]; simp only [hR, ↓reduceIte]
      rw [Sinc.genSincBasis_apply_right]
      have hne : j ≠ ⟨(N : ℤ), by simp⟩ := fun h' ↦ hR (congrArg Subtype.val h')
      simp [hne]

@[simp, grind =] theorem johnOgbonnaBasis_apply_tildeNode {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ}
    (hh : 0 < h) (i j : Finset.Icc (-(N : ℤ)) N) :
    johnOgbonnaBasis hab N hh j (Sinc.genSincNode (tildeDEReal_mem_Ioo hab) N h i) =
      if (j : ℤ) = -(N : ℤ) then
        (((b - tildeDEReal a b ((i : ℤ) * h)) / (b - a) : ℝ) : ℂ)
      else if (j : ℤ) = (N : ℤ) then
        (((tildeDEReal a b ((i : ℤ) * h) - a) / (b - a) : ℝ) : ℂ)
      else if i = j then 1 else 0 := by
  rw [johnOgbonnaBasis_def]
  by_cases hL : (j : ℤ) = -(N : ℤ)
  · simp only [hL, ↓reduceIte, omegaLeftIcc_apply, Sinc.genSincNode_val]
  · by_cases hR : (j : ℤ) = (N : ℤ)
    · simp only [hL, ↓reduceIte]
      simp only [hR, ↓reduceIte, omegaRightIcc_apply, Sinc.genSincNode_val]
    · simp only [hL, ↓reduceIte]; simp only [hR, ↓reduceIte]
      exact Sinc.genSincBasis_node ℂ hab (continuous_tildeDEReal a b) (tildeDEReal_mem_Ioo hab)
        (fun _ ht ↦ tildeDEReal_tildeDEInv hab ht) (tildeDEInv_tildeDEReal hab)
        (tendsto_tildeDEInv_nhdsGT hab) (tendsto_tildeDEInv_nhdsLT hab) N hh i j

/-- John–Ogbonna DE-Sinc approximate solution $u_N^{\mathrm{DE}}$ expanded in
`johnOgbonnaBasis`. -/
noncomputable def johnOgbonnaDEApprox {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (c : Finset.Icc (-(N : ℤ)) N → ℂ) : C(Set.Icc a b, ℂ) :=
  IntegralEquation.cardinalExpand (johnOgbonnaBasis hab N hh) c

/-- Definitional expansion of `johnOgbonnaDEApprox`. -/
theorem johnOgbonnaDEApprox_def {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (c : Finset.Icc (-(N : ℤ)) N → ℂ) :
    johnOgbonnaDEApprox hab N hh c =
      IntegralEquation.cardinalExpand (johnOgbonnaBasis hab N hh) c := by rfl

@[simp, grind =] theorem johnOgbonnaDEApprox_apply {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ}
    (hh : 0 < h) (c : Finset.Icc (-(N : ℤ)) N → ℂ) (t : Set.Icc a b) :
    johnOgbonnaDEApprox hab N hh c t =
      ∑ j : Finset.Icc (-(N : ℤ)) N, c j * johnOgbonnaBasis hab N hh j t := by
  rw [johnOgbonnaDEApprox_def, IntegralEquation.cardinalExpand_apply]

/-- Interior expansion of `johnOgbonnaDEApprox` on `(a, b)` matching the endpoint-augmented DE
Sinc formula. -/
theorem johnOgbonnaDEApprox_apply_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) {h : ℝ}
    (hh : 0 < h) (c : Finset.Icc (-(N : ℤ)) N → ℂ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    johnOgbonnaDEApprox hab N hh c ⟨t, ht.1.le, ht.2.le⟩ =
      c ⟨-(N : ℤ), by simp⟩ * (((b - t) / (b - a) : ℝ) : ℂ) +
        (∑ j ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).attach,
          c ⟨j.1, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp j.2).1],
            by linarith [(Finset.mem_Icc.mp j.2).2]⟩⟩ *
            (Sinc.basis j.1 h (tildeDEInv a b t) : ℂ)) +
        c ⟨(N : ℤ), by simp⟩ * (((t - a) / (b - a) : ℝ) : ℂ) := by
  rw [johnOgbonnaDEApprox_apply, sum_Icc_split_endpoints hN]
  have hneN : -(N : ℤ) ≠ (N : ℤ) := by omega
  congr 1
  · congr 1
    · rw [johnOgbonnaBasis_def]; simp
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [johnOgbonnaBasis_def]
      have hj := Finset.mem_Icc.mp j.2
      have hL : (j.1 : ℤ) ≠ -(N : ℤ) := by omega
      have hR : (j.1 : ℤ) ≠ (N : ℤ) := by omega
      simp only [hL, ↓reduceIte]
      simp only [hR, ↓reduceIte]
      rw [Sinc.genSincBasis_apply_Ioo _ _ _ _ _ _ _ _ _ _ _ ht]
      simp [hL, hR]
  · rw [johnOgbonnaBasis_def]; simp [hneN.symm]

/-- Inconsistent John–Ogbonna collocation nodes $t_i^{\mathrm{DE}} \in [a, b]$: $a$ at $i = -N$,
$b$ at $i = N$, and $\tilde{\psi}^{\mathrm{DE}}(i h)$ for $-N < i < N$. -/
noncomputable def johnOgbonnaNode {a b : ℝ} (hab : a < b) (N : ℕ) (h : ℝ)
    (i : Finset.Icc (-(N : ℤ)) N) : Set.Icc a b :=
  if (i : ℤ) = -(N : ℤ) then ⟨a, le_rfl, hab.le⟩
  else if (i : ℤ) = (N : ℤ) then ⟨b, hab.le, le_rfl⟩
  else Sinc.genSincNode (tildeDEReal_mem_Ioo hab) N h i

/-- Definitional expansion of `johnOgbonnaNode`. -/
theorem johnOgbonnaNode_def {a b : ℝ} (hab : a < b) (N : ℕ) (h : ℝ)
    (i : Finset.Icc (-(N : ℤ)) N) :
    johnOgbonnaNode hab N h i =
      if (i : ℤ) = -(N : ℤ) then ⟨a, le_rfl, hab.le⟩
      else if (i : ℤ) = (N : ℤ) then ⟨b, hab.le, le_rfl⟩
      else Sinc.genSincNode (tildeDEReal_mem_Ioo hab) N h i := by rfl

@[simp, grind =] theorem johnOgbonnaNode_left {a b : ℝ} (hab : a < b) (N : ℕ) (h : ℝ) :
    johnOgbonnaNode hab N h ⟨-(N : ℤ), by simp⟩ = ⟨a, le_rfl, hab.le⟩ := by
  rw [johnOgbonnaNode_def]; simp

@[simp, grind =] theorem johnOgbonnaNode_right {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (h : ℝ) :
    johnOgbonnaNode hab N h ⟨(N : ℤ), by simp⟩ = ⟨b, hab.le, le_rfl⟩ := by
  have hne : (N : ℤ) ≠ -(N : ℤ) := by omega
  rw [johnOgbonnaNode_def]; simp [hne]

theorem johnOgbonnaNode_interior {a b : ℝ} (hab : a < b) (N : ℕ) (h : ℝ)
    {i : Finset.Icc (-(N : ℤ)) N} (hiL : (i : ℤ) ≠ -(N : ℤ)) (hiR : (i : ℤ) ≠ (N : ℤ)) :
    johnOgbonnaNode hab N h i = Sinc.genSincNode (tildeDEReal_mem_Ioo hab) N h i := by
  rw [johnOgbonnaNode_def]; simp [hiL, hiR]

/-! ### 3. Block-Inconsistent Matrices and Linear System Equivalence -/

/-- John–Ogbonna collocation matrix $\tilde{E}_n^{\mathrm{DE}}$ whose `(i, j)` entry is
`johnOgbonnaBasis j` evaluated at the inconsistent node `t_i^{DE}`. -/
noncomputable def johnOgbonnaDEEMatrix {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h) :
    Matrix (Finset.Icc (-(N : ℤ)) N) (Finset.Icc (-(N : ℤ)) N) ℂ :=
  Matrix.of fun i j ↦ johnOgbonnaBasis hab N hh j (johnOgbonnaNode hab N h i)

/-- Definitional entry formula for `johnOgbonnaDEEMatrix`. -/
theorem johnOgbonnaDEEMatrix_def {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (i j : Finset.Icc (-(N : ℤ)) N) :
    johnOgbonnaDEEMatrix hab N hh i j =
      johnOgbonnaBasis hab N hh j (johnOgbonnaNode hab N h i) := by
  unfold johnOgbonnaDEEMatrix; rfl

@[simp, grind =] theorem johnOgbonnaDEEMatrix_apply {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ}
    (hh : 0 < h) (i j : Finset.Icc (-(N : ℤ)) N) :
    johnOgbonnaDEEMatrix hab N hh i j =
      johnOgbonnaBasis hab N hh j (johnOgbonnaNode hab N h i) :=
  johnOgbonnaDEEMatrix_def hab N hh i j

/-- Explicit block-matrix entry formula for $\tilde{E}_n^{\mathrm{DE}}$ (`1 ≤ N`). -/
theorem johnOgbonnaDEEMatrix_entry {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) {h : ℝ}
    (hh : 0 < h) (i j : Finset.Icc (-(N : ℤ)) N) :
    johnOgbonnaDEEMatrix hab N hh i j =
      if (i : ℤ) = -(N : ℤ) then if (j : ℤ) = -(N : ℤ) then 1 else 0
      else if (i : ℤ) = (N : ℤ) then if (j : ℤ) = (N : ℤ) then 1 else 0
      else if (j : ℤ) = -(N : ℤ) then
        (((b - tildeDEReal a b ((i : ℤ) * h)) / (b - a) : ℝ) : ℂ)
      else if (j : ℤ) = (N : ℤ) then
        (((tildeDEReal a b ((i : ℤ) * h) - a) / (b - a) : ℝ) : ℂ)
      else if i = j then 1 else 0 := by
  rw [johnOgbonnaDEEMatrix_apply]
  by_cases hiL : (i : ℤ) = -(N : ℤ)
  · simp only [hiL, ↓reduceIte]
    have hi_eq : i = ⟨-(N : ℤ), by simp⟩ := Subtype.ext hiL
    rw [hi_eq, johnOgbonnaNode_left, johnOgbonnaBasis_apply_left]
  · simp only [hiL, ↓reduceIte]
    by_cases hiR : (i : ℤ) = (N : ℤ)
    · simp only [hiR, ↓reduceIte]
      have hi_eq : i = ⟨(N : ℤ), by simp⟩ := Subtype.ext hiR
      rw [hi_eq, johnOgbonnaNode_right hab hN, johnOgbonnaBasis_apply_right hab hN]
    · simp only [hiR, ↓reduceIte]
      rw [johnOgbonnaNode_interior hab N h hiL hiR, johnOgbonnaBasis_apply_tildeNode]

/-- John–Ogbonna Volterra collocation matrix $\tilde{V}_n^{\mathrm{DE}}$. -/
noncomputable def johnOgbonnaDEVMatrix {a b : ℝ} (hab : a < b) (k₁ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) :
    Matrix (Finset.Icc (-(N : ℤ)) N) (Finset.Icc (-(N : ℤ)) N) ℂ :=
  Matrix.of fun i j ↦
    tildeVolDECLM hab k₁ hk₁ N hh (johnOgbonnaBasis hab N hh j) (johnOgbonnaNode hab N h i)

/-- Definitional entry formula for `johnOgbonnaDEVMatrix`. -/
theorem johnOgbonnaDEVMatrix_def {a b : ℝ} (hab : a < b) (k₁ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (i j : Finset.Icc (-(N : ℤ)) N) :
    johnOgbonnaDEVMatrix hab k₁ hk₁ N hh i j =
      tildeVolDECLM hab k₁ hk₁ N hh (johnOgbonnaBasis hab N hh j) (johnOgbonnaNode hab N h i) := by
  unfold johnOgbonnaDEVMatrix; rfl

@[simp, grind =] theorem johnOgbonnaDEVMatrix_apply {a b : ℝ} (hab : a < b) (k₁ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (i j : Finset.Icc (-(N : ℤ)) N) :
    johnOgbonnaDEVMatrix hab k₁ hk₁ N hh i j =
      tildeVolDECLM hab k₁ hk₁ N hh (johnOgbonnaBasis hab N hh j) (johnOgbonnaNode hab N h i) :=
  johnOgbonnaDEVMatrix_def hab k₁ hk₁ N hh i j

/-- Explicit block-matrix entry formula for $\tilde{V}_n^{\mathrm{DE}}$ (`1 ≤ N`): row `-N` is
identically `0`, endpoint columns apply `tildeVolDECLM` to $\omega_a$ and $\omega_b$, row `N`
interior columns collapse to `k₁ b t_j * ψ'(j h) * h`, and interior entries reduce to
`discreteVolterraMatrix`. -/
theorem johnOgbonnaDEVMatrix_entry {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (k₁ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    {h : ℝ} (hh : 0 < h) (i j : Finset.Icc (-(N : ℤ)) N) :
    johnOgbonnaDEVMatrix hab k₁ hk₁ N hh i j =
      if (i : ℤ) = -(N : ℤ) then 0
      else if (j : ℤ) = -(N : ℤ) then
        tildeVolDECLM hab k₁ hk₁ N hh (omegaLeftIcc a b) (johnOgbonnaNode hab N h i)
      else if (j : ℤ) = (N : ℤ) then
        tildeVolDECLM hab k₁ hk₁ N hh (omegaRightIcc a b) (johnOgbonnaNode hab N h i)
      else if (i : ℤ) = (N : ℤ) then
        k₁ (b : ℂ) (tildeDEReal a b ((j : ℤ) * h)) *
          (tildeDEDeriv a b ((j : ℤ) * h) : ℂ) * (h : ℂ)
      else discreteVolterraMatrix (tildeDEReal a b) (tildeDEDeriv a b) k₁ N h i j := by
  rw [johnOgbonnaDEVMatrix_apply]
  by_cases hiL : (i : ℤ) = -(N : ℤ)
  · simp only [hiL, ↓reduceIte]
    have hi_eq : i = ⟨-(N : ℤ), by simp⟩ := Subtype.ext hiL
    rw [hi_eq, johnOgbonnaNode_left, tildeVolDECLM_apply_left]
  · simp only [hiL, ↓reduceIte]
    by_cases hjL : (j : ℤ) = -(N : ℤ)
    · simp only [hjL, ↓reduceIte]; rw [johnOgbonnaBasis_def]; simp only [hjL, ↓reduceIte]
    · simp only [hjL, ↓reduceIte]
      by_cases hjR : (j : ℤ) = (N : ℤ)
      · simp only [hjR, ↓reduceIte]
        rw [johnOgbonnaBasis_def]
        simp only [hjL, ↓reduceIte]; simp only [hjR, ↓reduceIte]
      · simp only [hjR, ↓reduceIte]
        by_cases hiR : (i : ℤ) = (N : ℤ)
        · simp only [hiR, ↓reduceIte]
          have hi_eq : i = ⟨(N : ℤ), by simp⟩ := Subtype.ext hiR
          rw [hi_eq, johnOgbonnaNode_right hab hN, tildeVolDECLM_apply_right]
          have hterm : ∀ r : Finset.Icc (-(N : ℤ)) N,
              k₁ (b : ℂ) (tildeDEReal a b ((r : ℤ) * h)) *
                johnOgbonnaBasis hab N hh j
                  (Sinc.genSincNode (tildeDEReal_mem_Ioo hab) N h r) *
                (tildeDEDeriv a b ((r : ℤ) * h) : ℂ) * (h : ℂ) =
              if r = j then
                k₁ (b : ℂ) (tildeDEReal a b ((j : ℤ) * h)) *
                  (tildeDEDeriv a b ((j : ℤ) * h) : ℂ) * (h : ℂ)
              else 0 := fun r ↦ by
            rw [johnOgbonnaBasis_apply_tildeNode]
            simp only [hjL, ↓reduceIte]; simp only [hjR, ↓reduceIte]
            split_ifs with hrj
            · subst hrj; ring
            · simp
          simp_rw [hterm]; simp
        · simp only [hiR, ↓reduceIte]
          rw [johnOgbonnaNode_interior hab N h hiL hiR, tildeVolDECLM_apply_node,
            discreteVolterraMatrix_apply]
          have hterm : ∀ r : Finset.Icc (-(N : ℤ)) N,
              k₁ (tildeDEReal a b ((i : ℤ) * h)) (tildeDEReal a b ((r : ℤ) * h)) *
                johnOgbonnaBasis hab N hh j
                  (Sinc.genSincNode (tildeDEReal_mem_Ioo hab) N h r) *
                (tildeDEDeriv a b ((r : ℤ) * h) : ℂ) *
                (Sinc.indefBasis (r : ℤ) h ((i : ℤ) * h) : ℂ) =
              if r = j then
                k₁ (tildeDEReal a b ((i : ℤ) * h)) (tildeDEReal a b ((j : ℤ) * h)) *
                  (tildeDEDeriv a b ((j : ℤ) * h) : ℂ) *
                  (Sinc.indefBasis (j : ℤ) h ((i : ℤ) * h) : ℂ)
              else 0 := fun r ↦ by
            rw [johnOgbonnaBasis_apply_tildeNode]
            simp only [hjL, ↓reduceIte]; simp only [hjR, ↓reduceIte]
            split_ifs with hrj
            · subst hrj; ring
            · simp
          simp_rw [hterm]; simp

/-- John–Ogbonna Fredholm collocation matrix $\tilde{K}_n^{\mathrm{DE}}$. -/
noncomputable def johnOgbonnaDEKMatrix {a b : ℝ} (hab : a < b) (k₂ : ℂ → ℂ → ℂ)
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) :
    Matrix (Finset.Icc (-(N : ℤ)) N) (Finset.Icc (-(N : ℤ)) N) ℂ :=
  Matrix.of fun i j ↦
    tildeFredDECLM hab k₂ hk₂ N h (johnOgbonnaBasis hab N hh j) (johnOgbonnaNode hab N h i)

/-- Definitional entry formula for `johnOgbonnaDEKMatrix`. -/
theorem johnOgbonnaDEKMatrix_def {a b : ℝ} (hab : a < b) (k₂ : ℂ → ℂ → ℂ)
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (i j : Finset.Icc (-(N : ℤ)) N) :
    johnOgbonnaDEKMatrix hab k₂ hk₂ N hh i j =
      tildeFredDECLM hab k₂ hk₂ N h (johnOgbonnaBasis hab N hh j) (johnOgbonnaNode hab N h i) := by
  unfold johnOgbonnaDEKMatrix; rfl

@[simp, grind =] theorem johnOgbonnaDEKMatrix_apply {a b : ℝ} (hab : a < b) (k₂ : ℂ → ℂ → ℂ)
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (i j : Finset.Icc (-(N : ℤ)) N) :
    johnOgbonnaDEKMatrix hab k₂ hk₂ N hh i j =
      tildeFredDECLM hab k₂ hk₂ N h (johnOgbonnaBasis hab N hh j) (johnOgbonnaNode hab N h i) :=
  johnOgbonnaDEKMatrix_def hab k₂ hk₂ N hh i j

/-- Explicit column-wise entry formula for $\tilde{K}_n^{\mathrm{DE}}$: endpoint columns apply
`tildeFredDECLM` to $\omega_a$ and $\omega_b$, while interior columns equal
`h * k₂(t_i^{DE}, t_j^{DE}) * {\tilde{\psi}^{DE}}'(j h)`. -/
theorem johnOgbonnaDEKMatrix_entry {a b : ℝ} (hab : a < b) (k₂ : ℂ → ℂ → ℂ)
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (i j : Finset.Icc (-(N : ℤ)) N) :
    johnOgbonnaDEKMatrix hab k₂ hk₂ N hh i j =
      if (j : ℤ) = -(N : ℤ) then
        tildeFredDECLM hab k₂ hk₂ N h (omegaLeftIcc a b) (johnOgbonnaNode hab N h i)
      else if (j : ℤ) = (N : ℤ) then
        tildeFredDECLM hab k₂ hk₂ N h (omegaRightIcc a b) (johnOgbonnaNode hab N h i)
      else
        k₂ (johnOgbonnaNode hab N h i : ℝ) (tildeDEReal a b ((j : ℤ) * h)) *
          (tildeDEDeriv a b ((j : ℤ) * h) : ℂ) * (h : ℂ) := by
  rw [johnOgbonnaDEKMatrix_apply]
  split_ifs with hL hR
  · rw [johnOgbonnaBasis_def]; simp only [hL, ↓reduceIte]
  · rw [johnOgbonnaBasis_def]; simp only [hL, ↓reduceIte]; simp only [hR, ↓reduceIte]
  · rw [tildeFredDECLM_apply]
    have hterm : ∀ r : Finset.Icc (-(N : ℤ)) N,
        k₂ (johnOgbonnaNode hab N h i : ℝ) (tildeDEReal a b ((r : ℤ) * h)) *
          johnOgbonnaBasis hab N hh j
            (Sinc.genSincNode (tildeDEReal_mem_Ioo hab) N h r) *
          (tildeDEDeriv a b ((r : ℤ) * h) : ℂ) =
        if r = j then
          k₂ (johnOgbonnaNode hab N h i : ℝ) (tildeDEReal a b ((j : ℤ) * h)) *
            (tildeDEDeriv a b ((j : ℤ) * h) : ℂ)
        else 0 := fun r ↦ by
      rw [johnOgbonnaBasis_apply_tildeNode]
      simp only [hL, hR, ↓reduceIte]
      split_ifs with hrj
      · subst hrj; ring
      · simp
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- Right-hand side vector $\tilde{\mathbf{g}}_n^{\mathrm{DE}}$ evaluated at the inconsistent
nodes `johnOgbonnaNode`. -/
noncomputable def johnOgbonnaDERHS {a b : ℝ} (hab : a < b) (g : C(Set.Icc a b, ℂ))
    (N : ℕ) (h : ℝ) : Finset.Icc (-(N : ℤ)) N → ℂ :=
  fun i ↦ g (johnOgbonnaNode hab N h i)

/-- Definitional entry formula for `johnOgbonnaDERHS`. -/
theorem johnOgbonnaDERHS_def {a b : ℝ} (hab : a < b) (g : C(Set.Icc a b, ℂ))
    (N : ℕ) (h : ℝ) (i : Finset.Icc (-(N : ℤ)) N) :
    johnOgbonnaDERHS hab g N h i = g (johnOgbonnaNode hab N h i) := by rfl

@[simp, grind =] theorem johnOgbonnaDERHS_apply {a b : ℝ} (hab : a < b) (g : C(Set.Icc a b, ℂ))
    (N : ℕ) (h : ℝ) (i : Finset.Icc (-(N : ℤ)) N) :
    johnOgbonnaDERHS hab g N h i = g (johnOgbonnaNode hab N h i) := by rfl

/-- Action of the John–Ogbonna system matrix on a coefficient vector `c` equals evaluation of
the collocation residual applied to `johnOgbonnaDEApprox c` at `johnOgbonnaNode`. -/
theorem johnOgbonnaDE_mulVec_apply {a b : ℝ} (hab : a < b) (k₁ k₂ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (c : Finset.Icc (-(N : ℤ)) N → ℂ)
    (i : Finset.Icc (-(N : ℤ)) N) :
    ((johnOgbonnaDEEMatrix hab N hh - johnOgbonnaDEVMatrix hab k₁ hk₁ N hh -
        johnOgbonnaDEKMatrix hab k₂ hk₂ N hh) *ᵥ c) i =
      (johnOgbonnaDEApprox hab N hh c -
        tildeVolDECLM hab k₁ hk₁ N hh (johnOgbonnaDEApprox hab N hh c) -
        tildeFredDECLM hab k₂ hk₂ N h (johnOgbonnaDEApprox hab N hh c))
        (johnOgbonnaNode hab N h i) := by
  have hexp : johnOgbonnaDEApprox hab N hh c =
      ∑ j : Finset.Icc (-(N : ℤ)) N, c j • johnOgbonnaBasis hab N hh j := by
    rw [johnOgbonnaDEApprox_def, IntegralEquation.cardinalExpand_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
    johnOgbonnaDEEMatrix_apply, johnOgbonnaDEVMatrix_apply, johnOgbonnaDEKMatrix_apply,
    ContinuousMap.sub_apply, hexp, map_sum, map_smul, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Equivalence between the John–Ogbonna linear system and nodal collocation of
$u_N^{\mathrm{DE}} - \tilde{\mathcal{V}}_N^{\mathrm{DE}}
u_N^{\mathrm{DE}} - \tilde{\mathcal{K}}_N^{\mathrm{DE}} u_N^{\mathrm{DE}} = g$ at the
inconsistent collocation points $t_i^{\mathrm{DE}}$. -/
theorem johnOgbonnaDE_system_iff_collocation {a b : ℝ} (hab : a < b) (k₁ k₂ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (g : C(Set.Icc a b, ℂ)) (N : ℕ) {h : ℝ} (hh : 0 < h) (c : Finset.Icc (-(N : ℤ)) N → ℂ) :
    (johnOgbonnaDEEMatrix hab N hh - johnOgbonnaDEVMatrix hab k₁ hk₁ N hh -
        johnOgbonnaDEKMatrix hab k₂ hk₂ N hh) *ᵥ c = johnOgbonnaDERHS hab g N h ↔
      ∀ i : Finset.Icc (-(N : ℤ)) N,
        (johnOgbonnaDEApprox hab N hh c -
          tildeVolDECLM hab k₁ hk₁ N hh (johnOgbonnaDEApprox hab N hh c) -
          tildeFredDECLM hab k₂ hk₂ N h (johnOgbonnaDEApprox hab N hh c))
          (johnOgbonnaNode hab N h i) =
        g (johnOgbonnaNode hab N h i) := by
  rw [funext_iff]
  exact forall_congr' fun i ↦ by rw [johnOgbonnaDE_mulVec_apply, johnOgbonnaDERHS_apply]

end Papers.arxiv_2503_11569
