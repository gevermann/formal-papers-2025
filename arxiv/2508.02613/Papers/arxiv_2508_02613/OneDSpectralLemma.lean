module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Ladecký, Ivana Pultarová, François
   Bignonnet, Indre Jödicke, Jan Zeman, Lars Pastewka, "Jacobi-accelerated FFT-based solver for
   smooth high-contrast data", arXiv:2508.02613, https://arxiv.org/abs/2508.02613. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02613.OneDFEMSetup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Discrete Spectra and Rayleigh-Quotient Clustering Lemma

This module formalizes the spectral basis and Rayleigh-quotient clustering estimates from
Appendix A (`\label{app:one_d_spectra}`, `Ladecky_et_al_arxiv.tex` lines 1475--1580) of Ladecký
et al. (`arXiv:2508.02613`), using only standard Lean axioms:

- **Discrete Fourier and Dirichlet sine spectra**: exact eigenpairs and pairwise orthogonality of
  `cosMode`, `sinMode` for `oneDK0 N`, and `Matrix.discreteSineMode` for `Matrix.poissonTridiag`
  (`Poisson.lean`).
- **Spectral clustering lemma**: both the general existential proof via the
  Dirichlet sine subspace `dirichletSpectralSubspace` (requiring no periodicity of `c`, valid for
  all `N ≥ 2` and `α ∈ (0, 1)`) and the periodic Fourier subspace proof via
  `fourierSpectralSubspace` for `1`-periodic `c ∈ C^2(ℝ)`, with constants independent of `α, N`.
  Courant-Fischer eigenvalue interlacing and clustered CG convergence follow in
  `OneDEigenClustering.lean`.

## Source correspondence

- `Ladecky_et_al_arxiv.tex:1475-1580`: `oneDK0_mulVec_cosMode`,
  `oneDK0_mulVec_sinMode`, `lemma1_dirichlet`, `lemma1_periodic_fourier`.

## Formalization Notes

- In `Ladecky_et_al_arxiv.tex:1548-1557`, `lemma1` is stated for periodic coefficients using `V_α`
  without isolating the constant mode inside `C^2([0, 1])`; both the general non-periodic
  Dirichlet-sine proof (`lemma1_dirichlet`) and the `1`-periodic `C^2(ℝ)` Fourier proof
  (`lemma1_periodic_fourier`) are formalized cleanly here.
-/

public section

namespace Papers.arxiv_2508_02613

open scoped BigOperators Matrix

/-! ### 1. Spectrum of `oneDK0` and `Matrix.poissonTridiag (N - 1)` -/

section Spectra

/-- Discrete cosine mode `j ↦ cos(2π j k / N)` on `Fin N`. -/
noncomputable def cosMode (N : ℕ) (j : ℤ) (k : Fin N) : ℝ :=
  Real.cos (2 * Real.pi * (j : ℝ) * (k.1 : ℝ) / (N : ℝ))

/-- Definitional unfolding of `cosMode`. -/
theorem cosMode_def : cosMode = fun (N : ℕ) (j : ℤ) (k : Fin N) ↦
    Real.cos (2 * Real.pi * (j : ℝ) * (k.1 : ℝ) / (N : ℝ)) := by
  unfold cosMode; rfl

/-- Evaluation formula for `cosMode`. -/
@[simp] theorem cosMode_apply (N : ℕ) (j : ℤ) (k : Fin N) :
    cosMode N j k = Real.cos (2 * Real.pi * (j : ℝ) * (k.1 : ℝ) / (N : ℝ)) := by
  unfold cosMode; rfl

/-- Discrete sine mode `j ↦ sin(2π j k / N)` on `Fin N`. -/
noncomputable def sinMode (N : ℕ) (j : ℤ) (k : Fin N) : ℝ :=
  Real.sin (2 * Real.pi * (j : ℝ) * (k.1 : ℝ) / (N : ℝ))

/-- Definitional unfolding of `sinMode`. -/
theorem sinMode_def : sinMode = fun (N : ℕ) (j : ℤ) (k : Fin N) ↦
    Real.sin (2 * Real.pi * (j : ℝ) * (k.1 : ℝ) / (N : ℝ)) := by
  unfold sinMode; rfl

/-- Evaluation formula for `sinMode`. -/
@[simp] theorem sinMode_apply (N : ℕ) (j : ℤ) (k : Fin N) :
    sinMode N j k = Real.sin (2 * Real.pi * (j : ℝ) * (k.1 : ℝ) / (N : ℝ)) := by
  unfold sinMode; rfl

/-- Exact eigenvalue `2 - 2 cos(2π j / N)` of the periodic `P_1` Laplacian `oneDK0 N`. -/
noncomputable def oneDK0Eigenval (N : ℕ) (j : ℤ) : ℝ :=
  2 - 2 * Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ))

/-- Definitional unfolding of `oneDK0Eigenval`. -/
theorem oneDK0Eigenval_def :
    oneDK0Eigenval = fun (N : ℕ) (j : ℤ) ↦ 2 - 2 * Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) := by
  unfold oneDK0Eigenval; rfl

/-- Evaluation formula for `oneDK0Eigenval`. -/
@[simp] theorem oneDK0Eigenval_apply (N : ℕ) (j : ℤ) :
    oneDK0Eigenval N j = 2 - 2 * Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) := by
  unfold oneDK0Eigenval; rfl

/-- Half-angle identity `2 - 2 cos(2π j / N) = 4 sin²(π j / N)`. -/
theorem oneDK0Eigenval_eq_four_sin_sq (N : ℕ) (j : ℤ) :
    oneDK0Eigenval N j = 4 * Real.sin (Real.pi * (j : ℝ) / (N : ℝ)) ^ 2 := by
  rw [oneDK0Eigenval_apply, show 2 * Real.pi * (j : ℝ) / (N : ℝ) =
    2 * (Real.pi * (j : ℝ) / (N : ℝ)) by ring, Real.cos_two_mul, Real.cos_sq']
  ring

/-- Exact Dirichlet eigenvalue `4 sin²((k + 1) π / (2 N))` of `Matrix.poissonTridiag (N - 1)`. -/
noncomputable def dirichletEigenval (N : ℕ) (k : Fin (N - 1)) : ℝ :=
  4 * Real.sin (((k.1 : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) ^ 2

/-- Definitional unfolding of `dirichletEigenval`. -/
theorem dirichletEigenval_def {N : ℕ} :
    (dirichletEigenval N : Fin (N - 1) → ℝ) = fun k ↦
      4 * Real.sin (((k.1 : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) ^ 2 := by
  unfold dirichletEigenval; rfl

/-- Evaluation formula for `dirichletEigenval`. -/
@[simp] theorem dirichletEigenval_apply (N : ℕ) (k : Fin (N - 1)) :
    dirichletEigenval N k = 4 * Real.sin (((k.1 : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) ^ 2 := by
  unfold dirichletEigenval; rfl

/-- Exact sine eigenpair of `Matrix.poissonTridiag (N - 1)` for `1 ≤ N`, matching
`dirichletEigenval N k`. -/
theorem poissonTridiag_mulVec_discreteSineMode {N : ℕ} (hN : 1 ≤ N) (k : Fin (N - 1)) :
    Matrix.poissonTridiag (N - 1) *ᵥ Matrix.discreteSineMode (N - 1) k =
      dirichletEigenval N k • Matrix.discreteSineMode (N - 1) k := by
  have h := Matrix.mulVec_poissonTridiag_discreteSineMode (N - 1) k
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    rw [Nat.cast_sub hN, Nat.cast_one]; ring
  rwa [hcast] at h

/-- Pairwise orthogonality of distinct discrete sine modes `Matrix.discreteSineMode m`. -/
theorem dotProduct_discreteSineMode_eq_zero {m : ℕ} {k l : Fin m} (hkl : k ≠ l) :
    dotProduct (Matrix.discreteSineMode m k) (Matrix.discreteSineMode m l) = 0 := by
  let μk : ℝ := 4 * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2
  let μl : ℝ := 4 * Real.sin (((l.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2
  have hsym := (Matrix.isSymm_poissonTridiag m).dotProduct_mulVec_comm
    (x := Matrix.discreteSineMode m k) (y := Matrix.discreteSineMode m l)
  rw [Matrix.mulVec_poissonTridiag_discreteSineMode,
    Matrix.mulVec_poissonTridiag_discreteSineMode,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (Matrix.discreteSineMode m l)] at hsym
  rcases mul_eq_zero.mp (by linarith : (μl - μk) *
      dotProduct (Matrix.discreteSineMode m k) (Matrix.discreteSineMode m l) = 0) with hμ | hdot
  · exfalso; apply hkl
    have hang : ∀ j : Fin m, 0 < ((j.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) ∧
        ((j.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) < Real.pi / 2 := fun j ↦ by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have : (j.1 : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
      nlinarith [Real.pi_pos]
    have hsk := Real.sin_pos_of_pos_of_lt_pi (hang k).1 (by linarith [(hang k).2, Real.pi_pos])
    have hsl := Real.sin_pos_of_pos_of_lt_pi (hang l).1 (by linarith [(hang l).2, Real.pi_pos])
    have hsin_eq : Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) =
        Real.sin (((l.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) := by
      have hsq : Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2 =
          Real.sin (((l.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2 := by
        dsimp [μk, μl] at hμ; linarith
      nlinarith
    have hang_eq := Real.injOn_sin ⟨by linarith [(hang k).1, Real.pi_pos], (hang k).2.le⟩
      ⟨by linarith [(hang l).1, Real.pi_pos], (hang l).2.le⟩ hsin_eq
    have hnum := (div_left_inj₀ (by positivity : (2 : ℝ) * ((m : ℝ) + 1) ≠ 0)).mp hang_eq
    ext; exact_mod_cast add_right_cancel (mul_right_cancel₀ Real.pi_ne_zero hnum)
  · exact hdot

private lemma periodicSymTridiag_mulVec_apply {N : ℕ} (hN : 2 ≤ N) (a b v : Fin N → ℝ)
    (i : Fin N) :
    (Matrix.periodicSymTridiag N a b *ᵥ v) i =
      a i * v i + b i * v ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ +
        b ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ *
          v ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ := by
  let nxt : Fin N := ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
  let prv : Fin N := ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  have hmod_ne : (i.1 + 1) % N ≠ i.1 := by
    by_cases h1 : i.1 + 1 < N
    · rw [Nat.mod_eq_of_lt h1]; omega
    · rw [show i.1 + 1 = N by omega, Nat.mod_self]; omega
  have hprv_succ : (prv.1 + 1) % N = i.1 := by
    dsimp [prv]
    rw [Nat.mod_add_mod, show i.1 + N - 1 + 1 = i.1 + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]
  have hprv_iff : ∀ j : Fin N, (j.1 + 1) % N = i.1 ↔ j = prv := fun j ↦ by
    refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ h ▸ hprv_succ⟩
    have hmod : ((j.1 + 1) % N + (N - 1)) % N = (i.1 + (N - 1)) % N :=
      congrArg (fun x ↦ (x + (N - 1)) % N) h
    rw [Nat.mod_add_mod, show j.1 + 1 + (N - 1) = j.1 + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt j.2, show i.1 + (N - 1) = i.1 + N - 1 by omega] at hmod
    exact hmod
  have hnxt_ne : nxt ≠ i := fun h ↦ hmod_ne (congrArg Fin.val h)
  have hprv_ne : prv ≠ i := fun h ↦ by
    have hs := hprv_succ; rw [congrArg Fin.val h] at hs; exact hmod_ne hs
  have hpt : ∀ j : Fin N, Matrix.periodicSymTridiag N a b i j * v j =
      (if j = i then a i * v i else 0) + (if j = nxt then b i * v nxt else 0) +
        (if j = prv then b prv * v prv else 0) := fun j ↦ by
    rw [Matrix.periodicSymTridiag_def, Matrix.of_apply]
    by_cases hji : j = i
    · subst hji; simp [hnxt_ne.symm, hprv_ne.symm]
    · have hij : i ≠ j := Ne.symm hji
      have h1 : (i.1 + 1) % N = j.1 ↔ j = nxt := ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by rw [h]⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hji), add_mul]
      have ha : (if (i.1 + 1) % N = j.1 then b i else 0) * v j =
          if j = nxt then b i * v nxt else 0 := by
        by_cases hn : j = nxt
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (h1.mpr hn) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hn h), hn]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h1.mp h) hn),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hn), zero_mul]
      have hb' : (if (j.1 + 1) % N = i.1 then b j else 0) * v j =
          if j = prv then b prv * v prv else 0 := by
        by_cases hp : j = prv
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hprv_iff j).mpr hp) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hp h), hp]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hprv_iff j).mp h) hp),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hp), zero_mul]
      rw [ha, hb', zero_add]
  simp only [Matrix.mulVec, dotProduct, hpt, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rfl

private lemma trig_mode_shift_eq {N : ℕ} (hN : 1 ≤ N) (j : ℤ) (i : Fin N) :
    let θ := 2 * Real.pi * (j : ℝ) / (N : ℝ)
    let nxt : ℕ := (i.1 + 1) % N
    let prv : ℕ := (i.1 + N - 1) % N
    Real.cos (θ * (nxt : ℝ)) = Real.cos (((i.1 : ℝ) + 1) * θ) ∧
    Real.sin (θ * (nxt : ℝ)) = Real.sin (((i.1 : ℝ) + 1) * θ) ∧
    Real.cos (θ * (prv : ℝ)) = Real.cos (((i.1 : ℝ) - 1) * θ) ∧
    Real.sin (θ * (prv : ℝ)) = Real.sin (((i.1 : ℝ) - 1) * θ) := by
  intro θ nxt prv
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNθ : (N : ℝ) * θ = 2 * Real.pi * (j : ℝ) := by dsimp [θ]; field_simp
  have hnxt_eq : θ * (nxt : ℝ) = (((i.1 : ℝ) + 1) * θ) ∨
      θ * (nxt : ℝ) = (((i.1 : ℝ) + 1) * θ) - j * (2 * Real.pi) := by
    by_cases h1 : i.1 + 1 < N
    · left; dsimp [nxt]; rw [Nat.mod_eq_of_lt h1]; push_cast; ring
    · right; have hiN : i.1 + 1 = N := by omega
      have hnxt0 : nxt = 0 := by dsimp [nxt]; rw [hiN, Nat.mod_self]
      rw [hnxt0, Nat.cast_zero, mul_zero]
      have hcast : ((i.1 : ℝ) + 1) = (N : ℝ) := by exact_mod_cast hiN
      rw [hcast, hNθ]; ring
  have hprv_eq : θ * (prv : ℝ) = (((i.1 : ℝ) - 1) * θ) ∨
      θ * (prv : ℝ) = (((i.1 : ℝ) - 1) * θ) + j * (2 * Real.pi) := by
    by_cases h0 : i.1 = 0
    · right
      have hprvN : prv = N - 1 := by dsimp [prv]; rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hprvN, Nat.cast_sub hN, Nat.cast_one, h0, Nat.cast_zero]
      linear_combination hNθ
    · left
      have hprv1 : prv = i.1 - 1 := by
        dsimp [prv]
        rw [show i.1 + N - 1 = (i.1 - 1) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hprv1, Nat.cast_sub (Nat.pos_of_ne_zero h0), Nat.cast_one]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hnxt_eq with h | h <;> rw [h]; exact Real.cos_sub_int_mul_two_pi _ _
  · rcases hnxt_eq with h | h <;> rw [h]
    simpa [sub_eq_add_neg] using Real.sin_add_int_mul_two_pi (((i.1 : ℝ) + 1) * θ) (-j)
  · rcases hprv_eq with h | h <;> rw [h]; exact Real.cos_add_int_mul_two_pi _ _
  · rcases hprv_eq with h | h <;> rw [h]; exact Real.sin_add_int_mul_two_pi _ _

/-- Exact cosine eigenpair of `oneDK0 N`: for `N ≥ 2` and `j : ℤ`,
`oneDK0 N *ᵥ cosMode N j = oneDK0Eigenval N j • cosMode N j`. -/
theorem oneDK0_mulVec_cosMode {N : ℕ} (hN : 2 ≤ N) (j : ℤ) :
    oneDK0 N *ᵥ cosMode N j = oneDK0Eigenval N j • cosMode N j := by
  ext i
  rw [oneDK0_eq_periodicSymTridiag hN, periodicSymTridiag_mulVec_apply hN,
    Pi.smul_apply, smul_eq_mul, oneDK0Eigenval_apply, cosMode_apply, cosMode_apply, cosMode_apply]
  let θ := 2 * Real.pi * (j : ℝ) / (N : ℝ)
  have harg : ∀ k : ℕ, 2 * Real.pi * (j : ℝ) * (k : ℝ) / (N : ℝ) = θ * (k : ℝ) := fun _ ↦ by
    dsimp [θ]; ring
  rw [harg, harg, harg]
  have hs := trig_mode_shift_eq (by omega : 1 ≤ N) j i
  rw [hs.1, hs.2.2.1]
  have hadd : ((i.1 : ℝ) + 1) * θ = θ * (i.1 : ℝ) + θ := by ring
  have hsub : ((i.1 : ℝ) - 1) * θ = θ * (i.1 : ℝ) - θ := by ring
  rw [hadd, hsub, Real.cos_add, Real.cos_sub]
  ring

/-- Exact sine eigenpair of `oneDK0 N`: for `N ≥ 2` and `j : ℤ`,
`oneDK0 N *ᵥ sinMode N j = oneDK0Eigenval N j • sinMode N j`. -/
theorem oneDK0_mulVec_sinMode {N : ℕ} (hN : 2 ≤ N) (j : ℤ) :
    oneDK0 N *ᵥ sinMode N j = oneDK0Eigenval N j • sinMode N j := by
  ext i
  rw [oneDK0_eq_periodicSymTridiag hN, periodicSymTridiag_mulVec_apply hN,
    Pi.smul_apply, smul_eq_mul, oneDK0Eigenval_apply, sinMode_apply, sinMode_apply, sinMode_apply]
  let θ := 2 * Real.pi * (j : ℝ) / (N : ℝ)
  have harg : ∀ k : ℕ, 2 * Real.pi * (j : ℝ) * (k : ℝ) / (N : ℝ) = θ * (k : ℝ) := fun _ ↦ by
    dsimp [θ]; ring
  rw [harg, harg, harg]
  have hs := trig_mode_shift_eq (by omega : 1 ≤ N) j i
  rw [hs.2.1, hs.2.2.2]
  have hadd : ((i.1 : ℝ) + 1) * θ = θ * (i.1 : ℝ) + θ := by ring
  have hsub : ((i.1 : ℝ) - 1) * θ = θ * (i.1 : ℝ) - θ := by ring
  rw [hadd, hsub, Real.sin_add, Real.sin_sub]
  ring

/-- Orthogonality between discrete cosine and sine modes for all `N : ℕ` and `j, l : ℤ`. -/
theorem dotProduct_cosMode_sinMode (N : ℕ) (j l : ℤ) :
    dotProduct (cosMode N j) (sinMode N l) = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [dotProduct]
  · let rev : Fin N → Fin N := fun k ↦
      if hk : k.1 = 0 then ⟨0, hN⟩ else ⟨N - k.1, by have := k.2; omega⟩
    have hrev_inv : Function.Involutive rev := fun k ↦ by
      by_cases hk : k.1 = 0
      · simp [rev, hk, Fin.ext_iff]
      · have hk' : N - k.1 ≠ 0 := by have := k.2; omega
        simp [rev, hk, hk', Fin.ext_iff]; omega
    have hneg : ∀ k : Fin N, cosMode N j (rev k) * sinMode N l (rev k) =
        -(cosMode N j k * sinMode N l k) := fun k ↦ by
      by_cases hk : k.1 = 0
      · have h0 : sinMode N l k = 0 := by simp [sinMode_apply, hk]
        have hr : rev k = k := Fin.ext (by simp [rev, hk])
        rw [hr, h0, mul_zero, neg_zero]
      · have hr : (rev k).1 = N - k.1 := by simp [rev, hk]
        simp only [cosMode_apply, sinMode_apply, hr, Nat.cast_sub k.2.le]
        have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        have ha : ∀ r : ℤ, 2 * Real.pi * (r : ℝ) * ((N : ℝ) - (k.1 : ℝ)) / (N : ℝ) =
            -(2 * Real.pi * (r : ℝ) * (k.1 : ℝ) / (N : ℝ)) + (r : ℝ) * (2 * Real.pi) := fun r ↦ by
          field_simp; ring
        rw [ha j, ha l, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
          Real.cos_neg, Real.sin_neg]
        ring
    have hsum : dotProduct (cosMode N j) (sinMode N l) =
        ∑ k : Fin N, cosMode N j (rev k) * sinMode N l (rev k) :=
      (Fintype.sum_bijective rev hrev_inv.bijective _ _ (fun _ ↦ rfl)).symm
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum
    change dotProduct (cosMode N j) (sinMode N l) =
      -dotProduct (cosMode N j) (sinMode N l) at hsum
    linarith

private lemma oneDK0Eigenval_ne_of_ne {N : ℕ} (hN : 2 ≤ N) {j₁ j₂ : ℤ}
    (hj₁ : 0 ≤ j₁) (hj₂ : 0 ≤ j₂) (hj₁N : 2 * j₁ ≤ N) (hj₂N : 2 * j₂ ≤ N) (hne : j₁ ≠ j₂) :
    oneDK0Eigenval N j₁ ≠ oneDK0Eigenval N j₂ := by
  intro heq
  rw [oneDK0Eigenval_eq_four_sin_sq, oneDK0Eigenval_eq_four_sin_sq] at heq
  have hang : ∀ j : ℤ, 0 ≤ j → 2 * j ≤ N →
      0 ≤ Real.pi * (j : ℝ) / (N : ℝ) ∧ Real.pi * (j : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by
    intro j hj0 hjN
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < N)) two_pos]
    have : (2 : ℝ) * (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
    nlinarith [Real.pi_pos]
  have ha₁ := hang j₁ hj₁ hj₁N
  have ha₂ := hang j₂ hj₂ hj₂N
  have hs₁ := Real.sin_nonneg_of_nonneg_of_le_pi ha₁.1 (by linarith [ha₁.2, Real.pi_pos])
  have hs₂ := Real.sin_nonneg_of_nonneg_of_le_pi ha₂.1 (by linarith [ha₂.2, Real.pi_pos])
  have hsq : Real.sin (Real.pi * (j₁ : ℝ) / (N : ℝ)) ^ 2 =
      Real.sin (Real.pi * (j₂ : ℝ) / (N : ℝ)) ^ 2 := by linarith
  have hsin : Real.sin (Real.pi * (j₁ : ℝ) / (N : ℝ)) =
      Real.sin (Real.pi * (j₂ : ℝ) / (N : ℝ)) := by nlinarith
  have harg := Real.injOn_sin ⟨by linarith [ha₁.1, Real.pi_pos], ha₁.2⟩
    ⟨by linarith [ha₂.1, Real.pi_pos], ha₂.2⟩ hsin
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hj_real : (j₁ : ℝ) = (j₂ : ℝ) :=
    mul_left_cancel₀ Real.pi_ne_zero ((div_left_inj₀ hN_ne).mp harg)
  exact hne (by exact_mod_cast hj_real)

/-- Orthogonality of distinct cosine modes `cosMode N j₁`, `cosMode N j₂` for
`0 ≤ j₁, j₂ ≤ N / 2`. -/
theorem dotProduct_cosMode_cosMode {N : ℕ} (hN : 2 ≤ N) {j₁ j₂ : ℤ}
    (hj₁ : 0 ≤ j₁) (hj₂ : 0 ≤ j₂) (hj₁N : 2 * j₁ ≤ N) (hj₂N : 2 * j₂ ≤ N) (hne : j₁ ≠ j₂) :
    dotProduct (cosMode N j₁) (cosMode N j₂) = 0 := by
  have hsym := (isSymm_oneDK0 N).dotProduct_mulVec_comm (x := cosMode N j₁) (y := cosMode N j₂)
  rw [oneDK0_mulVec_cosMode hN, oneDK0_mulVec_cosMode hN, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_comm (cosMode N j₂)] at hsym
  have hmul : (oneDK0Eigenval N j₂ - oneDK0Eigenval N j₁) *
      dotProduct (cosMode N j₁) (cosMode N j₂) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left
    (sub_ne_zero.mpr (oneDK0Eigenval_ne_of_ne hN hj₁ hj₂ hj₁N hj₂N hne).symm)

/-- Orthogonality of distinct sine modes `sinMode N j₁`, `sinMode N j₂` for
`0 ≤ j₁, j₂ ≤ N / 2`. -/
theorem dotProduct_sinMode_sinMode {N : ℕ} (hN : 2 ≤ N) {j₁ j₂ : ℤ}
    (hj₁ : 0 ≤ j₁) (hj₂ : 0 ≤ j₂) (hj₁N : 2 * j₁ ≤ N) (hj₂N : 2 * j₂ ≤ N) (hne : j₁ ≠ j₂) :
    dotProduct (sinMode N j₁) (sinMode N j₂) = 0 := by
  have hsym := (isSymm_oneDK0 N).dotProduct_mulVec_comm (x := sinMode N j₁) (y := sinMode N j₂)
  rw [oneDK0_mulVec_sinMode hN, oneDK0_mulVec_sinMode hN, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_comm (sinMode N j₂)] at hsym
  have hmul : (oneDK0Eigenval N j₂ - oneDK0Eigenval N j₁) *
      dotProduct (sinMode N j₁) (sinMode N j₂) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left
    (sub_ne_zero.mpr (oneDK0Eigenval_ne_of_ne hN hj₁ hj₂ hj₁N hj₂N hne).symm)

/-- Every discrete cosine mode `cosMode N j` is nonzero when `1 ≤ N`. -/
theorem cosMode_ne_zero {N : ℕ} (hN : 1 ≤ N) (j : ℤ) : cosMode N j ≠ 0 := by
  intro h0
  have h := congr_fun h0 ⟨0, hN⟩
  simp [cosMode_apply] at h

/-- Every discrete sine mode `sinMode N j` with `1 ≤ j` and `2 * j < N` is nonzero. -/
theorem sinMode_ne_zero {N : ℕ} (hN : 2 ≤ N) {j : ℤ} (hj : 1 ≤ j) (hjN : 2 * j < N) :
    sinMode N j ≠ 0 := by
  intro h0
  have h := congr_fun h0 ⟨1, by omega⟩
  simp only [sinMode_apply, Nat.cast_one, mul_one, Pi.zero_apply] at h
  have hpos : 0 < 2 * Real.pi * (j : ℝ) / (N : ℝ) := by
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
    positivity
  have hlt : 2 * Real.pi * (j : ℝ) / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < N))]
    have : (2 : ℝ) * (j : ℝ) < (N : ℝ) := by exact_mod_cast hjN
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' h

private lemma dotProduct_self_pos {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) : 0 < dotProduct v v := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) fun h0 ↦
    hv (funext fun i ↦ mul_self_eq_zero.mp ?_)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp h0.symm i
    (Finset.mem_univ i)

private lemma dotProduct_sum_smul_eq_of_orthog {ι : Type*} [Fintype ι] {m : ℕ}
    (u : ι → Fin m → ℝ) (hu : Pairwise fun i j ↦ dotProduct (u i) (u j) = 0) (a b : ι → ℝ) :
    dotProduct (∑ i : ι, a i • u i) (∑ j : ι, b j • u j) =
      ∑ i : ι, (a i * b i) * dotProduct (u i) (u i) := by
  classical
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hu hji]; ring)
    (fun h ↦ (h (Finset.mem_univ i)).elim)]
  ring

private lemma linearIndependent_of_orthog {ι : Type*} {m : ℕ}
    (u : ι → Fin m → ℝ) (hne : ∀ i, u i ≠ 0)
    (hu : Pairwise fun i j ↦ dotProduct (u i) (u j) = 0) : LinearIndependent ℝ u := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hdot : dotProduct (∑ k ∈ s, g k • u k) (u i) = 0 := by rw [hg, zero_dotProduct]
  rw [sum_dotProduct] at hdot
  simp_rw [smul_dotProduct, smul_eq_mul] at hdot
  rw [Finset.sum_eq_single_of_mem i hi (fun k _ hki ↦ by rw [hu hki, mul_zero])] at hdot
  exact (mul_eq_zero.mp hdot).resolve_right (dotProduct_self_pos (hne i)).ne'

end Spectra

/-! ### 2. General Proof of Lemma 1 via Dirichlet Sine Subspace -/

section DirichletProof

/-- Spectral cutoff `m_α = 2 ⌊N^α / 2⌋` for excluding the low-frequency modes. -/
noncomputable def dirichletLowCutoff (N : ℕ) (α : ℝ) : ℕ :=
  2 * Nat.floor ((N : ℝ) ^ α / 2)

/-- Definitional unfolding of `dirichletLowCutoff`. -/
theorem dirichletLowCutoff_def :
    dirichletLowCutoff = fun (N : ℕ) (α : ℝ) ↦ 2 * Nat.floor ((N : ℝ) ^ α / 2) := by
  unfold dirichletLowCutoff; rfl

/-- Evaluation formula for `dirichletLowCutoff`. -/
@[simp] theorem dirichletLowCutoff_apply (N : ℕ) (α : ℝ) :
    dirichletLowCutoff N α = 2 * Nat.floor ((N : ℝ) ^ α / 2) := by
  unfold dirichletLowCutoff; rfl

/-- Cutoff bounds for `1 ≤ N` and `α ∈ (0, 1)`:
`dirichletLowCutoff N α + 1 ≤ N` and `(N : ℝ) ^ α / 2 ≤ dirichletLowCutoff N α + 1`. -/
theorem dirichletLowCutoff_add_one_le {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) :
    dirichletLowCutoff N α + 1 ≤ N ∧
      (N : ℝ) ^ α / 2 ≤ (dirichletLowCutoff N α + 1 : ℝ) := by
  rw [dirichletLowCutoff_apply]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hfl_nn : (0 : ℝ) ≤ (N : ℝ) ^ α / 2 := by positivity
  have h1 : 2 * Nat.floor ((N : ℝ) ^ α / 2) + 1 ≤ N := by
    rcases eq_or_lt_of_le hN with rfl | hN2
    · norm_num [Real.one_rpow]
    · have hlt : (N : ℝ) ^ α < (N : ℝ) := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hN2 : (1 : ℝ) < N) hα1
      have hfl : (Nat.floor ((N : ℝ) ^ α / 2) : ℝ) ≤ (N : ℝ) ^ α / 2 := Nat.floor_le hfl_nn
      have h2lt : (2 * Nat.floor ((N : ℝ) ^ α / 2) : ℝ) < (N : ℝ) := by
        linarith
      have hnat : 2 * Nat.floor ((N : ℝ) ^ α / 2) < N := by exact_mod_cast h2lt
      omega
  have h2 : (N : ℝ) ^ α / 2 ≤ ((2 * Nat.floor ((N : ℝ) ^ α / 2) : ℕ) : ℝ) + 1 := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ α / 2)
    have hfl_nonneg : (0 : ℝ) ≤ Nat.floor ((N : ℝ) ^ α / 2) := Nat.cast_nonneg _
    rw [Nat.cast_mul, Nat.cast_two]
    linarith
  exact ⟨h1, h2⟩

/-- High-frequency Dirichlet sine subspace `V'_α ⊂ ℝ^N` (`v 0 = 0`) spanned by zero-head extensions
of `Matrix.discreteSineMode (N - 1) k` with `dirichletLowCutoff N α ≤ k.1`. -/
noncomputable def dirichletSpectralSubspace (N : ℕ) (α : ℝ) : Submodule ℝ (Fin N → ℝ) :=
  Submodule.span ℝ (Set.range (fun k : {k : Fin (N - 1) // dirichletLowCutoff N α ≤ k.1} ↦
    extendZeroHead (Matrix.discreteSineMode (N - 1) k.1)))

/-- Definitional unfolding of `dirichletSpectralSubspace`. -/
theorem dirichletSpectralSubspace_def (N : ℕ) (α : ℝ) :
    dirichletSpectralSubspace N α =
      Submodule.span ℝ (Set.range (fun k : {k : Fin (N - 1) // dirichletLowCutoff N α ≤ k.1} ↦
        extendZeroHead (Matrix.discreteSineMode (N - 1) k.1))) := by
  unfold dirichletSpectralSubspace; rfl

/-- Exact dimension `dim(V'_α) = N - 2 ⌊N^α / 2⌋ - 1` for `2 ≤ N`. -/
theorem finrank_dirichletSpectralSubspace {N : ℕ} (hN : 2 ≤ N) (α : ℝ) :
    Module.finrank ℝ (dirichletSpectralSubspace N α) =
      N - 2 * Nat.floor ((N : ℝ) ^ α / 2) - 1 := by
  rw [dirichletSpectralSubspace_def, ← dirichletLowCutoff_apply]
  let u : {k : Fin (N - 1) // dirichletLowCutoff N α ≤ k.1} → Fin N → ℝ :=
    fun k ↦ extendZeroHead (Matrix.discreteSineMode (N - 1) k.1)
  have hne : ∀ k, u k ≠ 0 := fun k h0 ↦ Matrix.discreteSineMode_ne_zero (N - 1) k.1 <| by
    ext r
    have hr := congrFun h0 ⟨r.1 + 1, by omega⟩
    simpa [u] using hr
  have horth : Pairwise fun k l ↦ dotProduct (u k) (u l) = 0 := fun k l hkl ↦ by
    dsimp [u]
    rw [dotProduct_extendZeroHead (by omega : 1 ≤ N)]
    exact dotProduct_discreteSineMode_eq_zero (fun h ↦ hkl (Subtype.ext h))
  have hli := linearIndependent_of_orthog u hne horth
  have hcard : Fintype.card {k : Fin (N - 1) // dirichletLowCutoff N α ≤ k.1} =
      N - dirichletLowCutoff N α - 1 := by
    have heqv : {k : Fin (N - 1) // dirichletLowCutoff N α ≤ k.1} ≃
        ↥(Finset.Ico (dirichletLowCutoff N α) (N - 1)) :=
      { toFun := fun k ↦ ⟨k.1.1, Finset.mem_Ico.mpr ⟨k.2, k.1.2⟩⟩
        invFun := fun r ↦ ⟨⟨r.1, (Finset.mem_Ico.mp r.2).2⟩, (Finset.mem_Ico.mp r.2).1⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [Fintype.card_congr heqv, Fintype.card_coe, Nat.card_Ico]
    exact Nat.sub_right_comm N 1 (dirichletLowCutoff N α)
  rw [finrank_span_eq_card hli, hcard]

/-- Every vector in `dirichletSpectralSubspace N α` vanishes at index `0` when `1 ≤ N`. -/
theorem zero_at_zero_of_mem_dirichletSpectralSubspace {N : ℕ} (hN : 1 ≤ N) {α : ℝ}
    {v : Fin N → ℝ} (hv : v ∈ dirichletSpectralSubspace N α) : v ⟨0, hN⟩ = 0 := by
  rw [dirichletSpectralSubspace_def] at hv
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
    (fun r x _ hx ↦ by simp [hx]) hv
  rintro _ ⟨k, rfl⟩
  exact extendZeroHead_zero hN _

private lemma rpow_two_sub_two_mul_le_sin_sq {N : ℕ} (hN : 2 ≤ N) {α r : ℝ}
    (hNa : (N : ℝ) ^ α < 2 * r) (hr_le : r ≤ N) :
    (meshStep N) ^ (2 - 2 * α) ≤ 4 * Real.sin (r * Real.pi / (2 * (N : ℝ))) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hh_pos : 0 < meshStep N := meshStep_pos (by omega)
  have hr_pos : 0 < r := by
    have : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos α
    linarith
  let θ : ℝ := r * Real.pi / (2 * (N : ℝ))
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp [θ]; rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  have hjordan : r / (N : ℝ) ≤ Real.sin θ := by
    have hj := Real.mul_le_sin hθ_nn hθ_le
    have h2pi : 2 / Real.pi * θ = r / (N : ℝ) := by
      dsimp [θ]; field_simp [Real.pi_ne_zero]
    rwa [h2pi] at hj
  have hNa_div : (N : ℝ) ^ α / (N : ℝ) ≤ 2 * (r / (N : ℝ)) := by
    have : (N : ℝ) ^ α / (N : ℝ) ≤ (2 * r) / (N : ℝ) :=
      div_le_div_of_nonneg_right hNa.le hN_pos.le
    linarith [show (2 * r) / (N : ℝ) = 2 * (r / (N : ℝ)) by ring]
  have hbase : (meshStep N) ^ (1 - α) = (N : ℝ) ^ α / (N : ℝ) := by
    rw [meshStep_apply, one_div, Real.inv_rpow hN_pos.le, Real.rpow_sub hN_pos, Real.rpow_one]
    rw [inv_div]
  have hsq_eq : (meshStep N) ^ (2 - 2 * α) = ((meshStep N) ^ (1 - α)) ^ 2 := by
    rw [← Real.rpow_natCast ((meshStep N) ^ (1 - α)) 2,
      ← Real.rpow_mul hh_pos.le]
    congr 1; ring
  have hsin_ge : (meshStep N) ^ (1 - α) ≤ 2 * Real.sin θ := by
    rw [hbase]; linarith
  calc (meshStep N) ^ (2 - 2 * α)
      = ((meshStep N) ^ (1 - α)) ^ 2 := hsq_eq
    _ ≤ (2 * Real.sin θ) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hh_pos.le _) hsin_ge 2
    _ = 4 * Real.sin θ ^ 2 := by ring

/-- Lower Rayleigh-quotient bound on `dirichletSpectralSubspace N α`:
`(meshStep N) ^ (2 - 2 * α) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (oneDK0 N *ᵥ v)`. -/
theorem rayleigh_oneDK0_ge_of_mem_dirichletSpectralSubspace {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {v : Fin N → ℝ} (hv : v ∈ dirichletSpectralSubspace N α) :
    (meshStep N) ^ (2 - 2 * α) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (oneDK0 N *ᵥ v) := by
  have hv0 := zero_at_zero_of_mem_dirichletSpectralSubspace (by omega) hv
  rw [dirichletSpectralSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hv
  rcases hv with ⟨coeff, rfl⟩
  let ι := {k : Fin (N - 1) // dirichletLowCutoff N α ≤ k.1}
  let s : ι → Fin (N - 1) → ℝ := fun k ↦ Matrix.discreteSineMode (N - 1) k.1
  have hs_orth : Pairwise fun k l : ι ↦ dotProduct (s k) (s l) = 0 := fun _ _ hkl ↦
    dotProduct_discreteSineMode_eq_zero (fun h ↦ hkl (Subtype.ext h))
  have htail : tailVec (∑ k : ι, coeff k • extendZeroHead (s k)) = ∑ k : ι, coeff k • s k := by
    ext j
    simp [tailVec_apply, Finset.sum_apply]
  have hvv : dotProduct (∑ k : ι, coeff k • extendZeroHead (s k))
      (∑ k : ι, coeff k • extendZeroHead (s k)) =
      ∑ k : ι, (coeff k * coeff k) * dotProduct (s k) (s k) := by
    rw [← extendZeroHead_tailVec (by omega : 1 ≤ N) hv0,
      dotProduct_extendZeroHead (by omega : 1 ≤ N), htail,
      dotProduct_sum_smul_eq_of_orthog s hs_orth coeff coeff]
  have hvKv : dotProduct (∑ k : ι, coeff k • extendZeroHead (s k))
      (oneDK0 N *ᵥ ∑ k : ι, coeff k • extendZeroHead (s k)) =
      ∑ k : ι, (coeff k * (coeff k * dirichletEigenval N k.1)) * dotProduct (s k) (s k) := by
    rw [dotProduct_mulVec_oneDK0_of_zero_at_zero hN hv0, htail, Matrix.mulVec_sum]
    have hmul : (∑ k : ι, Matrix.poissonTridiag (N - 1) *ᵥ (coeff k • s k)) =
        ∑ k : ι, (coeff k * dirichletEigenval N k.1) • s k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_smul, poissonTridiag_mulVec_discreteSineMode (by omega : 1 ≤ N), smul_smul]
    rw [hmul, dotProduct_sum_smul_eq_of_orthog s hs_orth coeff _]
  rw [hvv, hvKv, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcut := (dirichletLowCutoff_add_one_le (by omega : 1 ≤ N) hα0 hα1).2
  have hNa : (N : ℝ) ^ α < 2 * ((k.1.1 : ℝ) + 1) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ α / 2)
    have hk2 : 2 * Nat.floor ((N : ℝ) ^ α / 2) ≤ k.1.1 := by
      simpa [dirichletLowCutoff_apply] using k.2
    have hk_le : ((2 * Nat.floor ((N : ℝ) ^ α / 2) : ℕ) : ℝ) ≤ (k.1.1 : ℝ) := by
      exact_mod_cast hk2
    push_cast at hfl hk_le
    linarith
  have hk_leN : ((k.1.1 : ℝ) + 1) ≤ (N : ℝ) := by
    have : k.1.1 + 1 ≤ N := by have := k.1.2; omega
    exact_mod_cast this
  have heig : (meshStep N) ^ (2 - 2 * α) ≤ dirichletEigenval N k.1 := by
    rw [dirichletEigenval_apply]
    exact rpow_two_sub_two_mul_le_sin_sq hN hNa hk_leN
  have hw_nn : 0 ≤ coeff k * coeff k * dotProduct (s k) (s k) :=
    mul_nonneg (mul_self_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  calc (meshStep N) ^ (2 - 2 * α) * (coeff k * coeff k * dotProduct (s k) (s k))
      ≤ dirichletEigenval N k.1 * (coeff k * coeff k * dotProduct (s k) (s k)) :=
        mul_le_mul_of_nonneg_right heig hw_nn
    _ = (coeff k * (coeff k * dirichletEigenval N k.1)) * dotProduct (s k) (s k) := by ring

private lemma abs_dotProduct_symTridiag_zero_diag_le {m : ℕ} (b : Fin (m - 1) → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ k : Fin (m - 1), |b k| ≤ M) (w : Fin m → ℝ) :
    |dotProduct w (Matrix.symTridiag m (fun _ ↦ 0) b *ᵥ w)| ≤ 2 * M * dotProduct w w := by
  have hquad : dotProduct w (Matrix.symTridiag m (fun _ ↦ 0) b *ᵥ w) =
      2 * ∑ k : Fin (m - 1), b k * w ⟨k.1, by omega⟩ * w ⟨k.1 + 1, by omega⟩ := by
    simp only [dotProduct, Matrix.mulVec, Matrix.symTridiag_def, Matrix.of_apply]
    have hsplit : ∀ i j : Fin m, w i * ((if i = j then (0 : ℝ)
          else if h₁ : i.1 + 1 = j.1 then b ⟨i.1, by omega⟩
          else if h₂ : j.1 + 1 = i.1 then b ⟨j.1, by omega⟩ else 0) * w j) =
        (if h₁ : i.1 + 1 = j.1 then b ⟨i.1, by omega⟩ * w i * w j else 0) +
        (if h₂ : j.1 + 1 = i.1 then b ⟨j.1, by omega⟩ * w j * w i else 0) := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · by_cases h1 : i.1 + 1 = j.1
        · have h2 : ¬ j.1 + 1 = i.1 := by omega
          simp [hij, h1, h2]; ring
        · by_cases h2 : j.1 + 1 = i.1
          · simp [hij, h1, h2]; ring
          · simp [hij, h1, h2]
    simp_rw [Finset.mul_sum, hsplit, Finset.sum_add_distrib]
    have hhalf : ∀ (f : ∀ i j : Fin m, i.1 + 1 = j.1 → ℝ),
        (∑ i : Fin m, ∑ j : Fin m,
          if h₁ : i.1 + 1 = j.1 then f i j h₁ else 0) =
        ∑ k : Fin (m - 1), f ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ rfl := fun f ↦ by
      cases m with
      | zero => simp
      | succ n =>
        rw [Fin.sum_univ_castSucc]
        have hlast : (∑ j : Fin (n + 1),
            if h₁ : (Fin.last n).1 + 1 = j.1 then f (Fin.last n) j h₁ else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ dite_eq_right_iff.mpr (by have := j.2; simp; omega)
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        let j0 : Fin (n + 1) := ⟨k.1 + 1, by omega⟩
        rw [Finset.sum_eq_single j0 (fun j _ hj ↦ dite_eq_right_iff.mpr fun h ↦
          absurd (Fin.ext (by simpa [j0] using h.symm)) hj)
          (fun h ↦ (h (Finset.mem_univ j0)).elim)]
        have hEq : k.castSucc.1 + 1 = j0.1 := rfl
        split_ifs
        congr 1
    have hswap : (∑ i : Fin m, ∑ j : Fin m,
          if h₂ : j.1 + 1 = i.1 then b ⟨j.1, by omega⟩ * w j * w i else 0) =
        ∑ j : Fin m, ∑ i : Fin m,
          if h₂ : j.1 + 1 = i.1 then b ⟨j.1, by omega⟩ * w j * w i else 0 := Finset.sum_comm
    rw [hswap, hhalf (fun i j _ ↦ b ⟨i.1, by omega⟩ * w i * w j), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.eta]
    ring
  rw [hquad, abs_mul, abs_of_pos two_pos]
  have hterm : ∀ k : Fin (m - 1), |b k * w ⟨k.1, by omega⟩ * w ⟨k.1 + 1, by omega⟩| ≤
      M * (w ⟨k.1, by omega⟩ ^ 2 + w ⟨k.1 + 1, by omega⟩ ^ 2) / 2 := fun k ↦ by
    have h1 : |b k| ≤ M := hb k
    have h2 : 2 * (|w ⟨k.1, by omega⟩| * |w ⟨k.1 + 1, by omega⟩|) ≤
        w ⟨k.1, by omega⟩ ^ 2 + w ⟨k.1 + 1, by omega⟩ ^ 2 := by
      nlinarith [sq_nonneg (|w ⟨k.1, by omega⟩| - |w ⟨k.1 + 1, by omega⟩|),
        sq_abs (w ⟨k.1, by omega⟩), sq_abs (w ⟨k.1 + 1, by omega⟩)]
    rw [abs_mul, abs_mul]
    calc |b k| * |w ⟨k.1, by omega⟩| * |w ⟨k.1 + 1, by omega⟩|
        ≤ M * (|w ⟨k.1, by omega⟩| * |w ⟨k.1 + 1, by omega⟩|) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ M * ((w ⟨k.1, by omega⟩ ^ 2 + w ⟨k.1 + 1, by omega⟩ ^ 2) / 2) := by
          gcongr; linarith
      _ = M * (w ⟨k.1, by omega⟩ ^ 2 + w ⟨k.1 + 1, by omega⟩ ^ 2) / 2 := by ring
  have hs1 : (∑ k : Fin (m - 1), w ⟨k.1, by omega⟩ ^ 2) ≤ dotProduct w w := by
    cases m with
    | zero => simp [dotProduct]
    | succ n =>
      rw [dotProduct, Fin.sum_univ_castSucc]
      have heq : (∑ k : Fin (n + 1 - 1), w ⟨k.1, by omega⟩ ^ 2) =
          ∑ k : Fin n, w k.castSucc * w k.castSucc :=
        Fintype.sum_equiv (finCongr (Nat.succ_sub_one n)) _ _ fun k ↦ by
          have hk : (⟨k.1, by omega⟩ : Fin (n + 1)) = (finCongr (Nat.succ_sub_one n) k).castSucc :=
            Fin.ext rfl
          rw [hk, sq]
      rw [heq]
      exact le_add_of_nonneg_right (mul_self_nonneg (w (Fin.last n)))
  have hs2 : (∑ k : Fin (m - 1), w ⟨k.1 + 1, by omega⟩ ^ 2) ≤ dotProduct w w := by
    cases m with
    | zero => simp [dotProduct]
    | succ n =>
      rw [dotProduct, Fin.sum_univ_succ]
      have heq : (∑ k : Fin (n + 1 - 1), w ⟨k.1 + 1, by omega⟩ ^ 2) =
          ∑ k : Fin n, w k.succ * w k.succ :=
        Fintype.sum_equiv (finCongr (Nat.succ_sub_one n)) _ _ fun k ↦ by
          have hk : (⟨k.1 + 1, by omega⟩ : Fin (n + 1)) = (finCongr (Nat.succ_sub_one n) k).succ :=
            Fin.ext rfl
          rw [hk, sq]
      rw [heq]
      exact le_add_of_nonneg_left (mul_self_nonneg (w 0))
  calc 2 * |∑ k : Fin (m - 1), b k * w ⟨k.1, by omega⟩ * w ⟨k.1 + 1, by omega⟩|
      ≤ 2 * ∑ k : Fin (m - 1), |b k * w ⟨k.1, by omega⟩ * w ⟨k.1 + 1, by omega⟩| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
    _ ≤ 2 * ∑ k : Fin (m - 1),
          M * (w ⟨k.1, by omega⟩ ^ 2 + w ⟨k.1 + 1, by omega⟩ ^ 2) / 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) zero_le_two
    _ = M * ((∑ k : Fin (m - 1), w ⟨k.1, by omega⟩ ^ 2) +
          (∑ k : Fin (m - 1), w ⟨k.1 + 1, by omega⟩ ^ 2)) := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
        ring
    _ ≤ M * (dotProduct w w + dotProduct w w) := mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) hM
    _ = 2 * M * dotProduct w w := by ring

/-- Quadratic perturbation bound for `(oneDKJ c N - oneDK0 N)` on vectors with `v 0 = 0`, valid
for all `N ≥ 2` without periodicity of `c`. -/
theorem abs_dotProduct_oneDKJ_sub_oneDK0_le {c : ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀)
    (hc : ContDiffOn ℝ 2 c (Set.Icc 0 1))
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      c₀ ≤ c x ∧ |deriv c x| ≤ c₁ ∧ |iteratedDeriv 2 c x| ≤ c₂)
    {N : ℕ} (hN : 2 ≤ N) {v : Fin N → ℝ} (hv0 : v ⟨0, by omega⟩ = 0) :
    |dotProduct v ((oneDKJ c N - oneDK0 N) *ᵥ v)| ≤
      (2 * taylorCoeffBound c₀ c₁ c₂ * (meshStep N) ^ 2 +
        2 * offDiagCubicConst c₀ c₁ c₂ * (meshStep N) ^ 3) * dotProduct v v ∧
    |dotProduct v ((oneDKJ c N - oneDK0 N) *ᵥ v)| ≤
      2 * offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ 2 * dotProduct v v := by
  have h0 := hb 0 ⟨le_rfl, zero_le_one⟩
  have hc₁_nn : 0 ≤ c₁ := (abs_nonneg _).trans h0.2.1
  have hc₂_nn : 0 ≤ c₂ := (abs_nonneg _).trans h0.2.2
  have hpos_q : ∀ q : Fin N, 0 < c (quadPoint N q.1) := fun q ↦ lt_of_lt_of_le hc₀
    (hb _ (Set.Ioo_subset_Icc_self (quadPoint_mem_Ioo (by omega) q.2))).1
  rw [oneDKJ_sub_oneDK0_eq_periodicSymTridiag hN hpos_q,
    dotProduct_mulVec_periodicSymTridiag_of_zero_at_zero hN _ _ hv0]
  have hdot : dotProduct (tailVec v) (tailVec v) = dotProduct v v := by
    rw [← dotProduct_extendZeroHead (by omega : 1 ≤ N), extendZeroHead_tailVec (by omega) hv0]
  let b : Fin (N - 1 - 1) → ℝ := fun k ↦ oneDKJOffDiag c N ⟨k.1 + 1, by omega⟩ + 1
  let M₁ := taylorCoeffBound c₀ c₁ c₂ * (meshStep N) ^ 2 +
    offDiagCubicConst c₀ c₁ c₂ * (meshStep N) ^ 3
  let M₂ := offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ 2
  have hM₁ : 0 ≤ M₁ := by
    have := taylorCoeffBound_nonneg (c₁ := c₁) hc₀ hc₂_nn
    have := offDiagCubicConst_nonneg hc₀ hc₁_nn hc₂_nn
    have := (meshStep_pos (by omega : 1 ≤ N)).le
    dsimp [M₁]; positivity
  have hM₂ : 0 ≤ M₂ := by
    have := offDiagQuadraticConst_nonneg hc₀ hc₁_nn hc₂_nn
    dsimp [M₂]; positivity
  have hb₁ : ∀ k : Fin (N - 1 - 1), |b k| ≤ M₁ := fun k ↦ by
    have hkN : (k.1 + 1) + 1 < N := by omega
    obtain ⟨ξ, _, ζ, _, hT, h3⟩ :=
      exists_repaired_taylor_expansion_oneDKJOffDiag hc₀ hc hb (by omega : 1 ≤ k.1 + 1) hkN
    have hsplit : b k = (meshStep N) ^ 2 * repairedT c N (k.1 + 1) ξ ζ +
        (oneDKJOffDiag c N ⟨k.1 + 1, by omega⟩ -
          (-1 + (meshStep N) ^ 2 * repairedT c N (k.1 + 1) ξ ζ)) := by dsimp [b]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ h3)
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right hT (sq_nonneg _)
  have hb₂ : ∀ k : Fin (N - 1 - 1), |b k| ≤ M₂ := fun k ↦
    abs_oneDKJOffDiag_add_one_le hc₀ hc hb (by omega : 1 ≤ k.1 + 1) (by omega)
  refine ⟨?_, ?_⟩
  · have h := abs_dotProduct_symTridiag_zero_diag_le b hM₁ hb₁ (tailVec v)
    rw [hdot] at h; exact h.trans_eq (by dsimp [M₁]; ring)
  · have h := abs_dotProduct_symTridiag_zero_diag_le b hM₂ hb₂ (tailVec v)
    rw [hdot] at h; exact h.trans_eq (by dsimp [M₂]; ring)

/-- Converts Rayleigh lower bound on `oneDK0` and perturbation bounds on `oneDKJ - oneDK0` into
relative Rayleigh-quotient error bounds `|vᵀ K_J v / vᵀ K_0 v - 1|`. -/
theorem rayleigh_error_from_bounds {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα0 : 0 < α)
    {c : ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {v : Fin N → ℝ} (hv : v ≠ 0)
    (hK0 : (meshStep N) ^ (2 - 2 * α) * dotProduct v v ≤ dotProduct v (oneDK0 N *ᵥ v))
    (hdiff1 : |dotProduct v ((oneDKJ c N - oneDK0 N) *ᵥ v)| ≤
      (2 * taylorCoeffBound c₀ c₁ c₂ * (meshStep N) ^ 2 +
        2 * offDiagCubicConst c₀ c₁ c₂ * (meshStep N) ^ 3) * dotProduct v v)
    (hdiff2 : |dotProduct v ((oneDKJ c N - oneDK0 N) *ᵥ v)| ≤
      2 * offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ 2 * dotProduct v v) :
    0 < dotProduct v (oneDK0 N *ᵥ v) ∧
    |dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) - 1| ≤
      2 * taylorCoeffBound c₀ c₁ c₂ * (meshStep N) ^ (2 * α) +
        2 * offDiagCubicConst c₀ c₁ c₂ * meshStep N ∧
    |dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) - 1| ≤
      2 * offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ (2 * α) := by
  have hh_pos : 0 < meshStep N := meshStep_pos (by omega)
  have hpow_pos : 0 < (meshStep N) ^ (2 - 2 * α) := Real.rpow_pos_of_pos hh_pos _
  have hvv_pos : 0 < dotProduct v v := dotProduct_self_pos hv
  have hden_pos : 0 < dotProduct v (oneDK0 N *ᵥ v) :=
    lt_of_lt_of_le (mul_pos hpow_pos hvv_pos) hK0
  have hquot : dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) - 1 =
      dotProduct v ((oneDKJ c N - oneDK0 N) *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_div, div_self hden_pos.ne']
  have hrpow2 : (meshStep N) ^ (2 : ℕ) / (meshStep N) ^ (2 - 2 * α) =
      (meshStep N) ^ (2 * α) := by
    rw [← Real.rpow_natCast (meshStep N) 2, ← Real.rpow_sub hh_pos]
    congr 1; push_cast; ring
  have hrpow3 : (meshStep N) ^ (3 : ℕ) / (meshStep N) ^ (2 - 2 * α) ≤ meshStep N := by
    rw [← Real.rpow_natCast (meshStep N) 3, ← Real.rpow_sub hh_pos]
    have hexp : ((3 : ℕ) : ℝ) - (2 - 2 * α) = 1 + 2 * α := by norm_num; ring
    rw [hexp]
    calc (meshStep N) ^ (1 + 2 * α) ≤ (meshStep N) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hh_pos (meshStep_le_one N) (by linarith)
      _ = meshStep N := Real.rpow_one _
  have hdiv_le : ∀ {A : ℝ}, |dotProduct v ((oneDKJ c N - oneDK0 N) *ᵥ v)| ≤ A * dotProduct v v →
      |dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) - 1| ≤
        A / (meshStep N) ^ (2 - 2 * α) := fun {A} hA ↦ by
    rw [hquot, abs_div, abs_of_pos hden_pos]
    calc |dotProduct v ((oneDKJ c N - oneDK0 N) *ᵥ v)| / dotProduct v (oneDK0 N *ᵥ v)
        ≤ (A * dotProduct v v) / dotProduct v (oneDK0 N *ᵥ v) :=
          div_le_div_of_nonneg_right hA hden_pos.le
      _ ≤ (A * dotProduct v v) / ((meshStep N) ^ (2 - 2 * α) * dotProduct v v) :=
          div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hA)
            (mul_pos hpow_pos hvv_pos) hK0
      _ = A / (meshStep N) ^ (2 - 2 * α) := mul_div_mul_right _ _ hvv_pos.ne'
  refine ⟨hden_pos, (hdiv_le hdiff1).trans ?_, (hdiv_le hdiff2).trans ?_⟩
  · have hC3 : 0 ≤ 2 * offDiagCubicConst c₀ c₁ c₂ :=
      mul_nonneg zero_le_two (offDiagCubicConst_nonneg hc₀ hc₁ hc₂)
    calc (2 * taylorCoeffBound c₀ c₁ c₂ * (meshStep N) ^ 2 +
          2 * offDiagCubicConst c₀ c₁ c₂ * (meshStep N) ^ 3) / (meshStep N) ^ (2 - 2 * α)
        = 2 * taylorCoeffBound c₀ c₁ c₂ * ((meshStep N) ^ 2 / (meshStep N) ^ (2 - 2 * α)) +
          2 * offDiagCubicConst c₀ c₁ c₂ * ((meshStep N) ^ 3 / (meshStep N) ^ (2 - 2 * α)) := by
          ring
      _ ≤ 2 * taylorCoeffBound c₀ c₁ c₂ * (meshStep N) ^ (2 * α) +
          2 * offDiagCubicConst c₀ c₁ c₂ * meshStep N := by
          rw [hrpow2]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrpow3 hC3)
  · exact le_of_eq <| by
      calc 2 * offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ 2 / (meshStep N) ^ (2 - 2 * α)
          = 2 * offDiagQuadraticConst c₀ c₁ c₂ *
              ((meshStep N) ^ 2 / (meshStep N) ^ (2 - 2 * α)) := by ring
        _ = 2 * offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ (2 * α) := by rw [hrpow2]

/-- General spectral clustering estimate on the Dirichlet sine subspace `V'_α` (without requiring
periodicity of `c`): for all `N ≥ 2`, `α ∈ (0, 1)`, and `c ∈ C^2([0, 1])`, there exists
`V : Submodule ℝ (Fin N → ℝ)` of dimension `N - 2 ⌊N^α / 2⌋ - 1` on which the Rayleigh-quotient
relative error `|vᵀ K_J v / vᵀ K_0 v - 1|` is `O(h^{2α}) + O(h)` with constants independent of
`α` and `N`. -/
theorem lemma1_dirichlet {c : ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀)
    (hc : ContDiffOn ℝ 2 c (Set.Icc 0 1))
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      c₀ ≤ c x ∧ |deriv c x| ≤ c₁ ∧ |iteratedDeriv 2 c x| ≤ c₂)
    {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ V : Submodule ℝ (Fin N → ℝ),
      Module.finrank ℝ V = N - 2 * Nat.floor ((N : ℝ) ^ α / 2) - 1 ∧
      ∀ v ∈ V, v ≠ 0 →
        0 < dotProduct v (oneDK0 N *ᵥ v) ∧
        |dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) - 1| ≤
          2 * taylorCoeffBound c₀ c₁ c₂ * (meshStep N) ^ (2 * α) +
            2 * offDiagCubicConst c₀ c₁ c₂ * meshStep N ∧
        |dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) - 1| ≤
          2 * offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ (2 * α) := by
  have h0 := hb 0 ⟨le_rfl, zero_le_one⟩
  have hc₁_nn : 0 ≤ c₁ := (abs_nonneg _).trans h0.2.1
  have hc₂_nn : 0 ≤ c₂ := (abs_nonneg _).trans h0.2.2
  refine ⟨dirichletSpectralSubspace N α, finrank_dirichletSpectralSubspace hN α, ?_⟩
  intro v hv hv0
  have hv_zero := zero_at_zero_of_mem_dirichletSpectralSubspace (by omega) hv
  have hK0 := rayleigh_oneDK0_ge_of_mem_dirichletSpectralSubspace hN hα0 hα1 hv
  obtain ⟨hd1, hd2⟩ := abs_dotProduct_oneDKJ_sub_oneDK0_le hc₀ hc hb hN hv_zero
  exact rayleigh_error_from_bounds hN hα0 hc₀ hc₁_nn hc₂_nn hv0 hK0 hd1 hd2

end DirichletProof

/-! ### 3. Periodic Fourier Subspace and `lemma1_periodic_fourier` -/

section PeriodicProof

/-- High-frequency periodic Fourier subspace `V_α ⊂ E₀^⊥ ⊂ ℝ^N`, spanned by `cosMode N j`
(`⌊N^α / 2⌋ < j`, `2 * j ≤ N`) and `sinMode N j` (`⌊N^α / 2⌋ < j`, `2 * j < N`). -/
noncomputable def fourierSpectralSubspace (N : ℕ) (α : ℝ) : Submodule ℝ (Fin N → ℝ) :=
  Submodule.span ℝ (Set.range (Sum.elim
    (fun j : ↥(Finset.Ioc (Nat.floor ((N : ℝ) ^ α / 2)) (N / 2)) ↦ cosMode N (j.1 : ℤ))
    (fun j : ↥(Finset.Ioc (Nat.floor ((N : ℝ) ^ α / 2)) ((N - 1) / 2)) ↦ sinMode N (j.1 : ℤ))))

/-- Definitional unfolding of `fourierSpectralSubspace`. -/
theorem fourierSpectralSubspace_def (N : ℕ) (α : ℝ) :
    fourierSpectralSubspace N α =
      Submodule.span ℝ (Set.range (Sum.elim
        (fun j : ↥(Finset.Ioc (Nat.floor ((N : ℝ) ^ α / 2)) (N / 2)) ↦ cosMode N (j.1 : ℤ))
        (fun j : ↥(Finset.Ioc (Nat.floor ((N : ℝ) ^ α / 2)) ((N - 1) / 2)) ↦
          sinMode N (j.1 : ℤ)))) := by
  unfold fourierSpectralSubspace; rfl

private lemma fourier_basis_orthog {N : ℕ} (hN : 2 ≤ N) (α : ℝ) :
    let kCut := Nat.floor ((N : ℝ) ^ α / 2)
    let u := Sum.elim
      (fun j : ↥(Finset.Ioc kCut (N / 2)) ↦ cosMode N (j.1 : ℤ))
      (fun j : ↥(Finset.Ioc kCut ((N - 1) / 2)) ↦ sinMode N (j.1 : ℤ))
    (∀ p, u p ≠ 0) ∧ Pairwise (fun p q ↦ dotProduct (u p) (u q) = 0) := by
  intro kCut u
  refine ⟨?_, ?_⟩
  · rintro (j | j)
    · exact cosMode_ne_zero (by omega) _
    · have hj := Finset.mem_Ioc.mp j.2
      exact sinMode_ne_zero hN (by exact_mod_cast (by omega : 1 ≤ j.1))
        (by exact_mod_cast (by omega : 2 * j.1 < N))
  · rintro (j₁ | j₁) (j₂ | j₂) hpq
    · have hj₁ := Finset.mem_Ioc.mp j₁.2; have hj₂ := Finset.mem_Ioc.mp j₂.2
      exact dotProduct_cosMode_cosMode hN (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by exact_mod_cast (by omega : 2 * j₁.1 ≤ N))
        (by exact_mod_cast (by omega : 2 * j₂.1 ≤ N))
        (fun h ↦ hpq (congrArg Sum.inl (Subtype.ext (by exact_mod_cast h))))
    · exact dotProduct_cosMode_sinMode N _ _
    · rw [dotProduct_comm]; exact dotProduct_cosMode_sinMode N _ _
    · have hj₁ := Finset.mem_Ioc.mp j₁.2; have hj₂ := Finset.mem_Ioc.mp j₂.2
      exact dotProduct_sinMode_sinMode hN (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by exact_mod_cast (by omega : 2 * j₁.1 ≤ N))
        (by exact_mod_cast (by omega : 2 * j₂.1 ≤ N))
        (fun h ↦ hpq (congrArg Sum.inr (Subtype.ext (by exact_mod_cast h))))

/-- Exact dimension `dim(V_α) = N - 2 ⌊N^α / 2⌋ - 1` of the periodic Fourier subspace `V_α` for
`2 ≤ N` and `α ∈ (0, 1)`. -/
theorem finrank_fourierSpectralSubspace {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    Module.finrank ℝ (fourierSpectralSubspace N α) =
      N - 2 * Nat.floor ((N : ℝ) ^ α / 2) - 1 := by
  have hcut := (dirichletLowCutoff_add_one_le (by omega : 1 ≤ N) hα0 hα1).1
  rw [dirichletLowCutoff_apply] at hcut
  let kCut := Nat.floor ((N : ℝ) ^ α / 2)
  have hle1 : kCut ≤ N / 2 := by omega
  have hle2 : kCut ≤ (N - 1) / 2 := by omega
  have hli := linearIndependent_of_orthog _ (fourier_basis_orthog hN α).1
    (fourier_basis_orthog hN α).2
  rw [fourierSpectralSubspace_def, finrank_span_eq_card hli, Fintype.card_sum,
    Fintype.card_coe, Fintype.card_coe, Nat.card_Ioc, Nat.card_Ioc]
  omega

/-- Every vector in `fourierSpectralSubspace N α` has zero mean (`v ⬝ᵥ 1 = 0`). -/
theorem dotProduct_const_one_eq_zero_of_mem_fourierSpectralSubspace {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    {v : Fin N → ℝ} (hv : v ∈ fourierSpectralSubspace N α) :
    dotProduct v (fun _ ↦ 1) = 0 := by
  have h1 : (fun _ : Fin N ↦ (1 : ℝ)) = cosMode N 0 := by ext; simp [cosMode_apply]
  rw [h1]
  rw [fourierSpectralSubspace_def] at hv
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [add_dotProduct, hx, hy, add_zero])
    (fun r x _ hx ↦ by rw [smul_dotProduct, hx, smul_eq_mul, mul_zero]) hv
  rintro _ ⟨j | j, rfl⟩
  · have hj := Finset.mem_Ioc.mp j.2
    rw [dotProduct_comm]
    exact dotProduct_cosMode_cosMode hN le_rfl (Int.natCast_nonneg _) (by omega)
      (by exact_mod_cast (by omega : 2 * j.1 ≤ N)) (by exact_mod_cast (by omega : 0 ≠ j.1))
  · rw [dotProduct_comm]; exact dotProduct_cosMode_sinMode N 0 _

/-- Lower Rayleigh-quotient bound on `fourierSpectralSubspace N α`:
`(meshStep N) ^ (2 - 2 * α) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (oneDK0 N *ᵥ v)`. -/
theorem rayleigh_oneDK0_ge_of_mem_fourierSpectralSubspace {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    {v : Fin N → ℝ} (hv : v ∈ fourierSpectralSubspace N α) :
    (meshStep N) ^ (2 - 2 * α) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (oneDK0 N *ᵥ v) := by
  let kCut := Nat.floor ((N : ℝ) ^ α / 2)
  let u := Sum.elim
    (fun j : ↥(Finset.Ioc kCut (N / 2)) ↦ cosMode N (j.1 : ℤ))
    (fun j : ↥(Finset.Ioc kCut ((N - 1) / 2)) ↦ sinMode N (j.1 : ℤ))
  let eig : ↥(Finset.Ioc kCut (N / 2)) ⊕ ↥(Finset.Ioc kCut ((N - 1) / 2)) → ℝ :=
    Sum.elim (fun j ↦ oneDK0Eigenval N (j.1 : ℤ)) (fun j ↦ oneDK0Eigenval N (j.1 : ℤ))
  have horth := (fourier_basis_orthog hN α).2
  rw [fourierSpectralSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hv
  rcases hv with ⟨coeff, rfl⟩
  have hvv := dotProduct_sum_smul_eq_of_orthog u horth coeff coeff
  have hvKv : dotProduct (∑ p, coeff p • u p) (oneDK0 N *ᵥ ∑ p, coeff p • u p) =
      ∑ p, (coeff p * (coeff p * eig p)) * dotProduct (u p) (u p) := by
    rw [Matrix.mulVec_sum]
    have hmul : (∑ p, oneDK0 N *ᵥ (coeff p • u p)) = ∑ p, (coeff p * eig p) • u p := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases p with j | j
      · simp [u, eig, Matrix.mulVec_smul, oneDK0_mulVec_cosMode hN, smul_smul]
      · simp [u, eig, Matrix.mulVec_smul, oneDK0_mulVec_sinMode hN, smul_smul]
    rw [hmul, dotProduct_sum_smul_eq_of_orthog u horth coeff _]
  rw [hvv, hvKv, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have heig_ge : ∀ j : ℕ, kCut < j → 2 * j ≤ N →
      (meshStep N) ^ (2 - 2 * α) ≤ oneDK0Eigenval N (j : ℤ) := fun j hkj hjN ↦ by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ α / 2)
    have hkj' : (kCut : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hkj
    have hNa : (N : ℝ) ^ α < 2 * (2 * (j : ℝ)) := by dsimp [kCut] at hkj'; linarith
    have hr_le : 2 * (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
    have hsin := rpow_two_sub_two_mul_le_sin_sq hN hNa hr_le
    rw [oneDK0Eigenval_eq_four_sin_sq]
    rwa [show 2 * (j : ℝ) * Real.pi / (2 * (N : ℝ)) =
      Real.pi * ((j : ℤ) : ℝ) / (N : ℝ) by push_cast; ring] at hsin
  have hp_eig : (meshStep N) ^ (2 - 2 * α) ≤ eig p := by
    rcases p with j | j
    · have hj := Finset.mem_Ioc.mp j.2
      exact heig_ge j.1 hj.1 (by omega)
    · have hj := Finset.mem_Ioc.mp j.2
      exact heig_ge j.1 hj.1 (by omega)
  have hw_nn : 0 ≤ coeff p * coeff p * dotProduct (u p) (u p) :=
    mul_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  calc (meshStep N) ^ (2 - 2 * α) * (coeff p * coeff p * dotProduct (u p) (u p))
      ≤ eig p * (coeff p * coeff p * dotProduct (u p) (u p)) :=
        mul_le_mul_of_nonneg_right hp_eig hw_nn
    _ = (coeff p * (coeff p * eig p)) * dotProduct (u p) (u p) := by ring

private lemma abs_dotProduct_periodicSymTridiag_zero_diag_le {N : ℕ} (hN : 2 ≤ N)
    (b : Fin N → ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i : Fin N, |b i| ≤ M) (v : Fin N → ℝ) :
    |dotProduct v (Matrix.periodicSymTridiag N (fun _ ↦ 0) b *ᵥ v)| ≤ 2 * M * dotProduct v v := by
  let nxt : Fin N → Fin N := fun i ↦ ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
  let prv : Fin N → Fin N := fun i ↦ ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  have hprv_nxt : ∀ i : Fin N, nxt (prv i) = i := fun i ↦ Fin.ext <| by
    dsimp [nxt, prv]
    rw [Nat.mod_add_mod, show i.1 + N - 1 + 1 = i.1 + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]
  have hnxt_prv : ∀ i : Fin N, prv (nxt i) = i := fun i ↦ Fin.ext <| by
    dsimp [nxt, prv]
    rw [show (i.1 + 1) % N + N - 1 = (i.1 + 1) % N + (N - 1) by omega, Nat.mod_add_mod,
      show i.1 + 1 + (N - 1) = i.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  have hquad : dotProduct v (Matrix.periodicSymTridiag N (fun _ ↦ 0) b *ᵥ v) =
      2 * ∑ i : Fin N, b i * v i * v (nxt i) := by
    have hrow : ∀ i : Fin N, v i * (Matrix.periodicSymTridiag N (fun _ ↦ 0) b *ᵥ v) i =
        b i * v i * v (nxt i) + b (prv i) * v (prv i) * v (nxt (prv i)) := fun i ↦ by
      rw [periodicSymTridiag_mulVec_apply hN, zero_mul, zero_add, hprv_nxt i]; ring
    simp only [dotProduct, hrow, Finset.sum_add_distrib]
    have hperm : (∑ i : Fin N, b (prv i) * v (prv i) * v (nxt (prv i))) =
        ∑ i : Fin N, b i * v i * v (nxt i) :=
      Finset.sum_nbij' prv nxt (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun i _ ↦ hprv_nxt i) (fun i _ ↦ hnxt_prv i) (fun _ _ ↦ rfl)
    rw [hperm]; ring
  rw [hquad, abs_mul, abs_of_pos two_pos]
  have hterm : ∀ i : Fin N, |b i * v i * v (nxt i)| ≤ M * (v i ^ 2 + v (nxt i) ^ 2) / 2 :=
    fun i ↦ by
      have h1 : |b i| ≤ M := hb i
      have h2 : 2 * (|v i| * |v (nxt i)|) ≤ v i ^ 2 + v (nxt i) ^ 2 := by
        nlinarith [sq_nonneg (|v i| - |v (nxt i)|), sq_abs (v i), sq_abs (v (nxt i))]
      rw [abs_mul, abs_mul]
      calc |b i| * |v i| * |v (nxt i)|
          ≤ M * (|v i| * |v (nxt i)|) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ M * ((v i ^ 2 + v (nxt i) ^ 2) / 2) := by gcongr; linarith
        _ = M * (v i ^ 2 + v (nxt i) ^ 2) / 2 := by ring
  have hsum_nxt : (∑ i : Fin N, v (nxt i) ^ 2) = dotProduct v v := by
    have hperm : (∑ i : Fin N, v (nxt i) ^ 2) = ∑ i : Fin N, v i ^ 2 :=
      Finset.sum_nbij' nxt prv (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun i _ ↦ hnxt_prv i) (fun i _ ↦ hprv_nxt i) (fun _ _ ↦ rfl)
    rw [hperm]; simp [dotProduct, sq]
  have hsum_v : (∑ i : Fin N, v i ^ 2) = dotProduct v v := by simp [dotProduct, sq]
  calc 2 * |∑ i : Fin N, b i * v i * v (nxt i)|
      ≤ 2 * ∑ i : Fin N, |b i * v i * v (nxt i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
    _ ≤ 2 * ∑ i : Fin N, M * (v i ^ 2 + v (nxt i) ^ 2) / 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) zero_le_two
    _ = M * ((∑ i : Fin N, v i ^ 2) + (∑ i : Fin N, v (nxt i) ^ 2)) := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
        ring
    _ = 2 * M * dotProduct v v := by rw [hsum_v, hsum_nxt]; ring

/-- Periodic `C^2(ℝ)` spectral clustering lemma on `fourierSpectralSubspace N α`:
`dim(V_α) = N - 2 ⌊N^α / 2⌋ - 1`, `V_α ⊂ E₀^⊥` (`v ⬝ᵥ 1 = 0`), and the Rayleigh-quotient
relative error is `O(h^{2α}) + O(h)` with constants independent of `α` and `N`. -/
theorem lemma1_periodic_fourier {c : ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀)
    (hc : ContDiff ℝ 2 c) (hper : Function.Periodic c 1)
    (hb : ∀ x : ℝ, c₀ ≤ c x ∧ |deriv c x| ≤ c₁ ∧ |iteratedDeriv 2 c x| ≤ c₂)
    {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Module.finrank ℝ (fourierSpectralSubspace N α) = N - 2 * Nat.floor ((N : ℝ) ^ α / 2) - 1 ∧
    (∀ v ∈ fourierSpectralSubspace N α, dotProduct v (fun _ ↦ 1) = 0) ∧
    (∀ v ∈ fourierSpectralSubspace N α, v ≠ 0 →
      0 < dotProduct v (oneDK0 N *ᵥ v) ∧
      |dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) - 1| ≤
        2 * taylorCoeffBound c₀ c₁ c₂ * (meshStep N) ^ (2 * α) +
          2 * offDiagCubicConst c₀ c₁ c₂ * meshStep N ∧
      |dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) - 1| ≤
        2 * offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ (2 * α)) := by
  have h0 := hb 0
  have hc₁_nn : 0 ≤ c₁ := (abs_nonneg _).trans h0.2.1
  have hc₂_nn : 0 ≤ c₂ := (abs_nonneg _).trans h0.2.2
  refine ⟨finrank_fourierSpectralSubspace hN hα0 hα1,
    fun _ hv ↦ dotProduct_const_one_eq_zero_of_mem_fourierSpectralSubspace hN hv, ?_⟩
  intro v hv hv0
  have hpos_q : ∀ q : Fin N, 0 < c (quadPoint N q.1) := fun q ↦ lt_of_lt_of_le hc₀ (hb _).1
  let b : Fin N → ℝ := fun i ↦ oneDKJOffDiag c N i + 1
  let M₁ := taylorCoeffBound c₀ c₁ c₂ * (meshStep N) ^ 2 +
    offDiagCubicConst c₀ c₁ c₂ * (meshStep N) ^ 3
  let M₂ := offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ 2
  have hM₁ : 0 ≤ M₁ := by
    have := taylorCoeffBound_nonneg (c₁ := c₁) hc₀ hc₂_nn
    have := offDiagCubicConst_nonneg hc₀ hc₁_nn hc₂_nn
    have := (meshStep_pos (by omega : 1 ≤ N)).le
    dsimp [M₁]; positivity
  have hM₂ : 0 ≤ M₂ := by
    have := offDiagQuadraticConst_nonneg hc₀ hc₁_nn hc₂_nn
    dsimp [M₂]; positivity
  have hb₁ : ∀ i : Fin N, |b i| ≤ M₁ := fun i ↦ by
    obtain ⟨ξ, _, ζ, _, hT, h3⟩ :=
      exists_repaired_taylor_expansion_oneDKJOffDiag_of_periodic hc₀ hc hper hb (by omega) i
    have hsplit : b i = (meshStep N) ^ 2 * repairedT c N i.1 ξ ζ +
        (oneDKJOffDiag c N i - (-1 + (meshStep N) ^ 2 * repairedT c N i.1 ξ ζ)) := by
      dsimp [b]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ h3)
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right hT (sq_nonneg _)
  have hb₂ : ∀ i : Fin N, |b i| ≤ M₂ := fun i ↦
    abs_oneDKJOffDiag_add_one_le_of_periodic hc₀ hc hper hb (by omega) i
  have hd1 := abs_dotProduct_periodicSymTridiag_zero_diag_le hN b hM₁ hb₁ v
  have hd2 := abs_dotProduct_periodicSymTridiag_zero_diag_le hN b hM₂ hb₂ v
  rw [← oneDKJ_sub_oneDK0_eq_periodicSymTridiag hN hpos_q] at hd1 hd2
  exact rayleigh_error_from_bounds hN hα0 hc₀ hc₁_nn hc₂_nn hv0
    (rayleigh_oneDK0_ge_of_mem_fourierSpectralSubspace hN hv)
    (hd1.trans_eq (by dsimp [M₁]; ring)) (hd2.trans_eq (by dsimp [M₂]; ring))

end PeriodicProof

end Papers.arxiv_2508_02613
