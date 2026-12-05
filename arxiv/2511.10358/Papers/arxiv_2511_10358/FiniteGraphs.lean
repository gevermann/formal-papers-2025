module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Wan, Heng Zhang, "Observable sets
   for Schrödinger equations on combinatorial graphs", arXiv:2511.10358,
   https://arxiv.org/abs/2511.10358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2511_10358.Defs

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Observability on Finite Graphs (`arXiv:2511.10358`, Section 3.1)

This module formalizes Section 3.1 of Zhiqiang Wan and Heng Zhang,
*Observable sets for Schrödinger equations on combinatorial graphs* (`arXiv:2511.10358`),
establishing the spectral characterization of observable sets for the free Schrödinger equation
`i ∂_t u = -Δ_disc u` on finite combinatorial graphs (`WZlatex.tex:1765-1918`).

## Main declarations

* `obsProj_eq_zero_iff`: equivalence between `obsProj E f = 0` and vanishing on `E`.
* `schrodingerEvo_zero_potential_eigenvector`: free Schrödinger evolution acts on a
  `Δ_disc`-eigenvector with eigenvalue `λ` by multiplication by `e^{i t λ}`.
* `not_observableAtSomeTime_of_hidden_eigenfunction`,
  `not_observableAtAnyTime_of_hidden_eigenfunction`: refutation of observability from a nonzero
  eigenfunction of `Δ_disc` vanishing on `E`.
* `finiteGraph_bounded_degree`: uniform degree bound for any finite simple graph.
* `finiteGraph_observability_tfae`, `observableAtSomeTime_iff_observableAtAnyTime`,
  `observableAtSomeTime_iff_no_hidden_eigenfunction`,
  `observableAtAnyTime_iff_no_hidden_eigenfunction`: `thm:finite` (`WZlatex.tex:1772-1789`),
  equivalence of some-time observability, any-time observability, and absence of hidden
  eigenfunctions.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti.Semigroups Matrix
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Real

namespace Papers.arxiv_2511_10358

/-! ### 1. Eigenvector evolution and hidden-eigenfunction obstruction -/

section EigenvectorObstruction

variable {V : Type*}

/-- Vanishing of the orthogonal projection `obsProj E f` is equivalent to `f` vanishing on `E`. -/
theorem obsProj_eq_zero_iff (E : Set V) (f : lp (fun _ : V ↦ ℂ) 2) :
    obsProj E f = 0 ↔ ∀ x ∈ E, f x = 0 := by
  constructor
  · intro h x hx
    have hx0 : obsProj E f x = 0 := by rw [h]; rfl
    simpa [obsProj_apply_mem hx] using hx0
  · intro h
    ext x
    change obsProj E f x = 0
    by_cases hx : x ∈ E
    · rw [obsProj_apply_mem hx, h x hx]
    · exact obsProj_apply_not_mem hx f

private lemma schrodingerOp_zero_potential (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D) :
    schrodingerOp G hdeg (0 : V → ℝ) bounded_zero_potential = -graphLaplacianCLM G hdeg := by
  ext f x
  rw [schrodingerOp_apply]
  simp [graphLaplacianCLM_apply]

private lemma schrodingerEvo_eq_ofBoundedExp (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M) (t : ℝ) :
    schrodingerEvo G hdeg V_pot hV t =
      StronglyContinuousGroup.ofBoundedExp (-schrodingerOp G hdeg V_pot hV) t := rfl

private lemma schrodingerEvo_map_smul_complex (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (V_pot : V → ℝ) (hV : ∃ M : ℝ, ∀ x : V, |V_pot x| ≤ M)
    (t : ℝ) (c : ℂ) (u : lp (fun _ : V ↦ ℂ) 2) :
    schrodingerEvo G hdeg V_pot hV t (c • u) = c • schrodingerEvo G hdeg V_pot hV t u := by
  rw [schrodingerEvo_eq_ofBoundedExp, StronglyContinuousGroup.ofBoundedExp_apply]
  change (NormedSpace.exp ((t : ℂ) • (Complex.I • -schrodingerOp G hdeg V_pot hV))) (c • u) =
    c • (NormedSpace.exp ((t : ℂ) • (Complex.I • -schrodingerOp G hdeg V_pot hV))) u
  exact map_smul _ c u

/-- For the free Schrödinger equation `i ∂_t u = -Δ_disc u`, an eigenfunction `f` of `Δ_disc`
with real eigenvalue `lam` evolves by `e^{i t lam} • f`. -/
theorem schrodingerEvo_zero_potential_eigenvector (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D) {lam : ℝ} {f : lp (fun _ : V ↦ ℂ) 2}
    (heig : graphLaplacianCLM G hdeg f = (lam : ℂ) • f) (t : ℝ) :
    schrodingerEvo G hdeg (0 : V → ℝ) bounded_zero_potential t f =
      Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ)) • f := by
  rw [schrodingerEvo_eq_ofBoundedExp, schrodingerOp_zero_potential, neg_neg,
    StronglyContinuousGroup.ofBoundedExp_apply]
  let B : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
    (t : ℂ) • (Complex.I • graphLaplacianCLM G hdeg)
  have hBf : B f = (Complex.I * (t : ℂ) * (lam : ℂ)) • f := by
    simp only [B, smul_apply, heig, smul_smul]
    congr 1
    ring
  change NormedSpace.exp B f = _
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul B hBf, Complex.exp_eq_exp_ℂ]

/-- A nonzero eigenfunction of `Δ_disc` vanishing on `E` refutes Schrödinger observability at
every positive time. -/
theorem not_observableAtSomeTime_of_hidden_eigenfunction (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D) {E : Set V} {lam : ℝ}
    {f : lp (fun _ : V ↦ ℂ) 2} (hf0 : f ≠ 0)
    (heig : graphLaplacianCLM G hdeg f = (lam : ℂ) • f) (hE : obsProj E f = 0) :
    ¬ ObservableAtSomeTime G hdeg (0 : V → ℝ) bounded_zero_potential E := by
  rintro ⟨T, _, C_obs, _, hbd⟩
  have hobs : ∀ t : ℝ,
      obsProj E (schrodingerEvo G hdeg (0 : V → ℝ) bounded_zero_potential t f) = 0 := by
    intro t
    rw [schrodingerEvo_zero_potential_eigenvector G hdeg heig t, map_smul, hE, smul_zero]
  have hf_le := hbd f
  simp only [hobs, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    intervalIntegral.integral_zero, mul_zero] at hf_le
  have hnorm0 : ‖f‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hf_le (sq_nonneg _))
  exact hf0 (norm_eq_zero.mp hnorm0)

/-- A nonzero eigenfunction of `Δ_disc` vanishing on `E` refutes Schrödinger observability at
all positive times. -/
theorem not_observableAtAnyTime_of_hidden_eigenfunction (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D) {E : Set V} {lam : ℝ}
    {f : lp (fun _ : V ↦ ℂ) 2} (hf0 : f ≠ 0)
    (heig : graphLaplacianCLM G hdeg f = (lam : ℂ) • f) (hE : obsProj E f = 0) :
    ¬ ObservableAtAnyTime G hdeg (0 : V → ℝ) bounded_zero_potential E := fun h ↦
  not_observableAtSomeTime_of_hidden_eigenfunction G hdeg hf0 heig hE
    (observableAtAnyTime_imp_someTime G hdeg (0 : V → ℝ) bounded_zero_potential h)

end EigenvectorObstruction

/-! ### 2. Linear independence of exponentials on `[0, T]` -/

section ExponentialLinearIndependence

private lemma exp_linearIndependent_Icc {T : ℝ} (hT : 0 < T) (S : Finset ℝ) :
    ∀ a : ℝ → ℂ,
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        (∑ μ ∈ S, a μ * Complex.exp (Complex.I * (t : ℂ) * (μ : ℂ))) = 0) →
      ∀ μ ∈ S, a μ = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro _ _ μ hμ
      simp at hμ
  | @insert μ₀ S' hnotmem ih =>
      intro a hsum
      let F : ℝ → ℂ := fun t ↦
        a μ₀ + ∑ μ ∈ S', a μ * Complex.exp (Complex.I * (t : ℂ) * ((μ - μ₀ : ℝ) : ℂ))
      let F' : ℝ → ℂ := fun t ↦
        ∑ μ ∈ S', (a μ * Complex.I * ((μ - μ₀ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) * ((μ - μ₀ : ℝ) : ℂ))
      have hF_zero : ∀ t ∈ Set.Icc (0 : ℝ) T, F t = 0 := by
        intro t ht
        have hsum_t := hsum t ht
        rw [Finset.sum_insert hnotmem] at hsum_t
        have hmul := congrArg (· * Complex.exp (-Complex.I * (t : ℂ) * (μ₀ : ℂ))) hsum_t
        rw [zero_mul, add_mul, Finset.sum_mul] at hmul
        have hfirst : a μ₀ * Complex.exp (Complex.I * (t : ℂ) * (μ₀ : ℂ)) *
            Complex.exp (-Complex.I * (t : ℂ) * (μ₀ : ℂ)) = a μ₀ := by
          rw [mul_assoc, ← Complex.exp_add]
          simp
        have hrest : ∑ μ ∈ S', a μ * Complex.exp (Complex.I * (t : ℂ) * (μ : ℂ)) *
            Complex.exp (-Complex.I * (t : ℂ) * (μ₀ : ℂ)) =
            ∑ μ ∈ S', a μ * Complex.exp (Complex.I * (t : ℂ) * ((μ - μ₀ : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [mul_assoc, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        rw [hfirst, hrest] at hmul
        exact hmul
      have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
        intro t
        have hterm : ∀ μ ∈ S',
            HasDerivAt (fun s : ℝ ↦ a μ * Complex.exp (Complex.I * (s : ℂ) * ((μ - μ₀ : ℝ) : ℂ)))
              ((a μ * Complex.I * ((μ - μ₀ : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (t : ℂ) * ((μ - μ₀ : ℝ) : ℂ))) t := by
          intro μ _
          have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
            (hasDerivAt_id t).ofReal_comp
          have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) * ((μ - μ₀ : ℝ) : ℂ))
              (Complex.I * ((μ - μ₀ : ℝ) : ℂ)) t := by
            simpa [mul_one] using (hofReal.const_mul Complex.I).mul_const ((μ - μ₀ : ℝ) : ℂ)
          have hexp : HasDerivAt
              (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * ((μ - μ₀ : ℝ) : ℂ)))
              (Complex.exp (Complex.I * (t : ℂ) * ((μ - μ₀ : ℝ) : ℂ)) *
                (Complex.I * ((μ - μ₀ : ℝ) : ℂ))) t :=
            (Complex.hasDerivAt_exp _).comp t hlin
          convert hexp.const_mul (a μ) using 1
          ring
        have hsumd := HasDerivAt.fun_sum (u := S') hterm
        convert (hasDerivAt_const t (a μ₀)).add hsumd using 1
        simp [F']
      have hF'_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) T, F' t = 0 := by
        intro t ht
        have h_ev : (fun _ : ℝ ↦ (0 : ℂ)) =ᶠ[𝓝 t] F := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
          exact (hF_zero s ⟨hs.1.le, hs.2.le⟩).symm
        exact (hF_deriv t).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq h_ev.symm)
      have hF'_cont : Continuous F' := by fun_prop
      have hF'_Icc : ∀ t ∈ Set.Icc (0 : ℝ) T, F' t = 0 := by
        have hcl : Set.Icc (0 : ℝ) T ⊆ {t : ℝ | F' t = 0} := by
          rw [← closure_Ioo hT.ne]
          exact (isClosed_eq hF'_cont continuous_const).closure_subset_iff.mpr hF'_Ioo
        exact fun t ht ↦ hcl ht
      have hS'_sum : ∀ t ∈ Set.Icc (0 : ℝ) T,
          (∑ μ ∈ S', (a μ * Complex.I * ((μ - μ₀ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (t : ℂ) * (μ : ℂ))) = 0 := by
        intro t ht
        have hmul := congrArg (· * Complex.exp (Complex.I * (t : ℂ) * (μ₀ : ℂ))) (hF'_Icc t ht)
        rw [zero_mul, Finset.sum_mul] at hmul
        have heq : ∑ μ ∈ S', (a μ * Complex.I * ((μ - μ₀ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (t : ℂ) * ((μ - μ₀ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (t : ℂ) * (μ₀ : ℂ)) =
            ∑ μ ∈ S', (a μ * Complex.I * ((μ - μ₀ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) * (μ : ℂ)) := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [mul_assoc, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        rwa [heq] at hmul
      have ha_S' : ∀ μ ∈ S', a μ = 0 := by
        intro μ hμ
        have hprod := ih (fun ν ↦ a ν * Complex.I * ((ν - μ₀ : ℝ) : ℂ)) hS'_sum μ hμ
        have hne : μ ≠ μ₀ := fun heq ↦ hnotmem (heq ▸ hμ)
        have hdiff : ((μ - μ₀ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
        rcases mul_eq_zero.mp hprod with h1 | hdiff0
        · rcases mul_eq_zero.mp h1 with h0 | hI
          · exact h0
          · exact absurd hI Complex.I_ne_zero
        · exact absurd hdiff0 hdiff
      have ha_mu0 : a μ₀ = 0 := by
        have h0 := hsum 0 ⟨le_rfl, hT.le⟩
        rw [Finset.sum_insert hnotmem] at h0
        have hrest0 : ∑ μ ∈ S', a μ * Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (μ : ℂ)) = 0 :=
          Finset.sum_eq_zero fun μ hμ ↦ by rw [ha_S' μ hμ, zero_mul]
        rw [hrest0, add_zero] at h0
        simpa using h0
      intro μ hμ
      rcases Finset.mem_insert.mp hμ with rfl | hmem
      · exact ha_mu0
      · exact ha_S' μ hmem

end ExponentialLinearIndependence

/-! ### 3. Finite-dimensional spectral decomposition, Gramian matrix, and `thm:finite` -/

section FiniteGraphs

private lemma finiteDimensional_lp2 (V : Type*) [Finite V] :
    FiniteDimensional ℂ (lp (fun _ : V ↦ ℂ) 2) := by
  have := Fintype.ofFinite V
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact (lpPiLpₗᵢ (fun _ : V ↦ ℂ) ℂ (p := 2)).symm.toLinearEquiv.finiteDimensional

private lemma finrank_lp2 (V : Type*) [Fintype V] :
    Module.finrank ℂ (lp (fun _ : V ↦ ℂ) 2) = Fintype.card V := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have he := (lpPiLpₗᵢ (fun _ : V ↦ ℂ) ℂ (p := 2)).toLinearEquiv.finrank_eq
  simpa [finrank_euclideanSpace] using he

private def gramMatrix {V : Type*} {n : ℕ}
    (ψ : OrthonormalBasis (Fin n) ℂ (lp (fun _ : V ↦ ℂ) 2))
    (lam : Fin n → ℝ) (E : Set V) (T : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun j k ↦ ⟪obsProj E (ψ j), obsProj E (ψ k)⟫_ℂ *
    ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (t : ℂ) * ((lam k - lam j : ℝ) : ℂ))

private lemma gramMatrix_isHermitian {V : Type*} {n : ℕ}
    (ψ : OrthonormalBasis (Fin n) ℂ (lp (fun _ : V ↦ ℂ) 2))
    (lam : Fin n → ℝ) (E : Set V) (T : ℝ) :
    (gramMatrix ψ lam E T).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, gramMatrix, star_mul']
  congr 1
  · exact inner_conj_symm _ _
  · change starRingEnd ℂ
      (∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (t : ℂ) * ((lam j - lam k : ℝ) : ℂ))) =
      ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (t : ℂ) * ((lam k - lam j : ℝ) : ℂ))
    rw [← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring

private lemma schrodingerEvo_eigenbasis_expansion {V : Type*} {n : ℕ}
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    {ψ : OrthonormalBasis (Fin n) ℂ (lp (fun _ : V ↦ ℂ) 2)} {lam : Fin n → ℝ}
    (heig : ∀ k : Fin n, graphLaplacianCLM G hdeg (ψ k) = (lam k : ℂ) • ψ k)
    (u₀ : lp (fun _ : V ↦ ℂ) 2) (t : ℝ) :
    schrodingerEvo G hdeg (0 : V → ℝ) bounded_zero_potential t u₀ =
      ∑ k : Fin n, (ψ.repr u₀ k * Complex.exp (Complex.I * (t : ℂ) * (lam k : ℂ))) • ψ k := by
  conv_lhs => rw [← ψ.sum_repr u₀]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [schrodingerEvo_map_smul_complex,
    schrodingerEvo_zero_potential_eigenvector G hdeg (heig k) t, smul_smul]

private lemma integral_obsProj_schrodingerEvo_eq_gramMatrix {V : Type*} {n : ℕ}
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    {ψ : OrthonormalBasis (Fin n) ℂ (lp (fun _ : V ↦ ℂ) 2)} {lam : Fin n → ℝ}
    (heig : ∀ k : Fin n, graphLaplacianCLM G hdeg (ψ k) = (lam k : ℂ) • ψ k)
    (E : Set V) (T : ℝ) (u₀ : lp (fun _ : V ↦ ℂ) 2) :
    ((∫ t in (0 : ℝ)..T,
        ‖obsProj E (schrodingerEvo G hdeg (0 : V → ℝ) bounded_zero_potential t u₀)‖ ^ 2 : ℝ) : ℂ) =
      star (fun k ↦ ψ.repr u₀ k) ⬝ᵥ (gramMatrix ψ lam E T *ᵥ (fun k ↦ ψ.repr u₀ k)) := by
  let c : Fin n → ℂ := fun k ↦ ψ.repr u₀ k
  have hpoint : ∀ t : ℝ,
      ((‖obsProj E (schrodingerEvo G hdeg (0 : V → ℝ) bounded_zero_potential t u₀)‖ ^ 2 :
          ℝ) : ℂ) =
        ∑ j : Fin n, ∑ k : Fin n,
          (star (c j) * c k * ⟪obsProj E (ψ j), obsProj E (ψ k)⟫_ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * ((lam k - lam j : ℝ) : ℂ)) := by
    intro t
    have hsq : ((‖obsProj E
        (schrodingerEvo G hdeg (0 : V → ℝ) bounded_zero_potential t u₀)‖ ^ 2 : ℝ) : ℂ) =
        ⟪obsProj E (schrodingerEvo G hdeg (0 : V → ℝ) bounded_zero_potential t u₀),
          obsProj E (schrodingerEvo G hdeg (0 : V → ℝ) bounded_zero_potential t u₀)⟫_ℂ := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [hsq, schrodingerEvo_eigenbasis_expansion G hdeg heig u₀ t, map_sum]
    simp_rw [map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hstar : starRingEnd ℂ
        (c j * Complex.exp (Complex.I * (t : ℂ) * (lam j : ℂ))) =
        star (c j) * Complex.exp (-Complex.I * (t : ℂ) * (lam j : ℂ)) := by
      rw [map_mul, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hstar]
    have hexp : Complex.exp (-Complex.I * (t : ℂ) * (lam j : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (lam k : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ) * ((lam k - lam j : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (star (c j) * Complex.exp (-Complex.I * (t : ℂ) * (lam j : ℂ))) *
          ((c k * Complex.exp (Complex.I * (t : ℂ) * (lam k : ℂ))) *
            ⟪obsProj E (ψ j), obsProj E (ψ k)⟫_ℂ)
        = (star (c j) * c k * ⟪obsProj E (ψ j), obsProj E (ψ k)⟫_ℂ) *
            (Complex.exp (-Complex.I * (t : ℂ) * (lam j : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) * (lam k : ℂ))) := by ring
      _ = (star (c j) * c k * ⟪obsProj E (ψ j), obsProj E (ψ k)⟫_ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * ((lam k - lam j : ℝ) : ℂ)) := by rw [hexp]
  have hint_exp : ∀ j k : Fin n,
      IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * ((lam k - lam j : ℝ) : ℂ)))
        volume 0 T := fun j k ↦
    (by fun_prop : Continuous _).intervalIntegrable 0 T
  have hint_inner : ∀ j : Fin n,
      IntervalIntegrable
        (fun t : ℝ ↦ ∑ k : Fin n,
          (star (c j) * c k * ⟪obsProj E (ψ j), obsProj E (ψ k)⟫_ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * ((lam k - lam j : ℝ) : ℂ)))
        volume 0 T := fun j ↦
    (by fun_prop : Continuous _).intervalIntegrable 0 T
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hint_inner j), dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (fun k _ ↦ (hint_exp j k).const_mul _),
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  dsimp only [gramMatrix, c]
  ac_rfl

private lemma gramMatrix_posDef {V : Type*} {n : ℕ}
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    {ψ : OrthonormalBasis (Fin n) ℂ (lp (fun _ : V ↦ ℂ) 2)} {lam : Fin n → ℝ}
    (heig : ∀ k : Fin n, graphLaplacianCLM G hdeg (ψ k) = (lam k : ℂ) • ψ k)
    (E : Set V) {T : ℝ} (hT : 0 < T)
    (hno : ∀ (μ : ℝ) (f : lp (fun _ : V ↦ ℂ) 2),
      graphLaplacianCLM G hdeg f = (μ : ℂ) • f → obsProj E f = 0 → f = 0) :
    (gramMatrix ψ lam E T).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (gramMatrix_isHermitian ψ lam E T) fun c hc ↦ ?_
  let u₀ : lp (fun _ : V ↦ ℂ) 2 := ∑ k : Fin n, c k • ψ k
  have hc_repr : ∀ k : Fin n, ψ.repr u₀ k = c k := fun j ↦ by
    rw [ψ.repr_apply_apply]
    simp only [u₀, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single j]
    · have h1 : ⟪ψ j, ψ j⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, ψ.orthonormal.1 j]
        simp
      rw [h1, mul_one]
    · intro k _ hkj
      rw [ψ.orthonormal.2 hkj.symm, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hc_fun : (fun k : Fin n ↦ ψ.repr u₀ k) = c := funext hc_repr
  have hEeq := integral_obsProj_schrodingerEvo_eq_gramMatrix G hdeg heig E T u₀
  rw [hc_fun] at hEeq
  rw [← hEeq, Complex.zero_lt_real]
  have hcont : Continuous fun t : ℝ ↦
      ‖obsProj E (schrodingerEvo G hdeg (0 : V → ℝ) bounded_zero_potential t u₀)‖ ^ 2 :=
    ((obsProj E).continuous.comp
      ((StronglyContinuousGroup.ofBoundedExp
        (-schrodingerOp G hdeg (0 : V → ℝ) bounded_zero_potential)).continuous_orbit u₀)).norm.pow 2
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T,
      ‖obsProj E (schrodingerEvo G hdeg (0 : V → ℝ) bounded_zero_potential t u₀)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hc ?_
  have hIcc_zero : ∀ t ∈ Set.Icc (0 : ℝ) T,
      obsProj E (schrodingerEvo G hdeg (0 : V → ℝ) bounded_zero_potential t u₀) = 0 := by
    intro t ht
    by_contra hne
    have hpos : 0 <
        ‖obsProj E (schrodingerEvo G hdeg (0 : V → ℝ) bounded_zero_potential t u₀)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hint_pos := intervalIntegral.integral_pos hT hcont.continuousOn
      (fun _ _ ↦ sq_nonneg _) ⟨t, ht, hpos⟩
    linarith
  let S : Finset ℝ := Finset.univ.image lam
  let w : ℝ → lp (fun _ : V ↦ ℂ) 2 :=
    fun μ ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ lam k = μ), c k • ψ k
  have hw_eig : ∀ μ : ℝ, graphLaplacianCLM G hdeg (w μ) = (μ : ℂ) • w μ := fun μ ↦ by
    simp only [w, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlam : lam k = μ := (Finset.mem_filter.mp hk).2
    rw [heig k, hlam, smul_smul, mul_comm, ← smul_smul]
  have hw_obs : ∀ μ ∈ S, obsProj E (w μ) = 0 := by
    intro μ hμS
    rw [obsProj_eq_zero_iff]
    intro x hx
    have hx_Icc : ∀ t ∈ Set.Icc (0 : ℝ) T,
        (∑ ν ∈ S, (w ν x) * Complex.exp (Complex.I * (t : ℂ) * (ν : ℂ))) = 0 := by
      intro t ht
      have hut := hIcc_zero t ht
      rw [obsProj_eq_zero_iff] at hut
      have hutx := hut x hx
      rw [schrodingerEvo_eigenbasis_expansion G hdeg heig u₀ t] at hutx
      simp_rw [hc_repr] at hutx
      have heval : (∑ k : Fin n, (c k * Complex.exp (Complex.I * (t : ℂ) * (lam k : ℂ))) •
          ψ k) x =
          ∑ k : Fin n, (c k * Complex.exp (Complex.I * (t : ℂ) * (lam k : ℂ))) * ψ k x := by
        simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [heval] at hutx
      have hgroup : ∑ k : Fin n,
          (c k * Complex.exp (Complex.I * (t : ℂ) * (lam k : ℂ))) * ψ k x =
          ∑ ν ∈ S, (w ν x) * Complex.exp (Complex.I * (t : ℂ) * (ν : ℂ)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := lam) (t := S)
          (fun k _ ↦ Finset.mem_image_of_mem lam (Finset.mem_univ k))]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        have hwx : w ν x = ∑ k ∈ Finset.univ.filter (fun k ↦ lam k = ν), c k * ψ k x := by
          simp only [w, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        rw [hwx, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlam : lam k = ν := (Finset.mem_filter.mp hk).2
        rw [hlam]
        ring
      rwa [hgroup] at hutx
    exact exp_linearIndependent_Icc hT S (fun ν ↦ w ν x) hx_Icc μ hμS
  have hw_zero : ∀ μ ∈ S, w μ = 0 := fun μ hμ ↦ hno μ (w μ) (hw_eig μ) (hw_obs μ hμ)
  have hu0_zero : u₀ = 0 := by
    have hsplit : u₀ = ∑ μ ∈ S, w μ := by
      dsimp only [u₀, w]
      exact (Finset.sum_fiberwise_of_maps_to (g := lam) (t := S)
        (fun k _ ↦ Finset.mem_image_of_mem lam (Finset.mem_univ k))
        (fun k ↦ c k • ψ k)).symm
    rw [hsplit]
    exact Finset.sum_eq_zero hw_zero
  rw [← hc_fun, hu0_zero, map_zero]
  rfl

private lemma re_dotProduct_mulVec_ge_eigenvalue_lb {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) {μ : ℝ}
    (hμ : ∀ i : Fin n, μ ≤ hA.eigenvalues i) (c : Fin n → ℂ) :
    μ * ∑ k : Fin n, ‖c k‖ ^ 2 ≤ (star c ⬝ᵥ (A *ᵥ c)).re := by
  let U : Matrix (Fin n) (Fin n) ℂ := hA.eigenvectorUnitary
  let d : Fin n → ℂ := (star U) *ᵥ c
  have hstar_d : star d = star c ᵥ* U := by
    simp only [d, Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, star_star]
  have hd_norm : ∑ i : Fin n, ‖d i‖ ^ 2 = ∑ k : Fin n, ‖c k‖ ^ 2 := by
    have hdot : star d ⬝ᵥ d = star c ⬝ᵥ c := by
      calc star d ⬝ᵥ d
          = (star c ᵥ* U) ⬝ᵥ ((star U) *ᵥ c) := by rw [hstar_d]
        _ = star c ⬝ᵥ (U *ᵥ ((star U) *ᵥ c)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star c ⬝ᵥ ((U * star U) *ᵥ c) := by rw [Matrix.mulVec_mulVec]
        _ = star c ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ c) := by
            rw [show U * star U = (1 : Matrix (Fin n) (Fin n) ℂ) from by
              rw [← Unitary.coe_star]
              exact Unitary.coe_mul_star_self hA.eigenvectorUnitary]
        _ = star c ⬝ᵥ c := by rw [Matrix.one_mulVec]
    have hre : ∀ v : Fin n → ℂ, (star v ⬝ᵥ v).re = ∑ i : Fin n, ‖v i‖ ^ 2 := fun v ↦ by
      simp only [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (starRingEnd ℂ (v i) * v i).re = ‖v i‖ ^ 2
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← hre d, ← hre c, hdot]
  have hquad : star c ⬝ᵥ (A *ᵥ c) =
      ∑ i : Fin n, (hA.eigenvalues i : ℂ) * ((‖d i‖ ^ 2 : ℝ) : ℂ) := by
    have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
    calc star c ⬝ᵥ (A *ᵥ c)
        = star c ⬝ᵥ ((U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U) *ᵥ c) := by
            conv_lhs => rw [hspec]
      _ = star c ⬝ᵥ (U *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ d)) := by
            simp only [d, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (star c ᵥ* U) ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ d) := by
            rw [Matrix.dotProduct_mulVec]
      _ = star d ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ d) := by
            rw [hstar_d]
      _ = ∑ i : Fin n, star (d i) * ((hA.eigenvalues i : ℂ) * d i) := by
            simp [dotProduct, Matrix.mulVec_diagonal]
      _ = ∑ i : Fin n, (hA.eigenvalues i : ℂ) * ((‖d i‖ ^ 2 : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hnormsq : star (d i) * d i = ((‖d i‖ ^ 2 : ℝ) : ℂ) := by
              change starRingEnd ℂ (d i) * d i = _
              rw [Complex.conj_mul', ← Complex.ofReal_pow]
            rw [← hnormsq]
            ring
  have hre_quad : (star c ⬝ᵥ (A *ᵥ c)).re = ∑ i : Fin n, hA.eigenvalues i * ‖d i‖ ^ 2 := by
    rw [hquad, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre_quad, ← hd_norm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hμ i) (sq_nonneg _)

private lemma observableAtAnyTime_of_no_hidden_eigenfunction
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D) (E : Set V)
    (hno : ∀ (lam : ℝ) (f : lp (fun _ : V ↦ ℂ) 2),
      graphLaplacianCLM G hdeg f = (lam : ℂ) • f → obsProj E f = 0 → f = 0) :
    ObservableAtAnyTime G hdeg (0 : V → ℝ) bounded_zero_potential E := by
  intro T hT
  rw [observableAtTime_iff]
  by_cases hne : Nonempty V
  · have : Nonempty (Fin (Fintype.card V)) :=
      Fin.pos_iff_nonempty.mp Fintype.card_pos
    have : FiniteDimensional ℂ (lp (fun _ : V ↦ ℂ) 2) := finiteDimensional_lp2 V
    let n : ℕ := Fintype.card V
    have hn : Module.finrank ℂ (lp (fun _ : V ↦ ℂ) 2) = n := finrank_lp2 V
    have hSymm : ((graphLaplacianCLM G hdeg : lp (fun _ : V ↦ ℂ) 2 →ₗ[ℂ]
        lp (fun _ : V ↦ ℂ) 2)).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjoint_graphLaplacianCLM G hdeg)
    let ψ : OrthonormalBasis (Fin n) ℂ (lp (fun _ : V ↦ ℂ) 2) :=
      hSymm.eigenvectorBasis hn
    let lam : Fin n → ℝ := hSymm.eigenvalues hn
    have heig : ∀ k : Fin n, graphLaplacianCLM G hdeg (ψ k) = (lam k : ℂ) • ψ k :=
      fun k ↦ hSymm.apply_eigenvectorBasis hn k
    let Gmat := gramMatrix ψ lam E T
    have hGherm : Gmat.IsHermitian := gramMatrix_isHermitian ψ lam E T
    have hGpos : Gmat.PosDef := gramMatrix_posDef G hdeg heig E hT hno
    let μ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty hGherm.eigenvalues
    have hμ_pos : 0 < μ_min :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hGpos.eigenvalues_pos i
    have hμ_le : ∀ i : Fin n, μ_min ≤ hGherm.eigenvalues i :=
      fun i ↦ Finset.inf'_le hGherm.eigenvalues (Finset.mem_univ i)
    refine ⟨μ_min, hμ_pos, fun u₀ ↦ ?_⟩
    let c : Fin n → ℂ := fun k ↦ ψ.repr u₀ k
    have hEeq := integral_obsProj_schrodingerEvo_eq_gramMatrix G hdeg heig E T u₀
    have hnorm_u0 : ‖u₀‖ ^ 2 = ∑ k : Fin n, ‖c k‖ ^ 2 := by
      have hr := ψ.repr.norm_map u₀
      rw [← hr, PiLp.norm_sq_eq_of_L2]
    have hre := re_dotProduct_mulVec_ge_eigenvalue_lb hGherm hμ_le c
    have hEre : (star c ⬝ᵥ (Gmat *ᵥ c)).re =
        ∫ t in (0 : ℝ)..T,
          ‖obsProj E (schrodingerEvo G hdeg (0 : V → ℝ) bounded_zero_potential t u₀)‖ ^ 2 := by
      have h := congrArg Complex.re hEeq
      simpa using h.symm
    rw [hnorm_u0, ← hEre]
    exact hre
  · have : IsEmpty V := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, fun u₀ ↦ ?_⟩
    have hu0 : u₀ = 0 := by ext x; exact isEmptyElim x
    rw [hu0, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _

/-- Any finite graph has uniformly bounded vertex degree. -/
theorem finiteGraph_bounded_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D :=
  ⟨Fintype.card V, fun x ↦ (G.degree_lt_card_verts x).le⟩

/-- **Finite-graph observability equivalence**:
for a finite combinatorial graph `G` with zero potential, observability of `E ⊆ V` at some
positive time, observability at every positive time, and absence of nonzero `Δ_disc`-eigenfunctions
vanishing on `E` are equivalent. -/
theorem finiteGraph_observability_tfae {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D) (E : Set V) :
    List.TFAE
      [ ObservableAtSomeTime G hdeg (0 : V → ℝ) bounded_zero_potential E,
        ObservableAtAnyTime G hdeg (0 : V → ℝ) bounded_zero_potential E,
        ∀ (lam : ℝ) (f : lp (fun _ : V ↦ ℂ) 2),
          graphLaplacianCLM G hdeg f = (lam : ℂ) • f → obsProj E f = 0 → f = 0 ] := by
  tfae_have 1 → 3 := fun hobs lam f heig hE ↦ by
    by_contra hf0
    exact not_observableAtSomeTime_of_hidden_eigenfunction G hdeg hf0 heig hE hobs
  tfae_have 3 → 2 := fun hno ↦ observableAtAnyTime_of_no_hidden_eigenfunction G hdeg E hno
  tfae_have 2 → 1 := fun h ↦
    observableAtAnyTime_imp_someTime G hdeg (0 : V → ℝ) bounded_zero_potential h
  tfae_finish

/-- On a finite graph with zero potential, observability at some positive time is equivalent to
observability at every positive time. -/
theorem observableAtSomeTime_iff_observableAtAnyTime {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (E : Set V) :
    ObservableAtSomeTime G hdeg (0 : V → ℝ) bounded_zero_potential E ↔
      ObservableAtAnyTime G hdeg (0 : V → ℝ) bounded_zero_potential E :=
  (finiteGraph_observability_tfae G hdeg E).out 1 2

/-- On a finite graph with zero potential, observability at some positive time holds iff no
nonzero `Δ_disc`-eigenfunction vanishes on `E`. -/
theorem observableAtSomeTime_iff_no_hidden_eigenfunction {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (E : Set V) :
    ObservableAtSomeTime G hdeg (0 : V → ℝ) bounded_zero_potential E ↔
      ∀ (lam : ℝ) (f : lp (fun _ : V ↦ ℂ) 2),
        graphLaplacianCLM G hdeg f = (lam : ℂ) • f → obsProj E f = 0 → f = 0 :=
  (finiteGraph_observability_tfae G hdeg E).out 1 3

/-- On a finite graph with zero potential, observability at any positive time holds iff no
nonzero `Δ_disc`-eigenfunction vanishes on `E`. -/
theorem observableAtAnyTime_iff_no_hidden_eigenfunction {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∃ D : ℕ, ∀ x : V, G.degree x ≤ D)
    (E : Set V) :
    ObservableAtAnyTime G hdeg (0 : V → ℝ) bounded_zero_potential E ↔
      ∀ (lam : ℝ) (f : lp (fun _ : V ↦ ℂ) 2),
        graphLaplacianCLM G hdeg f = (lam : ℂ) • f → obsProj E f = 0 → f = 0 :=
  (finiteGraph_observability_tfae G hdeg E).out 2 3

end FiniteGraphs

end Papers.arxiv_2511_10358

end
