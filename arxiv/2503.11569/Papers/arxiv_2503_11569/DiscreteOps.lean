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

public import PaperLib.Analysis.IntegralEquation.NystromPerturbation
public import PaperLib.NumericalAnalysis.Approximation.Sinc.DoubleExpTransform
public import PaperLib.NumericalAnalysis.Approximation.Sinc.Projector
public import Papers.arxiv_2503_11569.Defs

/-!
# Discrete Conformal, SE, and DE Sinc-Nyström Operators and Collocation Matrices

This module defines the discrete Sinc-Nyström Volterra and Fredholm integral operators and the
corresponding finite-dimensional collocation matrices on `C(Set.Icc a b, ℂ)` for general
conformal strip transformations as well as the single-exponential (`SE`) and double-exponential
(`DE`) specializations of Sections 4 and 6 of Okayama (`arXiv:2503.11569v3`).

## Main declarations

* General conformal operators and matrices: `discreteVolterraCLM`, `discreteFredholmCLM`,
  `discreteVolterraMatrix`, `discreteFredholmMatrix`, `discreteVolterraCLM_nodal_invariance`,
  `discreteFredholmCLM_nodal_invariance`, `isCompactOperator_discreteVolterraCLM`,
  `isCompactOperator_discreteFredholmCLM`,
  `isCompactOperator_discreteVolterraCLM_add_discreteFredholmCLM`,
  `opNorm_discreteVolterraCLM_le`, `opNorm_discreteFredholmCLM_le`,
  `opNorm_discreteVolterraCLM_add_discreteFredholmCLM_le`,
  `discreteCollocation_equiv_nystrom_and_matrix`.
* `SE` specializations: `volterraSECLM`, `fredholmSECLM`, `volterraSEMatrix`, `fredholmSEMatrix`,
  `isCompactOperator_volterraSECLM_add_fredholmSECLM`, `opNorm_volterraSECLM_add_fredholmSECLM_le`,
  `seCollocation_iff_isUnit_matrix`, `seNystrom_iff_seCollocation_and_eq`.
* `DE` specializations: `volterraDECLM`, `fredholmDECLM`, `volterraDEMatrix`, `fredholmDEMatrix`,
  `isCompactOperator_volterraDECLM_add_fredholmDECLM`, `opNorm_volterraDECLM_add_fredholmDECLM_le`,
  `deCollocation_iff_isUnit_matrix`, `deNystrom_iff_deCollocation_and_eq`.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* Section 3.1 (lines 605–613), Section 4.1 (`\label{eq:linear-eq-SE-Sinc}`, lines 940–960),
  Section 6.3 (`\label{thm:error-SE-Nystroem}`, lines 1541–1575), and Section 6.4
  (`\label{prop:SE-collocation-system}`, lines 1598–1659):
  `volterraSECLM`, `fredholmSECLM`, `volterraSEMatrix`, `fredholmSEMatrix`,
  `opNorm_volterraSECLM_add_fredholmSECLM_le`, `seCollocation_iff_isUnit_matrix`,
  `seNystrom_iff_seCollocation_and_eq`.
* Section 4.2 (`\label{eq:linear-eq-DE-Sinc}`, lines 1011–1053), Section 6.6
  (`\label{thm:error-DE-Nystroem}`, lines 1890–1920), and Section 6.7
  (`\label{prop:DE-collocation-system}`, lines 1943–1965):
  `volterraDECLM`, `fredholmDECLM`, `volterraDEMatrix`, `fredholmDEMatrix`,
  `opNorm_volterraDECLM_add_fredholmDECLM_le`, `deCollocation_iff_isUnit_matrix`,
  `deNystrom_iff_deCollocation_and_eq`.

## Formalization notes

In `VolterraFredholm.tex` (`arXiv:2503.11569v3`), Section 4.2, the displayed definition of
$\mathcal{K}_N^{\mathrm{DE}}$ (line 1018) prints `k_1` where `k_2` is intended, whereas the matrix
formula $K_n^{\mathrm{DE}}$ (line 1051) and the proofs in Section 6.6 (lines 1833, 1904) use
`k_2`; `fredholmDECLM` uses `k_2` consistently throughout.
-/

public section

namespace Papers.arxiv_2503_11569

open Filter Set Topology
open scoped Matrix

/-! ### 1. General Conformal Sinc-Nyström Operators and Collocation Matrices -/

private lemma continuous_kernel_left_Icc {a b : ℝ} {k : ℂ → ℂ → ℂ}
    (hk : ContinuousOn (Function.uncurry k)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    Continuous (fun t : Set.Icc a b ↦ k (t : ℝ) (s : ℂ)) :=
  hk.comp_continuous
    ((Complex.continuous_ofReal.comp continuous_subtype_val).prodMk continuous_const)
    fun t ↦ ⟨⟨t, t.2, rfl⟩, ⟨s, hs, rfl⟩⟩

private noncomputable def discreteVolterraBasis {a b : ℝ} (hab : a < b) {ψ ψInv : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Set.Ioo a b)
    (hright : ∀ t ∈ Set.Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
    (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
    (ψ' : ℝ → ℝ) (k₁ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (j : Finset.Icc (-(N : ℤ)) N) : C(Set.Icc a b, ℂ) :=
  ⟨fun t ↦ k₁ (t : ℝ) (ψ ((j : ℤ) * h)) * (ψ' ((j : ℤ) * h) : ℂ),
      (continuous_kernel_left_Icc hk₁ ⟨(hψ_mem _).1.le, (hψ_mem _).2.le⟩).mul
        continuous_const⟩ *
    Sinc.pulledIndefSincC ℂ hab hψ_cont hψ_mem hright hleft hlim_a hlim_b (j : ℤ) hh

private noncomputable def discreteFredholmBasis {a b : ℝ} {ψ : ℝ → ℝ}
    (hψ_mem : ∀ x : ℝ, ψ x ∈ Set.Ioo a b) (ψ' : ℝ → ℝ) (k₂ : ℂ → ℂ → ℂ)
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (h : ℝ) (j : ℤ) : C(Set.Icc a b, ℂ) :=
  ⟨fun t ↦ (h : ℂ) * (k₂ (t : ℝ) (ψ (j * h)) * (ψ' (j * h) : ℂ)),
    continuous_const.mul ((continuous_kernel_left_Icc hk₂
      ⟨(hψ_mem _).1.le, (hψ_mem _).2.le⟩).mul continuous_const)⟩

section GeneralMatrix

variable (ψ ψ' : ℝ → ℝ) (k₁ k₂ : ℂ → ℂ → ℂ) (N : ℕ) (h : ℝ) (i j : Finset.Icc (-(N : ℤ)) N)

/-- General conformal Sinc-collocation Volterra matrix `V_N`. -/
noncomputable def discreteVolterraMatrix :
    Matrix (Finset.Icc (-(N : ℤ)) N) (Finset.Icc (-(N : ℤ)) N) ℂ :=
  Matrix.of fun r c ↦
    k₁ (ψ ((r : ℤ) * h)) (ψ ((c : ℤ) * h)) * (ψ' ((c : ℤ) * h) : ℂ) *
      (Sinc.indefBasis (c : ℤ) h ((r : ℤ) * h) : ℂ)

/-- Definitional entry formula for `discreteVolterraMatrix`. -/
theorem discreteVolterraMatrix_def :
    discreteVolterraMatrix ψ ψ' k₁ N h i j =
      k₁ (ψ ((i : ℤ) * h)) (ψ ((j : ℤ) * h)) * (ψ' ((j : ℤ) * h) : ℂ) *
        (Sinc.indefBasis (j : ℤ) h ((i : ℤ) * h) : ℂ) := by unfold discreteVolterraMatrix; rfl

@[simp, grind =]
theorem discreteVolterraMatrix_apply :
    discreteVolterraMatrix ψ ψ' k₁ N h i j =
      k₁ (ψ ((i : ℤ) * h)) (ψ ((j : ℤ) * h)) * (ψ' ((j : ℤ) * h) : ℂ) *
        (Sinc.indefBasis (j : ℤ) h ((i : ℤ) * h) : ℂ) :=
  discreteVolterraMatrix_def ψ ψ' k₁ N h i j

/-- General conformal Sinc-collocation Fredholm matrix `K_N`. -/
noncomputable def discreteFredholmMatrix :
    Matrix (Finset.Icc (-(N : ℤ)) N) (Finset.Icc (-(N : ℤ)) N) ℂ :=
  Matrix.of fun r c ↦
    k₂ (ψ ((r : ℤ) * h)) (ψ ((c : ℤ) * h)) * (ψ' ((c : ℤ) * h) : ℂ) * (h : ℂ)

/-- Definitional entry formula for `discreteFredholmMatrix`. -/
theorem discreteFredholmMatrix_def :
    discreteFredholmMatrix ψ ψ' k₂ N h i j =
      k₂ (ψ ((i : ℤ) * h)) (ψ ((j : ℤ) * h)) * (ψ' ((j : ℤ) * h) : ℂ) * (h : ℂ) := by
  unfold discreteFredholmMatrix; rfl

@[simp, grind =]
theorem discreteFredholmMatrix_apply :
    discreteFredholmMatrix ψ ψ' k₂ N h i j =
      k₂ (ψ ((i : ℤ) * h)) (ψ ((j : ℤ) * h)) * (ψ' ((j : ℤ) * h) : ℂ) * (h : ℂ) :=
  discreteFredholmMatrix_def ψ ψ' k₂ N h i j

end GeneralMatrix

section GeneralVolterra

variable {a b : ℝ} (hab : a < b) {ψ ψInv : ℝ → ℝ}
  (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Set.Ioo a b)
  (hright : ∀ t ∈ Set.Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
  (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
  (ψ' : ℝ → ℝ) (k₁ : ℂ → ℂ → ℂ)
  (hk₁ : ContinuousOn (Function.uncurry k₁)
    ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
  (N : ℕ) {h : ℝ} (hh : 0 < h)

/-- General conformal Sinc-Nyström Volterra quadrature operator on `C(Set.Icc a b, ℂ)`. -/
noncomputable def discreteVolterraCLM : C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) :=
  ∑ j : Finset.Icc (-(N : ℤ)) N,
    (ContinuousMap.evalCLM ℂ (Sinc.genSincNode hψ_mem N h j)).smulRight
      (discreteVolterraBasis hab hψ_cont hψ_mem hright hleft hlim_a hlim_b ψ' k₁ hk₁ N hh j)

/-- Definitional pointwise evaluation of `discreteVolterraCLM` on `Set.Icc a b`. -/
theorem discreteVolterraCLM_def (f : C(Set.Icc a b, ℂ)) (t : Set.Icc a b) :
    discreteVolterraCLM hab hψ_cont hψ_mem hright hleft hlim_a hlim_b ψ' k₁ hk₁ N hh f t =
      ∑ j : Finset.Icc (-(N : ℤ)) N,
        k₁ (t : ℝ) (ψ ((j : ℤ) * h)) * f (Sinc.genSincNode hψ_mem N h j) *
          (ψ' ((j : ℤ) * h) : ℂ) *
          Sinc.pulledIndefSincC ℂ hab hψ_cont hψ_mem hright hleft hlim_a hlim_b (j : ℤ) hh t := by
  unfold discreteVolterraCLM
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousMap.coe_sum,
    ContinuousLinearMap.smulRight_apply, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
    smul_eq_mul, discreteVolterraBasis, ContinuousMap.mul_apply, ContinuousMap.coe_mk]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

@[simp, grind =]
theorem discreteVolterraCLM_apply_Ioo (f : C(Set.Icc a b, ℂ)) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    discreteVolterraCLM hab hψ_cont hψ_mem hright hleft hlim_a hlim_b ψ' k₁ hk₁ N hh f
        ⟨t, ht.1.le, ht.2.le⟩ =
      ∑ j : Finset.Icc (-(N : ℤ)) N,
        k₁ (t : ℂ) (ψ ((j : ℤ) * h)) * f (Sinc.genSincNode hψ_mem N h j) *
          (ψ' ((j : ℤ) * h) : ℂ) * (Sinc.indefBasis (j : ℤ) h (ψInv t) : ℂ) := by
  rw [discreteVolterraCLM_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Sinc.pulledIndefSincC_apply_Ioo ℂ hab hψ_cont hψ_mem hright hleft hlim_a hlim_b
      (j : ℤ) hh ht]; rfl

@[simp, grind =]
theorem discreteVolterraCLM_apply_left (f : C(Set.Icc a b, ℂ)) :
    discreteVolterraCLM hab hψ_cont hψ_mem hright hleft hlim_a hlim_b ψ' k₁ hk₁ N hh f
        ⟨a, le_rfl, hab.le⟩ = 0 := by rw [discreteVolterraCLM_def]; simp

@[simp, grind =]
theorem discreteVolterraCLM_apply_right (f : C(Set.Icc a b, ℂ)) :
    discreteVolterraCLM hab hψ_cont hψ_mem hright hleft hlim_a hlim_b ψ' k₁ hk₁ N hh f
        ⟨b, hab.le, le_rfl⟩ =
      ∑ j : Finset.Icc (-(N : ℤ)) N,
        k₁ (b : ℂ) (ψ ((j : ℤ) * h)) * f (Sinc.genSincNode hψ_mem N h j) *
          (ψ' ((j : ℤ) * h) : ℂ) * (h : ℂ) := by rw [discreteVolterraCLM_def]; simp

@[simp, grind =]
theorem discreteVolterraCLM_apply_node (f : C(Set.Icc a b, ℂ)) (i : Finset.Icc (-(N : ℤ)) N) :
    discreteVolterraCLM hab hψ_cont hψ_mem hright hleft hlim_a hlim_b ψ' k₁ hk₁ N hh f
        (Sinc.genSincNode hψ_mem N h i) =
      ∑ j : Finset.Icc (-(N : ℤ)) N,
        k₁ (ψ ((i : ℤ) * h)) (ψ ((j : ℤ) * h)) * f (Sinc.genSincNode hψ_mem N h j) *
          (ψ' ((j : ℤ) * h) : ℂ) * (Sinc.indefBasis (j : ℤ) h ((i : ℤ) * h) : ℂ) := by
  rw [discreteVolterraCLM_def]; simp

/-- Nodal matrix action of `discreteVolterraCLM`. -/
theorem discreteVolterraCLM_node_eq_mulVec (f : C(Set.Icc a b, ℂ))
    (i : Finset.Icc (-(N : ℤ)) N) :
    discreteVolterraCLM hab hψ_cont hψ_mem hright hleft hlim_a hlim_b ψ' k₁ hk₁ N hh f
        (Sinc.genSincNode hψ_mem N h i) =
      ∑ j : Finset.Icc (-(N : ℤ)) N,
        discreteVolterraMatrix ψ ψ' k₁ N h i j * f (Sinc.genSincNode hψ_mem N h j) := by
  rw [discreteVolterraCLM_apply_node]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [discreteVolterraMatrix_apply]; ring

/-- `discreteVolterraCLM` depends on `f` only via its values at `Sinc.genSincNode`. -/
theorem discreteVolterraCLM_nodal_invariance {f₁ f₂ : C(Set.Icc a b, ℂ)}
    (hfg : ∀ j : Finset.Icc (-(N : ℤ)) N,
      f₁ (Sinc.genSincNode hψ_mem N h j) = f₂ (Sinc.genSincNode hψ_mem N h j)) :
    discreteVolterraCLM hab hψ_cont hψ_mem hright hleft hlim_a hlim_b ψ' k₁ hk₁ N hh f₁ =
      discreteVolterraCLM hab hψ_cont hψ_mem hright hleft hlim_a hlim_b ψ' k₁ hk₁ N hh f₂ := by
  ext t; rw [discreteVolterraCLM_def, discreteVolterraCLM_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hfg j]

/-- Compactness of `discreteVolterraCLM` via nodal invariance. -/
theorem isCompactOperator_discreteVolterraCLM :
    IsCompactOperator
      (discreteVolterraCLM hab hψ_cont hψ_mem hright hleft hlim_a hlim_b ψ' k₁ hk₁ N hh) :=
  IntegralEquation.isCompactOperator_of_nodal_invariance
    (Sinc.genSincBasis_node ℂ hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh)
    (fun _ _ hf ↦ discreteVolterraCLM_nodal_invariance hab hψ_cont hψ_mem hright hleft
      hlim_a hlim_b ψ' k₁ hk₁ N hh hf)

/-- Operator-norm bound for `discreteVolterraCLM` via `‖pulledIndefSincC‖ ≤ (11 / 10) * h`. -/
theorem opNorm_discreteVolterraCLM_le {K₁ : ℝ}
    (hK₁ : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖k₁ (t : ℂ) (s : ℂ)‖ ≤ K₁) :
    ‖discreteVolterraCLM hab hψ_cont hψ_mem hright hleft hlim_a hlim_b ψ' k₁ hk₁ N hh‖ ≤
      K₁ * (11 / 10) * (h * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, |ψ' ((j : ℝ) * h)|) := by
  have hK₁0 : 0 ≤ K₁ := (norm_nonneg (k₁ (a : ℂ) (a : ℂ))).trans
    (hK₁ a (left_mem_Icc.mpr hab.le) a (left_mem_Icc.mpr hab.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [discreteVolterraCLM_def]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum
      (g := fun j : Finset.Icc (-(N : ℤ)) N ↦ (K₁ * (11 / 10) * h * ‖f‖) * |ψ' ((j : ℝ) * h)|)
      fun j _ ↦ ?_).trans_eq ?_
  · have hJ := (ContinuousMap.norm_coe_le_norm _ t).trans
      (Sinc.norm_pulledIndefSincC_le ℂ hab hψ_cont hψ_mem hright hleft hlim_a hlim_b (j : ℤ) hh)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (mul_le_mul (mul_le_mul
      (hK₁ t.1 t.2 (ψ ((j : ℤ) * h)) ⟨(hψ_mem _).1.le, (hψ_mem _).2.le⟩)
      (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _) hK₁0)
      le_rfl (abs_nonneg _) (by positivity)) hJ (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  · rw [← Finset.mul_sum,
      Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N) (fun j : ℤ ↦ |ψ' ((j : ℝ) * h)|)]; ring

end GeneralVolterra

section GeneralFredholm

variable {a b : ℝ} {ψ : ℝ → ℝ} (hψ_mem : ∀ x : ℝ, ψ x ∈ Set.Ioo a b) (ψ' : ℝ → ℝ)
  (k₂ : ℂ → ℂ → ℂ)
  (hk₂ : ContinuousOn (Function.uncurry k₂)
    ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
  (N : ℕ) (h : ℝ)

/-- General conformal Sinc-Nyström Fredholm quadrature operator on `C(Set.Icc a b, ℂ)`. -/
noncomputable def discreteFredholmCLM : C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) :=
  ∑ j : Finset.Icc (-(N : ℤ)) N,
    (ContinuousMap.evalCLM ℂ (Sinc.genSincNode hψ_mem N h j)).smulRight
      (discreteFredholmBasis hψ_mem ψ' k₂ hk₂ h (j : ℤ))

/-- Definitional pointwise evaluation of `discreteFredholmCLM` on `Set.Icc a b`. -/
theorem discreteFredholmCLM_def (f : C(Set.Icc a b, ℂ)) (t : Set.Icc a b) :
    discreteFredholmCLM hψ_mem ψ' k₂ hk₂ N h f t =
      (h : ℂ) * ∑ j : Finset.Icc (-(N : ℤ)) N,
        k₂ (t : ℝ) (ψ ((j : ℤ) * h)) * f (Sinc.genSincNode hψ_mem N h j) *
          (ψ' ((j : ℤ) * h) : ℂ) := by
  unfold discreteFredholmCLM
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousMap.coe_sum,
    ContinuousLinearMap.smulRight_apply, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
    smul_eq_mul, discreteFredholmBasis, ContinuousMap.coe_mk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

@[simp, grind =] theorem discreteFredholmCLM_apply (f : C(Set.Icc a b, ℂ)) (t : Set.Icc a b) :
    discreteFredholmCLM hψ_mem ψ' k₂ hk₂ N h f t =
      (h : ℂ) * ∑ j : Finset.Icc (-(N : ℤ)) N,
        k₂ (t : ℝ) (ψ ((j : ℤ) * h)) * f (Sinc.genSincNode hψ_mem N h j) *
          (ψ' ((j : ℤ) * h) : ℂ) :=
  discreteFredholmCLM_def hψ_mem ψ' k₂ hk₂ N h f t

theorem discreteFredholmCLM_apply_node (f : C(Set.Icc a b, ℂ)) (i : Finset.Icc (-(N : ℤ)) N) :
    discreteFredholmCLM hψ_mem ψ' k₂ hk₂ N h f (Sinc.genSincNode hψ_mem N h i) =
      (h : ℂ) * ∑ j : Finset.Icc (-(N : ℤ)) N,
        k₂ (ψ ((i : ℤ) * h)) (ψ ((j : ℤ) * h)) * f (Sinc.genSincNode hψ_mem N h j) *
          (ψ' ((j : ℤ) * h) : ℂ) := by simp

/-- Nodal matrix action of `discreteFredholmCLM`. -/
theorem discreteFredholmCLM_node_eq_mulVec (f : C(Set.Icc a b, ℂ))
    (i : Finset.Icc (-(N : ℤ)) N) :
    discreteFredholmCLM hψ_mem ψ' k₂ hk₂ N h f (Sinc.genSincNode hψ_mem N h i) =
      ∑ j : Finset.Icc (-(N : ℤ)) N,
        discreteFredholmMatrix ψ ψ' k₂ N h i j * f (Sinc.genSincNode hψ_mem N h j) := by
  rw [discreteFredholmCLM_apply_node, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [discreteFredholmMatrix_apply]; ring

/-- `discreteFredholmCLM` depends on `f` only via its values at `Sinc.genSincNode`. -/
theorem discreteFredholmCLM_nodal_invariance {f₁ f₂ : C(Set.Icc a b, ℂ)}
    (hfg : ∀ j : Finset.Icc (-(N : ℤ)) N,
      f₁ (Sinc.genSincNode hψ_mem N h j) = f₂ (Sinc.genSincNode hψ_mem N h j)) :
    discreteFredholmCLM hψ_mem ψ' k₂ hk₂ N h f₁ =
      discreteFredholmCLM hψ_mem ψ' k₂ hk₂ N h f₂ := by
  ext t; simp only [discreteFredholmCLM_apply]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hfg j]

/-- Compactness of `discreteFredholmCLM` as a finite sum of rank-one nodal operators. -/
theorem isCompactOperator_discreteFredholmCLM :
    IsCompactOperator (discreteFredholmCLM hψ_mem ψ' k₂ hk₂ N h) := by
  have hfn : (⇑(discreteFredholmCLM hψ_mem ψ' k₂ hk₂ N h) :
      C(Set.Icc a b, ℂ) → C(Set.Icc a b, ℂ)) =
      ∑ j : Finset.Icc (-(N : ℤ)) N,
        ⇑(ContinuousLinearMap.toSpanSingleton ℂ (discreteFredholmBasis hψ_mem ψ' k₂ hk₂ h (j : ℤ)))
          ∘ ⇑(ContinuousMap.evalCLM ℂ (Sinc.genSincNode hψ_mem N h j)) := by
    ext f t; unfold discreteFredholmCLM; simp
  rw [hfn]
  exact Finset.sum_induction _ IsCompactOperator (fun _ _ ha hb ↦ ha.add hb) isCompactOperator_zero
    fun j _ ↦ (isCompactOperator_of_locallyCompactSpace_dom
      (ContinuousMap.evalCLM ℂ (Sinc.genSincNode hψ_mem N h j))).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ _)

/-- Operator-norm bound for `discreteFredholmCLM`. -/
theorem opNorm_discreteFredholmCLM_le (hh : 0 ≤ h) {K₂ : ℝ}
    (hK₂ : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖k₂ (t : ℂ) (s : ℂ)‖ ≤ K₂) :
    ‖discreteFredholmCLM hψ_mem ψ' k₂ hk₂ N h‖ ≤
      K₂ * (h * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, |ψ' ((j : ℝ) * h)|) := by
  have hab : a < b := (hψ_mem 0).1.trans (hψ_mem 0).2
  have hK₂0 : 0 ≤ K₂ := (norm_nonneg (k₂ (a : ℂ) (a : ℂ))).trans
    (hK₂ a (left_mem_Icc.mpr hab.le) a (left_mem_Icc.mpr hab.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [discreteFredholmCLM_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <| Finset.sum_le_sum
      (g := fun j : Finset.Icc (-(N : ℤ)) N ↦ (K₂ * ‖f‖) * |ψ' ((j : ℝ) * h)|) fun j _ ↦ ?_)
    hh).trans_eq ?_
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (mul_le_mul
      (hK₂ t.1 t.2 (ψ ((j : ℤ) * h)) ⟨(hψ_mem _).1.le, (hψ_mem _).2.le⟩)
      (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _) hK₂0)
      le_rfl (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [← Finset.mul_sum,
      Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N) (fun j : ℤ ↦ |ψ' ((j : ℝ) * h)|)]; ring

end GeneralFredholm

section GeneralSystem

variable {a b : ℝ} (hab : a < b) {ψ ψInv : ℝ → ℝ}
  (hψ_cont : Continuous ψ) (hψ_mem : ∀ x : ℝ, ψ x ∈ Set.Ioo a b)
  (hright : ∀ t ∈ Set.Ioo a b, ψ (ψInv t) = t) (hleft : ∀ x : ℝ, ψInv (ψ x) = x)
  (hlim_a : Tendsto ψInv (𝓝[>] a) atBot) (hlim_b : Tendsto ψInv (𝓝[<] b) atTop)
  (ψ' : ℝ → ℝ) (k₁ k₂ : ℂ → ℂ → ℂ)
  (hk₁ : ContinuousOn (Function.uncurry k₁)
    ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
  (hk₂ : ContinuousOn (Function.uncurry k₂)
    ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
  (N : ℕ) {h : ℝ} (hh : 0 < h)

/-- Nodal right-invariance `(V_N + K_N) ∘ P_N = V_N + K_N` for general conformal Sinc-Nyström
operators. -/
theorem discreteNystrom_comp_genSincProjectorCLM :
    (discreteVolterraCLM hab hψ_cont hψ_mem hright hleft hlim_a hlim_b ψ' k₁ hk₁ N hh +
        discreteFredholmCLM hψ_mem ψ' k₂ hk₂ N h).comp
      (Sinc.genSincProjectorCLM ℂ hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh) =
      discreteVolterraCLM hab hψ_cont hψ_mem hright hleft hlim_a hlim_b ψ' k₁ hk₁ N hh +
        discreteFredholmCLM hψ_mem ψ' k₂ hk₂ N h := by
  rw [Sinc.genSincProjectorCLM_def]
  refine IntegralEquation.comp_cardinalProjectorCLM_eq
    (Sinc.genSincBasis_node ℂ hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh) fun f₁ f₂ hf ↦ ?_
  simp only [add_apply]
  rw [discreteVolterraCLM_nodal_invariance hab hψ_cont hψ_mem hright hleft hlim_a hlim_b
      ψ' k₁ hk₁ N hh hf, discreteFredholmCLM_nodal_invariance hψ_mem ψ' k₂ hk₂ N h hf]

/-- Compactness of the combined discrete Nyström operator `V_N + K_N` via nodal invariance. -/
theorem isCompactOperator_discreteVolterraCLM_add_discreteFredholmCLM :
    IsCompactOperator
      (discreteVolterraCLM hab hψ_cont hψ_mem hright hleft hlim_a hlim_b ψ' k₁ hk₁ N hh +
        discreteFredholmCLM hψ_mem ψ' k₂ hk₂ N h) :=
  IntegralEquation.isCompactOperator_of_nodal_invariance
    (Sinc.genSincBasis_node ℂ hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh)
    fun f₁ f₂ hf ↦ by
      simp only [add_apply]
      rw [discreteVolterraCLM_nodal_invariance hab hψ_cont hψ_mem hright hleft hlim_a hlim_b
          ψ' k₁ hk₁ N hh hf, discreteFredholmCLM_nodal_invariance hψ_mem ψ' k₂ hk₂ N h hf]

/-- Operator-norm bound for `discreteVolterraCLM + discreteFredholmCLM` under nonnegative
weights `ψ'` and a step-sum bound `h * ∑ j, ψ' (j * h) ≤ S`. -/
theorem opNorm_discreteVolterraCLM_add_discreteFredholmCLM_le {K₁ K₂ S : ℝ}
    (hK₁ : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖k₁ (t : ℂ) (s : ℂ)‖ ≤ K₁)
    (hK₂ : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖k₂ (t : ℂ) (s : ℂ)‖ ≤ K₂)
    (hψ'_nonneg : ∀ j : ℤ, 0 ≤ ψ' ((j : ℝ) * h))
    (hstep : h * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ψ' ((j : ℝ) * h) ≤ S) :
    ‖discreteVolterraCLM hab hψ_cont hψ_mem hright hleft hlim_a hlim_b ψ' k₁ hk₁ N hh +
        discreteFredholmCLM hψ_mem ψ' k₂ hk₂ N h‖ ≤ (11 / 10 * K₁ + K₂) * S := by
  have hK₁0 : 0 ≤ K₁ := (norm_nonneg _).trans
    (hK₁ a (left_mem_Icc.mpr hab.le) a (left_mem_Icc.mpr hab.le))
  have hK₂0 : 0 ≤ K₂ := (norm_nonneg _).trans
    (hK₂ a (left_mem_Icc.mpr hab.le) a (left_mem_Icc.mpr hab.le))
  have hv := opNorm_discreteVolterraCLM_le hab hψ_cont hψ_mem hright hleft hlim_a hlim_b
    ψ' k₁ hk₁ N hh hK₁
  have hf := opNorm_discreteFredholmCLM_le hψ_mem ψ' k₂ hk₂ N h hh.le hK₂
  rw [Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hψ'_nonneg j)] at hv hf
  refine (norm_add_le _ _).trans <| (add_le_add hv hf).trans ?_
  calc K₁ * (11 / 10) * (h * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ψ' ((j : ℝ) * h)) +
        K₂ * (h * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ψ' ((j : ℝ) * h))
      = (11 / 10 * K₁ + K₂) * (h * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ψ' ((j : ℝ) * h)) := by ring
    _ ≤ (11 / 10 * K₁ + K₂) * S := mul_le_mul_of_nonneg_left hstep (by positivity)

/-- Equivalences between unique solvability of the discrete Nyström equation, the projected
Sinc-collocation equation, and invertibility of `1 - (V_N + K_N)`, plus explicit solution
reconstruction when `IsUnit (1 - (V_N + K_N))`. -/
theorem discreteCollocation_equiv_nystrom_and_matrix (g : C(Set.Icc a b, ℂ)) :
    let P := Sinc.genSincProjectorCLM ℂ hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh
    let Kn :=
      discreteVolterraCLM hab hψ_cont hψ_mem hright hleft hlim_a hlim_b ψ' k₁ hk₁ N hh +
        discreteFredholmCLM hψ_mem ψ' k₂ hk₂ N h
    let A := discreteVolterraMatrix ψ ψ' k₁ N h + discreteFredholmMatrix ψ ψ' k₂ N h
    let t := Sinc.genSincNode hψ_mem N h
    let φ := Sinc.genSincBasis ℂ hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh
    ((∃! w : C(Set.Icc a b, ℂ), w - Kn w = g) ↔
      (∃! v : C(Set.Icc a b, ℂ), v - P (Kn v) = P g)) ∧
    ((∃! v : C(Set.Icc a b, ℂ), v - P (Kn v) = P g) ↔ IsUnit (1 - A)) ∧
    ((∃! w : C(Set.Icc a b, ℂ), w - Kn w = g) ↔ IsUnit (1 - A)) ∧
    (IsUnit (1 - A) →
      let c := (1 - A)⁻¹ *ᵥ fun i ↦ g (t i)
      let v := IntegralEquation.cardinalExpand φ c
      let w := g + Kn v
      (v - P (Kn v) = P g ∧ ∀ i, v (t i) = c i) ∧ w - Kn w = g ∧ P w = v) := by
  intro P Kn A t φ
  have hφ := Sinc.genSincBasis_node ℂ hab hψ_cont hψ_mem hright hleft hlim_a hlim_b N hh
  have hPK : Kn.comp P = Kn := discreteNystrom_comp_genSincProjectorCLM hab hψ_cont hψ_mem
    hright hleft hlim_a hlim_b ψ' k₁ k₂ hk₁ hk₂ N hh
  have hnodes : ∀ f₁ f₂ : C(Set.Icc a b, ℂ), (∀ j, f₁ (t j) = f₂ (t j)) → Kn f₁ = Kn f₂ :=
    fun f₁ f₂ hf ↦ by
      simp only [Kn, add_apply]
      rw [discreteVolterraCLM_nodal_invariance hab hψ_cont hψ_mem hright hleft hlim_a hlim_b
          ψ' k₁ hk₁ N hh hf, discreteFredholmCLM_nodal_invariance hψ_mem ψ' k₂ hk₂ N h hf]
  have heval : ∀ (f : C(Set.Icc a b, ℂ)) (i : Finset.Icc (-(N : ℤ)) N),
      (Kn f) (t i) = ∑ j, A i j * f (t j) := fun f i ↦ by
    simp only [Kn, A, add_apply, ContinuousMap.add_apply, Matrix.add_apply,
      add_mul, Finset.sum_add_distrib]
    rw [discreteVolterraCLM_node_eq_mulVec hab hψ_cont hψ_mem hright hleft hlim_a hlim_b
        ψ' k₁ hk₁ N hh f i, discreteFredholmCLM_node_eq_mulVec hψ_mem ψ' k₂ hk₂ N h f i]
  refine ⟨ContinuousLinearMap.existsUnique_sub_eq_iff_collocation hPK g, ?_, ?_, fun hA ↦ ?_⟩
  · simpa [P, Sinc.genSincProjectorCLM_def] using
      IntegralEquation.existsUnique_collocation_iff_isUnit hφ heval g
  · simpa [P] using IntegralEquation.existsUnique_nystrom_iff_isUnit hφ hnodes heval g
  · simpa [P, Sinc.genSincProjectorCLM_def] using
      IntegralEquation.collocation_and_nystrom_eq_of_isUnit hφ hnodes heval hA g

end GeneralSystem

/-! ### 2. Single-Exponential (`SE`) Sinc-Nyström Operators and Collocation Reduction -/

section SEFredholm

variable {a b : ℝ} (hab : a < b) (k₂ : ℂ → ℂ → ℂ)
  (hk₂ : ContinuousOn (Function.uncurry k₂)
    ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
  (N : ℕ) (h : ℝ)

/-- `SE`-transformed Sinc-Nyström Fredholm operator $\mathcal{K}_N^{\mathrm{SE}}$ on
`C(Set.Icc a b, ℂ)`. -/
noncomputable def fredholmSECLM : C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) :=
  discreteFredholmCLM (Sinc.seReal_mem_Ioo hab) (Sinc.seDeriv a b) k₂ hk₂ N h

/-- Definitional expansion of `fredholmSECLM`. -/
theorem fredholmSECLM_def : fredholmSECLM hab k₂ hk₂ N h =
    discreteFredholmCLM (Sinc.seReal_mem_Ioo hab) (Sinc.seDeriv a b) k₂ hk₂ N h := by
  unfold fredholmSECLM; rfl

@[simp, grind =] theorem fredholmSECLM_apply (f : C(Set.Icc a b, ℂ)) (t : Set.Icc a b) :
    fredholmSECLM hab k₂ hk₂ N h f t =
      (h : ℂ) * ∑ j : Finset.Icc (-(N : ℤ)) N,
        k₂ (t : ℝ) (Sinc.seReal a b ((j : ℤ) * h)) *
          f (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h j) *
          (Sinc.seDeriv a b ((j : ℤ) * h) : ℂ) := by
  rw [fredholmSECLM_def, discreteFredholmCLM_apply]

end SEFredholm

section SEMatrix

variable (a b : ℝ) (k₁ k₂ : ℂ → ℂ → ℂ) (N : ℕ) (h : ℝ) (i j : Finset.Icc (-(N : ℤ)) N)

/-- `SE` Sinc-collocation Volterra matrix $V_n^{\mathrm{SE}}$. -/
noncomputable def volterraSEMatrix :
    Matrix (Finset.Icc (-(N : ℤ)) N) (Finset.Icc (-(N : ℤ)) N) ℂ :=
  discreteVolterraMatrix (Sinc.seReal a b) (Sinc.seDeriv a b) k₁ N h

/-- Definitional characterization of `volterraSEMatrix`. -/
theorem volterraSEMatrix_def : volterraSEMatrix a b k₁ N h =
    discreteVolterraMatrix (Sinc.seReal a b) (Sinc.seDeriv a b) k₁ N h := by
  unfold volterraSEMatrix; rfl

@[simp, grind =] theorem volterraSEMatrix_apply :
    volterraSEMatrix a b k₁ N h i j =
      k₁ (Sinc.seReal a b ((i : ℤ) * h)) (Sinc.seReal a b ((j : ℤ) * h)) *
        (Sinc.seDeriv a b ((j : ℤ) * h) : ℂ) *
        (Sinc.indefBasis (j : ℤ) h ((i : ℤ) * h) : ℂ) := by
  rw [volterraSEMatrix_def, discreteVolterraMatrix_apply]

/-- `SE` Sinc-collocation Fredholm matrix $K_n^{\mathrm{SE}}$. -/
noncomputable def fredholmSEMatrix :
    Matrix (Finset.Icc (-(N : ℤ)) N) (Finset.Icc (-(N : ℤ)) N) ℂ :=
  discreteFredholmMatrix (Sinc.seReal a b) (Sinc.seDeriv a b) k₂ N h

/-- Definitional characterization of `fredholmSEMatrix`. -/
theorem fredholmSEMatrix_def : fredholmSEMatrix a b k₂ N h =
    discreteFredholmMatrix (Sinc.seReal a b) (Sinc.seDeriv a b) k₂ N h := by
  unfold fredholmSEMatrix; rfl

@[simp, grind =] theorem fredholmSEMatrix_apply :
    fredholmSEMatrix a b k₂ N h i j =
      k₂ (Sinc.seReal a b ((i : ℤ) * h)) (Sinc.seReal a b ((j : ℤ) * h)) *
        (Sinc.seDeriv a b ((j : ℤ) * h) : ℂ) * (h : ℂ) := by
  rw [fredholmSEMatrix_def, discreteFredholmMatrix_apply]

end SEMatrix

section SEOps

variable {a b : ℝ} (hab : a < b) (k₁ k₂ : ℂ → ℂ → ℂ)
  (hk₁ : ContinuousOn (Function.uncurry k₁)
    ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
  (hk₂ : ContinuousOn (Function.uncurry k₂)
    ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
  (N : ℕ) {h : ℝ} (hh : 0 < h)

/-- `SE`-transformed Sinc-Nyström Volterra operator $\mathcal{V}_N^{\mathrm{SE}}$ on
`C(Set.Icc a b, ℂ)`. -/
noncomputable def volterraSECLM : C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) :=
  discreteVolterraCLM hab (Sinc.continuous_seReal a b) (Sinc.seReal_mem_Ioo hab)
    (fun _ ↦ Sinc.seReal_seInv hab) (Sinc.seInv_seReal hab)
    (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) (Sinc.seDeriv a b) k₁ hk₁ N hh

/-- Definitional expansion of `volterraSECLM`. -/
theorem volterraSECLM_def : volterraSECLM hab k₁ hk₁ N hh = discreteVolterraCLM hab
    (Sinc.continuous_seReal a b) (Sinc.seReal_mem_Ioo hab) (fun _ ↦ Sinc.seReal_seInv hab)
    (Sinc.seInv_seReal hab) (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab)
    (Sinc.seDeriv a b) k₁ hk₁ N hh := by unfold volterraSECLM; rfl

@[simp, grind =] theorem volterraSECLM_apply (f : C(Set.Icc a b, ℂ)) (t : Set.Icc a b) :
    volterraSECLM hab k₁ hk₁ N hh f t = discreteVolterraCLM hab (Sinc.continuous_seReal a b)
      (Sinc.seReal_mem_Ioo hab) (fun _ ↦ Sinc.seReal_seInv hab) (Sinc.seInv_seReal hab)
      (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab)
      (Sinc.seDeriv a b) k₁ hk₁ N hh f t := by rw [volterraSECLM_def]

/-- Compactness of `volterraSECLM + fredholmSECLM`. -/
theorem isCompactOperator_volterraSECLM_add_fredholmSECLM :
    IsCompactOperator (volterraSECLM hab k₁ hk₁ N hh + fredholmSECLM hab k₂ hk₂ N h) :=
  isCompactOperator_discreteVolterraCLM_add_discreteFredholmCLM hab (Sinc.continuous_seReal a b)
    (Sinc.seReal_mem_Ioo hab) (fun _ ↦ Sinc.seReal_seInv hab) (Sinc.seInv_seReal hab)
    (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) (Sinc.seDeriv a b)
    k₁ k₂ hk₁ hk₂ N hh

/-- Uniform operator-norm bound for $\mathcal{V}_N^{\mathrm{SE}} + \mathcal{K}_N^{\mathrm{SE}}$ via
`Sinc.seDeriv_step_sum_le`. -/
theorem opNorm_volterraSECLM_add_fredholmSECLM_le {K₁ K₂ : ℝ}
    (hK₁ : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖k₁ (t : ℂ) (s : ℂ)‖ ≤ K₁)
    (hK₂ : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖k₂ (t : ℂ) (s : ℂ)‖ ≤ K₂) :
    ‖volterraSECLM hab k₁ hk₁ N hh + fredholmSECLM hab k₂ hk₂ N h‖ ≤
      (11 / 10 * K₁ + K₂) * ((b - a) + h * (b - a) / 4) := by
  rw [volterraSECLM_def, fredholmSECLM_def]
  exact opNorm_discreteVolterraCLM_add_discreteFredholmCLM_le hab (Sinc.continuous_seReal a b)
    (Sinc.seReal_mem_Ioo hab) (fun _ ↦ Sinc.seReal_seInv hab) (Sinc.seInv_seReal hab)
    (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) (Sinc.seDeriv a b)
    k₁ k₂ hk₁ hk₂ N hh hK₁ hK₂ (fun _ ↦ (Sinc.seDeriv_pos hab _).le)
    (Sinc.seDeriv_step_sum_le hab hh N)

/-- Unique solvability of the `SE` Sinc-collocation equation is equivalent to invertibility of
$I_n - V_n^{\mathrm{SE}} - K_n^{\mathrm{SE}}$. -/
theorem seCollocation_iff_isUnit_matrix (g : C(Set.Icc a b, ℂ)) :
    let P := Sinc.genSincProjectorCLM ℂ hab (Sinc.continuous_seReal a b)
      (Sinc.seReal_mem_Ioo hab) (fun _ ↦ Sinc.seReal_seInv hab) (Sinc.seInv_seReal hab)
      (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) N hh
    (∃! v : C(Set.Icc a b, ℂ),
      v - P ((volterraSECLM hab k₁ hk₁ N hh + fredholmSECLM hab k₂ hk₂ N h) v) = P g) ↔
      IsUnit (1 - (volterraSEMatrix a b k₁ N h + fredholmSEMatrix a b k₂ N h)) :=
  (discreteCollocation_equiv_nystrom_and_matrix hab (Sinc.continuous_seReal a b)
    (Sinc.seReal_mem_Ioo hab) (fun _ ↦ Sinc.seReal_seInv hab) (Sinc.seInv_seReal hab)
    (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) (Sinc.seDeriv a b)
    k₁ k₂ hk₁ hk₂ N hh g).2.1

/-- Equivalence of `SE` Nyström and collocation equations, matrix invertibility, and explicit
solution reconstruction under `IsUnit (1 - V_n^{SE} - K_n^{SE})`. -/
theorem seNystrom_iff_seCollocation_and_eq (g : C(Set.Icc a b, ℂ)) :
    let P := Sinc.genSincProjectorCLM ℂ hab (Sinc.continuous_seReal a b)
      (Sinc.seReal_mem_Ioo hab) (fun _ ↦ Sinc.seReal_seInv hab) (Sinc.seInv_seReal hab)
      (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) N hh
    let Kn := volterraSECLM hab k₁ hk₁ N hh + fredholmSECLM hab k₂ hk₂ N h
    let A := volterraSEMatrix a b k₁ N h + fredholmSEMatrix a b k₂ N h
    let t := Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h
    let φ := Sinc.genSincBasis ℂ hab (Sinc.continuous_seReal a b) (Sinc.seReal_mem_Ioo hab)
      (fun _ ↦ Sinc.seReal_seInv hab) (Sinc.seInv_seReal hab)
      (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) N hh
    ((∃! w : C(Set.Icc a b, ℂ), w - Kn w = g) ↔
      (∃! v : C(Set.Icc a b, ℂ), v - P (Kn v) = P g)) ∧
    ((∃! w : C(Set.Icc a b, ℂ), w - Kn w = g) ↔ IsUnit (1 - A)) ∧
    (IsUnit (1 - A) →
      let v := IntegralEquation.cardinalExpand φ ((1 - A)⁻¹ *ᵥ fun i ↦ g (t i))
      (v - P (Kn v) = P g ∧ ∀ i, v (t i) = ((1 - A)⁻¹ *ᵥ fun j ↦ g (t j)) i) ∧
        (g + Kn v) - Kn (g + Kn v) = g ∧ P (g + Kn v) = v) :=
  let h := discreteCollocation_equiv_nystrom_and_matrix hab (Sinc.continuous_seReal a b)
    (Sinc.seReal_mem_Ioo hab) (fun _ ↦ Sinc.seReal_seInv hab) (Sinc.seInv_seReal hab)
    (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) (Sinc.seDeriv a b)
    k₁ k₂ hk₁ hk₂ N hh g
  ⟨h.1, h.2.2.1, h.2.2.2⟩

end SEOps

/-! ### 3. Double-Exponential (`DE`) Sinc-Nyström Operators and Collocation Reduction -/

section DEFredholm

variable {a b : ℝ} (hab : a < b) (k₂ : ℂ → ℂ → ℂ)
  (hk₂ : ContinuousOn (Function.uncurry k₂)
    ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
  (N : ℕ) (h : ℝ)

/-- `DE`-transformed Sinc-Nyström Fredholm operator $\mathcal{K}_N^{\mathrm{DE}}$ on
`C(Set.Icc a b, ℂ)`. -/
noncomputable def fredholmDECLM : C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) :=
  discreteFredholmCLM (Sinc.deReal_mem_Ioo hab) (Sinc.deDeriv a b) k₂ hk₂ N h

/-- Definitional expansion of `fredholmDECLM`. -/
theorem fredholmDECLM_def : fredholmDECLM hab k₂ hk₂ N h =
    discreteFredholmCLM (Sinc.deReal_mem_Ioo hab) (Sinc.deDeriv a b) k₂ hk₂ N h := by
  unfold fredholmDECLM; rfl

@[simp, grind =] theorem fredholmDECLM_apply (f : C(Set.Icc a b, ℂ)) (t : Set.Icc a b) :
    fredholmDECLM hab k₂ hk₂ N h f t =
      (h : ℂ) * ∑ j : Finset.Icc (-(N : ℤ)) N,
        k₂ (t : ℝ) (Sinc.deReal a b ((j : ℤ) * h)) *
          f (Sinc.genSincNode (Sinc.deReal_mem_Ioo hab) N h j) *
          (Sinc.deDeriv a b ((j : ℤ) * h) : ℂ) := by
  rw [fredholmDECLM_def, discreteFredholmCLM_apply]

end DEFredholm

section DEMatrix

variable (a b : ℝ) (k₁ k₂ : ℂ → ℂ → ℂ) (N : ℕ) (h : ℝ) (i j : Finset.Icc (-(N : ℤ)) N)

/-- `DE` Sinc-collocation Volterra matrix $V_n^{\mathrm{DE}}$. -/
noncomputable def volterraDEMatrix :
    Matrix (Finset.Icc (-(N : ℤ)) N) (Finset.Icc (-(N : ℤ)) N) ℂ :=
  discreteVolterraMatrix (Sinc.deReal a b) (Sinc.deDeriv a b) k₁ N h

/-- Definitional characterization of `volterraDEMatrix`. -/
theorem volterraDEMatrix_def : volterraDEMatrix a b k₁ N h =
    discreteVolterraMatrix (Sinc.deReal a b) (Sinc.deDeriv a b) k₁ N h := by
  unfold volterraDEMatrix; rfl

@[simp, grind =] theorem volterraDEMatrix_apply :
    volterraDEMatrix a b k₁ N h i j =
      k₁ (Sinc.deReal a b ((i : ℤ) * h)) (Sinc.deReal a b ((j : ℤ) * h)) *
        (Sinc.deDeriv a b ((j : ℤ) * h) : ℂ) *
        (Sinc.indefBasis (j : ℤ) h ((i : ℤ) * h) : ℂ) := by
  rw [volterraDEMatrix_def, discreteVolterraMatrix_apply]

/-- `DE` Sinc-collocation Fredholm matrix $K_n^{\mathrm{DE}}$. -/
noncomputable def fredholmDEMatrix :
    Matrix (Finset.Icc (-(N : ℤ)) N) (Finset.Icc (-(N : ℤ)) N) ℂ :=
  discreteFredholmMatrix (Sinc.deReal a b) (Sinc.deDeriv a b) k₂ N h

/-- Definitional characterization of `fredholmDEMatrix`. -/
theorem fredholmDEMatrix_def : fredholmDEMatrix a b k₂ N h =
    discreteFredholmMatrix (Sinc.deReal a b) (Sinc.deDeriv a b) k₂ N h := by
  unfold fredholmDEMatrix; rfl

@[simp, grind =] theorem fredholmDEMatrix_apply :
    fredholmDEMatrix a b k₂ N h i j =
      k₂ (Sinc.deReal a b ((i : ℤ) * h)) (Sinc.deReal a b ((j : ℤ) * h)) *
        (Sinc.deDeriv a b ((j : ℤ) * h) : ℂ) * (h : ℂ) := by
  rw [fredholmDEMatrix_def, discreteFredholmMatrix_apply]

end DEMatrix

section DEOps

variable {a b : ℝ} (hab : a < b) (k₁ k₂ : ℂ → ℂ → ℂ)
  (hk₁ : ContinuousOn (Function.uncurry k₁)
    ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
  (hk₂ : ContinuousOn (Function.uncurry k₂)
    ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
  (N : ℕ) {h : ℝ} (hh : 0 < h)

/-- `DE`-transformed Sinc-Nyström Volterra operator $\mathcal{V}_N^{\mathrm{DE}}$ on
`C(Set.Icc a b, ℂ)`. -/
noncomputable def volterraDECLM : C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) :=
  discreteVolterraCLM hab (Sinc.continuous_deReal a b) (Sinc.deReal_mem_Ioo hab)
    (fun _ ↦ Sinc.deReal_deInv hab) (Sinc.deInv_deReal hab)
    (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab) (Sinc.deDeriv a b) k₁ hk₁ N hh

/-- Definitional expansion of `volterraDECLM`. -/
theorem volterraDECLM_def : volterraDECLM hab k₁ hk₁ N hh = discreteVolterraCLM hab
    (Sinc.continuous_deReal a b) (Sinc.deReal_mem_Ioo hab) (fun _ ↦ Sinc.deReal_deInv hab)
    (Sinc.deInv_deReal hab) (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab)
    (Sinc.deDeriv a b) k₁ hk₁ N hh := by unfold volterraDECLM; rfl

@[simp, grind =] theorem volterraDECLM_apply (f : C(Set.Icc a b, ℂ)) (t : Set.Icc a b) :
    volterraDECLM hab k₁ hk₁ N hh f t = discreteVolterraCLM hab (Sinc.continuous_deReal a b)
      (Sinc.deReal_mem_Ioo hab) (fun _ ↦ Sinc.deReal_deInv hab) (Sinc.deInv_deReal hab)
      (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab)
      (Sinc.deDeriv a b) k₁ hk₁ N hh f t := by rw [volterraDECLM_def]

/-- Compactness of `volterraDECLM + fredholmDECLM`. -/
theorem isCompactOperator_volterraDECLM_add_fredholmDECLM :
    IsCompactOperator (volterraDECLM hab k₁ hk₁ N hh + fredholmDECLM hab k₂ hk₂ N h) :=
  isCompactOperator_discreteVolterraCLM_add_discreteFredholmCLM hab (Sinc.continuous_deReal a b)
    (Sinc.deReal_mem_Ioo hab) (fun _ ↦ Sinc.deReal_deInv hab) (Sinc.deInv_deReal hab)
    (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab) (Sinc.deDeriv a b)
    k₁ k₂ hk₁ hk₂ N hh

/-- Uniform operator-norm bound for $\mathcal{V}_N^{\mathrm{DE}} + \mathcal{K}_N^{\mathrm{DE}}$ via
`Sinc.deDeriv_step_sum_le`. -/
theorem opNorm_volterraDECLM_add_fredholmDECLM_le {K₁ K₂ : ℝ}
    (hK₁ : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖k₁ (t : ℂ) (s : ℂ)‖ ≤ K₁)
    (hK₂ : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖k₂ (t : ℂ) (s : ℂ)‖ ≤ K₂) :
    ‖volterraDECLM hab k₁ hk₁ N hh + fredholmDECLM hab k₂ hk₂ N h‖ ≤
      (11 / 10 * K₁ + K₂) * ((b - a) + Real.pi * h * (b - a) / 4) := by
  rw [volterraDECLM_def, fredholmDECLM_def]
  exact opNorm_discreteVolterraCLM_add_discreteFredholmCLM_le hab (Sinc.continuous_deReal a b)
    (Sinc.deReal_mem_Ioo hab) (fun _ ↦ Sinc.deReal_deInv hab) (Sinc.deInv_deReal hab)
    (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab) (Sinc.deDeriv a b)
    k₁ k₂ hk₁ hk₂ N hh hK₁ hK₂ (fun _ ↦ (Sinc.deDeriv_pos hab _).le)
    (Sinc.deDeriv_step_sum_le hab hh N)

/-- Unique solvability of the `DE` Sinc-collocation equation is equivalent to invertibility of
$I_n - V_n^{\mathrm{DE}} - K_n^{\mathrm{DE}}$. -/
theorem deCollocation_iff_isUnit_matrix (g : C(Set.Icc a b, ℂ)) :
    let P := Sinc.genSincProjectorCLM ℂ hab (Sinc.continuous_deReal a b)
      (Sinc.deReal_mem_Ioo hab) (fun _ ↦ Sinc.deReal_deInv hab) (Sinc.deInv_deReal hab)
      (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab) N hh
    (∃! v : C(Set.Icc a b, ℂ),
      v - P ((volterraDECLM hab k₁ hk₁ N hh + fredholmDECLM hab k₂ hk₂ N h) v) = P g) ↔
      IsUnit (1 - (volterraDEMatrix a b k₁ N h + fredholmDEMatrix a b k₂ N h)) :=
  (discreteCollocation_equiv_nystrom_and_matrix hab (Sinc.continuous_deReal a b)
    (Sinc.deReal_mem_Ioo hab) (fun _ ↦ Sinc.deReal_deInv hab) (Sinc.deInv_deReal hab)
    (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab) (Sinc.deDeriv a b)
    k₁ k₂ hk₁ hk₂ N hh g).2.1

/-- Equivalence of `DE` Nyström and collocation equations, matrix invertibility, and explicit
solution reconstruction under `IsUnit (1 - V_n^{DE} - K_n^{DE})`. -/
theorem deNystrom_iff_deCollocation_and_eq (g : C(Set.Icc a b, ℂ)) :
    let P := Sinc.genSincProjectorCLM ℂ hab (Sinc.continuous_deReal a b)
      (Sinc.deReal_mem_Ioo hab) (fun _ ↦ Sinc.deReal_deInv hab) (Sinc.deInv_deReal hab)
      (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab) N hh
    let Kn := volterraDECLM hab k₁ hk₁ N hh + fredholmDECLM hab k₂ hk₂ N h
    let A := volterraDEMatrix a b k₁ N h + fredholmDEMatrix a b k₂ N h
    let t := Sinc.genSincNode (Sinc.deReal_mem_Ioo hab) N h
    let φ := Sinc.genSincBasis ℂ hab (Sinc.continuous_deReal a b) (Sinc.deReal_mem_Ioo hab)
      (fun _ ↦ Sinc.deReal_deInv hab) (Sinc.deInv_deReal hab)
      (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab) N hh
    ((∃! w : C(Set.Icc a b, ℂ), w - Kn w = g) ↔
      (∃! v : C(Set.Icc a b, ℂ), v - P (Kn v) = P g)) ∧
    ((∃! w : C(Set.Icc a b, ℂ), w - Kn w = g) ↔ IsUnit (1 - A)) ∧
    (IsUnit (1 - A) →
      let v := IntegralEquation.cardinalExpand φ ((1 - A)⁻¹ *ᵥ fun i ↦ g (t i))
      (v - P (Kn v) = P g ∧ ∀ i, v (t i) = ((1 - A)⁻¹ *ᵥ fun j ↦ g (t j)) i) ∧
        (g + Kn v) - Kn (g + Kn v) = g ∧ P (g + Kn v) = v) :=
  let h := discreteCollocation_equiv_nystrom_and_matrix hab (Sinc.continuous_deReal a b)
    (Sinc.deReal_mem_Ioo hab) (fun _ ↦ Sinc.deReal_deInv hab) (Sinc.deInv_deReal hab)
    (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab) (Sinc.deDeriv a b)
    k₁ k₂ hk₁ hk₂ N hh g
  ⟨h.1, h.2.2.1, h.2.2.2⟩

end DEOps

end Papers.arxiv_2503_11569
