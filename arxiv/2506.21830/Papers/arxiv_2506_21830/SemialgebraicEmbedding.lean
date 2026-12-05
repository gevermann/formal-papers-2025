module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew M. Lin, Bing-Ze Lu, "Optimizing
   Mixed Quantum Channels via Projected Gradient Dynamics", arXiv:2506.21830,
   https://arxiv.org/abs/2506.21830, DOI: https://doi.org/10.1007/s11128-025-04995-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21830.MonotonicityAndEquilibria
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff

import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Semialgebraic Embedding, Limiting Subdifferential, and KL Infrastructure

This module constructs the real Euclidean coordinate identification for the state space
`(Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)` and proves the semialgebraic Kurdyka–Łojasiewicz
(`KL`) inequality and limiting-subdifferential inclusion needed for the convergence proof of
`\label{thm:mainasymp0}` (`main0303.tex:549-556`).

## Main declarations

* `Papers.arxiv_2506_21830.stateDim`, `stateToE`, `eToState`: isometric linear identification of
  `(Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)` with `EuclideanSpace ℝ (Fin (stateDim n r))`.
* `Papers.arxiv_2506_21830.S_state`, `S_E`: the closed semialgebraic invariant manifold
  `{∑ p_k = c} × U(n)^r` in product and Euclidean coordinates.
* `Papers.arxiv_2506_21830.f_E`, `φ_E`, `hasLocalSubdiffKLAt_φ_E`: the polynomial channel
  objective and extended-real indicator sum `φ_E = χ_{S_E} + f_E`, satisfying the local
  subdifferential KL inequality on `S_E`.
* `Papers.arxiv_2506_21830.exists_hasFDerivAt_fE`,
  `Papers.arxiv_2506_21830.neg_flowField_mem_limitingSubdiff_phiE`: Fréchet differentiability of
  `f_E` and Riemannian subgradient inclusion `-flowField ρ σ x ∈ ∂φ_E(x)`.
* `Papers.arxiv_2506_21830.hasDerivWithinAt_stateToE_along_flow`,
  `Papers.arxiv_2506_21830.isEquilibrium_of_tendsto_flow`: Euclidean trajectory derivative and
  equilibrium identification of convergent flow limits.

## Source correspondence

* `\label{thm:mainasymp0}` (`main0303.tex:549-556`): Euclidean KL infrastructure supporting
  deterministic convergence of `\label{eq:dyflow}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21830

open Complex Filter Finset Matrix Set Topology
open scoped Matrix.Norms.Frobenius ComplexConjugate InnerProductSpace

private abbrev StateIdx (n r : ℕ) := Fin r ⊕ (Fin r × Fin n × Fin n × Fin 2)

/-- Real Euclidean dimension `r + 2 r n^2` of `(Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)`. -/
def stateDim (n r : ℕ) : ℕ := Fintype.card (StateIdx n r)

theorem stateDim_def (n r : ℕ) :
    stateDim n r = Fintype.card (Fin r ⊕ (Fin r × Fin n × Fin n × Fin 2)) := by rfl

private def stateIdxEquiv (n r : ℕ) : StateIdx n r ≃ Fin (stateDim n r) :=
  Fintype.equivFin (StateIdx n r)

private def stateToVec {n r : ℕ}
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) : Fin (stateDim n r) → ℝ :=
  fun idx ↦
    match (stateIdxEquiv n r).symm idx with
    | Sum.inl k => x.1 k
    | Sum.inr (k, i, j, b) => if b = 0 then (x.2 k i j).re else (x.2 k i j).im

private def vecToState {n r : ℕ} (v : Fin (stateDim n r) → ℝ) :
    (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) :=
  (fun k ↦ v (stateIdxEquiv n r (Sum.inl k)),
   fun k ↦ Matrix.of fun i j ↦
     (v (stateIdxEquiv n r (Sum.inr (k, i, j, 0))) : ℂ) +
     (v (stateIdxEquiv n r (Sum.inr (k, i, j, 1))) : ℂ) * Complex.I)

/-- Linear isometric embedding of `(Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)` into
`EuclideanSpace ℝ (Fin (stateDim n r))`. -/
def stateToE {n r : ℕ}
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    EuclideanSpace ℝ (Fin (stateDim n r)) :=
  (EuclideanSpace.equiv (Fin (stateDim n r)) ℝ).symm (stateToVec x)

/-- Inverse coordinate map from `EuclideanSpace ℝ (Fin (stateDim n r))` back to
`(Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)`. -/
def eToState {n r : ℕ} (y : EuclideanSpace ℝ (Fin (stateDim n r))) :
    (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) :=
  vecToState (EuclideanSpace.equiv (Fin (stateDim n r)) ℝ y)

@[simp]
private lemma vecToState_stateToVec {n r : ℕ}
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    vecToState (stateToVec x) = x := by
  refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ Matrix.ext fun i j ↦ ?_)
  · simp [vecToState, stateToVec]
  · apply Complex.ext <;> simp [vecToState, stateToVec]

@[simp]
private lemma stateToVec_vecToState {n r : ℕ} (v : Fin (stateDim n r) → ℝ) :
    stateToVec (vecToState v) = v := by
  ext idx
  rcases h : (stateIdxEquiv n r).symm idx with k | ⟨k, i, j, b⟩
  · rw [(Equiv.symm_apply_eq _).1 h]; simp [stateToVec, vecToState]
  · fin_cases b <;> (rw [(Equiv.symm_apply_eq _).1 h]; simp [stateToVec, vecToState])

@[simp]
theorem eToState_stateToE {n r : ℕ}
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    eToState (stateToE x) = x := by
  simp only [eToState, stateToE, ContinuousLinearEquiv.apply_symm_apply, vecToState_stateToVec]

@[simp]
theorem stateToE_eToState {n r : ℕ} (y : EuclideanSpace ℝ (Fin (stateDim n r))) :
    stateToE (eToState y) = y := by
  simp only [stateToE, eToState, stateToVec_vecToState]
  exact ContinuousLinearEquiv.symm_apply_apply _ y

@[simp]
theorem stateToE_neg {n r : ℕ}
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    stateToE (-x) = -stateToE x := by
  ext idx
  change stateToVec (-x) idx = -stateToVec x idx
  rcases h : (stateIdxEquiv n r).symm idx with k | ⟨k, i, j, b⟩
  · simp [stateToVec, h]
  · fin_cases b <;> simp [stateToVec, h]

private lemma stateToE_sub {n r : ℕ}
    (x₁ x₂ : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    stateToE (x₁ - x₂) = stateToE x₁ - stateToE x₂ := by
  ext idx
  change stateToVec (x₁ - x₂) idx = stateToVec x₁ idx - stateToVec x₂ idx
  rcases h : (stateIdxEquiv n r).symm idx with k | ⟨k, i, j, b⟩
  · simp [stateToVec, h]
  · fin_cases b <;> simp [stateToVec, h]

private lemma eToState_add {n r : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin (stateDim n r))) :
    eToState (y₁ + y₂) = eToState y₁ + eToState y₂ := by
  have hv : EuclideanSpace.equiv (Fin (stateDim n r)) ℝ (y₁ + y₂) =
      EuclideanSpace.equiv _ ℝ y₁ + EuclideanSpace.equiv _ ℝ y₂ := map_add _ y₁ y₂
  change vecToState (EuclideanSpace.equiv _ ℝ (y₁ + y₂)) = vecToState _ + vecToState _
  rw [hv]; refine Prod.ext (funext fun _ ↦ rfl) (funext fun k ↦ Matrix.ext fun i j ↦ ?_)
  apply Complex.ext <;> simp [vecToState]

private lemma eToState_smul {n r : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin (stateDim n r))) :
    eToState (c • y) = (c • (eToState y).1, fun k ↦ (c : ℂ) • (eToState y).2 k) := by
  have hv : EuclideanSpace.equiv (Fin (stateDim n r)) ℝ (c • y) =
      c • EuclideanSpace.equiv _ ℝ y := map_smul _ c y
  change vecToState (EuclideanSpace.equiv _ ℝ (c • y)) =
    (c • (vecToState _).1, fun k ↦ (c : ℂ) • (vecToState _).2 k)
  rw [hv]; refine Prod.ext (funext fun _ ↦ rfl) (funext fun k ↦ Matrix.ext fun i j ↦ ?_)
  dsimp only; rw [Matrix.smul_apply, Complex.coe_smul]
  apply Complex.ext <;> simp [vecToState, smul_eq_mul]

private lemma eToState_sub {n r : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin (stateDim n r))) :
    eToState (y₁ - y₂) = eToState y₁ - eToState y₂ := by
  have hv : EuclideanSpace.equiv (Fin (stateDim n r)) ℝ (y₁ - y₂) =
      EuclideanSpace.equiv _ ℝ y₁ - EuclideanSpace.equiv _ ℝ y₂ := map_sub _ y₁ y₂
  change vecToState (EuclideanSpace.equiv _ ℝ (y₁ - y₂)) = vecToState _ - vecToState _
  rw [hv]; refine Prod.ext (funext fun _ ↦ rfl) (funext fun k ↦ Matrix.ext fun i j ↦ ?_)
  apply Complex.ext <;> simp [vecToState]

private lemma inner_stateToE {n r : ℕ}
    (x₁ x₂ : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    ⟪stateToE x₁, stateToE x₂⟫_ℝ =
      ∑ k : Fin r, x₁.1 k * x₂.1 k + ∑ k : Fin r, realFrobInner (x₁.2 k) (x₂.2 k) := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  have hsum : (∑ idx : Fin (stateDim n r), stateToVec x₂ idx * stateToVec x₁ idx) =
      ∑ m : StateIdx n r,
        stateToVec x₂ (stateIdxEquiv n r m) * stateToVec x₁ (stateIdxEquiv n r m) :=
    Fintype.sum_equiv (stateIdxEquiv n r).symm _ _ fun idx ↦ by simp only [Equiv.apply_symm_apply]
  change (∑ idx : Fin (stateDim n r), stateToVec x₂ idx * stateToVec x₁ idx) = _
  rw [hsum, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [stateToVec, mul_comm]
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [realFrobInner_eq_sum_re_mul_conj]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [stateToVec, Equiv.symm_apply_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

/-- Squared Euclidean norm of `stateToE x` equals the sum of squared weights and squared
Frobenius norms. -/
theorem norm_sq_stateToE {n r : ℕ}
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    ‖stateToE x‖ ^ 2 = ∑ k : Fin r, (x.1 k) ^ 2 + ∑ k : Fin r, ‖x.2 k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_stateToE]; simp only [realFrobInner_self, sq]

private lemma single_le_sum_sq_real {r : ℕ} (v : Fin r → ℝ) (k : Fin r) :
    (v k) ^ 2 ≤ ∑ j : Fin r, (v j) ^ 2 :=
  Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ k)

private lemma single_le_sum_sq_frob {n r : ℕ} (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    ‖U k‖ ^ 2 ≤ ∑ j : Fin r, ‖U j‖ ^ 2 :=
  Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖U j‖)) (Finset.mem_univ k)

/-- Continuity of the coordinate embedding `stateToE`. -/
theorem continuous_stateToE {n r : ℕ} : Continuous (stateToE (n := n) (r := r)) := by
  refine (EuclideanSpace.equiv (Fin (stateDim n r)) ℝ).symm.continuous.comp
    (continuous_pi fun idx ↦ ?_)
  rcases h : (stateIdxEquiv n r).symm idx with k | ⟨k, i, j, b⟩
  · have : (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
        stateToVec x idx) = fun x ↦ x.1 k := funext fun x ↦ by simp [stateToVec, h]
    rw [this]; exact (continuous_apply k).comp continuous_fst
  · have hc : Continuous (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
        x.2 k i j) := by fun_prop
    fin_cases b
    · have : (fun x ↦ stateToVec x idx) = fun x ↦ (x.2 k i j).re :=
        funext fun x ↦ by simp [stateToVec, h]
      rw [this]; exact Complex.continuous_re.comp hc
    · have : (fun x ↦ stateToVec x idx) = fun x ↦ (x.2 k i j).im :=
        funext fun x ↦ by simp [stateToVec, h]
      rw [this]; exact Complex.continuous_im.comp hc

/-- Continuity of the inverse coordinate map `eToState`. -/
theorem continuous_eToState {n r : ℕ} : Continuous (eToState (n := n) (r := r)) := by
  refine Continuous.comp ?_ (EuclideanSpace.equiv (Fin (stateDim n r)) ℝ).continuous
  refine Continuous.prodMk (continuous_pi fun _ ↦ continuous_apply _) (continuous_pi fun _ ↦ ?_)
  refine continuous_matrix fun _ _ ↦ ?_
  exact (Complex.continuous_ofReal.comp (continuous_apply _)).add
    ((Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const)

private def entryPartCLM {n : ℕ} (b : Fin 2) (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ if b = 0 then (A i j).re else (A i j).im
      map_add' := fun _ _ ↦ by fin_cases b <;> rfl
      map_smul' := fun _ _ ↦ by fin_cases b <;> simp }
    1 fun A ↦ by
      rw [one_mul]
      have hsq : (if b = 0 then (A i j).re else (A i j).im) ^ 2 ≤ ‖A‖ ^ 2 := by
        rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
        have h1 : (if b = 0 then (A i j).re else (A i j).im) ^ 2 ≤ Complex.normSq (A i j) := by
          rw [Complex.normSq_apply]
          fin_cases b <;> simp <;> nlinarith [sq_nonneg (A i j).im, sq_nonneg (A i j).re]
        exact h1.trans <| (Finset.single_le_sum (fun q _ ↦ Complex.normSq_nonneg _)
          (Finset.mem_univ j)).trans (Finset.single_le_sum
            (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i))
      exact Real.norm_eq_abs _ ▸ abs_le.2 (abs_le_of_sq_le_sq' hsq (norm_nonneg A))

private lemma entryPartCLM_apply {n : ℕ} (b : Fin 2) (i j : Fin n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    entryPartCLM b i j A = if b = 0 then (A i j).re else (A i j).im := rfl

/-- Time derivative of `s ↦ stateToE (γ s)` along a flow trajectory equals
`stateToE (flowField ρ σ (γ t))`. -/
theorem hasDerivWithinAt_stateToE_along_flow {n r : ℕ}
    {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    {S : Set ℝ} {t : ℝ} (hγt : HasDerivWithinAt γ (flowField ρ σ (γ t)) S t) :
    HasDerivWithinAt (fun s ↦ stateToE (γ s)) (stateToE (flowField ρ σ (γ t))) S t := by
  have hpi : HasDerivWithinAt (fun s ↦ stateToVec (γ s))
      (stateToVec (flowField ρ σ (γ t))) S t := by
    rw [hasDerivWithinAt_pi]; intro idx
    rcases h : (stateIdxEquiv n r).symm idx with k | ⟨k, i, j, b⟩
    · have h1 := (ContinuousLinearMap.fst ℝ (Fin r → ℝ)
        (Fin r → Matrix (Fin n) (Fin n) ℂ)).hasFDerivAt.comp_hasDerivWithinAt t hγt
      change HasDerivWithinAt (fun s ↦ (γ s).1) (flowField ρ σ (γ t)).1 S t at h1
      rw [flowField_fst] at h1
      simpa [stateToVec, h] using (hasDerivWithinAt_pi.1 h1) k
    · have h1 := (ContinuousLinearMap.snd ℝ (Fin r → ℝ)
        (Fin r → Matrix (Fin n) (Fin n) ℂ)).hasFDerivAt.comp_hasDerivWithinAt t hγt
      change HasDerivWithinAt (fun s ↦ (γ s).2) (flowField ρ σ (γ t)).2 S t at h1
      rw [flowField_snd] at h1
      have hc : HasDerivWithinAt (fun x ↦ entryPartCLM b i j ((γ x).2 k))
          (entryPartCLM b i j (flowFieldU ρ σ (γ t).1 (γ t).2 k)) S t :=
        (entryPartCLM b i j).hasFDerivAt.comp_hasDerivWithinAt t ((hasDerivWithinAt_pi.1 h1) k)
      simp_rw [entryPartCLM_apply] at hc
      simpa [stateToVec, h] using hc
  exact ((EuclideanSpace.equiv (Fin (stateDim n r)) ℝ).symm :
    (Fin (stateDim n r) → ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin (stateDim n r))).hasFDerivAt.comp_hasDerivWithinAt t hpi

private lemma continuous_finset_sum_state {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_flowField_entrywise {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (flowField (n := n) (r := r) ρ σ) := by
  let X := (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)
  have hmul : ∀ {f g : X → Matrix (Fin n) (Fin n) ℂ}, Continuous f → Continuous g →
      Continuous (fun x ↦ f x * g x) := fun hf hg ↦ continuous_matrix fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact continuous_finset_sum_state _ _ fun a _ ↦
      ((continuous_apply a).comp ((continuous_apply i).comp hf)).mul
        ((continuous_apply j).comp ((continuous_apply a).comp hg))
  have hadj : ∀ {f : X → Matrix (Fin n) (Fin n) ℂ}, Continuous f → Continuous (fun x ↦ (f x)ᴴ) :=
    fun hf ↦ continuous_matrix fun i j ↦
      Complex.continuous_conj.comp ((continuous_apply i).comp ((continuous_apply j).comp hf))
  have hfrob : ∀ {f g : X → Matrix (Fin n) (Fin n) ℂ}, Continuous f → Continuous g →
      Continuous (fun x ↦ realFrobInner (f x) (g x)) := fun hf hg ↦ by
    simp only [realFrobInner_eq_sum_re_mul_conj]
    exact continuous_finset_sum_state _ _ fun i _ ↦ continuous_finset_sum_state _ _ fun j _ ↦
      Complex.continuous_re.comp (((continuous_apply j).comp ((continuous_apply i).comp hf)).mul
        (Complex.continuous_conj.comp ((continuous_apply j).comp ((continuous_apply i).comp hg))))
  have hp : ∀ k : Fin r, Continuous (fun x : X ↦ x.1 k) :=
    fun k ↦ (continuous_apply k).comp continuous_fst
  have hU : ∀ k : Fin r, Continuous (fun x : X ↦ x.2 k) :=
    fun k ↦ (continuous_apply k).comp continuous_snd
  have hrem : ∀ k : Fin r, Continuous (fun x : X ↦ channelRemainder ρ x.1 x.2 k) := fun k ↦ by
    simp only [channelRemainder_def]
    exact continuous_finset_sum_state _ _ fun j _ ↦ (Complex.continuous_ofReal.comp (hp j)).smul
      (hmul (hmul (hU j) continuous_const) (hadj (hU j)))
  have hgp : ∀ k : Fin r, Continuous (fun x : X ↦ paperGradP ρ σ x.1 x.2 k) := fun k ↦ by
    simp only [paperGradP_def]
    exact (hfrob ((hrem k).sub continuous_const)
      (hmul (hmul (hU k) continuous_const) (hadj (hU k)))).add ((hp k).mul continuous_const)
  have hgu : ∀ k : Fin r, Continuous (fun x : X ↦ paperGradU ρ σ x.1 x.2 k) := fun k ↦ by
    simp only [paperGradU_def]
    exact (continuous_const (y := (2 : ℂ))).smul ((Complex.continuous_ofReal.comp (hp k)).smul
      (hmul (hmul ((hrem k).sub continuous_const) (hU k)) continuous_const))
  rw [show flowField (n := n) (r := r) ρ σ =
      fun x ↦ (flowFieldP ρ σ x.1 x.2, flowFieldU ρ σ x.1 x.2) from funext (flowField_def ρ σ)]
  refine Continuous.prodMk (continuous_pi fun k ↦ ?_) (continuous_pi fun k ↦ ?_)
  · simp only [flowFieldP_def]
    exact (hgp k).neg.add (continuous_const.mul (continuous_finset_sum_state _ _ fun ℓ _ ↦ hgp ℓ))
  · simp only [flowFieldU_def, skewPart_def]
    have hprod := hmul (hadj (hU k)) (hgu k)
    exact hmul (hU k).neg ((continuous_const (y := (1 / 2 : ℂ))).smul (hprod.sub (hadj hprod)))

/-- Closed invariant manifold `{x | ∑ k, x.1 k = c} × U(n)^r` in state coordinates. -/
def S_state (n r : ℕ) (c : ℝ) :
    Set ((Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :=
  {x | (∑ k : Fin r, x.1 k = c) ∧ ∀ k : Fin r, x.2 k ∈ Matrix.unitaryGroup (Fin n) ℂ}

theorem S_state_def (n r : ℕ) (c : ℝ) :
    S_state n r c =
      {x | (∑ k : Fin r, x.1 k = c) ∧ ∀ k : Fin r, x.2 k ∈ Matrix.unitaryGroup (Fin n) ℂ} := by
  rfl

@[simp]
theorem mem_S_state_iff {n r : ℕ} (c : ℝ)
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    x ∈ S_state n r c ↔
      (∑ k : Fin r, x.1 k = c) ∧ ∀ k : Fin r, x.2 k ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rfl

private def S_fin (n r : ℕ) (c : ℝ) : Set (Fin (stateDim n r) → ℝ) :=
  {v | vecToState v ∈ S_state n r c}

/-- Closed invariant manifold `{∑ p_k = c} × U(n)^r` transported to
`EuclideanSpace ℝ (Fin (stateDim n r))`. -/
def S_E (n r : ℕ) (c : ℝ) : Set (EuclideanSpace ℝ (Fin (stateDim n r))) :=
  {y | eToState y ∈ S_state n r c}

theorem S_E_def (n r : ℕ) (c : ℝ) :
    S_E n r c = {y | eToState y ∈ S_state n r c} := by rfl

@[simp]
theorem mem_S_E_iff {n r : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin (stateDim n r))) :
    y ∈ S_E n r c ↔ eToState y ∈ S_state n r c := by rfl

theorem stateToE_mem_S_E_iff {n r : ℕ} (c : ℝ)
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    stateToE x ∈ S_E n r c ↔ x ∈ S_state n r c := by
  rw [mem_S_E_iff, eToState_stateToE]

/-- Closedness of `S_state n r c`. -/
theorem isClosed_S_state (n r : ℕ) (c : ℝ) : IsClosed (S_state n r c) := by
  have heq : S_state n r c = {x | ∑ k : Fin r, x.1 k = c} ∩
      ⋂ k : Fin r, {x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) |
        x.2 k ∈ Matrix.unitaryGroup (Fin n) ℂ} := by ext x; simp [S_state]
  rw [heq]
  exact (isClosed_eq (continuous_finset_sum_state _ _ fun k _ ↦
      (continuous_apply k).comp continuous_fst) continuous_const).inter
    (isClosed_iInter fun k ↦ TauCeti.Matrix.isCompact_unitaryGroup.isClosed.preimage
      ((continuous_apply k).comp continuous_snd))

private abbrev PolyC (d : ℕ) := MvPolynomial (Fin d) ℝ × MvPolynomial (Fin d) ℝ

private def evalPolyC {d : ℕ} (v : Fin d → ℝ) (z : PolyC d) : ℂ :=
  (MvPolynomial.eval v z.1 : ℂ) + (MvPolynomial.eval v z.2 : ℂ) * Complex.I

private def polyCConst {d : ℕ} (a : ℂ) : PolyC d := (MvPolynomial.C a.re, MvPolynomial.C a.im)

private def polyCMul {d : ℕ} (z w : PolyC d) : PolyC d :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

private def polyCSum {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → PolyC d) : PolyC d :=
  (∑ i ∈ s, (f i).1, ∑ i ∈ s, (f i).2)

private lemma evalPolyC_const {d : ℕ} (v : Fin d → ℝ) (a : ℂ) :
    evalPolyC v (polyCConst a) = a := by apply Complex.ext <;> simp [polyCConst, evalPolyC]

private lemma evalPolyC_sub {d : ℕ} (v : Fin d → ℝ) (z w : PolyC d) :
    evalPolyC v (z.1 - w.1, z.2 - w.2) = evalPolyC v z - evalPolyC v w := by
  apply Complex.ext <;> simp [evalPolyC]

private lemma evalPolyC_mul {d : ℕ} (v : Fin d → ℝ) (z w : PolyC d) :
    evalPolyC v (polyCMul z w) = evalPolyC v z * evalPolyC v w := by
  apply Complex.ext <;> simp [evalPolyC, polyCMul]

private lemma evalPolyC_sum {ι : Type*} {d : ℕ} (v : Fin d → ℝ) (s : Finset ι) (f : ι → PolyC d) :
    evalPolyC v (polyCSum s f) = ∑ i ∈ s, evalPolyC v (f i) := by
  apply Complex.ext <;> simp [evalPolyC, polyCSum, Complex.re_sum, Complex.im_sum]

private def unitaryPoly {n r : ℕ} (k : Fin r) (i j : Fin n) : PolyC (stateDim n r) :=
  (MvPolynomial.X (stateIdxEquiv n r (Sum.inr (k, i, j, 0))),
   MvPolynomial.X (stateIdxEquiv n r (Sum.inr (k, i, j, 1))))

private def matMulPoly {n d : ℕ} (A B : Fin n → Fin n → PolyC d) (i j : Fin n) : PolyC d :=
  polyCSum Finset.univ fun a ↦ polyCMul (A i a) (B a j)

private lemma eval_matMulPoly {n d : ℕ} (v : Fin d → ℝ) (A B : Fin n → Fin n → PolyC d)
    (i j : Fin n) :
    evalPolyC v (matMulPoly A B i j) =
      ((Matrix.of fun a b ↦ evalPolyC v (A a b)) *
       (Matrix.of fun a b ↦ evalPolyC v (B a b))) i j := by
  simp [matMulPoly, Matrix.mul_apply, evalPolyC_sum, evalPolyC_mul]

private lemma eval_unitaryPoly {n r : ℕ} (v : Fin (stateDim n r) → ℝ) (k : Fin r) :
    (Matrix.of fun a b ↦ evalPolyC v (unitaryPoly (n := n) (r := r) k a b)) =
      (vecToState v).2 k :=
  Matrix.ext fun a b ↦ by simp [unitaryPoly, evalPolyC, vecToState]

private lemma eval_unitaryConjPoly {n r : ℕ} (v : Fin (stateDim n r) → ℝ) (k : Fin r) :
    (Matrix.of fun a b ↦ evalPolyC v
      ((unitaryPoly (n := n) (r := r) k b a).1, -(unitaryPoly (n := n) (r := r) k b a).2)) =
      ((vecToState v).2 k)ᴴ :=
  Matrix.ext fun a b ↦ by apply Complex.ext <;> simp [unitaryPoly, evalPolyC, vecToState]

private def channelResPoly {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    PolyC (stateDim n r) :=
  let sumPoly := polyCSum Finset.univ fun k : Fin r ↦
    let pK := MvPolynomial.X (stateIdxEquiv n r (Sum.inl k))
    let uK := unitaryPoly (n := n) (r := r) k
    let uKH : Fin n → Fin n → PolyC (stateDim n r) := fun a b ↦ ((uK b a).1, -(uK b a).2)
    let prod := matMulPoly (matMulPoly uK (fun a b ↦ polyCConst (ρ a b))) uKH i j
    (pK * prod.1, pK * prod.2)
  ((polyCConst (σ i j)).1 - sumPoly.1, (polyCConst (σ i j)).2 - sumPoly.2)

private def channelObjPoly {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial (Fin (stateDim n r)) ℝ :=
  MvPolynomial.C (1 / 2 : ℝ) *
    ∑ i : Fin n, ∑ j : Fin n,
      ((channelResPoly (r := r) ρ σ i j).1 ^ 2 + (channelResPoly (r := r) ρ σ i j).2 ^ 2)

private lemma eval_channelResPoly {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin (stateDim n r) → ℝ) (i j : Fin n) :
    evalPolyC v (channelResPoly (r := r) ρ σ i j) =
      (σ - mixedUnitaryChannel (vecToState v).1 (vecToState v).2 ρ) i j := by
  have hrho : (Matrix.of fun a b ↦ evalPolyC v (polyCConst (d := stateDim n r) (ρ a b))) = ρ :=
    Matrix.ext fun a b ↦ evalPolyC_const v (ρ a b)
  have hsc : ∀ p (z : PolyC (stateDim n r)),
      evalPolyC v (p * z.1, p * z.2) = (MvPolynomial.eval v p : ℂ) * evalPolyC v z := fun p z ↦ by
    apply Complex.ext <;> simp [evalPolyC]
  rw [channelResPoly, evalPolyC_sub, evalPolyC_const, evalPolyC_sum, Matrix.sub_apply,
    mixedUnitaryChannel_apply]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsc]; simp_rw [eval_matMulPoly, eval_unitaryPoly, hrho, eval_unitaryConjPoly]
  rw [MvPolynomial.eval_X,
    show ∀ M : Matrix (Fin n) (Fin n) ℂ, (Matrix.of fun a b ↦ M a b) = M from fun _ ↦ rfl]
  rfl

private lemma eval_channelObjPoly {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin (stateDim n r) → ℝ) :
    MvPolynomial.eval v (channelObjPoly (r := r) ρ σ) =
      channelObj ρ σ (vecToState v).1 (vecToState v).2 := by
  rw [channelObj_def, Matrix.frobenius_norm_sq_eq_sum_normSq, channelObjPoly]
  simp only [map_mul, map_sum, map_add, map_pow, MvPolynomial.eval_C]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← eval_channelResPoly ρ σ v i j]
  simp only [evalPolyC, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, mul_one, zero_add]
  ring

private lemma isSemialgebraic_S_fin (n r : ℕ) (c : ℝ) :
    TauCeti.IsSemialgebraic (S_fin n r c) := by
  let Psum : MvPolynomial (Fin (stateDim n r)) ℝ :=
    (∑ k : Fin r, MvPolynomial.X (stateIdxEquiv n r (Sum.inl k))) - MvPolynomial.C c
  let D : Fin r → Fin n → Fin n → PolyC (stateDim n r) := fun k i j ↦
    let uK := unitaryPoly (n := n) (r := r) k
    let prod := matMulPoly uK (fun a b ↦ ((uK b a).1, -(uK b a).2)) i j
    let idC := polyCConst (d := stateDim n r) ((1 : Matrix (Fin n) (Fin n) ℂ) i j)
    (prod.1 - idC.1, prod.2 - idC.2)
  have hset : S_fin n r c = {v | MvPolynomial.eval v Psum = 0} ∩
      ⋂ k : Fin r, ⋂ i : Fin n, ⋂ j : Fin n,
        ({v | MvPolynomial.eval v (D k i j).1 = 0} ∩
         {v | MvPolynomial.eval v (D k i j).2 = 0}) := by
    ext v; simp only [S_fin, S_state, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    refine and_congr (by simp [Psum, vecToState, sub_eq_zero]) (forall_congr' fun k ↦ ?_)
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, ← sub_eq_zero, ← Matrix.ext_iff]
    refine forall₂_congr fun i j ↦ ?_
    have heval : evalPolyC v (D k i j) = ((vecToState v).2 k * ((vecToState v).2 k)ᴴ - 1) i j := by
      dsimp [D]
      rw [evalPolyC_sub, eval_matMulPoly, eval_unitaryPoly, eval_unitaryConjPoly, evalPolyC_const,
        ← Matrix.sub_apply]
    rw [Matrix.zero_apply, ← heval, Complex.ext_iff]; simp [evalPolyC]
  rw [hset]
  exact (TauCeti.isSemialgebraic_eval_eq_zero Psum).inter
    (TauCeti.IsSemialgebraic.iInter fun k ↦ TauCeti.IsSemialgebraic.iInter fun i ↦
      TauCeti.IsSemialgebraic.iInter fun j ↦
        (TauCeti.isSemialgebraic_eval_eq_zero (D k i j).1).inter
          (TauCeti.isSemialgebraic_eval_eq_zero (D k i j).2))

private def φ_fin (n r : ℕ) (c : ℝ) (ρ σ : Matrix (Fin n) (Fin n) ℂ) :
    (Fin (stateDim n r) → ℝ) → EReal :=
  fun v ↦ VariationalAnalysis.charIndicator (S_fin n r c) v +
    (MvPolynomial.eval v (channelObjPoly (r := r) ρ σ) : EReal)

/-- Channel objective `channelObj ρ σ` pulled back to `EuclideanSpace ℝ (Fin (stateDim n r))`. -/
def f_E (n r : ℕ) (ρ σ : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℝ (Fin (stateDim n r)) → ℝ :=
  fun y ↦ channelObj ρ σ (eToState y).1 (eToState y).2

theorem f_E_def (n r : ℕ) (ρ σ : Matrix (Fin n) (Fin n) ℂ) :
    f_E n r ρ σ = fun y ↦ channelObj ρ σ (eToState y).1 (eToState y).2 := by rfl

@[simp]
theorem f_E_apply (n r : ℕ) (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (y : EuclideanSpace ℝ (Fin (stateDim n r))) :
    f_E n r ρ σ y = channelObj ρ σ (eToState y).1 (eToState y).2 := by rfl

theorem f_E_stateToE {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    f_E n r ρ σ (stateToE x) = channelObj ρ σ x.1 x.2 := by
  rw [f_E_apply, eToState_stateToE]

/-- Extended-real objective `χ_{S_E} + f_E` on `EuclideanSpace ℝ (Fin (stateDim n r))`. -/
def φ_E (n r : ℕ) (c : ℝ) (ρ σ : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℝ (Fin (stateDim n r)) → EReal :=
  fun y ↦ VariationalAnalysis.charIndicator (S_E n r c) y + (f_E n r ρ σ y : EReal)

theorem φ_E_def (n r : ℕ) (c : ℝ) (ρ σ : Matrix (Fin n) (Fin n) ℂ) :
    φ_E n r c ρ σ =
      fun y ↦ VariationalAnalysis.charIndicator (S_E n r c) y + (f_E n r ρ σ y : EReal) := by
  rfl

@[simp]
theorem φ_E_apply (n r : ℕ) (c : ℝ) (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (y : EuclideanSpace ℝ (Fin (stateDim n r))) :
    φ_E n r c ρ σ y =
      VariationalAnalysis.charIndicator (S_E n r c) y + (f_E n r ρ σ y : EReal) := by
  rfl

theorem φ_E_eq_coe_of_mem_S_E {n r : ℕ} {c : ℝ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    {y : EuclideanSpace ℝ (Fin (stateDim n r))} (hy : y ∈ S_E n r c) :
    φ_E n r c ρ σ y = (f_E n r ρ σ y : EReal) := by
  rw [φ_E_apply, VariationalAnalysis.charIndicator_of_mem hy, zero_add]

private lemma φ_E_eq_φ_fin_comp (n r : ℕ) (c : ℝ) (ρ σ : Matrix (Fin n) (Fin n) ℂ) :
    φ_E n r c ρ σ = φ_fin n r c ρ σ ∘ (EuclideanSpace.equiv (Fin (stateDim n r)) ℝ) := by
  ext y; simp only [φ_E, φ_fin, Function.comp_apply, f_E, eval_channelObjPoly]; congr 1
  by_cases hy : y ∈ S_E n r c
  · exact (VariationalAnalysis.charIndicator_of_mem hy).trans
      (VariationalAnalysis.charIndicator_of_mem (show _ ∈ S_fin n r c from hy)).symm
  · exact (VariationalAnalysis.charIndicator_of_notMem hy).trans
      (VariationalAnalysis.charIndicator_of_notMem (show _ ∉ S_fin n r c from hy)).symm

/-- Every point `y ∈ S_E n r c` satisfies the subdifferential Kurdyka–Łojasiewicz property for
the extended-real semialgebraic objective `φ_E n r c ρ σ`. -/
theorem hasLocalSubdiffKLAt_φ_E {n r : ℕ} (c : ℝ) (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    {y : EuclideanSpace ℝ (Fin (stateDim n r))} (hy : y ∈ S_E n r c) :
    VariationalAnalysis.HasLocalSubdiffKLAt (φ_E n r c ρ σ) y := by
  have hsemi : VariationalAnalysis.IsSemialgebraicEReal (φ_fin n r c ρ σ) :=
    VariationalAnalysis.isSemialgebraicEReal_add
      (VariationalAnalysis.isSemialgebraicEReal_charIndicator (isSemialgebraic_S_fin n r c))
      (VariationalAnalysis.isSemialgebraicEReal_mvPolynomial (channelObjPoly (r := r) ρ σ))
  have htop : φ_fin n r c ρ σ (EuclideanSpace.equiv (Fin (stateDim n r)) ℝ y) ≠ ⊤ := by
    simp [φ_fin, VariationalAnalysis.charIndicator_of_mem (show _ ∈ S_fin n r c from hy)]
  rw [φ_E_eq_φ_fin_comp]
  exact (VariationalAnalysis.hasLocalSubdiffKLAt_comp_continuousLinearEquiv
    (EuclideanSpace.equiv (Fin (stateDim n r)) ℝ :
      EuclideanSpace ℝ (Fin (stateDim n r)) ≃L[ℝ] (Fin (stateDim n r) → ℝ))).2
    (VariationalAnalysis.hasLocalSubdiffKLAt_of_isSemialgebraicEReal hsemi htop)

/-- Fréchet differentiability of `f_E n r ρ σ` for Hermitian `ρ, σ`, with differential given by
`channelObjFDeriv`. -/
theorem exists_hasFDerivAt_fE {n r : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (y : EuclideanSpace ℝ (Fin (stateDim n r))) :
    ∃ g' : EuclideanSpace ℝ (Fin (stateDim n r)) →L[ℝ] ℝ,
      HasFDerivAt (f_E n r ρ σ) g' y ∧
      ∀ w, g' w = channelObjFDeriv ρ σ (eToState y).1 (eToState y).2 (eToState w) := by
  let eToStateCLM : EuclideanSpace ℝ (Fin (stateDim n r)) →L[ℝ]
      (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) :=
    ({ toFun := eToState, map_add' := eToState_add, map_smul' := eToState_smul } :
      EuclideanSpace ℝ (Fin (stateDim n r)) →ₗ[ℝ] _).mkContinuous 1 fun y₁ ↦ by
    change max ‖(eToState y₁).1‖ ‖(eToState y₁).2‖ ≤ 1 * ‖y₁‖
    have htot : ‖y₁‖ ^ 2 =
        ∑ k : Fin r, ((eToState y₁).1 k) ^ 2 + ∑ k : Fin r, ‖(eToState y₁).2 k‖ ^ 2 := by
      conv_lhs => rw [← stateToE_eToState y₁]; exact norm_sq_stateToE _
    rw [one_mul, max_le_iff]
    constructor <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg y₁)).2 fun k ↦
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    · have h1 : ‖(eToState y₁).1 k‖ ^ 2 ≤ ∑ j : Fin r, ((eToState y₁).1 j) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]; exact single_le_sum_sq_real (eToState y₁).1 k
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖(eToState y₁).2 j‖]
    · have h1 := single_le_sum_sq_frob (eToState y₁).2 k
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ((eToState y₁).1 j)]
  refine ⟨(channelObjFDeriv ρ σ (eToState y).1 (eToState y).2).comp eToStateCLM, ?_, fun _ ↦ rfl⟩
  exact (hasFDerivAt_channelObj_of_isHermitian hρ hσ (eToState y).1 (eToState y).2).comp y
    eToStateCLM.hasFDerivAt

/-- Continuity of `f_E n r ρ σ` for Hermitian `ρ, σ`. -/
theorem continuous_f_E {n r : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) : Continuous (f_E n r ρ σ) :=
  continuous_iff_continuousAt.2 fun y ↦ (exists_hasFDerivAt_fE hρ hσ y).choose_spec.1.continuousAt

private lemma unitary_tangent_pairing_le {n r : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsHermitian) (p : Fin r → ℝ) {U V : Fin r → Matrix (Fin n) (Fin n) ℂ}
    (hU : ∀ k : Fin r, U k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hV : ∀ k : Fin r, V k ∈ Matrix.unitaryGroup (Fin n) ℂ) (k : Fin r) :
    let G := (2 * p k : ℂ) • ((mixedUnitaryChannel p U ρ - σ) * U k * ρ)
    let S := (1 / 2 : ℂ) • ((U k)ᴴ * G + ((U k)ᴴ * G)ᴴ)
    realFrobInner (-flowFieldU ρ σ p U k) (V k - U k) - realFrobInner G (V k - U k) ≤
      (1 / 2 : ℝ) * ‖S‖ * ‖V k - U k‖ ^ 2 := by
  intro G S
  have hU_left : (U k)ᴴ * U k = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 (hU k)
  have hU_right : U k * (U k)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.1 (hU k)
  have hV_left : (V k)ᴴ * V k = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 (hV k)
  have hG_split : G = paperGradU ρ σ p U k + (2 * p k ^ 2 : ℂ) • (U k * (ρ * ρ)) := by
    dsimp [G]
    rw [show mixedUnitaryChannel p U ρ - σ =
      (channelRemainder ρ p U k - σ) + (p k : ℂ) • (U k * ρ * (U k)ᴴ) by
        rw [← channelRemainder_add_term ρ p U k]; abel,
      Matrix.add_mul, Matrix.add_mul, smul_add, paperGradU_def]
    congr 1
    · rw [← smul_smul]
    · rw [Matrix.smul_mul, Matrix.smul_mul, smul_smul]
      congr 1
      · ring
      · rw [show U k * ρ * (U k)ᴴ * U k * ρ = U k * (ρ * ((U k)ᴴ * U k) * ρ) by
          simp only [Matrix.mul_assoc], hU_left, Matrix.mul_one]
  let H : Matrix (Fin n) (Fin n) ℂ := (U k)ᴴ * G
  have hH_herm : ((2 * p k ^ 2 : ℂ) • (ρ * ρ)).IsHermitian := by
    change ((2 * p k ^ 2 : ℂ) • (ρ * ρ))ᴴ = _
    rw [Matrix.conjTranspose_smul, show star (2 * (p k : ℂ) ^ 2) = 2 * (p k : ℂ) ^ 2 by simp,
      Matrix.conjTranspose_mul, hρ.eq]
  have hskew : skewPart H = skewPart ((U k)ᴴ * paperGradU ρ σ p U k) := by
    rw [show H = (U k)ᴴ * paperGradU ρ σ p U k + (2 * p k ^ 2 : ℂ) • (ρ * ρ) by
      dsimp [H]; rw [hG_split, Matrix.mul_add, ← Matrix.mul_smul, ← Matrix.mul_assoc, hU_left,
        Matrix.one_mul], skewPart_add, skewPart_eq_zero_of_isHermitian hH_herm, add_zero]
  have hdiff : -flowFieldU ρ σ p U k - G = U k * (-S) := by
    rw [flowFieldU_def, neg_mul, neg_neg, ← hskew, show G = U k * H from by
      rw [show H = (U k)ᴴ * G from rfl, ← Matrix.mul_assoc, hU_right, Matrix.one_mul],
      ← Matrix.mul_sub]
    congr 1; rw [skewPart_def]; dsimp [S, H]
    rw [show (1 / 2 : ℂ) • (H - Hᴴ) - H = -(1 / 2 : ℂ) • (H + Hᴴ) by ext i j; simp; ring,
      neg_smul]
  let W : Matrix (Fin n) (Fin n) ℂ := (U k)ᴴ * (V k - U k)
  have hS_herm : S.IsHermitian := by change Sᴴ = S; simp [S, Matrix.conjTranspose_smul, add_comm]
  have hW1 : W = (U k)ᴴ * V k - 1 := by simp only [W, Matrix.mul_sub, hU_left]
  have hW2 : Wᴴ = (V k)ᴴ * U k - 1 := by
    rw [hW1, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
  have hW_quad : W + Wᴴ = -(Wᴴ * W) := by
    rw [hW2, hW1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc (V k)ᴴ (U k) ((U k)ᴴ * V k), ← Matrix.mul_assoc (U k) (U k)ᴴ, hU_right,
      Matrix.one_mul, hV_left, Matrix.one_mul]; abel
  have hquad_pair : -realFrobInner S W = (1 / 2 : ℝ) * realFrobInner S (Wᴴ * W) := by
    have hW_conj := (realFrobInner_conjTranspose S W).symm.trans (by rw [hS_herm.eq])
    have hadd : realFrobInner S (W + Wᴴ) = 2 * realFrobInner S W := by
      rw [realFrobInner_add_right, ← hW_conj, two_mul]
    rw [hW_quad, realFrobInner_neg_right] at hadd; linarith
  have hnorm_W : ‖W‖ ^ 2 = ‖V k - U k‖ ^ 2 :=
    frobenius_norm_sq_unitary_mul (star_eq_conjTranspose (U k) ▸ Unitary.star_mem (hU k)) _
  have hcs : realFrobInner S (Wᴴ * W) ≤ ‖S‖ * ‖V k - U k‖ ^ 2 := calc
    realFrobInner S (Wᴴ * W) ≤ ‖realFrobInner S (Wᴴ * W)‖ := Real.le_norm_self _
    _ ≤ ‖S‖ * ‖Wᴴ * W‖ := norm_realFrobInner_le _ _
    _ ≤ ‖S‖ * (‖Wᴴ‖ * ‖W‖) := mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _)
        (norm_nonneg _)
    _ = ‖S‖ * ‖V k - U k‖ ^ 2 := by rw [Matrix.frobenius_norm_conjTranspose, ← sq, hnorm_W]
  rw [← realFrobInner_sub_left, hdiff, realFrobInner_mul_left, realFrobInner_neg_left,
    hquad_pair, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcs (by norm_num)

private lemma realFrobInner_residual_conj_eq_paperGradP_se {n r : ℕ}
    (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    {U : Fin r → Matrix (Fin n) (Fin n) ℂ} {k : Fin r}
    (hUk : U k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    realFrobInner (mixedUnitaryChannel p U ρ - σ) (U k * ρ * (U k)ᴴ) =
      paperGradP ρ σ p U k := by
  have hsplit : mixedUnitaryChannel p U ρ - σ =
      (channelRemainder ρ p U k - σ) + (p k : ℂ) • (U k * ρ * (U k)ᴴ) := by
    rw [← channelRemainder_add_term ρ p U k]; abel
  rw [hsplit, realFrobInner_add_left, realFrobInner_ofReal_smul_left, realFrobInner_self,
    frobenius_norm_sq_conj_unitary_left hUk ρ, paperGradP_def]

/-- For every `x ∈ S_state n r c` and Hermitian `ρ, σ`, the negated projected gradient vector
`-flowField ρ σ x` embeds via Riesz duality into `limitingSubdiff (φ_E n r c ρ σ) (stateToE x)`.
-/
theorem neg_flowField_mem_limitingSubdiff_phiE {n r : ℕ} (c : ℝ)
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    {x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)} (hx : x ∈ S_state n r c) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (stateDim n r))))
        (stateToE (-flowField ρ σ x)) ∈
      VariationalAnalysis.limitingSubdiff (φ_E n r c ρ σ) (stateToE x) := by
  let y := stateToE x
  let ξ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (stateDim n r))))
    (stateToE (-flowField ρ σ x))
  obtain ⟨g', hg', hg'_eval⟩ := exists_hasFDerivAt_fE hρ hσ y
  refine VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff (φ_E n r c ρ σ) y ?_
  change ξ ∈ VariationalAnalysis.frechetSubdiff
    (fun z ↦ VariationalAnalysis.charIndicator (S_E n r c) z + (f_E n r ρ σ z : EReal)) y
  rw [VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg',
    VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone,
    VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
  have hy_mem : y ∈ S_E n r c := (stateToE_mem_S_E_iff c x).2 hx
  refine ⟨hy_mem, fun ε hε ↦ ?_⟩
  let S_mat : Fin r → Matrix (Fin n) (Fin n) ℂ := fun k ↦
    let G := (2 * x.1 k : ℂ) • ((mixedUnitaryChannel x.1 x.2 ρ - σ) * x.2 k * ρ)
    (1 / 2 : ℂ) • ((x.2 k)ᴴ * G + ((x.2 k)ᴴ * G)ᴴ)
  let M : ℝ := (1 / 2 : ℝ) * ∑ k : Fin r, ‖S_mat k‖
  have hM_nn : 0 ≤ M := mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
  refine ⟨ε / (M + 1), div_pos hε (by positivity), fun y' hy' hdist ↦ ?_⟩
  let x' := eToState y'; have hx' : x' ∈ S_state n r c := hy'
  have hsub_state : y' - y = stateToE (x' - x) := by
    rw [stateToE_sub, show stateToE x' = y' from stateToE_eToState y']
  have hξ_eval : ξ (y' - y) =
      ∑ k : Fin r, (-flowFieldP ρ σ x.1 x.2 k) * (x'.1 k - x.1 k) +
      ∑ k : Fin r, realFrobInner (-flowFieldU ρ σ x.1 x.2 k) (x'.2 k - x.2 k) := by
    change ⟪stateToE (-flowField ρ σ x), y' - y⟫_ℝ = _
    rw [hsub_state, inner_stateToE]
    simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Pi.sub_apply, flowField_fst,
      flowField_snd, Prod.fst_sub, Prod.snd_sub]
  have hg'_diff : g' (y' - y) = ∑ k : Fin r, paperGradP ρ σ x.1 x.2 k * (x'.1 k - x.1 k) +
      ∑ k : Fin r, realFrobInner ((2 * x.1 k : ℂ) •
        ((mixedUnitaryChannel x.1 x.2 ρ - σ) * x.2 k * ρ)) (x'.2 k - x.2 k) := by
    rw [hg'_eval, eToState_sub, eToState_stateToE, channelObjFDeriv_apply]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [realFrobInner_residual_conj_eq_paperGradP_se ρ σ x.1 (hx.2 k), mul_comm]; rfl
  have hp_zero : ∑ k : Fin r, (-flowFieldP ρ σ x.1 x.2 k) * (x'.1 k - x.1 k) -
      ∑ k : Fin r, paperGradP ρ σ x.1 x.2 k * (x'.1 k - x.1 k) = 0 := by
    let avg : ℝ := (r : ℝ)⁻¹ * ∑ ℓ : Fin r, paperGradP ρ σ x.1 x.2 ℓ
    calc ∑ k : Fin r, (-flowFieldP ρ σ x.1 x.2 k) * (x'.1 k - x.1 k) -
          ∑ k : Fin r, paperGradP ρ σ x.1 x.2 k * (x'.1 k - x.1 k)
        = ∑ k : Fin r, (-avg) * (x'.1 k - x.1 k) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by dsimp [avg]; rw [flowFieldP_def]; ring
      _ = (-avg) * (∑ k : Fin r, x'.1 k - ∑ k : Fin r, x.1 k) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = 0 := by rw [hx'.1, hx.1, sub_self, mul_zero]
  have hnorm_U : ∀ k : Fin r, ‖x'.2 k - x.2 k‖ ^ 2 ≤ ‖y' - y‖ ^ 2 := fun k ↦ by
    have htot : ‖y' - y‖ ^ 2 = ∑ j : Fin r, (x'.1 j - x.1 j) ^ 2 +
        ∑ j : Fin r, ‖x'.2 j - x.2 j‖ ^ 2 := by rw [hsub_state, norm_sq_stateToE]; rfl
    linarith [single_le_sum_sq_frob (fun j ↦ x'.2 j - x.2 j) k,
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (x'.1 j - x.1 j)]
  have hU_bound : ∑ k : Fin r, realFrobInner (-flowFieldU ρ σ x.1 x.2 k) (x'.2 k - x.2 k) -
      ∑ k : Fin r, realFrobInner ((2 * x.1 k : ℂ) •
        ((mixedUnitaryChannel x.1 x.2 ρ - σ) * x.2 k * ρ)) (x'.2 k - x.2 k) ≤
      M * ‖y' - y‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ k : Fin r, (realFrobInner (-flowFieldU ρ σ x.1 x.2 k) (x'.2 k - x.2 k) -
          realFrobInner ((2 * x.1 k : ℂ) •
            ((mixedUnitaryChannel x.1 x.2 ρ - σ) * x.2 k * ρ)) (x'.2 k - x.2 k))
        ≤ ∑ k : Fin r, (1 / 2 : ℝ) * ‖S_mat k‖ * ‖x'.2 k - x.2 k‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ unitary_tangent_pairing_le hρ x.1 hx.2 hx'.2 k
      _ ≤ ∑ k : Fin r, (1 / 2 : ℝ) * ‖S_mat k‖ * ‖y' - y‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hnorm_U k) (by positivity)
      _ = M * ‖y' - y‖ ^ 2 := by dsimp [M]; rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hM_mul : M * ‖y' - y‖ ≤ ε := by
    calc M * ‖y' - y‖ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hdist.le hM_nn
      _ = ε * (M / (M + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
          (div_le_one_of_le₀ (by linarith) (by positivity)) hε.le
      _ = ε := mul_one ε
  calc (ξ - g') (y' - y) = ξ (y' - y) - g' (y' - y) := rfl
    _ ≤ M * ‖y' - y‖ ^ 2 := by rw [hξ_eval, hg'_diff]; linarith
    _ = (M * ‖y' - y‖) * ‖y' - y‖ := by ring
    _ ≤ ε * ‖y' - y‖ := mul_le_mul_of_nonneg_right hM_mul (norm_nonneg _)

private lemma eToState_zero {n r : ℕ} :
    eToState (0 : EuclideanSpace ℝ (Fin (stateDim n r))) = 0 := by
  refine Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ Matrix.ext fun _ _ ↦ ?_)
  apply Complex.ext <;> simp [eToState, vecToState]

/-- Any global forward flow `γ` converging as `t → ∞` to `γ_star` has `IsEquilibrium ρ σ γ_star`.
-/
theorem isEquilibrium_of_tendsto_flow {n r : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hγ : IsDescentFlowSolution ρ σ (Ici 0) γ)
    {γ_star : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hlim : Tendsto γ atTop (𝓝 γ_star)) : IsEquilibrium ρ σ γ_star := by
  rw [isDescentFlowSolution_def] at hγ
  let y : ℝ → EuclideanSpace ℝ (Fin (stateDim n r)) := fun t ↦ stateToE (γ t)
  let v : EuclideanSpace ℝ (Fin (stateDim n r)) := stateToE (flowField ρ σ γ_star)
  have hy_lim : Tendsto y atTop (𝓝 (stateToE γ_star)) :=
    (continuous_stateToE.tendsto γ_star).comp hlim
  have hv_lim : Tendsto (fun t ↦ stateToE (flowField ρ σ (γ t))) atTop (𝓝 v) :=
    ((continuous_stateToE.comp (continuous_flowField_entrywise ρ σ)).tendsto γ_star).comp hlim
  have hmv : ∀ k : ℕ, ∃ c ∈ Ioo ((k : ℝ) + 1) ((k : ℝ) + 2),
      ⟪v, stateToE (flowField ρ σ (γ c))⟫_ℝ = ⟪v, y ((k : ℝ) + 2) - y ((k : ℝ) + 1)⟫_ℝ := by
    intro k
    have hd : ∀ s ∈ Icc ((k : ℝ) + 1) ((k : ℝ) + 2),
        HasDerivAt (fun s ↦ ⟪v, y s⟫_ℝ) ⟪v, stateToE (flowField ρ σ (γ s))⟫_ℝ s := fun s hs ↦ by
      have hs0 : (0 : ℝ) < s := by linarith [hs.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivWithinAt_stateToE_along_flow (hγ s hs0.le)).hasDerivAt (Ici_mem_nhds hs0))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ ⟪v, y s⟫_ℝ)
      (fun s ↦ ⟪v, stateToE (flowField ρ σ (γ s))⟫_ℝ) (by linarith)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hd s (Ioo_subset_Icc_self hs))
    rw [show (k : ℝ) + 2 - ((k : ℝ) + 1) = 1 by ring, div_one] at hslope
    exact ⟨c, hc, by simpa [inner_sub_right] using hslope⟩
  choose c hc_mem hc_eq using hmv
  have hc_top : Tendsto c atTop atTop := tendsto_atTop_mono (fun k ↦ (hc_mem k).1.le)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrhs : Tendsto (fun k : ℕ ↦ ⟪v, y ((k : ℝ) + 2) - y ((k : ℝ) + 1)⟫_ℝ) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun k : ℕ ↦ y ((k : ℝ) + 2) - y ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [sub_self] using (hy_lim.comp (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (2 : ℝ))))).sub
        (hy_lim.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    rw [← inner_zero_right v]; exact ((innerSL ℝ v).continuous.tendsto 0).comp hdiff
  have hlhs : Tendsto (fun k : ℕ ↦ ⟪v, stateToE (flowField ρ σ (γ (c k)))⟫_ℝ) atTop (𝓝 ⟪v, v⟫_ℝ) :=
    ((innerSL ℝ v).continuous.tendsto v).comp (hv_lim.comp hc_top)
  have h0 : ⟪v, v⟫_ℝ = 0 :=
    tendsto_nhds_unique hlhs (hrhs.congr' (Eventually.of_forall fun k ↦ (hc_eq k).symm))
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
  rw [isEquilibrium_def]
  calc flowField ρ σ γ_star = eToState v := (eToState_stateToE _).symm
    _ = 0 := by rw [h0, eToState_zero]

end Papers.arxiv_2506_21830
