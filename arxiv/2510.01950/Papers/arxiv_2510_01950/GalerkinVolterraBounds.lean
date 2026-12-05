module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiyuan Cui, Fuzhou Gong, "The log-Sobolev
   inequality and correlation functions for the renormalization of 1D Ising model",
   arXiv:2510.01950, https://arxiv.org/abs/2510.01950. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01950.VariationalIBP

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Galerkin Drift Matrix, Volterra Adjoint Inverse, & Backward Propagator

This module formalizes **Lemma 4.5 (`\label{lem:opera}`, `tex:933-1072`)** of Kaiyuan Cui and
Fuzhou Gong (`arXiv:2510.01950v1`):

1. Galerkin drift matrix `galerkinDriftMatrix`, symmetry
   `isSymm_galerkinDriftMatrix`, Volterra operator `volterraOp`, and
   fundamental-matrix inverse `volterraInvOp`.
2. Deterministic Fubini adjoint identity `volterraInvOp_det_duality` and conditional-expectation
   adjoint identity `volterraInvOp_condExp_duality` (`\label{eq:inveroperator}`, `tex:965-990`).
3. Well-spaced mode selection and uniform backward propagator bound
   `exists_modes_backward_propagator_norm_sq_le` (`\label{eq:opestimat}`, `tex:974-1072`).
-/

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2510_01950

public section

private lemma tendsto_finset_sum' {α : Type*} {l : Filter α} {ι : Type*} (s : Finset ι)
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact h1.add h2

private lemma continuous_finset_sum' {α : Type*} [TopologicalSpace α] {ι : Type*} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private lemma integrable_finset_sum' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])

private lemma integral_finset_sum' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcongr : ∀ x, (∑ i ∈ insert a s, f i x) = f a x + ∑ i ∈ s, f i x :=
      fun x ↦ Finset.sum_insert ha
    rw [integral_congr_ae (Eventually.of_forall hcongr),
      integral_add h1 (integrable_finset_sum' s h2), ih h2, Finset.sum_insert ha]

/-- Galerkin drift matrix `A(t)` (`\label{eq:matrix}`, `tex:943-945`, with `0`-indexed modes
`l : Fin n → ℕ` corresponding to `l_i + 1`). -/
noncomputable def galerkinDriftMatrix {n : ℕ} (ε δ γ K M : ℝ) (l : Fin n → ℕ) (v : ℝ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    2 * (∫ x in (0 : ℝ)..1, deriv (drift ε δ γ) (v x) *
      Real.sin (((l j : ℝ) + 1) * π * x) * Real.sin (((l i : ℝ) + 1) * π * x)) -
    (if i = j then dirichletEig (l i) * K / (4 * M ^ 2) else 0) +
    (if i = j then 2 * K else 0)

theorem isSymm_galerkinDriftMatrix {n : ℕ} (ε δ γ K M : ℝ) (l : Fin n → ℕ) (v : ℝ → ℝ) :
    (galerkinDriftMatrix ε δ γ K M l v).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, galerkinDriftMatrix, Matrix.of_apply]
  have hint : (∫ x in (0 : ℝ)..1, deriv (drift ε δ γ) (v x) *
        Real.sin (((l i : ℝ) + 1) * π * x) * Real.sin (((l j : ℝ) + 1) * π * x)) =
      ∫ x in (0 : ℝ)..1, deriv (drift ε δ γ) (v x) *
        Real.sin (((l j : ℝ) + 1) * π * x) * Real.sin (((l i : ℝ) + 1) * π * x) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hint]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

/-- Volterra operator `(\mathcal{A} r)(t) = r(t) - A(t) ∫₀^t r(s) ds`
(`\label{eq:operator}`, `tex:940`). -/
noncomputable def volterraOp {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (r : ℝ → Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  r t - A t *ᵥ ∫ s in (0 : ℝ)..t, r s

/-- Explicit Volterra inverse
`(\mathcal{A}^{-1} l)(t) = l(t) + A(t) \hat{M}(t) ∫₀^t \hat{M}^{-1}(s) l(s) ds`
(`\label{eq:opeinvers}`, `tex:959`). -/
noncomputable def volterraInvOp {n : ℕ} (A Mhat Minv : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (l : ℝ → Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  l t + (A t * Mhat t) *ᵥ ∫ s in (0 : ℝ)..t, Minv s *ᵥ l s

/-- Right-inverse identity `\mathcal{A} (\mathcal{A}^{-1} l) = l` (`\label{eq:opeinvers}`,
`tex:954-960`). -/
theorem volterraOp_volterraInvOp {n : ℕ} {A Mhat Minv : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) (hMhat : Continuous Mhat) (hMinv : Continuous Minv)
    (_hM0 : Mhat 0 = 1) (hinv : ∀ s, Mhat s * Minv s = 1 ∧ Minv s * Mhat s = 1)
    (hode : ∀ s, HasDerivAt Mhat (A s * Mhat s) s)
    {l : ℝ → Fin n → ℝ} (hl : Continuous l) (t : ℝ) :
    volterraOp A (volterraInvOp A Mhat Minv l) t = l t := by
  let g : ℝ → Fin n → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, Minv u *ᵥ l u
  have hg0 : g 0 = 0 := by simp [g]
  have hml_cont : Continuous fun u : ℝ ↦ Minv u *ᵥ l u := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finset_sum' _ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hMinv)).mul
        ((continuous_apply j).comp hl)
  have hg_hd : ∀ s : ℝ, HasDerivAt g (Minv s *ᵥ l s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hml_cont.intervalIntegrable 0 s)
      (hml_cont.stronglyMeasurableAtFilter _ _) hml_cont.continuousAt
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hg_hd s).continuousAt
  have hprod_hd :
      ∀ s : ℝ, HasDerivAt (fun u ↦ Mhat u *ᵥ g u) (volterraInvOp A Mhat Minv l s) s :=
    fun s ↦ by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      have hd_sum : HasDerivAt (fun u : ℝ ↦ ∑ j : Fin n, Mhat u i j * g u j)
          (∑ j : Fin n, ((A s * Mhat s) i j * g s j + Mhat s i j * (Minv s *ᵥ l s) j)) s :=
        HasDerivAt.fun_sum fun j _ ↦
          (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hode s) i) j).mul (hasDerivAt_pi.mp (hg_hd s) j)
      refine hd_sum.congr_deriv ?_
      have hmul_id : (Mhat s *ᵥ (Minv s *ᵥ l s)) i = l s i := by
        rw [Matrix.mulVec_mulVec, (hinv s).1, Matrix.one_mulVec]
      simp only [Finset.sum_add_distrib, volterraInvOp, Pi.add_apply]
      rw [← hmul_id]; simp only [Matrix.mulVec, dotProduct]; ring
  have hr_cont : Continuous (volterraInvOp A Mhat Minv l) := by
    unfold volterraInvOp
    refine hl.add (continuous_pi fun i ↦ ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finset_sum' _ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp (hA.mul hMhat))).mul
        ((continuous_apply j).comp hg_cont)
  have hint_r : ∫ s in (0 : ℝ)..t, volterraInvOp A Mhat Minv l s = Mhat t *ᵥ g t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprod_hd s)
      (hr_cont.intervalIntegrable 0 t), hg0, Matrix.mulVec_zero, sub_zero]
  dsimp [volterraOp]; rw [hint_r]; dsimp [volterraInvOp, g]; rw [Matrix.mulVec_mulVec]; abel

private lemma hasDerivAt_matrix_inv_of_ode {n : ℕ} {A Mhat Minv : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hMinv : Continuous Minv) (hinv : ∀ s, Mhat s * Minv s = 1 ∧ Minv s * Mhat s = 1)
    (hode : ∀ s, HasDerivAt Mhat (A s * Mhat s) s) (s : ℝ) :
    HasDerivAt Minv (-(Minv s * A s)) s := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  rw [hasDerivAt_iff_tendsto_slope]
  let B : Matrix (Fin n) (Fin n) ℝ := A s * Mhat s
  have hlim : Tendsto (fun u : ℝ ↦
      -(∑ m : Fin n, ∑ k : Fin n,
        Minv s i k * slope (fun w ↦ Mhat w k m) s u * Minv u m j))
      (𝓝[≠] s)
      (𝓝 (-(∑ m : Fin n, ∑ k : Fin n,
        Minv s i k * B k m * Minv s m j))) := by
    refine Tendsto.neg (tendsto_finset_sum' _ fun m _ ↦ tendsto_finset_sum' _ fun k _ ↦ ?_)
    have hsl := hasDerivAt_iff_tendsto_slope.mp
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hode s) k) m)
    have hcont_at : Tendsto (fun u ↦ Minv u m j) (𝓝[≠] s) (𝓝 (Minv s m j)) :=
      (((continuous_apply j).comp ((continuous_apply m).comp hMinv)).continuousAt).mono_left
        nhdsWithin_le_nhds
    exact (tendsto_const_nhds.mul hsl).mul hcont_at
  have htarget : -(∑ m : Fin n, ∑ k : Fin n, Minv s i k * B k m * Minv s m j) =
      (-(Minv s * A s)) i j := by
    have hmat : Minv s * B * Minv s = Minv s * A s := by
      dsimp [B]; rw [Matrix.mul_assoc, Matrix.mul_assoc, (hinv s).1, Matrix.mul_one]
    have h1 : (Minv s * B * Minv s) i j =
        ∑ m : Fin n, ∑ k : Fin n, Minv s i k * B k m * Minv s m j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
    rw [← h1, hmat, Matrix.neg_apply]
  rw [htarget] at hlim
  refine hlim.congr' (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun u _ ↦ ?_)
  let D : Matrix (Fin n) (Fin n) ℝ := Mhat u - Mhat s
  have hdiff : Minv u - Minv s = -(Minv s * D * Minv u) := by
    dsimp [D]
    calc Minv u - Minv s
        = 1 * Minv u - Minv s * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (Minv s * Mhat s) * Minv u - Minv s * (Mhat u * Minv u) := by
          rw [(hinv s).2, (hinv u).1]
      _ = -(Minv s * (Mhat u - Mhat s) * Minv u) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]; abel
  have hentry : Minv u i j - Minv s i j =
      -(∑ m : Fin n, ∑ k : Fin n, Minv s i k * D k m * Minv u m j) := by
    have h0 := congr_fun (congr_fun hdiff i) j
    rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at h0
    rw [h0]; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
  simp only [slope_def_module, smul_eq_mul]
  rw [hentry, mul_neg, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hD : D k m = Mhat u k m - Mhat s k m := rfl
  rw [hD]; ring

/-- Left-inverse identity `\mathcal{A}^{-1} (\mathcal{A} r) = r` (`tex:952-960`). -/
theorem volterraInvOp_volterraOp {n : ℕ} {A Mhat Minv : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) (_hMhat : Continuous Mhat) (hMinv : Continuous Minv)
    (_hM0 : Mhat 0 = 1) (hinv : ∀ s, Mhat s * Minv s = 1 ∧ Minv s * Mhat s = 1)
    (hode : ∀ s, HasDerivAt Mhat (A s * Mhat s) s)
    {r : ℝ → Fin n → ℝ} (hr : Continuous r) (t : ℝ) :
    volterraInvOp A Mhat Minv (volterraOp A r) t = r t := by
  let R : ℝ → Fin n → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, r u
  have hR0 : R 0 = 0 := by simp [R]
  have hR_hd : ∀ s : ℝ, HasDerivAt R (r s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable 0 s)
      (hr.stronglyMeasurableAtFilter _ _) hr.continuousAt
  have hR_cont : Continuous R := continuous_iff_continuousAt.mpr fun s ↦ (hR_hd s).continuousAt
  have hprod_hd : ∀ s : ℝ, HasDerivAt (fun u ↦ Minv u *ᵥ R u)
      (Minv s *ᵥ volterraOp A r s) s := fun s ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    have hd_sum : HasDerivAt (fun u : ℝ ↦ ∑ j : Fin n, Minv u i j * R u j)
        (∑ j : Fin n, ((-(Minv s * A s)) i j * R s j + Minv s i j * r s j)) s :=
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp
          (hasDerivAt_matrix_inv_of_ode hMinv hinv hode s) i) j).mul
          (hasDerivAt_pi.mp (hR_hd s) j)
    refine hd_sum.congr_deriv ?_
    have heq : (Minv s *ᵥ (r s - A s *ᵥ R s)) i =
        (Minv s *ᵥ r s) i - ((Minv s * A s) *ᵥ R s) i := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Pi.sub_apply]
    dsimp [volterraOp, R] at heq ⊢
    rw [heq]
    simp only [Finset.sum_add_distrib, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
    ring
  have hint_cont : Continuous fun s ↦ Minv s *ᵥ volterraOp A r s := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct, volterraOp, Pi.sub_apply]
    refine continuous_finset_sum' _ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hMinv)).mul ?_
    refine ((continuous_apply j).comp hr).sub ?_
    exact continuous_finset_sum' _ fun k _ ↦
      ((continuous_apply k).comp ((continuous_apply j).comp hA)).mul
        ((continuous_apply k).comp hR_cont)
  have hint_eq : ∫ s in (0 : ℝ)..t, Minv s *ᵥ volterraOp A r s = Minv t *ᵥ R t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprod_hd s)
      (hint_cont.intervalIntegrable 0 t), hR0, Matrix.mulVec_zero, sub_zero]
  dsimp [volterraInvOp]
  rw [hint_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc, (hinv t).1, Matrix.mul_one]
  dsimp [volterraOp, R]; abel

/-- Deterministic Fubini adjoint identity on `[0, T]` (`tex:983-986`). -/
theorem volterraInvOp_det_duality {n : ℕ} (T : ℝ≥0) {A Mhat Minv : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {r l : ℝ → Fin n → ℝ} (hAsymm : ∀ s, (A s).IsSymm)
    (hA : Continuous A) (hMhat : Continuous Mhat) (hMinv : Continuous Minv)
    (hr : Continuous r) (hl : Continuous l) :
    ∫ s in (0 : ℝ)..(T : ℝ), r s ⬝ᵥ volterraInvOp A Mhat Minv l s =
      ∫ s in (0 : ℝ)..(T : ℝ),
        (r s + (Minv s)ᵀ *ᵥ ∫ τ in s..(T : ℝ), (Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ)) ⬝ᵥ l s := by
  let μT := volume.restrict (Ioc (0 : ℝ) T)
  have hc1 : Continuous fun s : ℝ ↦ r s ⬝ᵥ l s := by
    simp only [dotProduct]
    exact continuous_finset_sum' _ fun i _ ↦
      ((continuous_apply i).comp hr).mul ((continuous_apply i).comp hl)
  have hml_c : Continuous fun u : ℝ ↦ Minv u *ᵥ l u := continuous_pi fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finset_sum' _ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hMinv)).mul
        ((continuous_apply j).comp hl)
  have hc2 : Continuous fun s : ℝ ↦
      r s ⬝ᵥ ((A s * Mhat s) *ᵥ ∫ u in (0 : ℝ)..s, Minv u *ᵥ l u) := by
    have hg_c : Continuous fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, Minv u *ᵥ l u :=
      continuous_iff_continuousAt.mpr fun s ↦
        (intervalIntegral.integral_hasDerivAt_right (hml_c.intervalIntegrable 0 s)
          (hml_c.stronglyMeasurableAtFilter _ _) hml_c.continuousAt).continuousAt
    simp only [dotProduct, Matrix.mulVec]
    exact continuous_finset_sum' _ fun i _ ↦ ((continuous_apply i).comp hr).mul <|
      continuous_finset_sum' _ fun j _ ↦
        ((continuous_apply j).comp ((continuous_apply i).comp (hA.mul hMhat))).mul
          ((continuous_apply j).comp hg_c)
  have hma_c : Continuous fun τ : ℝ ↦ (Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ) := continuous_pi fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact continuous_finset_sum' _ fun j _ ↦
      ((continuous_apply i).comp ((continuous_apply j).comp hMhat)).mul <|
        continuous_finset_sum' _ fun k _ ↦
          ((continuous_apply k).comp ((continuous_apply j).comp hA)).mul
            ((continuous_apply k).comp hr)
  have hc3 : Continuous fun s : ℝ ↦
      ((Minv s)ᵀ *ᵥ ∫ τ in s..(T : ℝ), (Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ)) ⬝ᵥ l s := by
    have hback_c : Continuous fun s : ℝ ↦ ∫ τ in s..(T : ℝ), (Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ) := by
      have heq : (fun s : ℝ ↦ ∫ τ in s..(T : ℝ), (Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ)) =
          fun s ↦ (∫ τ in (0 : ℝ)..(T : ℝ), (Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ)) -
            ∫ τ in (0 : ℝ)..s, (Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ) := funext fun s ↦ by
        ext i
        have hadj := congr_fun (intervalIntegral.integral_add_adjacent_intervals
          (hma_c.intervalIntegrable (μ := volume) 0 s)
          (hma_c.intervalIntegrable (μ := volume) s T)) i
        simp only [Pi.add_apply, Pi.sub_apply] at hadj ⊢
        linarith
      rw [heq]
      exact continuous_const.sub (continuous_iff_continuousAt.mpr fun s ↦
        (intervalIntegral.integral_hasDerivAt_right (hma_c.intervalIntegrable 0 s)
          (hma_c.stronglyMeasurableAtFilter _ _) hma_c.continuousAt).continuousAt)
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    exact continuous_finset_sum' _ fun i _ ↦
      (continuous_finset_sum' _ fun j _ ↦
        ((continuous_apply i).comp ((continuous_apply j).comp hMinv)).mul
          ((continuous_apply j).comp hback_c)).mul ((continuous_apply i).comp hl)
  have hsplit_L : (fun s : ℝ ↦ r s ⬝ᵥ volterraInvOp A Mhat Minv l s) =
      fun s ↦ (r s ⬝ᵥ l s) + r s ⬝ᵥ ((A s * Mhat s) *ᵥ ∫ u in (0 : ℝ)..s, Minv u *ᵥ l u) := by
    ext s; simp [volterraInvOp, dotProduct_add]
  have hsplit_R : (fun s : ℝ ↦
      (r s + (Minv s)ᵀ *ᵥ ∫ τ in s..(T : ℝ), (Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ)) ⬝ᵥ l s) =
      fun s ↦ (r s ⬝ᵥ l s) +
        (((Minv s)ᵀ *ᵥ ∫ τ in s..(T : ℝ), (Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ)) ⬝ᵥ l s) := by
    ext s; simp [add_dotProduct]
  rw [hsplit_L, hsplit_R, intervalIntegral.integral_add (hc1.intervalIntegrable 0 T)
    (hc2.intervalIntegrable 0 T), intervalIntegral.integral_add (hc1.intervalIntegrable 0 T)
    (hc3.intervalIntegrable 0 T)]
  congr 1
  rw [intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_of_le T.coe_nonneg]
  let K_fn : ℝ → ℝ → ℝ := fun τ s ↦
    if s ≤ τ then (((Minv s)ᵀ *ᵥ ((Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ))) ⬝ᵥ l s) else 0
  have hK_c : Continuous fun p : ℝ × ℝ ↦
      (((Minv p.2)ᵀ *ᵥ ((Mhat p.1)ᵀ *ᵥ (A p.1 *ᵥ r p.1))) ⬝ᵥ l p.2) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    exact continuous_finset_sum' _ fun i _ ↦
      (continuous_finset_sum' _ fun j _ ↦
        ((continuous_apply i).comp ((continuous_apply j).comp (hMinv.comp continuous_snd))).mul
          ((continuous_apply j).comp (hma_c.comp continuous_fst))).mul
        ((continuous_apply i).comp (hl.comp continuous_snd))
  have hK_int : Integrable (Function.uncurry K_fn) (μT.prod μT) := by
    obtain ⟨B₀, hB₀⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := T))).exists_bound_of_continuousOn hK_c.continuousOn
    have : IsFiniteMeasure μT :=
      isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hbase : Integrable
        (fun p : ℝ × ℝ ↦ (((Minv p.2)ᵀ *ᵥ ((Mhat p.1)ᵀ *ᵥ (A p.1 *ᵥ r p.1))) ⬝ᵥ l p.2))
        (μT.prod μT) :=
      (integrable_const B₀).mono' hK_c.aestronglyMeasurable <| by
        dsimp [μT]
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        exact hB₀ p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
    have heq_ind : Function.uncurry K_fn = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator
        (fun p ↦ (((Minv p.2)ᵀ *ᵥ ((Mhat p.1)ᵀ *ᵥ (A p.1 *ᵥ r p.1))) ⬝ᵥ l p.2)) := by
      ext ⟨τ, s⟩; by_cases h : s ≤ τ <;> simp [K_fn, Set.indicator, h]
    rw [heq_ind]
    exact hbase.indicator (isClosed_le continuous_snd continuous_fst).measurableSet
  have h1 : (∫ τ in Ioc (0 : ℝ) T,
      r τ ⬝ᵥ ((A τ * Mhat τ) *ᵥ ∫ s in (0 : ℝ)..τ, Minv s *ᵥ l s)) =
      ∫ τ, (∫ s, K_fn τ s ∂μT) ∂μT := by
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    rw [intervalIntegral.integral_of_le hτ.1.le]
    have hint_ml : ∀ j : Fin n, IntegrableOn (fun s : ℝ ↦ (Minv s *ᵥ l s) j) (Ioc 0 τ) volume :=
      fun j ↦ ((continuous_apply j).comp hml_c).integrableOn_Ioc
    have heval_ml : ∀ j : Fin n,
        (∫ s in Ioc (0 : ℝ) τ, Minv s *ᵥ l s) j = ∫ s in Ioc (0 : ℝ) τ, (Minv s *ᵥ l s) j :=
      fun j ↦ (ContinuousLinearMap.integral_comp_comm
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)
        (integrable_pi_iff.mpr hint_ml)).symm
    have hpull_L : r τ ⬝ᵥ ((A τ * Mhat τ) *ᵥ ∫ s in Ioc (0 : ℝ) τ, Minv s *ᵥ l s) =
        ∫ s in Ioc (0 : ℝ) τ, r τ ⬝ᵥ ((A τ * Mhat τ) *ᵥ (Minv s *ᵥ l s)) := by
      let u_τ : Fin n → ℝ := r τ ᵥ* (A τ * Mhat τ)
      calc r τ ⬝ᵥ ((A τ * Mhat τ) *ᵥ ∫ s in Ioc (0 : ℝ) τ, Minv s *ᵥ l s)
          = u_τ ⬝ᵥ ∫ s in Ioc (0 : ℝ) τ, Minv s *ᵥ l s := Matrix.dotProduct_mulVec _ _ _
        _ = ∑ j : Fin n, u_τ j * ∫ s in Ioc (0 : ℝ) τ, (Minv s *ᵥ l s) j := by
            rw [dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ by rw [heval_ml j]
        _ = ∑ j : Fin n, ∫ s in Ioc (0 : ℝ) τ, u_τ j * (Minv s *ᵥ l s) j :=
            Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
        _ = ∫ s in Ioc (0 : ℝ) τ, ∑ j : Fin n, u_τ j * (Minv s *ᵥ l s) j :=
            (integral_finset_sum' Finset.univ fun j _ ↦ (hint_ml j).const_mul (u_τ j)).symm
        _ = ∫ s in Ioc (0 : ℝ) τ, r τ ⬝ᵥ ((A τ * Mhat τ) *ᵥ (Minv s *ᵥ l s)) :=
            setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
              change u_τ ⬝ᵥ (Minv s *ᵥ l s) = _
              exact (Matrix.dotProduct_mulVec _ _ _).symm
    have hind_eq : K_fn τ = (Iic τ).indicator
        (fun s ↦ (((Minv s)ᵀ *ᵥ ((Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ))) ⬝ᵥ l s)) := by
      ext s; by_cases hs : s ≤ τ <;> simp [K_fn, Set.indicator, hs]
    rw [hpull_L, hind_eq, integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic,
      show Iic τ ∩ Ioc (0 : ℝ) T = Ioc 0 τ from by
        ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hτ.2⟩⟩]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose,
      (hAsymm τ).eq]
  have h2 : ∫ s, (∫ τ, K_fn τ s ∂μT) ∂μT =
      ∫ s in Ioc (0 : ℝ) T,
        (((Minv s)ᵀ *ᵥ ∫ τ in s..(T : ℝ), (Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ)) ⬝ᵥ l s) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le hs.2]
    have hind_eq : (fun τ ↦ K_fn τ s) = (Ici s).indicator
        (fun τ ↦ (((Minv s)ᵀ *ᵥ ((Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ))) ⬝ᵥ l s)) := by
      ext τ; by_cases hτ : s ≤ τ <;> simp [K_fn, Set.indicator, hτ]
    rw [hind_eq, integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici,
      show Ici s ∩ Ioc (0 : ℝ) T = Icc s T from by
        ext τ; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hs.1.trans_le h.1, h.2⟩⟩,
      integral_Icc_eq_integral_Ioc]
    have hint_ma : ∀ j : Fin n,
        IntegrableOn (fun τ : ℝ ↦ ((Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ)) j) (Ioc s T) volume :=
      fun j ↦ ((continuous_apply j).comp hma_c).integrableOn_Ioc
    have heval_ma : ∀ j : Fin n,
        (∫ τ in Ioc s (T : ℝ), (Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ)) j =
          ∫ τ in Ioc s (T : ℝ), ((Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ)) j :=
      fun j ↦ (ContinuousLinearMap.integral_comp_comm
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)
        (integrable_pi_iff.mpr hint_ma)).symm
    have htr_dot : ∀ v : Fin n → ℝ, (((Minv s)ᵀ *ᵥ v) ⬝ᵥ l s) = v ⬝ᵥ (Minv s *ᵥ l s) :=
      fun v ↦ by rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    let u_s : Fin n → ℝ := Minv s *ᵥ l s
    calc (∫ τ in Ioc s (T : ℝ), (((Minv s)ᵀ *ᵥ ((Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ))) ⬝ᵥ l s))
        = ∫ τ in Ioc s (T : ℝ), ∑ j : Fin n, ((Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ)) j * u_s j :=
          setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ htr_dot _
      _ = ∑ j : Fin n, ∫ τ in Ioc s (T : ℝ), ((Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ)) j * u_s j :=
          integral_finset_sum' Finset.univ fun j _ ↦ (hint_ma j).mul_const (u_s j)
      _ = ∑ j : Fin n, (∫ τ in Ioc s (T : ℝ), (Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ)) j * u_s j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, heval_ma j]
      _ = (((Minv s)ᵀ *ᵥ ∫ τ in Ioc s (T : ℝ), (Mhat τ)ᵀ *ᵥ (A τ *ᵥ r τ)) ⬝ᵥ l s) :=
          (htr_dot _).symm
  rw [h1, integral_integral_swap hK_int, h2]

/-- **Lemma 4.5a (`\label{lem:opera}`, `tex:965-990`)**:
conditional-expectation adjoint identity for `((\mathcal{A}^*)^{-1} r)(s)` in `L²(Ω × [0, T]; ℝⁿ)`
against adapted processes `l`. -/
theorem volterraInvOp_condExp_duality {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {T : ℝ≥0}
    {A Mhat Minv : Ω → ℝ → Matrix (Fin n) (Fin n) ℝ} {r l : Ω → ℝ → Fin n → ℝ}
    (hAsymm : ∀ ω s, (A ω s).IsSymm)
    (hcont : ∀ ω, Continuous (A ω) ∧ Continuous (Mhat ω) ∧ Continuous (Minv ω) ∧
      Continuous (r ω) ∧ Continuous (l ω))
    (hl_adap : ∀ s : ℝ≥0, s ≤ T → ∀ i : Fin n, AEStronglyMeasurable[ℱ s] (fun ω ↦ l ω s i) P)
    (hraw_int : Integrable (Function.uncurry fun ω s ↦
      (r ω s + (Minv ω s)ᵀ *ᵥ ∫ τ in s..(T : ℝ), (Mhat ω τ)ᵀ *ᵥ (A ω τ *ᵥ r ω τ)) ⬝ᵥ l ω s)
      (P.prod (volume.restrict (Ioc (0 : ℝ) T))))
    (hce_int : Integrable (Function.uncurry fun ω s ↦
      (r ω s + fun i ↦ P[fun ω' ↦ ((Minv ω' s)ᵀ *ᵥ
        ∫ τ in s..(T : ℝ), (Mhat ω' τ)ᵀ *ᵥ (A ω' τ *ᵥ r ω' τ)) i | ℱ s.toNNReal] ω) ⬝ᵥ l ω s)
      (P.prod (volume.restrict (Ioc (0 : ℝ) T))))
    (hslice_int : ∀ s ∈ Ioc (0 : ℝ) T, (∀ i : Fin n, Integrable (fun ω ↦ r ω s i * l ω s i) P) ∧
      ∀ i : Fin n,
        Integrable (fun ω ↦ ((Minv ω s)ᵀ *ᵥ
          ∫ τ in s..(T : ℝ), (Mhat ω τ)ᵀ *ᵥ (A ω τ *ᵥ r ω τ)) i) P ∧
        Integrable (fun ω ↦ ((Minv ω s)ᵀ *ᵥ
          ∫ τ in s..(T : ℝ), (Mhat ω τ)ᵀ *ᵥ (A ω τ *ᵥ r ω τ)) i * l ω s i) P ∧
        Integrable (fun ω ↦ P[fun ω' ↦ ((Minv ω' s)ᵀ *ᵥ
          ∫ τ in s..(T : ℝ), (Mhat ω' τ)ᵀ *ᵥ (A ω' τ *ᵥ r ω' τ)) i | ℱ s.toNNReal] ω *
          l ω s i) P) :
    ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ), r ω s ⬝ᵥ volterraInvOp (A ω) (Mhat ω) (Minv ω) (l ω) s) ∂P =
      ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ),
        (r ω s + fun i ↦ P[fun ω' ↦ ((Minv ω' s)ᵀ *ᵥ
          ∫ τ in s..(T : ℝ), (Mhat ω' τ)ᵀ *ᵥ (A ω' τ *ᵥ r ω' τ)) i | ℱ s.toNNReal] ω) ⬝ᵥ
          l ω s) ∂P := by
  have hdet_ω : ∀ ω : Ω,
      ∫ s in (0 : ℝ)..(T : ℝ), r ω s ⬝ᵥ volterraInvOp (A ω) (Mhat ω) (Minv ω) (l ω) s =
        ∫ s in (0 : ℝ)..(T : ℝ),
          (r ω s + (Minv ω s)ᵀ *ᵥ ∫ τ in s..(T : ℝ),
            (Mhat ω τ)ᵀ *ᵥ (A ω τ *ᵥ r ω τ)) ⬝ᵥ l ω s :=
    fun ω ↦ volterraInvOp_det_duality T (hAsymm ω) (hcont ω).1 (hcont ω).2.1 (hcont ω).2.2.1
      (hcont ω).2.2.2.1 (hcont ω).2.2.2.2
  simp_rw [hdet_ω, intervalIntegral.integral_of_le T.coe_nonneg]
  rw [integral_integral_swap hraw_int, integral_integral_swap hce_int]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  obtain ⟨hrl_s, hZ_s⟩ := hslice_int s hs
  let Z : Fin n → Ω → ℝ := fun i ω ↦
    ((Minv ω s)ᵀ *ᵥ ∫ τ in s..(T : ℝ), (Mhat ω τ)ᵀ *ᵥ (A ω τ *ᵥ r ω τ)) i
  have hs_le : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
  have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
  simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [integral_add (integrable_finset_sum' _ fun i _ ↦ hrl_s i)
    (integrable_finset_sum' _ fun i _ ↦ (hZ_s i).2.1),
    integral_add (integrable_finset_sum' _ fun i _ ↦ hrl_s i)
    (integrable_finset_sum' _ fun i _ ↦ (hZ_s i).2.2)]
  congr 1
  rw [integral_finset_sum' _ fun i _ ↦ (hZ_s i).2.1,
    integral_finset_sum' _ fun i _ ↦ (hZ_s i).2.2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadap_i : AEStronglyMeasurable[ℱ s.toNNReal] (fun ω ↦ l ω s i) P := by
    simpa only [hs_coe] using hl_adap s.toNNReal hs_le i
  have hpull := condExp_mul_of_aestronglyMeasurable_right (m := ℱ s.toNNReal)
    hadap_i (hZ_s i).2.1 (hZ_s i).1
  rw [← integral_condExp (ℱ.le s.toNNReal) (f := fun ω ↦ Z i ω * l ω s i)]
  exact integral_congr_ae hpull

private lemma abs_integral_deriv_drift_mul_cos_le {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (γ : ℝ) {N_grad : ℝ} (_hN : 0 ≤ N_grad) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hv_grad : ∫ x in (0 : ℝ)..1, (deriv v x) ^ 2 ≤ N_grad ^ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    |∫ x in (0 : ℝ)..1, deriv (drift ε δ γ) (v x) * Real.cos ((k : ℝ) * π * x)| ≤
      (jHat * Real.exp (-1) * (ε⁻¹ - ε) / δ * N_grad / π) / (k : ℝ) := by
  have hv'_cont : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hL1_le : ∫ x in (0 : ℝ)..1, |deriv v x| ≤ N_grad := by
    let I : ℝ := ∫ x in (0 : ℝ)..1, |deriv v x|
    have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (|deriv v x| - I) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hexp : ∫ x in (0 : ℝ)..1, (|deriv v x| - I) ^ 2 =
        (∫ x in (0 : ℝ)..1, (deriv v x) ^ 2) - I ^ 2 := by
      have hfn : (fun x ↦ (|deriv v x| - I) ^ 2) =
          fun x ↦ ((deriv v x) ^ 2 - (2 * I) * |deriv v x|) + I ^ 2 := by
        ext x; rw [← sq_abs (deriv v x)]; ring
      have hi1 : IntervalIntegrable (fun x ↦ (deriv v x) ^ 2) volume 0 1 :=
        (hv'_cont.pow 2).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun x ↦ (2 * I) * |deriv v x|) volume 0 1 :=
        (continuous_const.mul hv'_cont.abs).intervalIntegrable 0 1
      rw [hfn, intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp [I]; ring
    nlinarith
  let ω_k : ℝ := (k : ℝ) * π
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hω_pos : 0 < ω_k := mul_pos hk_pos pi_pos
  let F : ℝ → ℝ := fun x ↦ deriv (drift ε δ γ) (v x) * (Real.sin (ω_k * x) / ω_k)
  let f1 : ℝ → ℝ := fun x ↦
    deriv (deriv (uPotential ε δ)) (v x) * deriv v x * (Real.sin (ω_k * x) / ω_k)
  let f2 : ℝ → ℝ := fun x ↦ deriv (drift ε δ γ) (v x) * Real.cos (ω_k * x)
  have hF_hd : ∀ x : ℝ, HasDerivAt F (f1 x + f2 x) x := fun x ↦ by
    have hdb : HasDerivAt (deriv (drift ε δ γ)) (deriv (deriv (uPotential ε δ)) (v x)) (v x) := by
      rw [show deriv (drift ε δ γ) = fun z ↦ deriv (uPotential ε δ) z + (1 - γ) from
        funext fun z ↦ deriv_drift_eq hε.ne' hδ z]
      have hd := (hasDerivAt_deriv_uPotential hε.ne' hδ (v x)).add_const (1 - γ)
      rwa [← (hasDerivAt_deriv_uPotential hε.ne' hδ (v x)).deriv] at hd
    have hdv : HasDerivAt v (deriv v x) x := (hv.differentiable one_ne_zero x).hasDerivAt
    have hds : HasDerivAt (fun y : ℝ ↦ Real.sin (ω_k * y) / ω_k) (Real.cos (ω_k * x)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ ω_k * y) ω_k x := by
        simpa using (hasDerivAt_id x).const_mul ω_k
      simpa [mul_div_cancel_right₀ _ hω_pos.ne'] using hlin.sin.div_const ω_k
    exact ((hdb.comp x hdv).mul hds).congr_deriv rfl
  have hf1_cont : Continuous f1 := by
    have hdd_cont : Continuous (deriv (deriv (uPotential ε δ))) :=
      (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp
        (contDiff_uPotential (n := (⊤ : ℕ∞)) hε.ne' hδ)).2).2.continuous
    exact ((hdd_cont.comp hv.continuous).mul hv'_cont).mul (by unfold ω_k; fun_prop)
  have hf2_cont : Continuous f2 :=
    (((contDiff_drift (n := 1) hε.ne' hδ).continuous_deriv le_rfl).comp hv.continuous).mul
      (by unfold ω_k; fun_prop)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_hd x)
    ((hf1_cont.add hf2_cont).intervalIntegrable 0 1)
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 0 := by
    dsimp [F, ω_k]; rw [mul_one, Real.sin_nat_mul_pi k, zero_div, mul_zero]
  rw [hF0, hF1, sub_zero, intervalIntegral.integral_add (hf1_cont.intervalIntegrable 0 1)
    (hf2_cont.intervalIntegrable 0 1)] at hftc
  have heq : ∫ x in (0 : ℝ)..1, deriv (drift ε δ γ) (v x) * Real.cos ((k : ℝ) * π * x) =
      -(∫ x in (0 : ℝ)..1, f1 x) := by
    dsimp [f2, ω_k] at hftc; linarith
  let Cb2 : ℝ := jHat * Real.exp (-1) * (ε⁻¹ - ε) / δ
  have hCb2_nn : 0 ≤ Cb2 := by
    have hcoeff : 0 ≤ ε⁻¹ - ε := sub_nonneg.mpr (hε1.trans ((one_le_inv₀ hε).mpr hε1))
    have hj : 0 < jHat := jHat_pos
    dsimp [Cb2]; positivity
  rw [heq, abs_neg]
  calc |∫ x in (0 : ℝ)..1, f1 x|
      ≤ ∫ x in (0 : ℝ)..1, |f1 x| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ x in (0 : ℝ)..1, (Cb2 / ω_k) * |deriv v x| :=
        intervalIntegral.integral_mono_on zero_le_one
          (hf1_cont.abs.intervalIntegrable 0 1)
          ((continuous_const.mul hv'_cont.abs).intervalIntegrable 0 1) fun x _ ↦ by
            dsimp [f1]
            rw [abs_mul, abs_mul, abs_div, abs_of_pos hω_pos]
            have h1 := abs_deriv_deriv_uPotential_le hε hε1 hδ (v x)
            have h2 : |Real.sin (ω_k * x)| / ω_k ≤ 1 / ω_k :=
              div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hω_pos.le
            calc |deriv (deriv (uPotential ε δ)) (v x)| * |deriv v x| *
                  (|Real.sin (ω_k * x)| / ω_k)
                ≤ Cb2 * |deriv v x| * (1 / ω_k) := by gcongr
              _ = (Cb2 / ω_k) * |deriv v x| := by ring
    _ = (Cb2 / ω_k) * ∫ x in (0 : ℝ)..1, |deriv v x| := intervalIntegral.integral_const_mul _ _
    _ ≤ (Cb2 / ω_k) * N_grad := mul_le_mul_of_nonneg_left hL1_le (div_nonneg hCb2_nn hω_pos.le)
    _ = (Cb2 * N_grad / π) / (k : ℝ) := by dsimp [ω_k]; field_simp [pi_pos.ne', hk_pos.ne']

/-- **Lemma 4.5b (`\label{lem:opera}`, `tex:974-1072`)**:
for any `0 < ε ≤ 1`, `0 < δ`, `1 < γ`, `0 ≤ K`, `M ≠ 0`, `n : ℕ`, and gradient threshold
`0 ≤ N_grad`, there exist strictly increasing mode indices `l : Fin n → ℕ` (`StrictMono l`) such
that `galerkinDriftMatrix` satisfies `A(s) ≤ ((1 - γ - ε)/2 + 2K) I_d` whenever
`‖∂_x v‖_{L²} ≤ N_grad`, and the backward propagator `J(s) = \hat{M}(τ) \hat{M}^{-1}(s)` obeys
`‖J*(s) y‖² ≤ exp((1 - γ - ε + 4K)(τ - s)) ‖y‖²` for all `s ≤ τ` and `y ∈ ℝⁿ`. -/
theorem exists_modes_backward_propagator_norm_sq_le {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) {γ K M : ℝ} (hγ : 1 < γ) (hK : 0 ≤ K) (_hM : M ≠ 0) (n : ℕ)
    {N_grad : ℝ} (hN : 0 ≤ N_grad) :
    ∃ l : Fin n → ℕ, StrictMono l ∧
      (∀ {v : ℝ → ℝ}, ContDiff ℝ 1 v → ∫ x in (0 : ℝ)..1, (deriv v x) ^ 2 ≤ N_grad ^ 2 →
        ∀ y : Fin n → ℝ,
          y ⬝ᵥ (galerkinDriftMatrix ε δ γ K M l v *ᵥ y) ≤
            ((1 - γ - ε) / 2 + 2 * K) * (y ⬝ᵥ y)) ∧
      ∀ (τ : ℝ) {v_path : ℝ → ℝ → ℝ} {Mhat Minv : ℝ → Matrix (Fin n) (Fin n) ℝ},
        Continuous (fun s ↦ galerkinDriftMatrix ε δ γ K M l (v_path s)) →
        Continuous Mhat → Continuous Minv →
        (∀ s, Mhat s * Minv s = 1 ∧ Minv s * Mhat s = 1) →
        (∀ s, HasDerivAt Mhat (galerkinDriftMatrix ε δ γ K M l (v_path s) * Mhat s) s) →
        (∀ s ≤ τ, ContDiff ℝ 1 (v_path s) ∧
          ∫ x in (0 : ℝ)..1, (deriv (v_path s) x) ^ 2 ≤ N_grad ^ 2) →
        ∀ s ≤ τ, ∀ y : Fin n → ℝ,
          (((Mhat τ * Minv s)ᵀ *ᵥ y) ⬝ᵥ ((Mhat τ * Minv s)ᵀ *ᵥ y)) ≤
            Real.exp ((1 - γ - ε + 4 * K) * (τ - s)) * (y ⬝ᵥ y) := by
  let η : ℝ := γ + ε - 1
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let C_cos : ℝ := jHat * Real.exp (-1) * (ε⁻¹ - ε) / δ * N_grad / π
  have hC_cos_nn : 0 ≤ C_cos := by
    have hcoeff : 0 ≤ ε⁻¹ - ε := sub_nonneg.mpr (hε1.trans ((one_le_inv₀ hε).mpr hε1))
    have hj : 0 < jHat := jHat_pos
    dsimp [C_cos]; positivity
  let S : ℕ := Nat.ceil (8 * ((n : ℝ) + 1) * C_cos / η) + 1
  have hS_pos : 1 ≤ S := Nat.le_add_left 1 _
  have hS_small : C_cos / (S : ℝ) ≤ η / (8 * ((n : ℝ) + 1)) := by
    have hS_ge : 8 * ((n : ℝ) + 1) * C_cos / η ≤ (S : ℝ) := by
      dsimp [S]; push_cast
      exact (Nat.le_ceil _).trans (by linarith)
    have h8 : (0 : ℝ) < 8 * ((n : ℝ) + 1) := by positivity
    have hS_posR : (0 : ℝ) < S := by exact_mod_cast hS_pos
    rw [div_le_div_iff₀ hS_posR h8]
    have hm := (div_le_iff₀ hη_pos).mp hS_ge
    nlinarith
  let l : Fin n → ℕ := fun i ↦ S * (i.1 + 1)
  have hl_mono : StrictMono l := fun i j hij ↦
    Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hij) hS_pos
  have hquad : ∀ {v : ℝ → ℝ}, ContDiff ℝ 1 v →
      ∫ x in (0 : ℝ)..1, (deriv v x) ^ 2 ≤ N_grad ^ 2 →
      ∀ y : Fin n → ℝ,
        y ⬝ᵥ (galerkinDriftMatrix ε δ γ K M l v *ᵥ y) ≤
          ((1 - γ - ε) / 2 + 2 * K) * (y ⬝ᵥ y) := by
    intro v hv hv_grad y
    let A := galerkinDriftMatrix ε δ γ K M l v
    have hcos_S : ∀ {k : ℕ}, S ≤ k →
        |∫ x in (0 : ℝ)..1, deriv (drift ε δ γ) (v x) * Real.cos ((k : ℝ) * π * x)| ≤
          η / (8 * ((n : ℝ) + 1)) := fun {k} hkS ↦ by
      have hk1 : 1 ≤ k := hS_pos.trans hkS
      refine (abs_integral_deriv_drift_mul_cos_le hε hε1 hδ γ hN hv hv_grad hk1).trans ?_
      refine (div_le_div_of_nonneg_left hC_cos_nn (by exact_mod_cast hS_pos)
        (by exact_mod_cast hkS)).trans hS_small
    have hdiag : ∀ i : Fin n, A i i ≤ -η + η / (8 * ((n : ℝ) + 1)) + 2 * K := fun i ↦ by
      dsimp [A, galerkinDriftMatrix]
      simp only [↓reduceIte]
      have hfn : (fun x : ℝ ↦ deriv (drift ε δ γ) (v x) *
          Real.sin (((l i : ℝ) + 1) * π * x) * Real.sin (((l i : ℝ) + 1) * π * x)) =
          fun x ↦ (1 / 2) * deriv (drift ε δ γ) (v x) -
            (1 / 2) * (deriv (drift ε δ γ) (v x) *
              Real.cos (((2 * (l i + 1) : ℕ) : ℝ) * π * x)) := by
        ext x
        have hc2 := Real.cos_two_mul (((l i : ℝ) + 1) * π * x)
        rw [Real.cos_sq'] at hc2
        have harg : (((2 * (l i + 1) : ℕ) : ℝ) * π * x) = 2 * (((l i : ℝ) + 1) * π * x) := by
          push_cast; ring
        rw [harg, hc2]; ring
      have hc_b : Continuous fun x : ℝ ↦ deriv (drift ε δ γ) (v x) :=
        ((contDiff_drift (n := 1) hε.ne' hδ).continuous_deriv le_rfl).comp hv.continuous
      have hi_d1 : IntervalIntegrable (fun x ↦ (1 / 2) * deriv (drift ε δ γ) (v x)) volume 0 1 :=
        (continuous_const.mul hc_b).intervalIntegrable 0 1
      have hi_d2 : IntervalIntegrable (fun x ↦ (1 / 2) * (deriv (drift ε δ γ) (v x) *
          Real.cos (((2 * (l i + 1) : ℕ) : ℝ) * π * x))) volume 0 1 :=
        (continuous_const.mul (hc_b.mul (by fun_prop))).intervalIntegrable 0 1
      rw [hfn, intervalIntegral.integral_sub hi_d1 hi_d2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hb_le : ∫ x in (0 : ℝ)..1, deriv (drift ε δ γ) (v x) ≤ -η := by
        calc ∫ x in (0 : ℝ)..1, deriv (drift ε δ γ) (v x)
            ≤ ∫ _ in (0 : ℝ)..1, (1 - γ - ε) :=
              intervalIntegral.integral_mono_on zero_le_one (hc_b.intervalIntegrable 0 1)
                intervalIntegrable_const fun x _ ↦ (deriv_drift_mem_Icc hε hε1 hδ (v x)).2
          _ = -η := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; dsimp [η]; ring
      have hkS : S ≤ 2 * (l i + 1) := by dsimp [l]; nlinarith [hS_pos]
      have hcos_bd := (abs_le.mp (hcos_S hkS)).1
      have heig_nn : 0 ≤ dirichletEig (l i) * K / (4 * M ^ 2) :=
        div_nonneg (mul_nonneg (dirichletEig_nonneg _) hK) (by positivity)
      linarith
    have hoff : ∀ i j : Fin n, i ≠ j → |A i j| ≤ η / (4 * ((n : ℝ) + 1)) := fun i j hij ↦ by
      dsimp [A, galerkinDriftMatrix]
      simp only [hij, ↓reduceIte, sub_zero, add_zero]
      have hc_b : Continuous fun x : ℝ ↦ deriv (drift ε δ γ) (v x) :=
        ((contDiff_drift (n := 1) hε.ne' hδ).continuous_deriv le_rfl).comp hv.continuous
      let k_sum : ℕ := (l i + 1) + (l j + 1)
      have hk_sum_S : S ≤ k_sum := by dsimp [k_sum, l]; nlinarith [hS_pos]
      let k_diff : ℕ := if l i < l j then l j - l i else l i - l j
      have hk_diff_S : S ≤ k_diff := by
        dsimp [k_diff]
        rcases lt_or_gt_of_ne (hl_mono.injective.ne hij) with hlt | hlt
        · simp only [hlt, ↓reduceIte]
          have hji : i.1 + 1 ≤ j.1 := hl_mono.lt_iff_lt.mp hlt
          dsimp [l]; calc S = S * 1 := (mul_one S).symm
            _ ≤ S * (j.1 + 1 - (i.1 + 1)) := Nat.mul_le_mul_left S (by omega)
            _ = S * (j.1 + 1) - S * (i.1 + 1) := Nat.mul_sub_left_distrib S _ _
        · have hnot : ¬ l i < l j := not_lt.mpr hlt.le
          simp only [hnot, ↓reduceIte]
          have hij' : j.1 + 1 ≤ i.1 := hl_mono.lt_iff_lt.mp hlt
          dsimp [l]; calc S = S * 1 := (mul_one S).symm
            _ ≤ S * (i.1 + 1 - (j.1 + 1)) := Nat.mul_le_mul_left S (by omega)
            _ = S * (i.1 + 1) - S * (j.1 + 1) := Nat.mul_sub_left_distrib S _ _
      have hfn : (fun x : ℝ ↦ 2 * (deriv (drift ε δ γ) (v x) *
          Real.sin (((l j : ℝ) + 1) * π * x) * Real.sin (((l i : ℝ) + 1) * π * x))) =
          fun x ↦ deriv (drift ε δ γ) (v x) * Real.cos ((k_diff : ℝ) * π * x) -
            deriv (drift ε δ γ) (v x) * Real.cos ((k_sum : ℝ) * π * x) := by
        ext x
        have hprod : 2 * Real.sin (((l j : ℝ) + 1) * π * x) *
            Real.sin (((l i : ℝ) + 1) * π * x) =
            Real.cos ((((l j : ℝ) + 1) * π * x) - (((l i : ℝ) + 1) * π * x)) -
              Real.cos ((((l j : ℝ) + 1) * π * x) + (((l i : ℝ) + 1) * π * x)) := by
          rw [Real.cos_sub, Real.cos_add]; ring
        have hsum_cos : Real.cos ((((l j : ℝ) + 1) * π * x) + (((l i : ℝ) + 1) * π * x)) =
            Real.cos ((k_sum : ℝ) * π * x) := by
          congr 1; dsimp [k_sum]; push_cast; ring
        have hdiff_cos : Real.cos ((((l j : ℝ) + 1) * π * x) - (((l i : ℝ) + 1) * π * x)) =
            Real.cos ((k_diff : ℝ) * π * x) := by
          dsimp [k_diff]
          rcases lt_or_gt_of_ne (hl_mono.injective.ne hij) with hlt | hlt
          · simp only [hlt, ↓reduceIte]
            rw [Nat.cast_sub hlt.le]; congr 1; ring
          · have hnot : ¬ l i < l j := not_lt.mpr hlt.le
            simp only [hnot, ↓reduceIte]
            rw [Nat.cast_sub hlt.le, ← Real.cos_neg]; congr 1; ring
        calc 2 * (deriv (drift ε δ γ) (v x) * Real.sin (((l j : ℝ) + 1) * π * x) *
              Real.sin (((l i : ℝ) + 1) * π * x))
            = deriv (drift ε δ γ) (v x) * (2 * Real.sin (((l j : ℝ) + 1) * π * x) *
                Real.sin (((l i : ℝ) + 1) * π * x)) := by ring
          _ = _ := by rw [hprod, hdiff_cos, hsum_cos]; ring
      have hi_o1 : IntervalIntegrable
          (fun x ↦ deriv (drift ε δ γ) (v x) * Real.cos ((k_diff : ℝ) * π * x)) volume 0 1 :=
        (hc_b.mul (by fun_prop)).intervalIntegrable 0 1
      have hi_o2 : IntervalIntegrable
          (fun x ↦ deriv (drift ε δ γ) (v x) * Real.cos ((k_sum : ℝ) * π * x)) volume 0 1 :=
        (hc_b.mul (by fun_prop)).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_const_mul, hfn, intervalIntegral.integral_sub hi_o1 hi_o2]
      have hb1 := hcos_S hk_diff_S
      have hb2 := hcos_S hk_sum_S
      have htri := abs_sub_le (∫ x in (0 : ℝ)..1, deriv (drift ε δ γ) (v x) *
          Real.cos ((k_diff : ℝ) * π * x)) 0
        (∫ x in (0 : ℝ)..1, deriv (drift ε δ γ) (v x) * Real.cos ((k_sum : ℝ) * π * x))
      rw [sub_zero, zero_sub, abs_neg] at htri
      have hquarter : η / (8 * ((n : ℝ) + 1)) + η / (8 * ((n : ℝ) + 1)) =
          η / (4 * ((n : ℝ) + 1)) := by
        have h4 : (4 * ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
        have h8 : (8 * ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
        field_simp [h4, h8]; ring
      linarith
    let c_off : ℝ := η / (4 * ((n : ℝ) + 1))
    have hcoff_nn : 0 ≤ c_off := by dsimp [c_off]; positivity
    have hquad_split : y ⬝ᵥ (A *ᵥ y) ≤
        ∑ i : Fin n, ((-η + η / (8 * ((n : ℝ) + 1)) + 2 * K) * y i ^ 2 +
          ∑ j : Fin n, (c_off / 2) * (y i ^ 2 + y j ^ 2)) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      have hrow : ∑ j : Fin n, y i * (A i j * y j) ≤
          (-η + η / (8 * ((n : ℝ) + 1)) + 2 * K) * y i ^ 2 +
            ∑ j : Fin n, if j = i then 0 else (c_off / 2) * (y i ^ 2 + y j ^ 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hd_i : y i * (A i i * y i) ≤ (-η + η / (8 * ((n : ℝ) + 1)) + 2 * K) * y i ^ 2 := by
          calc y i * (A i i * y i) = A i i * y i ^ 2 := by ring
            _ ≤ (-η + η / (8 * ((n : ℝ) + 1)) + 2 * K) * y i ^ 2 :=
              mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)
        have ho_i : ∑ j ∈ Finset.univ.erase i, y i * (A i j * y j) ≤
            ∑ j : Fin n, if j = i then 0 else (c_off / 2) * (y i ^ 2 + y j ^ 2) := by
          rw [← Finset.add_sum_erase _ (fun j ↦ if j = i then (0 : ℝ) else
            (c_off / 2) * (y i ^ 2 + y j ^ 2)) (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hne : j ≠ i := Finset.ne_of_mem_erase hj
          simp only [hne, ↓reduceIte]
          have h1 : y i * (A i j * y j) ≤ |A i j| * (|y i| * |y j|) := by
            calc y i * (A i j * y j) ≤ |y i * (A i j * y j)| := le_abs_self _
              _ = |A i j| * (|y i| * |y j|) := by rw [abs_mul, abs_mul]; ring
          have h2 : |y i| * |y j| ≤ (1 / 2) * (y i ^ 2 + y j ^ 2) := by
            have := sq_nonneg (|y i| - |y j|)
            rw [← sq_abs (y i), ← sq_abs (y j)]; nlinarith
          calc y i * (A i j * y j)
              ≤ |A i j| * (|y i| * |y j|) := h1
            _ ≤ c_off * ((1 / 2) * (y i ^ 2 + y j ^ 2)) :=
                mul_le_mul (hoff i j hne.symm) h2 (by positivity) hcoff_nn
            _ = (c_off / 2) * (y i ^ 2 + y j ^ 2) := by ring
        linarith
      refine hrow.trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_))
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; positivity
      · simp [hji]
    have hsum_eval : ∑ i : Fin n, ((-η + η / (8 * ((n : ℝ) + 1)) + 2 * K) * y i ^ 2 +
          ∑ j : Fin n, (c_off / 2) * (y i ^ 2 + y j ^ 2)) =
        (-η + η / (8 * ((n : ℝ) + 1)) + 2 * K + (n : ℝ) * c_off) * (y ⬝ᵥ y) := by
      let S_y : ℝ := ∑ k : Fin n, y k ^ 2
      have hsq_eq : y ⬝ᵥ y = S_y := by
        rw [dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ (sq (y k)).symm
      have hinner : ∀ i : Fin n,
          ∑ j : Fin n, (c_off / 2) * (y i ^ 2 + y j ^ 2) =
            (c_off / 2) * (n : ℝ) * y i ^ 2 + (c_off / 2) * S_y := fun i ↦ by
        have h1 : ∀ j : Fin n, (c_off / 2) * (y i ^ 2 + y j ^ 2) =
            (c_off / 2) * y i ^ 2 + (c_off / 2) * y j ^ 2 := fun j ↦ by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        dsimp [S_y]; ring
      simp_rw [hinner]
      have h2 : ∀ i : Fin n, (-η + η / (8 * ((n : ℝ) + 1)) + 2 * K) * y i ^ 2 +
          ((c_off / 2) * (n : ℝ) * y i ^ 2 + (c_off / 2) * S_y) =
          (-η + η / (8 * ((n : ℝ) + 1)) + 2 * K + (c_off / 2) * (n : ℝ)) * y i ^ 2 +
            (c_off / 2) * S_y := fun i ↦ by ring
      simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hsq_eq]
      dsimp [S_y]; ring
    rw [hsum_eval] at hquad_split
    have hcoef_le : -η + η / (8 * ((n : ℝ) + 1)) + 2 * K + (n : ℝ) * c_off ≤
        (1 - γ - ε) / 2 + 2 * K := by
      dsimp [c_off, η]
      have h8 : (0 : ℝ) < 8 * ((n : ℝ) + 1) := by positivity
      have hfrac : (γ + ε - 1) / (8 * ((n : ℝ) + 1)) +
          (n : ℝ) * ((γ + ε - 1) / (4 * ((n : ℝ) + 1))) ≤ (γ + ε - 1) / 2 := by
        rw [show (n : ℝ) * ((γ + ε - 1) / (4 * ((n : ℝ) + 1))) =
            (2 * (n : ℝ)) * (γ + ε - 1) / (8 * ((n : ℝ) + 1)) by
          field_simp [show (4 * ((n : ℝ) + 1) : ℝ) ≠ 0 by positivity]; ring,
          ← add_div, div_le_div_iff₀ h8 two_pos]
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [hη_pos]
      linarith
    have hdot_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
    exact hquad_split.trans (mul_le_mul_of_nonneg_right hcoef_le hdot_nn)
  refine ⟨l, hl_mono, hquad, ?_⟩
  intro τ v_path Mhat Minv hA_cont _hMhat_cont hMinv_cont hinv hode hv_path s hsτ y
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun u ↦ galerkinDriftMatrix ε δ γ K M l (v_path u)
  let Jt : ℝ → Matrix (Fin n) (Fin n) ℝ := fun u ↦ (Mhat τ * Minv u)ᵀ
  let z : ℝ → Fin n → ℝ := fun u ↦ Jt u *ᵥ y
  let c : ℝ := 1 - γ - ε + 4 * K
  let g : ℝ → ℝ := fun u ↦ Real.exp (c * u) * (z u ⬝ᵥ z u)
  have hMinv_hd : ∀ u : ℝ, HasDerivAt Minv (-(Minv u * A u)) u := fun u ↦
    hasDerivAt_matrix_inv_of_ode hMinv_cont hinv hode u
  have hz_hd : ∀ u : ℝ, HasDerivAt z (-(A u *ᵥ z u)) u := fun u ↦ by
    let w₀ : Fin n → ℝ := (Mhat τ)ᵀ *ᵥ y
    have hJt_eq : ∀ w : ℝ, z w = (Minv w)ᵀ *ᵥ w₀ := fun w ↦ by
      dsimp [z, Jt, w₀]; rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    have hzi_eq : (fun w ↦ z w i) = fun w ↦ ∑ j : Fin n, Minv w j i * w₀ j := by
      ext w; rw [hJt_eq w]; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hzi_eq]
    have hd_sum : HasDerivAt (fun w : ℝ ↦ ∑ j : Fin n, Minv w j i * w₀ j)
        (∑ j : Fin n, (-(Minv u * A u)) j i * w₀ j) u :=
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hMinv_hd u) j) i).mul_const (w₀ j)
    refine hd_sum.congr_deriv ?_
    have htr : (-(Minv u * A u))ᵀ *ᵥ w₀ = -(A u *ᵥ ((Minv u)ᵀ *ᵥ w₀)) := by
      rw [Matrix.transpose_neg, Matrix.neg_mulVec, Matrix.transpose_mul,
        (isSymm_galerkinDriftMatrix ε δ γ K M l (v_path u)).eq, ← Matrix.mulVec_mulVec]
    rw [← hJt_eq u] at htr
    have hi := congr_fun htr i
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hi
  have hzz_hd : ∀ u : ℝ, HasDerivAt (fun w ↦ z w ⬝ᵥ z w) (-2 * (z u ⬝ᵥ (A u *ᵥ z u))) u :=
    fun u ↦ by
      simp only [dotProduct]
      have hd_sum : HasDerivAt (fun w : ℝ ↦ ∑ i : Fin n, z w i * z w i)
          (∑ i : Fin n, ((-(A u *ᵥ z u) i) * z u i + z u i * (-(A u *ᵥ z u) i))) u :=
        HasDerivAt.fun_sum fun i _ ↦
          (hasDerivAt_pi.mp (hz_hd u) i).mul (hasDerivAt_pi.mp (hz_hd u) i)
      refine hd_sum.congr_deriv ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  let dg : ℝ → ℝ := fun u ↦ Real.exp (c * u) * (c * (z u ⬝ᵥ z u) - 2 * (z u ⬝ᵥ (A u *ᵥ z u)))
  have hg_hd : ∀ u : ℝ, HasDerivAt g (dg u) u := fun u ↦ by
    have hexp_hd : HasDerivAt (fun w : ℝ ↦ Real.exp (c * w)) (c * Real.exp (c * u)) u := by
      have hlin : HasDerivAt (fun w : ℝ ↦ c * w) c u := by
        simpa using (hasDerivAt_id u).const_mul c
      simpa [mul_comm] using hlin.exp
    exact (hexp_hd.mul (hzz_hd u)).congr_deriv (by dsimp [dg]; ring)
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun u ↦ (hz_hd u).continuousAt
  have hdg_cont : Continuous dg := by
    refine (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (c * u)).mul ?_
    refine (continuous_const.mul ?_).sub (continuous_const.mul ?_)
    · simp only [dotProduct]
      exact continuous_finset_sum' _ fun i _ ↦
        ((continuous_apply i).comp hz_cont).mul ((continuous_apply i).comp hz_cont)
    · simp only [dotProduct, Matrix.mulVec]
      exact continuous_finset_sum' _ fun i _ ↦ ((continuous_apply i).comp hz_cont).mul <|
        continuous_finset_sum' _ fun j _ ↦
          ((continuous_apply j).comp ((continuous_apply i).comp hA_cont)).mul
            ((continuous_apply j).comp hz_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hg_hd u)
    (hdg_cont.intervalIntegrable s τ)
  have hint_nn : 0 ≤ ∫ u in s..τ, dg u := by
    refine intervalIntegral.integral_nonneg hsτ fun u hu ↦ ?_
    obtain ⟨hv_u, hgrad_u⟩ := hv_path u hu.2
    have hq_u := hquad hv_u hgrad_u (z u)
    have h2q : 2 * (z u ⬝ᵥ (A u *ᵥ z u)) ≤ c * (z u ⬝ᵥ z u) := by
      dsimp [c]; linarith
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h2q)
  have hg_le : g s ≤ g τ := by linarith
  have hgτ : g τ = Real.exp (c * τ) * (y ⬝ᵥ y) := by
    dsimp [g, z, Jt]
    rw [(hinv τ).1, Matrix.transpose_one, Matrix.one_mulVec]
  rw [hgτ] at hg_le
  have hmul := mul_le_mul_of_nonneg_left hg_le (Real.exp_pos (-c * s)).le
  have hexp_s : Real.exp (-c * s) * g s = z s ⬝ᵥ z s := by
    dsimp [g]; rw [← mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, one_mul]
  have hexp_τ : Real.exp (-c * s) * (Real.exp (c * τ) * (y ⬝ᵥ y)) =
      Real.exp (c * (τ - s)) * (y ⬝ᵥ y) := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rwa [hexp_s, hexp_τ] at hmul

end

end Papers.arxiv_2510_01950
