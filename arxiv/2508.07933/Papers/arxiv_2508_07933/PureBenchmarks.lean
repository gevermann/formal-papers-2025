module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaditya Rudra, Maria Anastasia Jivulescu,
   "Calculating the Projective Norm of higher-order tensors using a gradient descent algorithm",
   arXiv:2508.07933, https://arxiv.org/abs/2508.07933. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import Papers.arxiv_2508_07933.SchattenMatrix
public import Papers.arxiv_2508_07933.TensorNorms

import Mathlib.Analysis.RCLike.Lemmas

/-!
# Analytical Pure-State Benchmarks (Section 4.1)

This module proves the exact analytical projective and injective tensor norms for the pure-state
benchmarks in Section 4.1 (`main.tex:539-600`) of Aaditya Rudra and Maria Anastasia Jivulescu,
*"Calculating the Projective Norm of higher-order tensors using a gradient descent algorithm"*
(`arXiv:2508.07933`):

* 2-qubit Bell state `|φ⁺⟩ = (|00⟩ + |11⟩)/√2` (`fig:2-qubit-bell-state`), bridged to
  `Cslib.Quantum.bell`: `‖φ⁺‖_ε = 1/√2`, `‖φ⁺‖_π = √2`, `E_G(φ⁺) = 1/2`, entangled.
* 2-qubit separable state (`fig:2-qubit-separable-state`): `‖ψ‖_ε = ‖ψ‖_π = 1`.
* 3-qubit GHZ state `(|000⟩ + |111⟩)/√2` (`fig:3-qubit-GHZ-state`): `‖GHZ‖_ε = 1/√2`,
  `‖GHZ‖_π = √2`, entangled.
* 3-qubit state `|ψ⟩ = ½(|001⟩ + |010⟩ + |100⟩ - |111⟩)` (`main.tex:569`,
  `fig:3-qubit-B-state-real`, `fig:3-qubit-B-state-complex`):
  `‖ψ‖_π^ℝ = 2` whereas `‖ψ‖_π^ℂ = √2` (strict field separation `√2 < 2`).
* 3-qubit W state `|W⟩ = (|001⟩ + |010⟩ + |100⟩)/√3` (`main.tex:569`,
  `fig:3-qubit-W-state-real`, `fig:3-qubit-W-state-complex`):
  `‖W‖_π^ℝ = √3` whereas `‖W‖_π^ℂ = 3/2` and `‖W‖_ε^ℂ = 2/3` (strict field separation `3/2 < √3`).
-/

public section

open scoped TensorProduct InnerProductSpace
open Set

namespace Papers.arxiv_2508_07933

section DualityInequality

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
variable {κ : ι → Type*} [∀ i, Fintype (κ i)]

/-- Cauchy–Schwarz-type duality bound `|⟨φ, ψ⟩| ≤ ‖φ‖_ε ‖ψ‖_π` in multipartite Hilbert spaces. -/
theorem norm_inner_le_injective_mul_projective
    (φ ψ : ⨂[𝕜] i, EuclideanSpace 𝕜 (κ i)) :
    ‖⟪hilbertTensorEquiv κ φ, hilbertTensorEquiv κ ψ⟫_𝕜‖ ≤
      injectiveNorm φ * projectiveNorm ψ := by
  obtain ⟨r, w, c, x, hw_pos, hw_sum, hc1, hx1, hψ⟩ := exists_optimal_projective_decomp ψ
  conv_lhs => rw [hψ]
  rw [map_sum, inner_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [← hw_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [map_smul, inner_smul_right, norm_mul, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (hw_pos k).le, hc1 k, mul_one, mul_comm (injectiveNorm φ) (w k)]
  refine mul_le_mul_of_nonneg_left ?_ (hw_pos k).le
  rw [← inner_conj_symm, RCLike.norm_conj, injectiveNorm_eq_sSup_inner]
  refine le_csSup ?_ ⟨x k, fun i ↦ (hx1 k i).le, rfl⟩
  refine ⟨‖hilbertTensorEquiv κ φ‖, ?_⟩
  rintro s ⟨u, hu, rfl⟩
  calc ‖⟪hilbertTensorEquiv κ (⨂ₜ[𝕜] i, u i), hilbertTensorEquiv κ φ⟫_𝕜‖
      ≤ ‖hilbertTensorEquiv κ (⨂ₜ[𝕜] i, u i)‖ * ‖hilbertTensorEquiv κ φ‖ :=
        norm_inner_le_norm _ _
    _ ≤ 1 * ‖hilbertTensorEquiv κ φ‖ := by
        rw [norm_hilbertTensorEquiv_tprod]
        exact mul_le_mul_of_nonneg_right
          (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hu i)) (norm_nonneg _)
    _ = ‖hilbertTensorEquiv κ φ‖ := one_mul _

/-- Helper: 2D real Cauchy–Schwarz `a c + b d ≤ 1` when `a² + b² ≤ 1` and `c² + d² ≤ 1`. -/
private theorem two_dim_cs_le_one {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : a ^ 2 + b ^ 2 ≤ 1) (hcd : c ^ 2 + d ^ 2 ≤ 1) :
    a * c + b * d ≤ 1 := by
  have hsq : (a * c + b * d) ^ 2 ≤ 1 ^ 2 := by
    have h1 : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
      nlinarith [sq_nonneg (a * d - b * c)]
    have h2 : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) ≤ 1 * 1 :=
      mul_le_mul hab hcd (by positivity) zero_le_one
    linarith
  exact (sq_le_sq₀ (by positivity) zero_le_one).mp hsq

end DualityInequality

section BasisTensors

/-- Standard computational basis vector `|k⟩` in `EuclideanSpace 𝕜 (Fin 2)`. -/
noncomputable def qubitKet {𝕜 : Type*} [RCLike 𝕜] (k : Fin 2) : EuclideanSpace 𝕜 (Fin 2) :=
  EuclideanSpace.single k (1 : 𝕜)

@[simp]
theorem norm_qubitKet {𝕜 : Type*} [RCLike 𝕜] (k : Fin 2) : ‖qubitKet (𝕜 := 𝕜) k‖ = 1 := by
  simp [qubitKet, PiLp.norm_single]

@[simp]
theorem qubitKet_apply {𝕜 : Type*} [RCLike 𝕜] (k j : Fin 2) :
    (qubitKet (𝕜 := 𝕜) k).ofLp j = if j = k then 1 else 0 := by
  simp [qubitKet, EuclideanSpace.single, PiLp.single_apply]

/-- A 2D vector of norm `≤ 1` satisfies `‖v 0‖² + ‖v 1‖² ≤ 1`. -/
private theorem norm_sq_add_norm_sq_le_one {𝕜 : Type*} [RCLike 𝕜]
    {v : EuclideanSpace 𝕜 (Fin 2)} (hv : ‖v‖ ≤ 1) :
    ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2 ≤ 1 := by
  have hsq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  exact hsq

/-- Helper: simple tensor of computational basis kets for a bitstring `b : Fin m → Fin 2`. -/
noncomputable def basisTprod {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (b : Fin m → Fin 2) :
    ⨂[𝕜] _ : Fin m, EuclideanSpace 𝕜 (Fin 2) :=
  ⨂ₜ[𝕜] i : Fin m, qubitKet (b i)

theorem projectiveNorm_basisTprod {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (b : Fin m → Fin 2) :
    projectiveNorm (basisTprod (𝕜 := 𝕜) b) = 1 := by
  simp [basisTprod, projectiveNorm_tprod]

@[simp]
theorem hilbertTensorEquiv_basisTprod_apply {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (b f : Fin m → Fin 2) :
    (hilbertTensorEquiv (fun _ : Fin m ↦ Fin 2) (basisTprod (𝕜 := 𝕜) b)).ofLp f =
      if f = b then 1 else 0 := by
  rw [basisTprod, hilbertTensorEquiv_tprod_apply]
  simp_rw [qubitKet_apply]
  by_cases h : f = b
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
    have hne : ∃ i, f i ≠ b i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h' ↦ (hi₀ h').elim)

theorem inner_tprod_basisTprod {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (u : Fin m → EuclideanSpace 𝕜 (Fin 2)) (b : Fin m → Fin 2) :
    ⟪hilbertTensorEquiv (fun _ : Fin m ↦ Fin 2) (⨂ₜ[𝕜] i, u i),
      hilbertTensorEquiv (fun _ : Fin m ↦ Fin 2) (basisTprod (𝕜 := 𝕜) b)⟫_𝕜 =
        ∏ i, starRingEnd 𝕜 ((u i).ofLp (b i)) := by
  rw [basisTprod, inner_hilbertTensorEquiv_tprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply, Finset.sum_eq_single (b i)]
  · simp [RCLike.inner_apply]
  · intro j _ hj; simp [RCLike.inner_apply, hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

end BasisTensors

section BellAndSeparable

/-- **2-qubit Bell state** `|φ⁺⟩ = (|00⟩ + |11⟩) / √2` (`fig:2-qubit-bell-state`,
`main.tex:546`). -/
noncomputable def bellTensor : ⨂[ℂ] _ : Fin 2, EuclideanSpace ℂ (Fin 2) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (basisTprod ![0, 0] + basisTprod ![1, 1])

/-- Entrywise bridge identifying `bellTensor` with `Cslib.Quantum.bell` under `Fin 2 ≃ Bool`. -/
theorem bellTensor_apply_eq_cslib_bell (f : Fin 2 → Fin 2) :
    (hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin 2) bellTensor).ofLp f =
      Cslib.Quantum.bell.ofLp (f 0 == 1, f 1 == 1) := by
  simp only [bellTensor, map_smul, map_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    hilbertTensorEquiv_basisTprod_apply, Cslib.Quantum.bell_apply]
  have hf0 : f 0 = 0 ∨ f 0 = 1 := by omega
  have hf1 : f 1 = 0 ∨ f 1 = 1 := by omega
  rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1
  · have hEq0 : f = ![0, 0] := by ext i; fin_cases i <;> simp [h0, h1]
    rw [hEq0]; simp
  · have hNe0 : f ≠ ![0, 0] := by intro h; have := congrFun h 1; simp [h1] at this
    have hNe1 : f ≠ ![1, 1] := by intro h; have := congrFun h 0; simp [h0] at this
    simp [hNe0, hNe1, h0, h1]
  · have hNe0 : f ≠ ![0, 0] := by intro h; have := congrFun h 0; simp [h0] at this
    have hNe1 : f ≠ ![1, 1] := by intro h; have := congrFun h 1; simp [h1] at this
    simp [hNe0, hNe1, h0, h1]
  · have hNe0 : f ≠ ![0, 0] := by intro h; have := congrFun h 0; simp [h0] at this
    have hEq1 : f = ![1, 1] := by ext i; fin_cases i <;> simp [h0, h1]
    rw [hEq1]; simp

theorem norm_bellTensor : ‖hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin 2) bellTensor‖ = 1 := by
  have hsq : ‖hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin 2) bellTensor‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ f : Fin 2 → Fin 2,
        ‖(hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin 2) bellTensor).ofLp f‖ ^ 2 =
          ∑ a : Fin 2, ∑ b : Fin 2,
            ‖(hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin 2) bellTensor).ofLp ![a, b]‖ ^ 2 := by
      let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
        { toFun := fun p ↦ ![p.1, p.2]
          invFun := fun f ↦ (f 0, f 1)
          left_inv := fun _ ↦ rfl
          right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
      exact (Fintype.sum_equiv e (fun p : Fin 2 × Fin 2 ↦
        ‖(hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin 2) bellTensor).ofLp ![p.1, p.2]‖ ^ 2)
        _ fun _ ↦ rfl).symm.trans (Fintype.sum_prod_type _)
    rw [hsum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [bellTensor_apply_eq_cslib_bell, Matrix.cons_val_zero, Matrix.cons_val_one,
      Cslib.Quantum.bell_apply, beq_self_eq_true, ↓reduceIte]
    have h10 : ((0 : Fin 2) == 1) = false := rfl
    simp only [h10, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add, Complex.norm_real]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Exact injective norm `‖φ⁺‖_ε = 1 / √2` of the 2-qubit Bell state (`fig:2-qubit-bell-state`). -/
theorem injectiveNorm_bellTensor : injectiveNorm bellTensor = (Real.sqrt 2)⁻¹ := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine le_antisymm ?_ ?_
  · rw [injectiveNorm_eq_sSup_inner]
    refine csSup_le ⟨_, 0, fun _ ↦ by simp, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [bellTensor, map_smul, map_add, inner_smul_right, inner_add_right,
      inner_tprod_basisTprod, inner_tprod_basisTprod, Fin.prod_univ_two, Fin.prod_univ_two,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
    calc (Real.sqrt 2)⁻¹ *
          ‖starRingEnd ℂ ((u 0).ofLp 0) * starRingEnd ℂ ((u 1).ofLp 0) +
            starRingEnd ℂ ((u 0).ofLp 1) * starRingEnd ℂ ((u 1).ofLp 1)‖
        ≤ (Real.sqrt 2)⁻¹ *
            (‖(u 0).ofLp 0‖ * ‖(u 1).ofLp 0‖ + ‖(u 0).ofLp 1‖ * ‖(u 1).ofLp 1‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hsqrt_pos.le)
          refine (norm_add_le _ _).trans_eq ?_
          simp only [norm_mul, RCLike.norm_conj]
      _ ≤ (Real.sqrt 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left
          (two_dim_cs_le_one (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
            (norm_sq_add_norm_sq_le_one (hu 0)) (norm_sq_add_norm_sq_le_one (hu 1)))
          (inv_nonneg.mpr hsqrt_pos.le)
      _ = (Real.sqrt 2)⁻¹ := mul_one _
  · rw [injectiveNorm_eq_sSup_inner]
    refine le_csSup ?_ ⟨fun _ ↦ qubitKet 0, fun _ ↦ by simp, ?_⟩
    · refine ⟨‖hilbertTensorEquiv (fun _ : Fin 2 ↦ Fin 2) bellTensor‖, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      calc ‖⟪hilbertTensorEquiv _ (⨂ₜ[ℂ] i, u i), hilbertTensorEquiv _ bellTensor⟫_ℂ‖
          ≤ ‖hilbertTensorEquiv _ (⨂ₜ[ℂ] i, u i)‖ * ‖hilbertTensorEquiv _ bellTensor‖ :=
            norm_inner_le_norm _ _
        _ ≤ 1 * ‖hilbertTensorEquiv _ bellTensor‖ := by
            rw [norm_hilbertTensorEquiv_tprod]
            exact mul_le_mul_of_nonneg_right
              (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hu i)) (norm_nonneg _)
        _ = ‖hilbertTensorEquiv _ bellTensor‖ := one_mul _
    · rw [bellTensor, map_smul, map_add, inner_smul_right, inner_add_right,
        inner_tprod_basisTprod, inner_tprod_basisTprod, Fin.prod_univ_two, Fin.prod_univ_two]
      simp [abs_of_pos hsqrt_pos]

/-- Exact projective norm `‖φ⁺‖_π = √2` of the 2-qubit Bell state (`fig:2-qubit-bell-state`). -/
theorem projectiveNorm_bellTensor : projectiveNorm bellTensor = Real.sqrt 2 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine le_antisymm ?_ ?_
  · rw [bellTensor, map_smul_eq_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
    have hadd : projectiveNorm (basisTprod (𝕜 := ℂ) ![0, 0] + basisTprod ![1, 1]) ≤ 2 := by
      calc projectiveNorm (basisTprod (𝕜 := ℂ) ![0, 0] + basisTprod ![1, 1])
          ≤ projectiveNorm (basisTprod (𝕜 := ℂ) ![0, 0]) +
              projectiveNorm (basisTprod (𝕜 := ℂ) ![1, 1]) := map_add_le_add projectiveNorm _ _
        _ = 1 + 1 := by simp [basisTprod, projectiveNorm_tprod]
        _ = 2 := by norm_num
    calc (Real.sqrt 2)⁻¹ * projectiveNorm (basisTprod (𝕜 := ℂ) ![0, 0] + basisTprod ![1, 1])
        ≤ (Real.sqrt 2)⁻¹ * 2 := mul_le_mul_of_nonneg_left hadd (inv_nonneg.mpr hsqrt_pos.le)
      _ = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by
          rw [Real.mul_self_sqrt (by norm_num)]
      _ = Real.sqrt 2 := by rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  · have hd := norm_inner_le_injective_mul_projective bellTensor bellTensor
    rw [inner_self_eq_norm_sq_to_K, norm_bellTensor, RCLike.ofReal_one, one_pow, norm_one,
      injectiveNorm_bellTensor] at hd
    have hmul := mul_le_mul_of_nonneg_left hd hsqrt_pos.le
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at hmul

/-- The Bell state is entangled and has geometric measure of entanglement `1/2`. -/
theorem not_isSeparablePure_bellTensor : ¬ IsSeparablePure bellTensor := by
  rw [isSeparablePure_iff_projectiveNorm_eq_one norm_bellTensor, projectiveNorm_bellTensor]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

theorem geometricMeasureOfEntanglement_bellTensor :
    geometricMeasureOfEntanglement bellTensor = 1 / 2 := by
  rw [geometricMeasureOfEntanglement_eq_of_injectiveNorm injectiveNorm_bellTensor, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- A concrete 2-qubit separable pure state (`fig:2-qubit-separable-state`, `main.tex:554`). -/
noncomputable def separableTwoQubit : ⨂[ℂ] _ : Fin 2, EuclideanSpace ℂ (Fin 2) :=
  basisTprod ![0, 1]

theorem isSeparablePure_separableTwoQubit : IsSeparablePure separableTwoQubit :=
  ⟨fun i ↦ qubitKet (![0, 1] i), rfl⟩

theorem projectiveNorm_separableTwoQubit : projectiveNorm separableTwoQubit = 1 := by
  simp [separableTwoQubit, basisTprod, projectiveNorm_tprod]

theorem injectiveNorm_separableTwoQubit : injectiveNorm separableTwoQubit = 1 := by
  simp [separableTwoQubit, basisTprod, injectiveNorm_tprod]

end BellAndSeparable

section GHZState

/-- **3-qubit GHZ state** `|GHZ⟩ = (|000⟩ + |111⟩) / √2` (`fig:3-qubit-GHZ-state`,
`main.tex:558-564`). -/
noncomputable def ghzTensor : ⨂[ℂ] _ : Fin 3, EuclideanSpace ℂ (Fin 2) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (basisTprod ![0, 0, 0] + basisTprod ![1, 1, 1])

theorem norm_ghzTensor : ‖hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) ghzTensor‖ = 1 := by
  have hsq : ‖hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) ghzTensor‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hinner : ∀ f : Fin 3 → Fin 2,
        (hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) ghzTensor).ofLp f =
          if f = ![0, 0, 0] ∨ f = ![1, 1, 1] then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
      intro f
      simp only [ghzTensor, map_smul, map_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        hilbertTensorEquiv_basisTprod_apply]
      have hne : (![0, 0, 0] : Fin 3 → Fin 2) ≠ ![1, 1, 1] := by
        intro h; have := congrFun h 0; simp at this
      by_cases h0 : f = ![0, 0, 0]
      · subst h0; simp [hne]
      · by_cases h1 : f = ![1, 1, 1]
        · subst h1; simp [h0]
        · simp [h0, h1]
    simp_rw [hinner]
    have hdisj : (![0, 0, 0] : Fin 3 → Fin 2) ≠ ![1, 1, 1] := by
      intro h; have := congrFun h 0; simp at this
    have hsum : ∑ f : Fin 3 → Fin 2,
        ‖if f = ![0, 0, 0] ∨ f = ![1, 1, 1] then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 =
          ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 + ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({![0, 0, 0], ![1, 1, 1]} : Finset _))]
      · rw [Finset.sum_pair hdisj]
        simp
      · intro f _ hf
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf
        simp [hf.1, hf.2]
    rw [hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Exact injective norm `‖GHZ‖_ε = 1 / √2` (`fig:3-qubit-GHZ-state`). -/
theorem injectiveNorm_ghzTensor : injectiveNorm ghzTensor = (Real.sqrt 2)⁻¹ := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine le_antisymm ?_ ?_
  · rw [injectiveNorm_eq_sSup_inner]
    refine csSup_le ⟨_, 0, fun _ ↦ by simp, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [ghzTensor, map_smul, map_add, inner_smul_right, inner_add_right,
      inner_tprod_basisTprod, inner_tprod_basisTprod, Fin.prod_univ_three, Fin.prod_univ_three,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
    have hw0 : ‖(u 2).ofLp 0‖ ≤ 1 := by
      have := norm_sq_add_norm_sq_le_one (hu 2); nlinarith [norm_nonneg ((u 2).ofLp 0),
        sq_nonneg ‖(u 2).ofLp 1‖]
    have hw1 : ‖(u 2).ofLp 1‖ ≤ 1 := by
      have := norm_sq_add_norm_sq_le_one (hu 2); nlinarith [norm_nonneg ((u 2).ofLp 1),
        sq_nonneg ‖(u 2).ofLp 0‖]
    calc (Real.sqrt 2)⁻¹ *
          ‖starRingEnd ℂ ((u 0).ofLp 0) * starRingEnd ℂ ((u 1).ofLp 0) *
              starRingEnd ℂ ((u 2).ofLp 0) +
            starRingEnd ℂ ((u 0).ofLp 1) * starRingEnd ℂ ((u 1).ofLp 1) *
              starRingEnd ℂ ((u 2).ofLp 1)‖
        ≤ (Real.sqrt 2)⁻¹ *
            (‖(u 0).ofLp 0‖ * ‖(u 1).ofLp 0‖ * ‖(u 2).ofLp 0‖ +
              ‖(u 0).ofLp 1‖ * ‖(u 1).ofLp 1‖ * ‖(u 2).ofLp 1‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hsqrt_pos.le)
          refine (norm_add_le _ _).trans_eq ?_
          simp only [norm_mul, RCLike.norm_conj]
      _ ≤ (Real.sqrt 2)⁻¹ *
            (‖(u 0).ofLp 0‖ * ‖(u 1).ofLp 0‖ + ‖(u 0).ofLp 1‖ * ‖(u 1).ofLp 1‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hsqrt_pos.le)
          exact add_le_add (mul_le_of_le_one_right (by positivity) hw0)
            (mul_le_of_le_one_right (by positivity) hw1)
      _ ≤ (Real.sqrt 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left
          (two_dim_cs_le_one (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
            (norm_sq_add_norm_sq_le_one (hu 0)) (norm_sq_add_norm_sq_le_one (hu 1)))
          (inv_nonneg.mpr hsqrt_pos.le)
      _ = (Real.sqrt 2)⁻¹ := mul_one _
  · rw [injectiveNorm_eq_sSup_inner]
    refine le_csSup ?_ ⟨fun _ ↦ qubitKet 0, fun _ ↦ by simp, ?_⟩
    · refine ⟨‖hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) ghzTensor‖, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      calc ‖⟪hilbertTensorEquiv _ (⨂ₜ[ℂ] i, u i), hilbertTensorEquiv _ ghzTensor⟫_ℂ‖
          ≤ ‖hilbertTensorEquiv _ (⨂ₜ[ℂ] i, u i)‖ * ‖hilbertTensorEquiv _ ghzTensor‖ :=
            norm_inner_le_norm _ _
        _ ≤ 1 * ‖hilbertTensorEquiv _ ghzTensor‖ := by
            rw [norm_hilbertTensorEquiv_tprod]
            exact mul_le_mul_of_nonneg_right
              (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hu i)) (norm_nonneg _)
        _ = ‖hilbertTensorEquiv _ ghzTensor‖ := one_mul _
    · rw [ghzTensor, map_smul, map_add, inner_smul_right, inner_add_right,
        inner_tprod_basisTprod, inner_tprod_basisTprod, Fin.prod_univ_three, Fin.prod_univ_three]
      simp [abs_of_pos hsqrt_pos]

/-- Exact projective norm `‖GHZ‖_π = √2` (`fig:3-qubit-GHZ-state`). -/
theorem projectiveNorm_ghzTensor : projectiveNorm ghzTensor = Real.sqrt 2 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine le_antisymm ?_ ?_
  · rw [ghzTensor, map_smul_eq_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
    have hadd : projectiveNorm (basisTprod (𝕜 := ℂ) ![0, 0, 0] + basisTprod ![1, 1, 1]) ≤ 2 := by
      calc projectiveNorm (basisTprod (𝕜 := ℂ) ![0, 0, 0] + basisTprod ![1, 1, 1])
          ≤ projectiveNorm (basisTprod (𝕜 := ℂ) ![0, 0, 0]) +
              projectiveNorm (basisTprod (𝕜 := ℂ) ![1, 1, 1]) := map_add_le_add projectiveNorm _ _
        _ = 1 + 1 := by simp [basisTprod, projectiveNorm_tprod]
        _ = 2 := by norm_num
    calc (Real.sqrt 2)⁻¹ * projectiveNorm (basisTprod (𝕜 := ℂ) ![0, 0, 0] + basisTprod ![1, 1, 1])
        ≤ (Real.sqrt 2)⁻¹ * 2 := mul_le_mul_of_nonneg_left hadd (inv_nonneg.mpr hsqrt_pos.le)
      _ = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by
          rw [Real.mul_self_sqrt (by norm_num)]
      _ = Real.sqrt 2 := by rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  · have hd := norm_inner_le_injective_mul_projective ghzTensor ghzTensor
    rw [inner_self_eq_norm_sq_to_K, norm_ghzTensor, RCLike.ofReal_one, one_pow, norm_one,
      injectiveNorm_ghzTensor] at hd
    have hmul := mul_le_mul_of_nonneg_left hd hsqrt_pos.le
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at hmul

theorem not_isSeparablePure_ghzTensor : ¬ IsSeparablePure ghzTensor := by
  rw [isSeparablePure_iff_projectiveNorm_eq_one norm_ghzTensor, projectiveNorm_ghzTensor]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

end GHZState

section RealVsComplexSeparation

/-- **3-qubit B-state** `|ψ⟩ = ½(|001⟩ + |010⟩ + |100⟩ - |111⟩)` over `𝕜 ∈ {ℝ, ℂ}`
(`main.tex:569`, `fig:3-qubit-B-state-real`, `fig:3-qubit-B-state-complex`). -/
@[expose] noncomputable def bTensor (𝕜 : Type*) [RCLike 𝕜] :
    ⨂[𝕜] _ : Fin 3, EuclideanSpace 𝕜 (Fin 2) :=
  ((2⁻¹ : ℝ) : 𝕜) • (basisTprod ![0, 0, 1] + basisTprod ![0, 1, 0] +
    basisTprod ![1, 0, 0] - basisTprod ![1, 1, 1])

/-- **3-qubit W-state** `|W⟩ = (|001⟩ + |010⟩ + |100⟩) / √3` over `𝕜 ∈ {ℝ, ℂ}`
(`main.tex:569`, `fig:3-qubit-W-state-real`, `fig:3-qubit-W-state-complex`). -/
noncomputable def wTensor (𝕜 : Type*) [RCLike 𝕜] :
    ⨂[𝕜] _ : Fin 3, EuclideanSpace 𝕜 (Fin 2) :=
  (((Real.sqrt 3)⁻¹ : ℝ) : 𝕜) •
    (basisTprod ![0, 0, 1] + basisTprod ![0, 1, 0] + basisTprod ![1, 0, 0])

/-- Entrywise formula for `wTensor 𝕜` in the computational basis of `𝕜^{2 × 2 × 2}`. -/
theorem hilbertTensorEquiv_wTensor_apply {𝕜 : Type*} [RCLike 𝕜] (f : Fin 3 → Fin 2) :
    (hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) (wTensor 𝕜)).ofLp f =
      (((Real.sqrt 3)⁻¹ : ℝ) : 𝕜) *
        ((if f = ![0, 0, 1] then 1 else 0) + (if f = ![0, 1, 0] then 1 else 0) +
          (if f = ![1, 0, 0] then 1 else 0)) := by
  simp only [wTensor, map_smul, map_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    hilbertTensorEquiv_basisTprod_apply]

/-- Exact real injective norm `‖B‖_ε^ℝ = 1/2` via `Im((u₀ + i u₁)(v₀ + i v₁)(w₀ + i w₁))`. -/
theorem injectiveNorm_bTensor_real : injectiveNorm (bTensor ℝ) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [injectiveNorm_eq_sSup_inner]
    refine csSup_le ⟨_, 0, fun _ ↦ by simp, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [bTensor, map_smul, map_sub, map_add, map_add, inner_smul_right, inner_sub_right,
      inner_add_right, inner_add_right, inner_tprod_basisTprod, inner_tprod_basisTprod,
      inner_tprod_basisTprod, inner_tprod_basisTprod]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, starRingEnd_apply, star_trivial, norm_mul,
      RCLike.ofReal_real_eq_id, id, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    let z0 : ℂ := ⟨(u 0).ofLp 0, (u 0).ofLp 1⟩
    let z1 : ℂ := ⟨(u 1).ofLp 0, (u 1).ofLp 1⟩
    let z2 : ℂ := ⟨(u 2).ofLp 0, (u 2).ofLp 1⟩
    have him : (z0 * z1 * z2).im =
        (u 0).ofLp 0 * (u 1).ofLp 0 * (u 2).ofLp 1 +
        (u 0).ofLp 0 * (u 1).ofLp 1 * (u 2).ofLp 0 +
        (u 0).ofLp 1 * (u 1).ofLp 0 * (u 2).ofLp 0 -
        (u 0).ofLp 1 * (u 1).ofLp 1 * (u 2).ofLp 1 := by
      simp [z0, z1, z2]; ring
    have hz : ∀ k : Fin 3, ‖(⟨(u k).ofLp 0, (u k).ofLp 1⟩ : ℂ)‖ ≤ 1 := fun k ↦ by
      have hsq : ‖(⟨(u k).ofLp 0, (u k).ofLp 1⟩ : ℂ)‖ ^ 2 ≤ 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_mk]
        simpa [sq] using norm_sq_add_norm_sq_le_one (hu k)
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hle1 : |(z0 * z1 * z2).im| ≤ 1 := by
      calc |(z0 * z1 * z2).im| ≤ ‖z0 * z1 * z2‖ := Complex.abs_im_le_norm _
        _ = ‖z0‖ * ‖z1‖ * ‖z2‖ := by simp
        _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (hz 0) (hz 1) (norm_nonneg _) zero_le_one)
            (hz 2) (norm_nonneg _) (by norm_num)
        _ = 1 := by ring
    rw [← him]
    linarith
  · rw [injectiveNorm_eq_sSup_inner]
    refine le_csSup ?_ ⟨![qubitKet 0, qubitKet 0, qubitKet 1], fun i ↦ by fin_cases i <;> simp, ?_⟩
    · refine ⟨‖hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) (bTensor ℝ)‖, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      calc ‖⟪hilbertTensorEquiv _ (⨂ₜ[ℝ] i, u i), hilbertTensorEquiv _ (bTensor ℝ)⟫_ℝ‖
          ≤ ‖hilbertTensorEquiv _ (⨂ₜ[ℝ] i, u i)‖ * ‖hilbertTensorEquiv _ (bTensor ℝ)‖ :=
            norm_inner_le_norm _ _
        _ ≤ 1 * ‖hilbertTensorEquiv _ (bTensor ℝ)‖ := by
            rw [norm_hilbertTensorEquiv_tprod]
            exact mul_le_mul_of_nonneg_right
              (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hu i)) (norm_nonneg _)
        _ = ‖hilbertTensorEquiv _ (bTensor ℝ)‖ := one_mul _
    · rw [bTensor, map_smul, map_sub, map_add, map_add, inner_smul_right, inner_sub_right,
        inner_add_right, inner_add_right, inner_tprod_basisTprod, inner_tprod_basisTprod,
        inner_tprod_basisTprod, inner_tprod_basisTprod]
      simp [Fin.prod_univ_three]

/-- Helper computing inner products between basis tensors `basisTprod a` and `basisTprod b`. -/
private theorem inner_basisTprod_basisTprod {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (a b : Fin m → Fin 2) :
    ⟪hilbertTensorEquiv (fun _ : Fin m ↦ Fin 2) (basisTprod (𝕜 := 𝕜) a),
      hilbertTensorEquiv (fun _ : Fin m ↦ Fin 2) (basisTprod (𝕜 := 𝕜) b)⟫_𝕜 =
        if a = b then 1 else 0 := by
  rw [basisTprod, inner_tprod_basisTprod]
  simp_rw [qubitKet_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
    have hne : ∃ i, b i ≠ a i := by
      by_contra hall; push Not at hall; exact h (funext fun i ↦ (hall i).symm)
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [ite_eq_right_iff.mpr fun h' ↦ (hi₀ h').elim, map_zero])

/-- Exact real projective norm `‖B‖_π^ℝ = 2` (`fig:3-qubit-B-state-real`, `main.tex:569`). -/
theorem projectiveNorm_bTensor_real : projectiveNorm (bTensor ℝ) = 2 := by
  refine le_antisymm ?_ ?_
  · rw [bTensor, map_smul_eq_mul, RCLike.norm_ofReal,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    have hsum : projectiveNorm (basisTprod (𝕜 := ℝ) ![0, 0, 1] + basisTprod ![0, 1, 0] +
        basisTprod ![1, 0, 0] - basisTprod ![1, 1, 1]) ≤ 4 := by
      have h1 : projectiveNorm (basisTprod (𝕜 := ℝ) ![0, 0, 1]) = 1 := by
        simp [basisTprod, projectiveNorm_tprod]
      have h2 : projectiveNorm (basisTprod (𝕜 := ℝ) ![0, 1, 0]) = 1 := by
        simp [basisTprod, projectiveNorm_tprod]
      have h3 : projectiveNorm (basisTprod (𝕜 := ℝ) ![1, 0, 0]) = 1 := by
        simp [basisTprod, projectiveNorm_tprod]
      have h4 : projectiveNorm (basisTprod (𝕜 := ℝ) ![1, 1, 1]) = 1 := by
        simp [basisTprod, projectiveNorm_tprod]
      have ht1 := map_sub_le_add (projectiveNorm (𝕜 := ℝ))
        (basisTprod (𝕜 := ℝ) ![0, 0, 1] + basisTprod ![0, 1, 0] + basisTprod ![1, 0, 0])
        (basisTprod ![1, 1, 1])
      have ht2 := map_add_le_add (projectiveNorm (𝕜 := ℝ))
        (basisTprod (𝕜 := ℝ) ![0, 0, 1] + basisTprod ![0, 1, 0])
        (basisTprod ![1, 0, 0])
      have ht3 := map_add_le_add (projectiveNorm (𝕜 := ℝ))
        (basisTprod (𝕜 := ℝ) ![0, 0, 1]) (basisTprod ![0, 1, 0])
      linarith
    linarith
  · have hinner : ⟪hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) (bTensor ℝ),
        hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) (bTensor ℝ)⟫_ℝ = 1 := by
      rw [bTensor, map_smul, map_sub, map_add, map_add, inner_smul_left, inner_smul_right,
        inner_sub_left, inner_add_left, inner_add_left]
      simp only [inner_sub_right, inner_add_right, inner_basisTprod_basisTprod,
        starRingEnd_apply, star_trivial]
      have hne01 : (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![0, 1, 0] := by
        intro h; have := congrFun h 1; simp at this
      have hne02 : (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![1, 0, 0] := by
        intro h; have := congrFun h 0; simp at this
      have hne03 : (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![1, 1, 1] := by
        intro h; have := congrFun h 0; simp at this
      have hne12 : (![0, 1, 0] : Fin 3 → Fin 2) ≠ ![1, 0, 0] := by
        intro h; have := congrFun h 0; simp at this
      have hne13 : (![0, 1, 0] : Fin 3 → Fin 2) ≠ ![1, 1, 1] := by
        intro h; have := congrFun h 0; simp at this
      have hne23 : (![1, 0, 0] : Fin 3 → Fin 2) ≠ ![1, 1, 1] := by
        intro h; have := congrFun h 1; simp at this
      simp [hne01, hne01.symm, hne02, hne02.symm, hne03, hne03.symm,
        hne12, hne12.symm, hne13, hne13.symm, hne23, hne23.symm]
      norm_num
    have hd := norm_inner_le_injective_mul_projective (bTensor ℝ) (bTensor ℝ)
    rw [hinner, norm_one, injectiveNorm_bTensor_real] at hd
    linarith

/-- Exact real projective norm `‖W‖_π^ℝ = √3` (`fig:3-qubit-W-state-real`, `main.tex:569`). -/
theorem projectiveNorm_wTensor_real : projectiveNorm (wTensor ℝ) = Real.sqrt 3 := by
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine le_antisymm ?_ ?_
  · rw [wTensor, map_smul_eq_mul, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
    have hsum : projectiveNorm (basisTprod (𝕜 := ℝ) ![0, 0, 1] + basisTprod ![0, 1, 0] +
        basisTprod ![1, 0, 0]) ≤ 3 := by
      have h1 : projectiveNorm (basisTprod (𝕜 := ℝ) ![0, 0, 1]) = 1 := by
        simp [basisTprod, projectiveNorm_tprod]
      have h2 : projectiveNorm (basisTprod (𝕜 := ℝ) ![0, 1, 0]) = 1 := by
        simp [basisTprod, projectiveNorm_tprod]
      have h3 : projectiveNorm (basisTprod (𝕜 := ℝ) ![1, 0, 0]) = 1 := by
        simp [basisTprod, projectiveNorm_tprod]
      have ht1 := map_add_le_add (projectiveNorm (𝕜 := ℝ))
        (basisTprod (𝕜 := ℝ) ![0, 0, 1] + basisTprod ![0, 1, 0])
        (basisTprod ![1, 0, 0])
      have ht2 := map_add_le_add (projectiveNorm (𝕜 := ℝ))
        (basisTprod (𝕜 := ℝ) ![0, 0, 1]) (basisTprod ![0, 1, 0])
      linarith
    calc (Real.sqrt 3)⁻¹ * projectiveNorm _
        ≤ (Real.sqrt 3)⁻¹ * 3 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hsqrt_pos.le)
      _ = (Real.sqrt 3)⁻¹ * (Real.sqrt 3 * Real.sqrt 3) := by
          rw [Real.mul_self_sqrt (by norm_num)]
      _ = Real.sqrt 3 := by rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  · have hinner : ⟪hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) (bTensor ℝ),
        hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) (wTensor ℝ)⟫_ℝ = Real.sqrt 3 / 2 := by
      simp only [bTensor, wTensor, map_smul, map_sub, map_add, inner_smul_left, inner_smul_right,
        inner_sub_left, inner_add_left, inner_add_right, inner_basisTprod_basisTprod,
        RCLike.ofReal_real_eq_id, id]
      have hne01 : (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![0, 1, 0] := by decide
      have hne02 : (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![1, 0, 0] := by decide
      have hne03 : (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![1, 1, 1] := by decide
      have hne12 : (![0, 1, 0] : Fin 3 → Fin 2) ≠ ![1, 0, 0] := by decide
      have hne13 : (![0, 1, 0] : Fin 3 → Fin 2) ≠ ![1, 1, 1] := by decide
      have hne23 : (![1, 0, 0] : Fin 3 → Fin 2) ≠ ![1, 1, 1] := by decide
      simp only [↓reduceIte, hne01, hne01.symm, hne02, hne02.symm, hne03.symm,
        hne12, hne12.symm, hne13.symm, hne23.symm, add_zero, zero_add, sub_zero,
        starRingEnd_apply, star_trivial]
      have h3 : (Real.sqrt 3)⁻¹ * 3 = Real.sqrt 3 := by
        calc (Real.sqrt 3)⁻¹ * 3 = (Real.sqrt 3)⁻¹ * (Real.sqrt 3 * Real.sqrt 3) := by
              rw [Real.mul_self_sqrt (by norm_num)]
          _ = Real.sqrt 3 := by rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
      linarith
    have hd := norm_inner_le_injective_mul_projective (bTensor ℝ) (wTensor ℝ)
    rw [hinner, Real.norm_of_nonneg (by positivity), injectiveNorm_bTensor_real] at hd
    linarith

/-- Exact complex projective norm `‖B‖_π^ℂ = √2` (`fig:3-qubit-B-state-complex`, `main.tex:569`). -/
theorem projectiveNorm_bTensor_complex : projectiveNorm (bTensor ℂ) = Real.sqrt 2 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let p : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![c, c * Complex.I]
  let m : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![c, -c * Complex.I]
  have hc_sq : c * c = (2⁻¹ : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hp_norm : ‖p‖ = 1 := by
    have hsq : ‖p‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [p, c, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hm_norm : ‖m‖ = 1 := by
    have hsq : ‖m‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [m, c, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hdecomp : bTensor ℂ =
      (-c * Complex.I) • (⨂ₜ[ℂ] _ : Fin 3, p) + (c * Complex.I) • (⨂ₜ[ℂ] _ : Fin 3, m) := by
    apply (hilbertTensorEquiv (𝕜 := ℂ) (fun _ : Fin 3 ↦ Fin 2)).injective
    ext f
    simp only [bTensor, map_smul, map_sub, map_add, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.add_apply, smul_eq_mul, hilbertTensorEquiv_basisTprod_apply,
      hilbertTensorEquiv_tprod_apply, Fin.prod_univ_three]
    have hf0 : f 0 = 0 ∨ f 0 = 1 := by omega
    have hf1 : f 1 = 0 ∨ f 1 = 1 := by omega
    have hf2 : f 2 = 0 ∨ f 2 = 1 := by omega
    have hc4 : c * c * (c * c) = (4⁻¹ : ℂ) := by rw [hc_sq]; norm_num
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have h2inv : (((2⁻¹ : ℝ) : ℂ)) = (2⁻¹ : ℂ) := by norm_num
    rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1 <;> rcases hf2 with h2 | h2
    all_goals
      have hf : f = ![f 0, f 1, f 2] := by ext i; fin_cases i <;> rfl
      rw [hf, h0, h1, h2]
      simp only [p, m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, RCLike.ofReal_eq_complex_ofReal, h2inv, ↓reduceIte,
        show (![0, 0, 0] : Fin 3 → Fin 2) ≠ ![0, 0, 1] from by decide,
        show (![0, 0, 0] : Fin 3 → Fin 2) ≠ ![0, 1, 0] from by decide,
        show (![0, 0, 0] : Fin 3 → Fin 2) ≠ ![1, 0, 0] from by decide,
        show (![0, 0, 0] : Fin 3 → Fin 2) ≠ ![1, 1, 1] from by decide,
        show (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![0, 1, 0] from by decide,
        show (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![1, 0, 0] from by decide,
        show (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![1, 1, 1] from by decide,
        show (![0, 1, 0] : Fin 3 → Fin 2) ≠ ![0, 0, 1] from by decide,
        show (![0, 1, 0] : Fin 3 → Fin 2) ≠ ![1, 0, 0] from by decide,
        show (![0, 1, 0] : Fin 3 → Fin 2) ≠ ![1, 1, 1] from by decide,
        show (![0, 1, 1] : Fin 3 → Fin 2) ≠ ![0, 0, 1] from by decide,
        show (![0, 1, 1] : Fin 3 → Fin 2) ≠ ![0, 1, 0] from by decide,
        show (![0, 1, 1] : Fin 3 → Fin 2) ≠ ![1, 0, 0] from by decide,
        show (![0, 1, 1] : Fin 3 → Fin 2) ≠ ![1, 1, 1] from by decide,
        show (![1, 0, 0] : Fin 3 → Fin 2) ≠ ![0, 0, 1] from by decide,
        show (![1, 0, 0] : Fin 3 → Fin 2) ≠ ![0, 1, 0] from by decide,
        show (![1, 0, 0] : Fin 3 → Fin 2) ≠ ![1, 1, 1] from by decide,
        show (![1, 0, 1] : Fin 3 → Fin 2) ≠ ![0, 0, 1] from by decide,
        show (![1, 0, 1] : Fin 3 → Fin 2) ≠ ![0, 1, 0] from by decide,
        show (![1, 0, 1] : Fin 3 → Fin 2) ≠ ![1, 0, 0] from by decide,
        show (![1, 0, 1] : Fin 3 → Fin 2) ≠ ![1, 1, 1] from by decide,
        show (![1, 1, 0] : Fin 3 → Fin 2) ≠ ![0, 0, 1] from by decide,
        show (![1, 1, 0] : Fin 3 → Fin 2) ≠ ![0, 1, 0] from by decide,
        show (![1, 1, 0] : Fin 3 → Fin 2) ≠ ![1, 0, 0] from by decide,
        show (![1, 1, 0] : Fin 3 → Fin 2) ≠ ![1, 1, 1] from by decide,
        show (![1, 1, 1] : Fin 3 → Fin 2) ≠ ![0, 0, 1] from by decide,
        show (![1, 1, 1] : Fin 3 → Fin 2) ≠ ![0, 1, 0] from by decide,
        show (![1, 1, 1] : Fin 3 → Fin 2) ≠ ![1, 0, 0] from by decide]
      first
      | ring1
      | linear_combination (2 * c ^ 4) * hI2 - 2 * hc4
      | linear_combination (2 * c ^ 4 * (Complex.I ^ 2 - 1)) * hI2 + 2 * hc4
  have hnorm_c : ‖c‖ = (Real.sqrt 2)⁻¹ := by
    simp [c]
  have hcs : starRingEnd ℂ c = c := Complex.conj_ofReal _
  refine le_antisymm ?_ ?_
  · rw [hdecomp]
    calc projectiveNorm ((-c * Complex.I) • (⨂ₜ[ℂ] _ : Fin 3, p) +
            (c * Complex.I) • (⨂ₜ[ℂ] _ : Fin 3, m))
        ≤ projectiveNorm ((-c * Complex.I) • (⨂ₜ[ℂ] _ : Fin 3, p)) +
            projectiveNorm ((c * Complex.I) • (⨂ₜ[ℂ] _ : Fin 3, m)) :=
          map_add_le_add projectiveNorm _ _
      _ = (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ := by
          simp [map_smul_eq_mul, projectiveNorm_tprod, hp_norm, hm_norm, hnorm_c]
      _ = 2 * (Real.sqrt 2)⁻¹ := by ring
      _ = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by
          rw [Real.mul_self_sqrt (by norm_num)]
      _ = Real.sqrt 2 := by rw [mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
  · have hpm_orth : ⟪p, m⟫_ℂ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, p, m, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_mul, hcs, Complex.conj_I]
      linear_combination c * c * Complex.I_sq
    have hinj_le : injectiveNorm (bTensor ℂ) ≤ (Real.sqrt 2)⁻¹ := by
      rw [injectiveNorm_eq_sSup_inner]
      refine csSup_le ⟨_, 0, fun _ ↦ by simp, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [hdecomp, map_add, map_smul, map_smul, inner_add_right, inner_smul_right,
        inner_smul_right, inner_hilbertTensorEquiv_tprod, inner_hilbertTensorEquiv_tprod,
        Fin.prod_univ_three, Fin.prod_univ_three]
      have hparseval : ∀ k : Fin 3, ‖⟪u k, p⟫_ℂ‖ ^ 2 + ‖⟪u k, m⟫_ℂ‖ ^ 2 ≤ 1 := fun k ↦ by
        have hsq : ‖u k‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u k), hu k]
        have hexpand : u k = ⟪p, u k⟫_ℂ • p + ⟪m, u k⟫_ℂ • m := by
          ext j
          fin_cases j
          · change (u k).ofLp 0 = (⟪p, u k⟫_ℂ • p + ⟪m, u k⟫_ℂ • m).ofLp 0
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
              Fin.sum_univ_two, RCLike.inner_apply, p, m, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, map_mul, map_neg, Complex.conj_I, hcs]
            linear_combination -2 * (u k).ofLp 0 * hc_sq
          · change (u k).ofLp 1 = (⟪p, u k⟫_ℂ • p + ⟪m, u k⟫_ℂ • m).ofLp 1
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
              Fin.sum_univ_two, RCLike.inner_apply, p, m, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, map_mul, map_neg, Complex.conj_I, hcs]
            linear_combination -2 * (u k).ofLp 1 * hc_sq +
              2 * (u k).ofLp 1 * c * c * Complex.I_sq
        have hvec : ‖u k‖ ^ 2 = ‖⟪u k, p⟫_ℂ‖ ^ 2 + ‖⟪u k, m⟫_ℂ‖ ^ 2 := by
          have horth : ⟪⟪p, u k⟫_ℂ • p, ⟪m, u k⟫_ℂ • m⟫_ℂ = 0 := by
            rw [inner_smul_left, inner_smul_right, hpm_orth, mul_zero, mul_zero]
          have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
          rw [← hexpand, norm_smul, norm_smul, hp_norm, hm_norm, mul_one, mul_one] at hpyth
          rw [← inner_conj_symm p (u k), ← inner_conj_symm m (u k), RCLike.norm_conj,
            RCLike.norm_conj] at hpyth
          simpa only [sq] using hpyth
        linarith
      have hw0 : ‖⟪u 2, p⟫_ℂ‖ ≤ 1 := by
        nlinarith [hparseval 2, norm_nonneg ⟪u 2, p⟫_ℂ, sq_nonneg ‖⟪u 2, m⟫_ℂ‖]
      have hw1 : ‖⟪u 2, m⟫_ℂ‖ ≤ 1 := by
        nlinarith [hparseval 2, norm_nonneg ⟪u 2, m⟫_ℂ, sq_nonneg ‖⟪u 2, p⟫_ℂ‖]
      calc ‖(-c * Complex.I) * (⟪u 0, p⟫_ℂ * ⟪u 1, p⟫_ℂ * ⟪u 2, p⟫_ℂ) +
              (c * Complex.I) * (⟪u 0, m⟫_ℂ * ⟪u 1, m⟫_ℂ * ⟪u 2, m⟫_ℂ)‖
          ≤ ‖(-c * Complex.I) * (⟪u 0, p⟫_ℂ * ⟪u 1, p⟫_ℂ * ⟪u 2, p⟫_ℂ)‖ +
              ‖(c * Complex.I) * (⟪u 0, m⟫_ℂ * ⟪u 1, m⟫_ℂ * ⟪u 2, m⟫_ℂ)‖ := norm_add_le _ _
        _ = (Real.sqrt 2)⁻¹ * (‖⟪u 0, p⟫_ℂ‖ * ‖⟪u 1, p⟫_ℂ‖ * ‖⟪u 2, p⟫_ℂ‖ +
              ‖⟪u 0, m⟫_ℂ‖ * ‖⟪u 1, m⟫_ℂ‖ * ‖⟪u 2, m⟫_ℂ‖) := by
            simp only [norm_mul, norm_neg, hnorm_c, Complex.norm_I, mul_one]; ring
        _ ≤ (Real.sqrt 2)⁻¹ * (‖⟪u 0, p⟫_ℂ‖ * ‖⟪u 1, p⟫_ℂ‖ +
              ‖⟪u 0, m⟫_ℂ‖ * ‖⟪u 1, m⟫_ℂ‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hsqrt_pos.le)
            exact add_le_add (mul_le_of_le_one_right (by positivity) hw0)
              (mul_le_of_le_one_right (by positivity) hw1)
        _ ≤ (Real.sqrt 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left
            (two_dim_cs_le_one (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
              (hparseval 0) (hparseval 1))
            (inv_nonneg.mpr hsqrt_pos.le)
        _ = (Real.sqrt 2)⁻¹ := mul_one _
    have hnormB : ⟪hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) (bTensor ℂ),
        hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) (bTensor ℂ)⟫_ℂ = 1 := by
      have hmp : ⟪m, p⟫_ℂ = 0 := by rw [← inner_conj_symm, hpm_orth, map_zero]
      have hpp : ⟪p, p⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hp_norm]; simp
      have hmm : ⟪m, m⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hm_norm]; simp
      simp only [hdecomp, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, inner_hilbertTensorEquiv_tprod, hpm_orth, hmp, hpp, hmm,
        Fin.prod_univ_three, mul_zero, mul_one, add_zero, zero_add, map_mul, map_neg,
        Complex.conj_I, hcs]
      linear_combination 2 * hc_sq - 2 * c * c * Complex.I_sq
    have hd := norm_inner_le_injective_mul_projective (bTensor ℂ) (bTensor ℂ)
    rw [hnormB, norm_one] at hd
    have hd' : 1 ≤ (Real.sqrt 2)⁻¹ * projectiveNorm (bTensor ℂ) :=
      hd.trans (mul_le_mul_of_nonneg_right hinj_le (apply_nonneg projectiveNorm _))
    have hmul := mul_le_mul_of_nonneg_left hd' hsqrt_pos.le
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at hmul

/-- Strict separation `‖B‖_π^ℂ < ‖B‖_π^ℝ` between complex and real projective norms
(`main.tex:569`, `fig:3-qubit-B-state-real`, `fig:3-qubit-B-state-complex`). -/
theorem projectiveNorm_bTensor_complex_lt_real :
    projectiveNorm (bTensor ℂ) < projectiveNorm (bTensor ℝ) := by
  rw [projectiveNorm_bTensor_complex, projectiveNorm_bTensor_real]
  have h : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- Key algebraic inequality for the injective norm of the 3-qubit W state:
`a b c' + a b' c + a' b c ≤ 2 / √3` on the product of 2D unit balls. -/
private theorem w_injective_ineq {a a' b b' c c' : ℝ}
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (h1 : a ^ 2 + a' ^ 2 ≤ 1) (h2 : b ^ 2 + b' ^ 2 ≤ 1) (h3 : c ^ 2 + c' ^ 2 ≤ 1) :
    (a * b * c' + a * b' * c + a' * b * c) ^ 2 ≤ 4 / 3 := by
  let t : ℝ := b' * c'
  have hb'1 : b' ≤ 1 := by nlinarith [sq_nonneg b]
  have hc'1 : c' ≤ 1 := by nlinarith [sq_nonneg c]
  have ht0 : 0 ≤ t := mul_nonneg hb' hc'
  have ht1 : t ≤ 1 := (mul_le_mul hb'1 hc'1 hc' zero_le_one).trans_eq (mul_one 1)
  have hbc_sq : (b * c) ^ 2 ≤ (1 - t) ^ 2 := by
    have hprod : b ^ 2 * c ^ 2 ≤ (1 - b' ^ 2) * (1 - c' ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (sq_nonneg c) (by nlinarith)
    have hsum : 2 * t ≤ b' ^ 2 + c' ^ 2 := by nlinarith [sq_nonneg (b' - c')]
    nlinarith
  have hbc_le : b * c ≤ 1 - t :=
    (sq_le_sq₀ (mul_nonneg hb hc) (sub_nonneg.mpr ht1)).mp hbc_sq
  have hmid : (b * c' + b' * c) ^ 2 + (b * c) ^ 2 ≤ 4 / 3 := by
    have hquad : (b * c' + b' * c) ^ 2 + (b * c) ^ 2 =
        b ^ 2 * (c ^ 2 + c' ^ 2) + b' ^ 2 * c ^ 2 + 2 * t * (b * c) := by
      dsimp only [t]; ring
    rw [hquad]
    have hterm1 : b ^ 2 * (c ^ 2 + c' ^ 2) ≤ 1 - b' ^ 2 := by
      calc b ^ 2 * (c ^ 2 + c' ^ 2) ≤ b ^ 2 * 1 := mul_le_mul_of_nonneg_left h3 (sq_nonneg b)
        _ = b ^ 2 := mul_one _
        _ ≤ 1 - b' ^ 2 := by linarith
    have hterm2 : b' ^ 2 * c ^ 2 ≤ b' ^ 2 * (1 - c' ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg b')
    have hterm3 : 2 * t * (b * c) ≤ 2 * t * (1 - t) :=
      mul_le_mul_of_nonneg_left hbc_le (by linarith)
    nlinarith [sq_nonneg (t - 1 / 3)]
  have hcs : (a * (b * c' + b' * c) + a' * (b * c)) ^ 2 ≤
      (a ^ 2 + a' ^ 2) * ((b * c' + b' * c) ^ 2 + (b * c) ^ 2) := by
    nlinarith [sq_nonneg (a * (b * c) - a' * (b * c' + b' * c))]
  have heq : a * b * c' + a * b' * c + a' * b * c = a * (b * c' + b' * c) + a' * (b * c) := by ring
  rw [heq]
  calc (a * (b * c' + b' * c) + a' * (b * c)) ^ 2
      ≤ (a ^ 2 + a' ^ 2) * ((b * c' + b' * c) ^ 2 + (b * c) ^ 2) := hcs
    _ ≤ 1 * (4 / 3) := mul_le_mul h1 hmid (by positivity) zero_le_one
    _ = 4 / 3 := one_mul _

/-- Exact complex injective norm `‖W‖_ε^ℂ = 2/3` (`fig:3-qubit-W-state-complex`). -/
theorem injectiveNorm_wTensor_complex : injectiveNorm (wTensor ℂ) = 2 / 3 := by
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine le_antisymm ?_ ?_
  · rw [injectiveNorm_eq_sSup_inner]
    refine csSup_le ⟨_, 0, fun _ ↦ by simp, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [wTensor, map_smul, map_add, map_add, inner_smul_right, inner_add_right, inner_add_right,
      inner_tprod_basisTprod, inner_tprod_basisTprod, inner_tprod_basisTprod, norm_mul,
      RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    set S := ‖(u 0).ofLp 0‖ * ‖(u 1).ofLp 0‖ * ‖(u 2).ofLp 1‖ +
      ‖(u 0).ofLp 0‖ * ‖(u 1).ofLp 1‖ * ‖(u 2).ofLp 0‖ +
      ‖(u 0).ofLp 1‖ * ‖(u 1).ofLp 0‖ * ‖(u 2).ofLp 0‖
    have htri : ‖starRingEnd ℂ ((u 0).ofLp 0) * starRingEnd ℂ ((u 1).ofLp 0) *
            starRingEnd ℂ ((u 2).ofLp 1) +
          starRingEnd ℂ ((u 0).ofLp 0) * starRingEnd ℂ ((u 1).ofLp 1) *
            starRingEnd ℂ ((u 2).ofLp 0) +
          starRingEnd ℂ ((u 0).ofLp 1) * starRingEnd ℂ ((u 1).ofLp 0) *
            starRingEnd ℂ ((u 2).ofLp 0)‖ ≤ S := by
      have h1 := norm_add_le
        (starRingEnd ℂ ((u 0).ofLp 0) * starRingEnd ℂ ((u 1).ofLp 0) *
          starRingEnd ℂ ((u 2).ofLp 1) +
         starRingEnd ℂ ((u 0).ofLp 0) * starRingEnd ℂ ((u 1).ofLp 1) *
          starRingEnd ℂ ((u 2).ofLp 0))
        (starRingEnd ℂ ((u 0).ofLp 1) * starRingEnd ℂ ((u 1).ofLp 0) *
          starRingEnd ℂ ((u 2).ofLp 0))
      have h2 := norm_add_le
        (starRingEnd ℂ ((u 0).ofLp 0) * starRingEnd ℂ ((u 1).ofLp 0) *
          starRingEnd ℂ ((u 2).ofLp 1))
        (starRingEnd ℂ ((u 0).ofLp 0) * starRingEnd ℂ ((u 1).ofLp 1) *
          starRingEnd ℂ ((u 2).ofLp 0))
      simp only [norm_mul, RCLike.norm_conj] at h1 h2
      dsimp only [S]
      linarith
    have hS_sq : S ^ 2 ≤ 4 / 3 :=
      w_injective_ineq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (norm_sq_add_norm_sq_le_one (hu 0)) (norm_sq_add_norm_sq_le_one (hu 1))
        (norm_sq_add_norm_sq_le_one (hu 2))
    have hprod_sq : ((Real.sqrt 3)⁻¹ * S) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linarith
    have hprod_le : (Real.sqrt 3)⁻¹ * S ≤ 2 / 3 :=
      (sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) (by positivity))
        (by norm_num)).mp hprod_sq
    exact (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hsqrt_pos.le)).trans hprod_le
  · let v : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![((Real.sqrt (2 / 3) : ℝ) : ℂ), ((Real.sqrt (1 / 3) : ℝ) : ℂ)]
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    rw [injectiveNorm_eq_sSup_inner]
    refine le_csSup ?_ ⟨fun _ ↦ v, fun _ ↦ hv_norm.le, ?_⟩
    · refine ⟨‖hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) (wTensor ℂ)‖, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      calc ‖⟪hilbertTensorEquiv _ (⨂ₜ[ℂ] i, u i), hilbertTensorEquiv _ (wTensor ℂ)⟫_ℂ‖
          ≤ ‖hilbertTensorEquiv _ (⨂ₜ[ℂ] i, u i)‖ * ‖hilbertTensorEquiv _ (wTensor ℂ)‖ :=
            norm_inner_le_norm _ _
        _ ≤ 1 * ‖hilbertTensorEquiv _ (wTensor ℂ)‖ := by
            rw [norm_hilbertTensorEquiv_tprod]
            exact mul_le_mul_of_nonneg_right
              (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hu i)) (norm_nonneg _)
        _ = ‖hilbertTensorEquiv _ (wTensor ℂ)‖ := one_mul _
    · rw [wTensor, map_smul, map_add, map_add, inner_smul_right, inner_add_right, inner_add_right,
        inner_tprod_basisTprod, inner_tprod_basisTprod, inner_tprod_basisTprod]
      simp only [Fin.prod_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.conj_ofReal,
        RCLike.ofReal_eq_complex_ofReal]
      have hr : (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (2 / 3) : ℝ) : ℂ) * ((Real.sqrt (2 / 3) : ℝ) : ℂ) *
                ((Real.sqrt (1 / 3) : ℝ) : ℂ) +
              ((Real.sqrt (2 / 3) : ℝ) : ℂ) * ((Real.sqrt (1 / 3) : ℝ) : ℂ) *
                ((Real.sqrt (2 / 3) : ℝ) : ℂ) +
              ((Real.sqrt (1 / 3) : ℝ) : ℂ) * ((Real.sqrt (2 / 3) : ℝ) : ℂ) *
                ((Real.sqrt (2 / 3) : ℝ) : ℂ)) = ((2 / 3 : ℝ) : ℂ) := by
        norm_cast
        have h1 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 :=
          Real.mul_self_sqrt (by norm_num)
        have h2 : (Real.sqrt 3)⁻¹ * Real.sqrt (1 / 3) = 1 / 3 := by
          rw [one_div, Real.sqrt_inv, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
        have h3 : Real.sqrt (2 / 3) * Real.sqrt (1 / 3) * Real.sqrt (2 / 3) =
            (Real.sqrt (2 / 3) * Real.sqrt (2 / 3)) * Real.sqrt (1 / 3) := by ring
        have h4 : Real.sqrt (1 / 3) * Real.sqrt (2 / 3) * Real.sqrt (2 / 3) =
            (Real.sqrt (2 / 3) * Real.sqrt (2 / 3)) * Real.sqrt (1 / 3) := by ring
        rw [h3, h4, h1]
        linear_combination 2 * h2
      rw [hr, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

/-- Exact complex projective norm `‖W‖_π^ℂ = 3/2` (`fig:3-qubit-W-state-complex`,
`main.tex:569`). -/
theorem projectiveNorm_wTensor_complex : projectiveNorm (wTensor ℂ) = 3 / 2 := by
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  have hω_norm : ‖ω‖ = 1 := by
    have hsq : ‖ω‖ ^ 2 = 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hω3 : ω ^ 3 = 1 := by
    apply Complex.ext
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, ω, Complex.one_re]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, ω, Complex.one_im]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
  have hω_sum : 1 + ω + ω ^ 2 = 0 := by
    apply Complex.ext
    · simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re, ω]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    · simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im, ω]
      ring
  let a : ℂ := ((Real.sqrt (2 / 3) : ℝ) : ℂ)
  let b : ℂ := ((Real.sqrt (1 / 3) : ℝ) : ℂ)
  let v : Fin 3 → EuclideanSpace ℂ (Fin 2) :=
    fun k ↦ WithLp.toLp 2 ![a, ω ^ (k : ℕ) * b]
  have hv_norm : ∀ k : Fin 3, ‖v k‖ = 1 := fun k ↦ by
    have hsq : ‖v k‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [v, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        norm_mul, norm_pow, hω_norm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hdecomp : wTensor ℂ =
      ∑ k : Fin 3, (((2⁻¹ : ℝ) : ℂ) * ω ^ (2 * (k : ℕ))) • (⨂ₜ[ℂ] _ : Fin 3, v k) := by
    apply (hilbertTensorEquiv (𝕜 := ℂ) (fun _ : Fin 3 ↦ Fin 2)).injective
    ext f
    simp only [wTensor, map_smul, map_add, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, hilbertTensorEquiv_basisTprod_apply, hilbertTensorEquiv_tprod_apply,
      Fin.sum_univ_three, Fin.prod_univ_three, RCLike.ofReal_eq_complex_ofReal]
    have ha2 : a * a = ((2 / 3 : ℝ) : ℂ) := by
      dsimp only [a]; norm_cast; exact Real.mul_self_sqrt (by norm_num)
    have hb_eq : (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) = b := by
      dsimp only [b]; norm_cast; rw [one_div, Real.sqrt_inv]
    have h2inv : ((2⁻¹ : ℝ) : ℂ) = 2⁻¹ := by norm_num
    have h23 : ((2 / 3 : ℝ) : ℂ) = 2 / 3 := by norm_num
    have hf0 : f 0 = 0 ∨ f 0 = 1 := by omega
    have hf1 : f 1 = 0 ∨ f 1 = 1 := by omega
    have hf2 : f 2 = 0 ∨ f 2 = 1 := by omega
    rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1 <;> rcases hf2 with h2 | h2
    all_goals
      have hf : f = ![f 0, f 1, f 2] := by ext i; fin_cases i <;> rfl
      rw [hf, h0, h1, h2]
      have h22 : (2 : ℕ) * 2 = 4 := rfl
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Fin.val_zero, Fin.val_one, Fin.val_two,
        mul_zero, mul_one, pow_zero, pow_one, one_mul, h22, h2inv, hb_eq, ↓reduceIte,
        show (![0, 0, 0] : Fin 3 → Fin 2) ≠ ![0, 0, 1] from by decide,
        show (![0, 0, 0] : Fin 3 → Fin 2) ≠ ![0, 1, 0] from by decide,
        show (![0, 0, 0] : Fin 3 → Fin 2) ≠ ![1, 0, 0] from by decide,
        show (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![0, 1, 0] from by decide,
        show (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![1, 0, 0] from by decide,
        show (![0, 1, 0] : Fin 3 → Fin 2) ≠ ![0, 0, 1] from by decide,
        show (![0, 1, 0] : Fin 3 → Fin 2) ≠ ![1, 0, 0] from by decide,
        show (![0, 1, 1] : Fin 3 → Fin 2) ≠ ![0, 0, 1] from by decide,
        show (![0, 1, 1] : Fin 3 → Fin 2) ≠ ![0, 1, 0] from by decide,
        show (![0, 1, 1] : Fin 3 → Fin 2) ≠ ![1, 0, 0] from by decide,
        show (![1, 0, 0] : Fin 3 → Fin 2) ≠ ![0, 0, 1] from by decide,
        show (![1, 0, 0] : Fin 3 → Fin 2) ≠ ![0, 1, 0] from by decide,
        show (![1, 0, 1] : Fin 3 → Fin 2) ≠ ![0, 0, 1] from by decide,
        show (![1, 0, 1] : Fin 3 → Fin 2) ≠ ![0, 1, 0] from by decide,
        show (![1, 0, 1] : Fin 3 → Fin 2) ≠ ![1, 0, 0] from by decide,
        show (![1, 1, 0] : Fin 3 → Fin 2) ≠ ![0, 0, 1] from by decide,
        show (![1, 1, 0] : Fin 3 → Fin 2) ≠ ![0, 1, 0] from by decide,
        show (![1, 1, 0] : Fin 3 → Fin 2) ≠ ![1, 0, 0] from by decide,
        show (![1, 1, 1] : Fin 3 → Fin 2) ≠ ![0, 0, 1] from by decide,
        show (![1, 1, 1] : Fin 3 → Fin 2) ≠ ![0, 1, 0] from by decide,
        show (![1, 1, 1] : Fin 3 → Fin 2) ≠ ![1, 0, 0] from by decide]
      first
      | linear_combination -(2⁻¹ * a ^ 3) * hω_sum - (2⁻¹ * a ^ 3 * ω) * hω3
      | linear_combination -(3 / 2 * b) * (ha2.trans h23) -
          (2⁻¹ * a ^ 2 * b * (2 + ω ^ 3)) * hω3
      | linear_combination -(2⁻¹ * a * b ^ 2) * hω_sum -
          (2⁻¹ * a * b ^ 2 * (ω + ω ^ 2 + ω ^ 5)) * hω3
      | linear_combination -(2⁻¹ * b ^ 3) * hω_sum -
          (2⁻¹ * b ^ 3 * (ω + ω ^ 2 + ω ^ 4 + ω ^ 7)) * hω3
  refine le_antisymm ?_ ?_
  · rw [hdecomp]
    refine (projectiveNorm_sum_smul_tprod_le _ _).trans_eq ?_
    simp [norm_pow, hω_norm, hv_norm]
    norm_num
  · have hnormW : ⟪hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) (wTensor ℂ),
        hilbertTensorEquiv (fun _ : Fin 3 ↦ Fin 2) (wTensor ℂ)⟫_ℂ = 1 := by
      rw [wTensor, map_smul, map_add, map_add, inner_smul_left, inner_smul_right,
        inner_add_left, inner_add_left]
      simp only [inner_add_right, inner_basisTprod_basisTprod, RCLike.ofReal_eq_complex_ofReal,
        Complex.conj_ofReal]
      have hne01 : (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![0, 1, 0] := by decide
      have hne02 : (![0, 0, 1] : Fin 3 → Fin 2) ≠ ![1, 0, 0] := by decide
      have hne12 : (![0, 1, 0] : Fin 3 → Fin 2) ≠ ![1, 0, 0] := by decide
      simp only [↓reduceIte, hne01, hne01.symm, hne02, hne02.symm, hne12, hne12.symm,
        add_zero, zero_add]
      norm_cast
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hd := norm_inner_le_injective_mul_projective (wTensor ℂ) (wTensor ℂ)
    rw [hnormW, norm_one, injectiveNorm_wTensor_complex] at hd
    linarith

/-- Strict separation `‖W‖_π^ℂ < ‖W‖_π^ℝ` between complex and real projective norms
(`main.tex:569`, `fig:3-qubit-W-state-real`, `fig:3-qubit-W-state-complex`). -/
theorem projectiveNorm_wTensor_complex_lt_real :
    projectiveNorm (wTensor ℂ) < projectiveNorm (wTensor ℝ) := by
  rw [projectiveNorm_wTensor_complex, projectiveNorm_wTensor_real]
  have h : Real.sqrt (9 / 4) < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h94 : Real.sqrt (9 / 4) = 3 / 2 := by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

end RealVsComplexSeparation

end Papers.arxiv_2508_07933
