

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Morotti, Davide Evangelista, Andrea
   Sebastiani, Elena Loli Piccolomini, "Adaptive Weighted Total Variation boosted by learning
   techniques in few-view tomographic imaging", arXiv:2501.09845v1,
   https://arxiv.org/abs/2501.09845v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09845.Optimality

/-!
# Ray-Sum Assumption (A.1) Verification and Subdifferential / Optimality Counterexamples

This module proves the nonnegative CT ray-sum verification of Assumption (A.1) and establishes
compiling Lean 4 counterexamples for the TV subdifferential, KKT optimality, and fidelity-factor
discrepancies in `arXiv:2501.09845v1`. (Unicity and stability counterexamples live in
`Papers.arxiv_2501_09845.StabilityErrata`.)

## Main declarations

* `Papers.arxiv_2501_09845.ker_inter_gradOp_eq_bot_of_nonneg_weights` and
  `Papers.arxiv_2501_09845.ker_inter_gradOp_eq_bot_of_ray_sum` — nonnegative CT forward
  operators together with constant-image `ker D` satisfy Assumption (A.1).
* `Papers.arxiv_2501_09845.counterexample_tv_gradient_not_necessity` and
  `Papers.arxiv_2501_09845.counterexample_tv_gradient_not_sufficiency` — counterexamples to the
  `(c, c)` box characterization of `∂ TV(x)` in Lemma 3 and Appendix A.2.
* `Papers.arxiv_2501_09845.counterexample_regularizer_subdiff_hadamard` — counterexample to
  `∂ R_{Ψ,δ}(x) = w ⊙ ∂ TV(x)` (Equation (3.8)).
* `Papers.arxiv_2501_09845.counterexample_optimality_boundary` and
  `Papers.arxiv_2501_09845.counterexample_optimality_interior_hadamard` — counterexamples to
  Lemma 4 both at nonnegative boundary points (missing normal cone `ν`) and on
  interior points (misplaced `w ⊙ D^T g`).
* `Papers.arxiv_2501_09845.counterexample_2_model_cp_half_factor` — mismatch between the
  `1 / 2` fidelity factor in Equation (2.9) and `weightedTVObj` (Equation (2.7)).

## Source correspondence

* Section 2 (`2_model.tex`): Equation (2.9) (`counterexample_2_model_cp_half_factor`).
* Section 3 (`4_well-posedness.tex`): Equation (3.1) (`ker_inter_gradOp_eq_bot_of_ray_sum`),
  Lemma 3 (`counterexample_tv_gradient_not_necessity`,
  `counterexample_tv_gradient_not_sufficiency`),
  Equation (3.8) (`counterexample_regularizer_subdiff_hadamard`), and Lemma 4
  (`counterexample_optimality_boundary`, `counterexample_optimality_interior_hadamard`).
* Appendix A.2 (`7_appendix_proof.tex`): `counterexample_tv_gradient_not_necessity`,
  `counterexample_tv_gradient_not_sufficiency`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2501_09845

/-! ### Nonnegative CT Ray-Sum Verification of `(A.1)` -/

section RaySumCondition

/-- Any forward operator represented by non-negative weights with at least one strictly positive
entry satisfies `ker K ⊓ ker (gradOp D_h D_v) = ⊥` whenever `ker (gradOp D_h D_v)` consists only
of constant vectors. -/
theorem ker_inter_gradOp_eq_bot_of_nonneg_weights {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (A : Fin m → Fin n → ℝ)
    (hA_nn : ∀ i j, 0 ≤ A i j)
    (hA_pos : ∃ i₀ j₀, 0 < A i₀ j₀)
    (hK : ∀ x i, K x i = ∑ j : Fin n, A i j * x j)
    (hkerD : ∀ x ∈ LinearMap.ker (gradOp D_h D_v), ∃ c : ℝ, ∀ j : Fin n, x j = c) :
    LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hxK, hxD⟩
  obtain ⟨c, hc⟩ := hkerD x hxD
  obtain ⟨i₀, j₀, hpos⟩ := hA_pos
  have hsum_pos : 0 < ∑ j : Fin n, A i₀ j :=
    Finset.sum_pos' (fun j _ ↦ hA_nn i₀ j) ⟨j₀, Finset.mem_univ j₀, hpos⟩
  have hKx0 : K x i₀ = 0 := by
    have hxK0 : K x = 0 := LinearMap.mem_ker.1 hxK
    simp [hxK0]
  have hmul : (∑ j : Fin n, A i₀ j) * c = 0 := by
    calc
      (∑ j : Fin n, A i₀ j) * c = ∑ j : Fin n, A i₀ j * c := Finset.sum_mul ..
      _ = ∑ j : Fin n, A i₀ j * x j := Finset.sum_congr rfl fun j _ ↦ by rw [hc j]
      _ = K x i₀ := (hK x i₀).symm
      _ = 0 := hKx0
  have hc0 : c = 0 := (mul_eq_zero.1 hmul).resolve_left hsum_pos.ne'
  rw [Submodule.mem_bot]
  ext j
  simp [hc j, hc0]

/-- Ray-sum CT specialization `(K x) i = ∑ j ∈ L i, x j`: if some ray trajectory `L i₀` is
nonempty and `ker (gradOp D_h D_v)` consists of constant vectors, then
`ker K ⊓ ker (gradOp D_h D_v) = ⊥`. -/
theorem ker_inter_gradOp_eq_bot_of_ray_sum {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (L : Fin m → Finset (Fin n))
    (hL : ∃ i₀, (L i₀).Nonempty)
    (hK : ∀ x i, K x i = ∑ j ∈ L i, x j)
    (hkerD : ∀ x ∈ LinearMap.ker (gradOp D_h D_v), ∃ c : ℝ, ∀ j : Fin n, x j = c) :
    LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥ := by
  let A : Fin m → Fin n → ℝ := fun i j ↦ if j ∈ L i then 1 else 0
  have hA_nn : ∀ i j, 0 ≤ A i j := fun i j ↦ by by_cases h : j ∈ L i <;> simp [A, h]
  obtain ⟨i₀, j₀, hj₀⟩ := hL
  have hA_pos : ∃ i j, 0 < A i j := ⟨i₀, j₀, by simp [A, hj₀]⟩
  have hKA : ∀ x i, K x i = ∑ j : Fin n, A i j * x j := fun x i ↦ by
    rw [hK x i]
    simp only [A, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  exact ker_inter_gradOp_eq_bot_of_nonneg_weights K D_h D_v A hA_nn hA_pos hKA hkerD

end RaySumCondition

/-! ### Helper Concrete Difference and Tomographic Operators -/

section ConcreteOperators

private def mkEuc1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![a]

private def mkEuc2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private def mkEuc3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, b, c]

private def mkEuc4 (a b c d : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![a, b, c, d]

private def fwdDiff1D2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := mkEuc2 (x 1 - x 0) 0
  map_add' x y := by ext i; fin_cases i <;> simp [mkEuc2]; ring
  map_smul' c x := by ext i; fin_cases i <;> simp [mkEuc2]; ring

private def fwdDiff1D3 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := mkEuc3 (x 1 - x 0) (x 2 - x 1) 0
  map_add' x y := by ext i; fin_cases i <;> simp [mkEuc3] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [mkEuc3] <;> ring

private def fwdDiff2x2H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := mkEuc4 (x 1 - x 0) 0 (x 3 - x 2) 0
  map_add' x y := by ext i; fin_cases i <;> simp [mkEuc4] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [mkEuc4] <;> ring

private def fwdDiff2x2V : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := mkEuc4 (x 2 - x 0) (x 3 - x 1) 0 0
  map_add' x y := by ext i; fin_cases i <;> simp [mkEuc4] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [mkEuc4] <;> ring

private def raySum1x2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := mkEuc1 (x 0 + x 1)
  map_add' x y := by ext i; fin_cases i; simp [mkEuc1]; ring
  map_smul' c x := by ext i; fin_cases i; simp [mkEuc1]; ring

private def ct2x3 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := mkEuc2 (x 0 + x 2) (x 1)
  map_add' x y := by ext i; fin_cases i <;> simp [mkEuc2]; ring
  map_smul' c x := by ext i; fin_cases i <;> simp [mkEuc2]; ring

private lemma ker_fwdDiff1D3_const
    (D_v : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ LinearMap.ker (gradOp fwdDiff1D3 D_v)) :
    ∃ c : ℝ, ∀ j : Fin 3, x j = c := by
  obtain ⟨hh, _⟩ := (mem_ker_gradOp_iff fwdDiff1D3 D_v).1 hx
  have h1 : x 1 = x 0 := sub_eq_zero.1 <| by
    simpa [fwdDiff1D3, mkEuc3] using congr_arg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hh
  have h2 : x 2 = x 1 := sub_eq_zero.1 <| by
    simpa [fwdDiff1D3, mkEuc3] using congr_arg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hh
  refine ⟨x 0, fun j ↦ ?_⟩
  fin_cases j <;> simp [h1, h2]

private lemma ker_ct2x3_fwdDiff1D3_eq_bot
    (D_v : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    LinearMap.ker ct2x3 ⊓ LinearMap.ker (gradOp fwdDiff1D3 D_v) = ⊥ :=
  ker_inter_gradOp_eq_bot_of_ray_sum ct2x3 fwdDiff1D3 D_v
    (fun i ↦ if i = 0 then {0, 2} else {1}) ⟨0, ⟨0, by simp⟩⟩
    (fun x i ↦ by fin_cases i <;> simp [ct2x3, mkEuc2]) (ker_fwdDiff1D3_const D_v)

private lemma lipschitz_mkEuc_const {m n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (fun _ : EuclideanSpace ℝ (Fin m) ↦ v) ∈ reconstructorSet m n := by
  rw [mem_reconstructorSet_iff]
  exact ⟨0, LipschitzWith.const' v⟩

end ConcreteOperators

/-! ### Disproofs of TV Gradient, Regularizer Subdifferential, and Optimality Errata -/

section SubdiffAndOptimalityErrata

/-- Necessity counterexample to the equal-component `(c, c)` subdifferential box description of
`tvFunctional`: on standard `2 × 2` forward differences at `x = 0`, there exists `v ∈ ∂ TV(0)` not
equal to `(gradOp D_h D_v)† g` for any `g` satisfying `g (Sum.inl i) = c ∧ g (Sum.inr i) = c` on
zero-gradient pixels. -/
theorem counterexample_tv_gradient_not_necessity :
    ∃ (n : ℕ) (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (x v : EuclideanSpace ℝ (Fin n)),
      v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (tvFunctional D_h D_v z : EReal)) x ∧
      ∀ (c : ℝ) (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)),
        (∀ i ∈ zeroGradIndices D_h D_v x, g (Sum.inl i) = c ∧ g (Sum.inr i) = c) →
        (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint g ≠ v := by
  let gTrue : EuclideanSpace ℝ (Fin 4 ⊕ Fin 4) :=
    gradPair (mkEuc4 1 0 0 0) (0 : EuclideanSpace ℝ (Fin 4))
  let v : EuclideanSpace ℝ (Fin 4) :=
    (LinearMap.toContinuousLinearMap (gradOp fwdDiff2x2H fwdDiff2x2V)).adjoint gTrue
  refine ⟨4, fwdDiff2x2H, fwdDiff2x2V, 0, v, ?_, ?_⟩
  · rw [mem_subdifferential_tvFunctional_iff]
    refine ⟨gTrue, rfl, fun i ↦ ⟨fun hi ↦ ?_, fun _ ↦ ?_⟩⟩
    · simp [gradMag_zero] at hi
    · fin_cases i <;> simp [gTrue, mkEuc4]
  · intro c g hg heq
    have hmem : ∀ i : Fin 4, i ∈ zeroGradIndices fwdDiff2x2H fwdDiff2x2V 0 := fun i ↦ by
      simp [mem_zeroGradIndices_iff, gradMag_zero]
    have hgc : ∀ i : Fin 4, g (Sum.inl i) = c ∧ g (Sum.inr i) = c := fun i ↦ hg i (hmem i)
    let e₁ : EuclideanSpace ℝ (Fin 4) := mkEuc4 0 1 0 0
    have hlhs : ⟪(LinearMap.toContinuousLinearMap (gradOp fwdDiff2x2H fwdDiff2x2V)).adjoint g,
        e₁⟫ = 0 := by
      rw [inner_adjoint_gradOp_left, Fin.sum_univ_four]
      simp only [hgc 0, hgc 1, hgc 2, hgc 3, fwdDiff2x2H, fwdDiff2x2V, LinearMap.coe_mk,
        AddHom.coe_mk, e₁, mkEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hrhs : ⟪v, e₁⟫ = 1 := by
      rw [inner_adjoint_gradOp_left, Fin.sum_univ_four]
      simp [gTrue, gradPair_apply_inl, gradPair_apply_inr, fwdDiff2x2H, fwdDiff2x2V, e₁, mkEuc4]
    have h01 : (0 : ℝ) = 1 := by rw [← hlhs, heq, hrhs]
    norm_num at h01

/-- Sufficiency counterexample to the equal-component `(c, c)` subdifferential box description of
`tvFunctional`: on standard `2 × 2` forward differences at `x = 0`, choosing constant components
`c = 1 ∈ [-1, 1]` yields `(gradOp D_h D_v)† g ∉ ∂ TV(0)`. -/
theorem counterexample_tv_gradient_not_sufficiency :
    ∃ (n : ℕ) (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)),
      c ∈ Set.Icc (-1 : ℝ) 1 ∧
      (∀ i ∈ zeroGradIndices D_h D_v x, g (Sum.inl i) = c ∧ g (Sum.inr i) = c) ∧
      (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint g ∉
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (tvFunctional D_h D_v z : EReal)) x := by
  let g : EuclideanSpace ℝ (Fin 4 ⊕ Fin 4) :=
    gradPair (mkEuc4 1 1 1 1) (mkEuc4 1 1 1 1)
  refine ⟨4, fwdDiff2x2H, fwdDiff2x2V, 0, 1, g, ⟨by norm_num, le_rfl⟩, ?_, ?_⟩
  · intro i _
    fin_cases i <;> simp [g, mkEuc4]
  · intro hmem
    rw [TauCeti.mem_subdifferential_coe_iff] at hmem
    let z : EuclideanSpace ℝ (Fin 4) := mkEuc4 0 1 1 1
    have hz := hmem z
    have htv0 : tvFunctional fwdDiff2x2H fwdDiff2x2V 0 = 0 := tvFunctional_zero _ _
    have htvz : tvFunctional fwdDiff2x2H fwdDiff2x2V z = √2 := by
      rw [tvFunctional_def, Fin.sum_univ_four]
      have h0 : gradMag fwdDiff2x2H fwdDiff2x2V z 0 = √2 := by
        rw [gradMag_apply]; norm_num [fwdDiff2x2H, fwdDiff2x2V, z, mkEuc4]
      have h1 : gradMag fwdDiff2x2H fwdDiff2x2V z 1 = 0 := by
        rw [gradMag_apply]; norm_num [fwdDiff2x2H, fwdDiff2x2V, z, mkEuc4]
      have h2 : gradMag fwdDiff2x2H fwdDiff2x2V z 2 = 0 := by
        rw [gradMag_apply]; norm_num [fwdDiff2x2H, fwdDiff2x2V, z, mkEuc4]
      have h3 : gradMag fwdDiff2x2H fwdDiff2x2V z 3 = 0 := by
        rw [gradMag_apply]; norm_num [fwdDiff2x2H, fwdDiff2x2V, z, mkEuc4]
      rw [h0, h1, h2, h3]
      ring
    have hin : innerₗ (EuclideanSpace ℝ (Fin 4)) (z - 0)
        ((LinearMap.toContinuousLinearMap (gradOp fwdDiff2x2H fwdDiff2x2V)).adjoint g) = 2 := by
      rw [innerₗ_apply_apply, sub_zero, real_inner_comm, inner_adjoint_gradOp_left,
        Fin.sum_univ_four]
      norm_num [g, gradPair_apply_inl, gradPair_apply_inr, fwdDiff2x2H, fwdDiff2x2V, z, mkEuc4]
    rw [htv0, htvz, hin] at hz
    have hlt : √2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith

/-- Disproof of the Hadamard-product subdifferential claim `∂ R_{Ψ,δ}(x) = w ⊙ ∂ TV(x)`: on `1 × 2`
forward differences with non-constant weights `w = (w₀, 1)` (`w₀ < 1`), `∂ R_{Ψ,δ}(x)` and
`{w ⊙ v | v ∈ ∂ TV(x)}` are disjoint. -/
theorem counterexample_regularizer_subdiff_hadamard :
    ∃ (m n : ℕ) (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (η p : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)),
      0 < η ∧ 0 < p ∧ p < 1 ∧ Ψ ∈ reconstructorSet m n ∧
      (∃ r ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (weightedTVReg D_h D_v η p Ψ y z : EReal)) x,
        ∀ v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (tvFunctional D_h D_v z : EReal)) x,
          r ≠ WithLp.toLp 2 (fun i ↦ adaptiveWeights D_h D_v η p (Ψ y) i * v i)) ∧
      (∃ v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (tvFunctional D_h D_v z : EReal)) x,
        WithLp.toLp 2 (fun i ↦ adaptiveWeights D_h D_v η p (Ψ y) i * v i) ∉
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (weightedTVReg D_h D_v η p Ψ y z : EReal)) x) := by
  let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ mkEuc2 0 1
  let y : EuclideanSpace ℝ (Fin 1) := 0
  let x : EuclideanSpace ℝ (Fin 2) := mkEuc2 0 1
  let w : EuclideanSpace ℝ (Fin 2) := adaptiveWeights fwdDiff1D2 0 1 (1 / 2) (Ψ y)
  let g0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := gradPair (mkEuc2 1 0) 0
  let r : EuclideanSpace ℝ (Fin 2) :=
    (LinearMap.toContinuousLinearMap (gradOp fwdDiff1D2 0)).adjoint (diagWeightOp w g0)
  let v0 : EuclideanSpace ℝ (Fin 2) :=
    (LinearMap.toContinuousLinearMap (gradOp fwdDiff1D2 0)).adjoint g0
  have hgx0 : gradMag fwdDiff1D2 0 x 0 = 1 := by
    rw [gradMag_apply]; norm_num [fwdDiff1D2, x, mkEuc2]
  have hgx1 : gradMag fwdDiff1D2 0 x 1 = 0 := by
    rw [gradMag_apply]; norm_num [fwdDiff1D2, x, mkEuc2]
  have hw0_lt : w 0 < 1 := by
    have hspec := adaptiveWeights_mem_Ioc_and_eq_one_iff fwdDiff1D2 (0 : _ →ₗ[ℝ] _)
      one_pos (by norm_num : (1 / 2 : ℝ) < 1) (Ψ y)
    refine lt_of_le_of_ne (hspec.1 0).2 fun h1 ↦ ?_
    have hg : gradMag fwdDiff1D2 0 (Ψ y) 0 = 0 := (hspec.2 0).1 h1
    rw [gradMag_apply] at hg
    norm_num [Ψ, fwdDiff1D2, mkEuc2] at hg
  have hr_sum0 : ∀ s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (weightedTVReg fwdDiff1D2 0 1 (1 / 2) Ψ y z : EReal)) x,
      s 0 + s 1 = 0 := by
    intro s hs
    rw [TauCeti.mem_subdifferential_coe_iff] at hs
    have hshift : ∀ t : ℝ,
        weightedTVReg fwdDiff1D2 0 1 (1 / 2) Ψ y (x + mkEuc2 t t) =
          weightedTVReg fwdDiff1D2 0 1 (1 / 2) Ψ y x := fun t ↦ by
      rw [weightedTVReg_def, weightedTVReg_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      fin_cases i <;> · rw [gradMag_apply, gradMag_apply]; simp [fwdDiff1D2, x, mkEuc2]
    have h1 := hs (x + mkEuc2 1 1)
    have h2 := hs (x + mkEuc2 (-1) (-1))
    rw [hshift 1] at h1
    rw [hshift (-1)] at h2
    have hin1 : innerₗ (EuclideanSpace ℝ (Fin 2)) ((x + mkEuc2 1 1) - x) s = s 0 + s 1 := by
      rw [add_sub_cancel_left, innerₗ_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [mkEuc2]
    have hin2 : innerₗ (EuclideanSpace ℝ (Fin 2)) ((x + mkEuc2 (-1) (-1)) - x) s =
        -(s 0 + s 1) := by
      rw [add_sub_cancel_left, innerₗ_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [mkEuc2]; ring
    rw [hin1] at h1; rw [hin2] at h2; linarith
  have hv_coord : ∀ v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (tvFunctional fwdDiff1D2 0 z : EReal)) x, v 0 = -1 ∧ v 1 = 1 := by
    intro v hv
    rw [mem_subdifferential_tvFunctional_iff] at hv
    rcases hv with ⟨g, rfl, hg⟩
    have hg0 : g (Sum.inl 0) = 1 := by
      have hfst := ((hg 0).1 (by rw [hgx0]; exact one_ne_zero)).1
      rw [hgx0, div_one] at hfst
      simpa [fwdDiff1D2, x, mkEuc2] using hfst
    have he0 : ⟪(LinearMap.toContinuousLinearMap (gradOp fwdDiff1D2 0)).adjoint g,
        mkEuc2 1 0⟫ = -1 := by
      rw [inner_adjoint_gradOp_left, Fin.sum_univ_two]; simp [hg0, fwdDiff1D2, mkEuc2]
    have he1 : ⟪(LinearMap.toContinuousLinearMap (gradOp fwdDiff1D2 0)).adjoint g,
        mkEuc2 0 1⟫ = 1 := by
      rw [inner_adjoint_gradOp_left, Fin.sum_univ_two]; simp [hg0, fwdDiff1D2, mkEuc2]
    exact ⟨by simpa [PiLp.inner_apply, Fin.sum_univ_two, mkEuc2] using he0,
      by simpa [PiLp.inner_apply, Fin.sum_univ_two, mkEuc2] using he1⟩
  have hr_mem : r ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (weightedTVReg fwdDiff1D2 0 1 (1 / 2) Ψ y z : EReal)) x := by
    rw [mem_subdifferential_weightedTVReg_iff _ _ one_pos]
    refine ⟨g0, rfl, fun i ↦ ⟨fun hi ↦ ?_, fun _ ↦ ?_⟩⟩
    · fin_cases i
      · simp [g0, fwdDiff1D2, x, mkEuc2]
      · exact False.elim (hi hgx1)
    · fin_cases i <;> simp [g0, mkEuc2]
  have hv0_mem : v0 ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (tvFunctional fwdDiff1D2 0 z : EReal)) x := by
    rw [mem_subdifferential_tvFunctional_iff]
    refine ⟨g0, rfl, fun i ↦ ⟨fun hi ↦ ?_, fun _ ↦ ?_⟩⟩
    · fin_cases i
      · simp [g0, fwdDiff1D2, x, mkEuc2]
      · exact False.elim (hi hgx1)
    · fin_cases i <;> simp [g0, mkEuc2]
  have hw1 : w 1 = 1 := by
    have hspec := adaptiveWeights_mem_Ioc_and_eq_one_iff fwdDiff1D2 (0 : _ →ₗ[ℝ] _)
      one_pos (by norm_num : (1 / 2 : ℝ) < 1) (Ψ y)
    refine (hspec.2 1).2 ?_
    rw [gradMag_apply]; simp [Ψ, fwdDiff1D2, mkEuc2]
  refine ⟨1, 2, fwdDiff1D2, 0, 1, 1 / 2, Ψ, y, x, one_pos, by norm_num, by norm_num,
    lipschitz_mkEuc_const _, ⟨r, hr_mem, fun v hv hEq ↦ ?_⟩, ⟨v0, hv0_mem, fun hmem ↦ ?_⟩⟩
  · have hsum := hr_sum0 r hr_mem
    have hsum_v : r 0 + r 1 = w 0 * v 0 + w 1 * v 1 := by
      have h0 : r 0 = w 0 * v 0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hEq
      have h1 : r 1 = w 1 * v 1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hEq
      linarith
    obtain ⟨hv0, hv1⟩ := hv_coord v hv
    rw [hsum, hv0, hv1, hw1] at hsum_v
    linarith
  · have hsum := hr_sum0 _ hmem
    obtain ⟨hv0, hv1⟩ := hv_coord v0 hv0_mem
    have h0 : (WithLp.toLp 2 (fun i ↦ w i * v0 i)) 0 = w 0 * (-1) := by simp [hv0]
    have h1 : (WithLp.toLp 2 (fun i ↦ w i * v0 i)) 1 = 1 := by simp [hv1, hw1]
    change (WithLp.toLp 2 (fun i ↦ w i * v0 i)) 0 +
      (WithLp.toLp 2 (fun i ↦ w i * v0 i)) 1 = 0 at hsum
    linarith

/-- Boundary minimizer counterexample showing that unconstrained optimality
`w ⊙ D† g = -(2 / lam) • K† (K x* - y)` and `D† (diagWeightOp w g) = -(2 / lam) • K† (K x* - y)`
both fail at boundary minimizers on `nonnegCone n` even when `m ≤ n` and
`ker K ⊓ ker (gradOp D_h D_v) = ⊥`. -/
theorem counterexample_optimality_boundary :
    ∃ (m n : ℕ) (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
      (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (η p lam : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (xStar : EuclideanSpace ℝ (Fin n)) (yObs : EuclideanSpace ℝ (Fin m)),
      m ≤ n ∧ LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥ ∧
      0 < η ∧ 0 < p ∧ p < 1 ∧ 0 < lam ∧ Ψ ∈ reconstructorSet m n ∧
      xStar ∈ minimizerSet K D_h D_v η p lam Ψ yObs ∧
      (∀ g : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        WithLp.toLp 2 (fun i ↦ adaptiveWeights D_h D_v η p (Ψ yObs) i *
          ((LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint g) i) ≠
          -(2 / lam) • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - yObs)) ∧
      (∀ g : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint
            (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ yObs)) g) ≠
          -(2 / lam) • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - yObs)) := by
  let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let yObs : EuclideanSpace ℝ (Fin 1) := mkEuc1 (-1)
  have hker : LinearMap.ker raySum1x2 ⊓ LinearMap.ker (gradOp fwdDiff1D2 0) = ⊥ := by
    refine ker_inter_gradOp_eq_bot_of_ray_sum raySum1x2 fwdDiff1D2 0 (fun _ ↦ {0, 1})
      ⟨0, ⟨0, by simp⟩⟩ (fun x i ↦ by fin_cases i; simp [raySum1x2, mkEuc1]) ?_
    intro x hx
    obtain ⟨hh, _⟩ := (mem_ker_gradOp_iff fwdDiff1D2 0).1 hx
    have h01 : x 1 = x 0 := sub_eq_zero.1 <| by
      simpa [fwdDiff1D2, mkEuc2] using congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hh
    refine ⟨x 0, fun j ↦ ?_⟩
    fin_cases j <;> simp [h01]
  have hmin : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      minimizerSet raySum1x2 fwdDiff1D2 0 1 (1 / 2) 1 Ψ yObs := by
    rw [mem_minimizerSet_iff, isMinOn_iff]
    refine ⟨zero_mem_nonnegCone 2, fun z hz ↦ ?_⟩
    rw [weightedTVObj_def, weightedTVObj_def, map_zero, zero_sub, norm_neg,
      weightedTVReg_zero, mul_zero, add_zero]
    have hnorm0 : ‖yObs‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; norm_num [yObs, mkEuc1]
    have hnormz : 1 ≤ ‖raySum1x2 z - yObs‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      have hge : 1 ≤ z 0 + z 1 - (-1) := by linarith [hz 0, hz 1]
      have hsq : 1 ≤ (z 0 + z 1 - (-1)) ^ 2 := by nlinarith
      simpa [raySum1x2, yObs, mkEuc1] using hsq
    have hreg : 0 ≤ (1 : ℝ) * weightedTVReg fwdDiff1D2 0 1 (1 / 2) Ψ yObs z :=
      mul_nonneg zero_le_one (weightedTVReg_nonneg fwdDiff1D2 0 one_pos _ _ _ _)
    linarith
  have hones : adaptiveWeights fwdDiff1D2 0 1 (1 / 2) (Ψ yObs) = mkEuc2 1 1 := by
    ext i; rw [adaptiveWeights_apply, adaptiveWeightScalar_def]
    fin_cases i <;> norm_num [Ψ, gradMag_zero, mkEuc2]
  have hrhs : -(2 / (1 : ℝ)) • (LinearMap.toContinuousLinearMap raySum1x2).adjoint
      (raySum1x2 0 - yObs) = mkEuc2 (-2) (-2) := by
    apply ext_inner_right ℝ; intro z
    rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      LinearMap.coe_toContinuousLinearMap', EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [map_zero, zero_sub, star_trivial, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
      raySum1x2, yObs, mkEuc1, mkEuc2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, PiLp.neg_apply]
    ring
  have hsum4 : ⟪mkEuc2 (-2) (-2), mkEuc2 1 1⟫ = -4 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [mkEuc2]
  refine ⟨1, 2, raySum1x2, fwdDiff1D2, 0, 1, 1 / 2, 1, Ψ, 0, yObs,
    by omega, hker, one_pos, by norm_num, by norm_num, one_pos, lipschitz_mkEuc_const _, hmin,
    fun g heq ↦ ?_, fun g heq ↦ ?_⟩
  · have hsum0 : ⟪WithLp.toLp 2 (fun i ↦ adaptiveWeights fwdDiff1D2 0 1 (1 / 2) (Ψ yObs) i *
        ((LinearMap.toContinuousLinearMap (gradOp fwdDiff1D2 0)).adjoint g) i),
        mkEuc2 1 1⟫ = 0 := by
      rw [hones, PiLp.inner_apply, Fin.sum_univ_two]
      have h0 : ((LinearMap.toContinuousLinearMap (gradOp fwdDiff1D2 0)).adjoint g) 0 +
          ((LinearMap.toContinuousLinearMap (gradOp fwdDiff1D2 0)).adjoint g) 1 = 0 := by
        have h' := inner_adjoint_gradOp_left fwdDiff1D2 0 g (mkEuc2 1 1)
        have h1 : ⟪(LinearMap.toContinuousLinearMap (gradOp fwdDiff1D2 0)).adjoint g,
            mkEuc2 1 1⟫ =
            ((LinearMap.toContinuousLinearMap (gradOp fwdDiff1D2 0)).adjoint g) 0 +
              ((LinearMap.toContinuousLinearMap (gradOp fwdDiff1D2 0)).adjoint g) 1 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mkEuc2]
        have h2 : ∑ i : Fin 2, (g (Sum.inl i) * fwdDiff1D2 (mkEuc2 1 1) i +
            g (Sum.inr i) *
              (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
                (mkEuc2 1 1) i) = 0 := by
          rw [Fin.sum_univ_two]; simp [fwdDiff1D2, mkEuc2]
        linarith
      simp [mkEuc2]; linarith
    rw [heq, hrhs, hsum4] at hsum0; norm_num at hsum0
  · have hsum0 : ⟪(LinearMap.toContinuousLinearMap (gradOp fwdDiff1D2 0)).adjoint
        (diagWeightOp (adaptiveWeights fwdDiff1D2 0 1 (1 / 2) (Ψ yObs)) g),
        mkEuc2 1 1⟫ = 0 := by
      rw [inner_adjoint_gradOp_left, Fin.sum_univ_two]; simp [fwdDiff1D2, mkEuc2]
    rw [heq, hrhs, hsum4] at hsum0; norm_num at hsum0

private lemma interior_hadamard_min
    (w : EuclideanSpace ℝ (Fin 3)) (hw_pos : 0 < w 0) (hw_le : w 0 ≤ 1)
    (hw1 : w 1 = 1)
    (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hw_eq : adaptiveWeights fwdDiff1D3 0 1 (1 / 2) (Ψ (mkEuc2 (3 - w 0 / 2) (2 + w 0))) = w) :
    let yObs := mkEuc2 (3 - w 0 / 2) (2 + w 0)
    let xStar := mkEuc3 1 2 2
    xStar ∈ minimizerSet ct2x3 fwdDiff1D3 0 1 (1 / 2) 1 Ψ yObs ∧
      (LinearMap.toContinuousLinearMap ct2x3).adjoint (ct2x3 xStar - yObs) =
        mkEuc3 (w 0 / 2) (-w 0) (w 0 / 2) := by
  intro yObs xStar
  have hfid : (LinearMap.toContinuousLinearMap ct2x3).adjoint (ct2x3 xStar - yObs) =
      mkEuc3 (w 0 / 2) (-w 0) (w 0 / 2) := by
    apply ext_inner_right ℝ; intro z
    rw [ContinuousLinearMap.adjoint_inner_left, LinearMap.coe_toContinuousLinearMap',
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [ct2x3, xStar, yObs, PiLp.sub_apply, mkEuc2, mkEuc3, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, star_trivial,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  let gCert : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) := gradPair (mkEuc3 1 (-w 0) 0) 0
  have hgrad_res :
      (LinearMap.toContinuousLinearMap (gradOp fwdDiff1D3 0)).adjoint (diagWeightOp w gCert) =
        mkEuc3 (-w 0) (2 * w 0) (-w 0) := by
    apply ext_inner_right ℝ; intro z
    rw [inner_adjoint_gradOp_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [diagWeightOp_apply_inl, diagWeightOp_apply_inr, gCert, gradPair_apply_inl,
      gradPair_apply_inr, PiLp.zero_apply, mul_zero, add_zero, hw1, one_mul, LinearMap.zero_apply,
      fwdDiff1D3, LinearMap.coe_mk, AddHom.coe_mk, mkEuc3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, star_trivial, dotProduct, Fin.sum_univ_three]
    ring
  have hgrad0 : gradMag fwdDiff1D3 0 xStar 0 = 1 := by
    rw [gradMag_apply]; norm_num [fwdDiff1D3, xStar, mkEuc3]
  have hgrad1 : gradMag fwdDiff1D3 0 xStar 1 = 0 := by
    rw [gradMag_apply]; norm_num [fwdDiff1D3, xStar, mkEuc3]
  have hgrad2 : gradMag fwdDiff1D3 0 xStar 2 = 0 := by
    rw [gradMag_apply]; norm_num [fwdDiff1D3, xStar, mkEuc3]
  refine ⟨?_, hfid⟩
  rw [mem_minimizerSet_iff_exists_gradDual_normalCone _ _ _ one_pos zero_le_one]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [xStar, mkEuc3], gCert, 0, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨fun _ ↦ ?_, fun h ↦ False.elim (one_ne_zero (hgrad0 ▸ h))⟩
      change gCert (Sum.inl 0) = fwdDiff1D3 xStar 0 / gradMag fwdDiff1D3 0 xStar 0 ∧
        gCert (Sum.inr 0) =
          (0 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) xStar 0 /
            gradMag fwdDiff1D3 0 xStar 0
      rw [hgrad0]; norm_num [gCert, fwdDiff1D3, xStar, mkEuc3]
    · refine ⟨fun h ↦ False.elim (h hgrad1), fun _ ↦ ?_⟩
      have hsq : gCert (Sum.inl 1) ^ 2 + gCert (Sum.inr 1) ^ 2 = w 0 ^ 2 := by
        simp [gCert, mkEuc3]
      dsimp; rw [hsq]; nlinarith [hw_pos, hw_le]
    · exact ⟨fun h ↦ False.elim (h hgrad2), fun _ ↦ by simp [gCert, mkEuc3]⟩
  · rw [mem_innerFrechetNormalCone_nonnegCone_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [xStar, mkEuc3], fun _ ↦ ⟨le_rfl, fun _ ↦ rfl⟩⟩
  · rw [hw_eq, hfid, hgrad_res, one_smul, add_zero]
    ext i; fin_cases i <;> simp [mkEuc3] <;> ring

/-- Interior minimizer counterexample to the misplaced weight equation
`w ⊙ D† g = -(2 / lam) • K† (K x* - y)`: even when `∀ i, 0 < xStar i` (so `ν = 0`), `m ≤ n`,
and `ker K ⊓ ker (gradOp D_h D_v) = ⊥`, no `g` with `D† g ∈ ∂ TV(x*)` solves that equation. -/
theorem counterexample_optimality_interior_hadamard :
    ∃ (m n : ℕ) (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
      (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (η p lam : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (yObs : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n)),
      m ≤ n ∧ LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥ ∧
      0 < η ∧ 0 < p ∧ p < 1 ∧ 0 < lam ∧ Ψ ∈ reconstructorSet m n ∧
      (∀ i : Fin n, 0 < xStar i) ∧
      xStar ∈ minimizerSet K D_h D_v η p lam Ψ yObs ∧
      ∀ g : EuclideanSpace ℝ (Fin n ⊕ Fin n),
        (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint g ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (tvFunctional D_h D_v z : EReal)) xStar →
        WithLp.toLp 2 (fun i ↦ adaptiveWeights D_h D_v η p (Ψ yObs) i *
          ((LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint g) i) ≠
          -(2 / lam) • (LinearMap.toContinuousLinearMap K).adjoint (K xStar - yObs) := by
  let xTil : EuclideanSpace ℝ (Fin 3) := mkEuc3 0 4 4
  let Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ xTil
  let w : EuclideanSpace ℝ (Fin 3) := adaptiveWeights fwdDiff1D3 0 1 (1 / 2) xTil
  let yObs : EuclideanSpace ℝ (Fin 2) := mkEuc2 (3 - w 0 / 2) (2 + w 0)
  let xStar : EuclideanSpace ℝ (Fin 3) := mkEuc3 1 2 2
  have hw_spec := adaptiveWeights_mem_Ioc_and_eq_one_iff fwdDiff1D3 (0 : _ →ₗ[ℝ] _)
    one_pos (by norm_num : (1 / 2 : ℝ) < 1) xTil
  have hw0_pos : 0 < w 0 := (hw_spec.1 0).1
  have hw0_le : w 0 ≤ 1 := (hw_spec.1 0).2
  have hw0_lt : w 0 < 1 := lt_of_le_of_ne hw0_le fun h1 ↦ by
    have hg0 : gradMag fwdDiff1D3 0 xTil 0 = 0 := (hw_spec.2 0).1 h1
    rw [gradMag_apply] at hg0; norm_num [fwdDiff1D3, xTil, mkEuc3] at hg0
  have hw1 : w 1 = 1 := (hw_spec.2 1).2 <| by
    rw [gradMag_apply]; norm_num [fwdDiff1D3, xTil, mkEuc3]
  have hw2 : w 2 = 1 := (hw_spec.2 2).2 <| by
    rw [gradMag_apply]; norm_num [fwdDiff1D3, xTil, mkEuc3]
  obtain ⟨hmin, hfid_res⟩ := interior_hadamard_min w hw0_pos hw0_le hw1 Ψ rfl
  have hgrad0 : gradMag fwdDiff1D3 0 xStar 0 = 1 := by
    rw [gradMag_apply]; norm_num [fwdDiff1D3, xStar, mkEuc3]
  refine ⟨2, 3, ct2x3, fwdDiff1D3, 0, 1, 1 / 2, 1, Ψ, yObs, xStar, by omega,
    ker_ct2x3_fwdDiff1D3_eq_bot 0, one_pos, by norm_num, by norm_num, one_pos,
    lipschitz_mkEuc_const _, fun i ↦ by fin_cases i <;> norm_num [xStar, mkEuc3], hmin, ?_⟩
  intro g hg heq
  rw [mem_subdifferential_tvFunctional_iff] at hg
  rcases hg with ⟨g', hg'_eq, hg'_cond⟩
  have hginl0 : g' (Sum.inl 0) = 1 := by
    have hfst := ((hg'_cond 0).1 (by rw [hgrad0]; exact one_ne_zero)).1
    rw [hgrad0, div_one] at hfst
    norm_num [fwdDiff1D3, xStar, mkEuc3] at hfst
    exact hfst
  have hdag1 : ((LinearMap.toContinuousLinearMap (gradOp fwdDiff1D3 0)).adjoint g) 1 =
      1 - g' (Sum.inl 1) := by
    have h1 := inner_adjoint_gradOp_left fwdDiff1D3 0 g' (mkEuc3 0 1 0)
    have h2 : ⟪(LinearMap.toContinuousLinearMap (gradOp fwdDiff1D3 0)).adjoint g',
        mkEuc3 0 1 0⟫ =
        ((LinearMap.toContinuousLinearMap (gradOp fwdDiff1D3 0)).adjoint g) 1 := by
      rw [hg'_eq, PiLp.inner_apply, Fin.sum_univ_three]; simp [mkEuc3]
    have h3 : ∑ i : Fin 3, (g' (Sum.inl i) * fwdDiff1D3 (mkEuc3 0 1 0) i +
        g' (Sum.inr i) *
          (0 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (mkEuc3 0 1 0) i) =
        1 - g' (Sum.inl 1) := by
      rw [Fin.sum_univ_three]; simp [hginl0, fwdDiff1D3, mkEuc3]; ring
    linarith
  have hdag2 : ((LinearMap.toContinuousLinearMap (gradOp fwdDiff1D3 0)).adjoint g) 2 =
      g' (Sum.inl 1) := by
    have h1 := inner_adjoint_gradOp_left fwdDiff1D3 0 g' (mkEuc3 0 0 1)
    have h2 : ⟪(LinearMap.toContinuousLinearMap (gradOp fwdDiff1D3 0)).adjoint g',
        mkEuc3 0 0 1⟫ =
        ((LinearMap.toContinuousLinearMap (gradOp fwdDiff1D3 0)).adjoint g) 2 := by
      rw [hg'_eq, PiLp.inner_apply, Fin.sum_univ_three]; simp [mkEuc3]
    have h3 : ∑ i : Fin 3, (g' (Sum.inl i) * fwdDiff1D3 (mkEuc3 0 0 1) i +
        g' (Sum.inr i) *
          (0 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (mkEuc3 0 0 1) i) =
        g' (Sum.inl 1) := by
      rw [Fin.sum_univ_three]; simp [fwdDiff1D3, mkEuc3]
    linarith
  have hc1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) heq
  have hc2 := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) heq
  change w 1 * ((LinearMap.toContinuousLinearMap (gradOp fwdDiff1D3 0)).adjoint g) 1 =
    -(2 / (1 : ℝ)) *
      ((LinearMap.toContinuousLinearMap ct2x3).adjoint (ct2x3 xStar - yObs)) 1 at hc1
  change w 2 * ((LinearMap.toContinuousLinearMap (gradOp fwdDiff1D3 0)).adjoint g) 2 =
    -(2 / (1 : ℝ)) *
      ((LinearMap.toContinuousLinearMap ct2x3).adjoint (ct2x3 xStar - yObs)) 2 at hc2
  rw [hfid_res, hw1, one_mul, hdag1] at hc1
  rw [hfid_res, hw2, one_mul, hdag2] at hc2
  simp only [mkEuc3, Matrix.cons_val_one, Matrix.cons_val] at hc1 hc2
  exact hw0_lt.ne (by linarith)

end SubdiffAndOptimalityErrata

/-! ### Fidelity Factor Typo in Informal Chambolle--Pock Formulation -/

section FidelityFactorErratum

/-- Counterexample showing that the `1 / 2` fidelity factor in `(1 / 2) * ‖K x - y‖ ^ 2 +
lam * weightedTVReg D_h D_v η p Ψ y x` disagrees with `weightedTVObj` both in objective value
and in its resulting minimizers over `nonnegCone n`. -/
theorem counterexample_2_model_cp_half_factor :
    ∃ (m n : ℕ) (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
      (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (η p lam : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (y : EuclideanSpace ℝ (Fin m)) (x₁ x₂ : EuclideanSpace ℝ (Fin n)),
      LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥ ∧
      0 < η ∧ 0 < p ∧ p < 1 ∧ 0 < lam ∧ Ψ ∈ reconstructorSet m n ∧
      (1 / 2 : ℝ) * ‖K x₁ - y‖ ^ 2 + lam * weightedTVReg D_h D_v η p Ψ y x₁ ≠
        weightedTVObj K D_h D_v η p lam Ψ y x₁ ∧
      x₁ ∈ minimizerSet K D_h D_v η p lam Ψ y ∧
      x₂ ∈ nonnegCone n ∧
      IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖K x - y‖ ^ 2 + lam * weightedTVReg D_h D_v η p Ψ y x)
        (nonnegCone n) x₂ ∧
      x₁ ≠ x₂ := by
  let K : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := LinearMap.id
  let D1 : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := LinearMap.id
  let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let y : EuclideanSpace ℝ (Fin 1) := mkEuc1 2
  let x₁ : EuclideanSpace ℝ (Fin 1) := mkEuc1 (3 / 2)
  let x₂ : EuclideanSpace ℝ (Fin 1) := mkEuc1 1
  have hR_val : ∀ u : EuclideanSpace ℝ (Fin 1),
      weightedTVReg D1 0 1 (1 / 2) Ψ y u = |u 0| := fun u ↦ by
    rw [weightedTVReg_def, Fin.sum_univ_one, adaptiveWeights_apply, adaptiveWeightScalar_def,
      gradMag_apply, gradMag_apply]
    simp only [Ψ, PiLp.zero_apply, LinearMap.zero_apply, D1, LinearMap.id_apply]
    norm_num [Real.sqrt_sq_eq_abs]
  have hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D1 0) = ⊥ := by
    simp [K, LinearMap.ker_id]
  have hx₁_min : x₁ ∈ minimizerSet K D1 0 1 (1 / 2) 1 Ψ y := by
    rw [mem_minimizerSet_iff, isMinOn_iff]
    refine ⟨fun i ↦ by fin_cases i; norm_num [x₁, mkEuc1], fun z hz ↦ ?_⟩
    rw [weightedTVObj_def, weightedTVObj_def, hR_val x₁, hR_val z, one_mul, one_mul,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
      Fin.sum_univ_one]
    have hz0 : 0 ≤ z 0 := hz 0
    rw [abs_of_nonneg hz0, abs_of_nonneg (by norm_num [x₁, mkEuc1] : 0 ≤ x₁ 0)]
    simp only [K, LinearMap.id_apply, PiLp.sub_apply, x₁, y, mkEuc1, Matrix.cons_val_zero]
    nlinarith [sq_nonneg (z 0 - 3 / 2)]
  have hx₂_min : IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖K x - y‖ ^ 2 +
      (1 : ℝ) * weightedTVReg D1 0 1 (1 / 2) Ψ y x) (nonnegCone 1) x₂ := by
    rw [isMinOn_iff]
    intro z hz
    rw [hR_val x₂, hR_val z, one_mul, one_mul, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one]
    have hz0 : 0 ≤ z 0 := hz 0
    rw [abs_of_nonneg hz0, abs_of_nonneg (by norm_num [x₂, mkEuc1] : 0 ≤ x₂ 0)]
    simp only [K, LinearMap.id_apply, PiLp.sub_apply, x₂, y, mkEuc1, Matrix.cons_val_zero]
    nlinarith [sq_nonneg (z 0 - 1)]
  have hobj_ne : (1 / 2 : ℝ) * ‖K x₁ - y‖ ^ 2 +
      (1 : ℝ) * weightedTVReg D1 0 1 (1 / 2) Ψ y x₁ ≠
      weightedTVObj K D1 0 1 (1 / 2) 1 Ψ y x₁ := by
    rw [weightedTVObj_def]
    have hnorm_pos : 0 < ‖K x₁ - y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; norm_num [K, x₁, y, mkEuc1]
    linarith
  have hne : x₁ ≠ x₂ := fun heq ↦ by
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
    norm_num [x₁, x₂, mkEuc1] at h0
  exact ⟨1, 1, K, D1, 0, 1, 1 / 2, 1, Ψ, y, x₁, x₂,
    hker, one_pos, by norm_num, by norm_num, one_pos, lipschitz_mkEuc_const _,
    hobj_ne, hx₁_min, fun i ↦ by fin_cases i; norm_num [x₂, mkEuc1], hx₂_min, hne⟩

end FidelityFactorErratum

end Papers.arxiv_2501_09845
