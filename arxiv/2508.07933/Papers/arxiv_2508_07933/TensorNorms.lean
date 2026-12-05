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

public import Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import TauCeti.Analysis.Normed.Module.PiTensorProduct.Projective.Crossnorm
public import TauCeti.Analysis.Normed.Module.PiTensorProduct.Projective.Seminorm

import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Dual.Basis
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Projective and Injective Tensor Norms on Higher-Order Tensors

This module formalizes Section 2 (`S:PN-def`) and the tensor-rank upper bound of Section 3.3
of Aaditya Rudra and Maria Anastasia Jivulescu, *"Calculating the Projective Norm of higher-order
tensors using a gradient descent algorithm"* (`arXiv:2508.07933`).

## Main definitions

* `Papers.arxiv_2508_07933.projectiveNorm`: the projective (nuclear) tensor norm on a finite
  algebraic tensor product `⨂[𝕜] i, V i` of normed spaces, reusing Mathlib's
  `PiTensorProduct.projectiveSeminorm` (`eq:def-projective-norm`).
* `Papers.arxiv_2508_07933.injectiveNorm`: the injective (spectral) tensor norm on
  `⨂[𝕜] i, V i` (`eq:def-injective-norm`).
* `Papers.arxiv_2508_07933.tensorPairing`: the canonical bilinear pairing between
  `⨂[𝕜] i, StrongDual 𝕜 (V i)` and `⨂[𝕜] i, V i`.
* `Papers.arxiv_2508_07933.IsReasonableCrossnorm`: reasonable crossnorm predicate on
  `⨂[𝕜] i, V i`.
* `Papers.arxiv_2508_07933.tensorRank`: the CP / tensor rank of an element of `⨂[𝕜] i, V i`.

## Main results

* `projectiveNorm_eq_sInf_sum_prod`, `projectiveNorm_eq_sInf_weighted`: equivalence of the
  projective norm with `eq:def-projective-norm` and `eq:def-projective-norm-2`.
* `projectiveNorm_tprod`, `injectiveNorm_tprod`: cross-norm factorization on simple tensors.
* `projectiveNorm_eq_sSup_dual_injective`, `injectiveNorm_eq_sSup_dual_projective`: duality
  between the projective and injective tensor norms on finite-dimensional Banach spaces.
* `injectiveNorm_le_of_isReasonableCrossnorm`, `le_projectiveNorm_of_isReasonableCrossnorm`:
  extremality of the injective and projective norms among reasonable crossnorms.
* `exists_optimal_projective_decomp`: finite-dimensional attainment of the projective norm by a
  finite sum of unit simple tensors.
* `tensorRank_le_prod_div_max`: the strong upper bound `r(T) ≤ (∏ d_i) / max d_i`.
-/

public section

open scoped TensorProduct Topology
open Module Set Filter

namespace Papers.arxiv_2508_07933

section ProjectiveBasic

variable {ι 𝕜 : Type*} [Fintype ι] [NormedField 𝕜]
variable {V : ι → Type*} [∀ i, SeminormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]

/-- The projective (nuclear) tensor norm on `⨂[𝕜] i, V i`, reusing Mathlib's projective tensor
norm (`eq:def-projective-norm`, `main.tex:222-230`). -/
noncomputable abbrev projectiveNorm : Seminorm 𝕜 (⨂[𝕜] i, V i) :=
  normSeminorm 𝕜 (⨂[𝕜] i, V i)

/-- `projectiveNorm` coincides with Mathlib's `PiTensorProduct.projectiveSeminorm`. -/
theorem projectiveNorm_eq_piTensorProduct :
    (projectiveNorm : Seminorm 𝕜 (⨂[𝕜] i, V i)) = PiTensorProduct.projectiveSeminorm := by
  ext x
  rfl

/-- Every finite sum of simple tensors bounds the projective norm by the sum of products of
factor norms. -/
theorem projectiveNorm_sum_tprod_le {r : ℕ} (x : Fin r → ∀ i, V i) :
    projectiveNorm (∑ k : Fin r, ⨂ₜ[𝕜] i, x k i) ≤ ∑ k : Fin r, ∏ i, ‖x k i‖ := by
  rw [coe_normSeminorm]
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum fun k _ ↦ PiTensorProduct.projectiveSeminorm_tprod_le (x k)

/-- Every finite weighted sum of simple tensors bounds the projective norm. -/
theorem projectiveNorm_sum_smul_tprod_le {r : ℕ} (c : Fin r → 𝕜) (x : Fin r → ∀ i, V i) :
    projectiveNorm (∑ k : Fin r, c k • ⨂ₜ[𝕜] i, x k i) ≤
      ∑ k : Fin r, ‖c k‖ * ∏ i, ‖x k i‖ := by
  rw [coe_normSeminorm]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (PiTensorProduct.projectiveSeminorm_tprod_le (x k))
    (norm_nonneg (c k))

/-- Any tensor `T` with `projectiveNorm T < b` admits a finite weighted pure-tensor decomposition
of total cost `< b`. -/
theorem exists_weighted_decomp_lt {T : ⨂[𝕜] i, V i} {b : ℝ} (h : projectiveNorm T < b) :
    ∃ (r : ℕ) (c : Fin r → 𝕜) (x : Fin r → ∀ i, V i),
      (∑ k : Fin r, c k • ⨂ₜ[𝕜] i, x k i) = T ∧
      (∑ k : Fin r, ‖c k‖ * ∏ i, ‖x k i‖) < b := by
  have hlt : ⨅ p : PiTensorProduct.lifts T, PiTensorProduct.projectiveSeminormAux p.val < b := h
  obtain ⟨⟨p, hp⟩, hpb⟩ := exists_lt_of_ciInf_lt hlt
  let l := p.toList
  refine ⟨l.length, fun k ↦ (l.get k).1, fun k ↦ (l.get k).2, ?_, ?_⟩
  · have hmem := (PiTensorProduct.mem_lifts_iff T p).mp hp
    rw [← hmem, ← List.sum_ofFn]
    congr 1
    exact List.ext_get (by simp [l]) fun n h1 h2 ↦ by simp [l]
  · have heq : (∑ k : Fin l.length, ‖(l.get k).1‖ * ∏ i, ‖(l.get k).2 i‖) =
        PiTensorProduct.projectiveSeminormAux p := by
      rw [PiTensorProduct.projectiveSeminormAux, ← List.sum_ofFn]
      congr 1
      exact List.ext_get (by simp [l]) fun n h1 h2 ↦ by simp [l]
    exact heq.trans_lt hpb

end ProjectiveBasic

section ProjectiveRCLike

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
variable {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]

/-- Cross-norm factorization of the projective norm on simple tensors (`main.tex:244`). -/
theorem projectiveNorm_tprod (x : ∀ i, V i) :
    projectiveNorm (⨂ₜ[𝕜] i, x i) = ∏ i, ‖x i‖ :=
  PiTensorProduct.norm_tprod x

/-- Any tensor `T` admits a finite unit-ball weighted decomposition of total scalar weight
strictly below any `b > projectiveNorm T`. -/
theorem exists_unit_weighted_decomp_lt {T : ⨂[𝕜] i, V i} {b : ℝ} (h : projectiveNorm T < b) :
    ∃ (r : ℕ) (c : Fin r → 𝕜) (x : Fin r → ∀ i, V i),
      (∀ k i, ‖x k i‖ ≤ 1) ∧
      (∑ k : Fin r, c k • ⨂ₜ[𝕜] i, x k i) = T ∧
      (∑ k : Fin r, ‖c k‖) < b := by
  classical
  obtain ⟨r, c, x, hsum, hcost⟩ := exists_weighted_decomp_lt h
  let d : Fin r → 𝕜 := fun k ↦ c k * ∏ i, ((‖x k i‖ : ℝ) : 𝕜)
  let y : Fin r → ∀ i, V i := fun k i ↦
    if x k i = 0 then 0 else ((‖x k i‖⁻¹ : ℝ) : 𝕜) • x k i
  refine ⟨r, d, y, fun k i ↦ ?_, ?_, ?_⟩
  · dsimp only [y]
    split_ifs with h0
    · simp
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  · rw [← hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h0 : ∃ i, x k i = 0
    · obtain ⟨i₀, hi₀⟩ := h0
      have ht1 : (⨂ₜ[𝕜] i, x k i) = 0 :=
        (PiTensorProduct.tprod 𝕜).map_coord_zero i₀ hi₀
      have hprod : ∏ i, ((‖x k i‖ : ℝ) : 𝕜) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      simp [d, hprod, ht1]
    · push Not at h0
      have hy : ∀ i, y k i = ((‖x k i‖⁻¹ : ℝ) : 𝕜) • x k i := fun i ↦ by
        simp [y, h0 i]
      simp_rw [hy]
      rw [(PiTensorProduct.tprod 𝕜).map_smul_univ, smul_smul]
      congr 1
      dsimp only [d]
      simp only [RingHom.id_apply]
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      have h1 : ∀ i ∈ (Finset.univ : Finset ι),
          ((‖x k i‖ : ℝ) : 𝕜) * ((‖x k i‖⁻¹ : ℝ) : 𝕜) = 1 := fun i _ ↦ by
        rw [← RCLike.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (h0 i)), RCLike.ofReal_one]
      rw [Finset.prod_eq_one h1, mul_one]
  · refine lt_of_eq_of_lt ?_ hcost
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [d, norm_mul, norm_prod, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]

/-- Equivalence of `projectiveNorm` with the paper's Definition 1 (`eq:def-projective-norm`,
`main.tex:222-230`) for any nonempty index set `ι`. -/
theorem projectiveNorm_eq_sInf_sum_prod [Nonempty ι] (T : ⨂[𝕜] i, V i) :
    projectiveNorm T = sInf { s : ℝ | ∃ (r : ℕ) (x : Fin r → ∀ i, V i),
      (∑ k : Fin r, ⨂ₜ[𝕜] i, x k i) = T ∧ s = ∑ k : Fin r, ∏ i, ‖x k i‖ } := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set S : Set ℝ := { s : ℝ | ∃ (r : ℕ) (x : Fin r → ∀ i, V i),
    (∑ k : Fin r, ⨂ₜ[𝕜] i, x k i) = T ∧ s = ∑ k : Fin r, ∏ i, ‖x k i‖ }
  have hmem_of_lt : ∀ b, projectiveNorm T < b → ∃ s ∈ S, s < b := by
    intro b hb
    obtain ⟨r, c, x, hsum, hcost⟩ := exists_weighted_decomp_lt hb
    let y : Fin r → ∀ i, V i := fun k ↦ Function.update (x k) i₀ (c k • x k i₀)
    refine ⟨∑ k : Fin r, ∏ i, ‖y k i‖, ⟨r, y, ?_, rfl⟩, ?_⟩
    · rw [← hsum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (PiTensorProduct.tprod 𝕜) (Function.update (x k) i₀ (c k • x k i₀)) = _
      rw [(PiTensorProduct.tprod 𝕜).map_update_smul, Function.update_eq_self]
      rfl
    · refine lt_of_eq_of_lt ?_ hcost
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase _ (fun i ↦ ‖x k i‖) (Finset.mem_univ i₀)]
      have hupd : y k i₀ = c k • x k i₀ := Function.update_self i₀ _ _
      rw [hupd, norm_smul, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [y, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hne : S.Nonempty := by
    obtain ⟨s, hs, _⟩ := hmem_of_lt (projectiveNorm T + 1) (lt_add_one _)
    exact ⟨s, hs⟩
  have hbdd : BddBelow S := by
    refine ⟨projectiveNorm T, ?_⟩
    rintro s ⟨r, x, rfl, rfl⟩
    exact projectiveNorm_sum_tprod_le x
  refine le_antisymm (le_csInf hne fun s hs ↦ ?_) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · rcases hs with ⟨r, x, rfl, rfl⟩
    exact projectiveNorm_sum_tprod_le x
  · obtain ⟨s, hs, hslt⟩ := hmem_of_lt (projectiveNorm T + ε) (lt_add_of_pos_right _ hε)
    exact (csInf_le hbdd hs).trans hslt.le

/-- Equivalence of `projectiveNorm` with the weighted unit-ball formula
(`eq:def-projective-norm-2`, `main.tex:232-234`). -/
theorem projectiveNorm_eq_sInf_weighted (T : ⨂[𝕜] i, V i) :
    projectiveNorm T = sInf { s : ℝ | ∃ (r : ℕ) (c : Fin r → 𝕜) (x : Fin r → ∀ i, V i),
      (∀ k i, ‖x k i‖ ≤ 1) ∧ (∑ k : Fin r, c k • ⨂ₜ[𝕜] i, x k i) = T ∧
      s = ∑ k : Fin r, ‖c k‖ } := by
  set S : Set ℝ := { s : ℝ | ∃ (r : ℕ) (c : Fin r → 𝕜) (x : Fin r → ∀ i, V i),
    (∀ k i, ‖x k i‖ ≤ 1) ∧ (∑ k : Fin r, c k • ⨂ₜ[𝕜] i, x k i) = T ∧
    s = ∑ k : Fin r, ‖c k‖ }
  have hne : S.Nonempty := by
    obtain ⟨r, c, x, hx, hsum, _⟩ := exists_unit_weighted_decomp_lt (lt_add_one (projectiveNorm T))
    exact ⟨∑ k, ‖c k‖, r, c, x, hx, hsum, rfl⟩
  have hlb : ∀ s ∈ S, projectiveNorm T ≤ s := by
    rintro s ⟨r, c, x, hx, rfl, rfl⟩
    refine (projectiveNorm_sum_smul_tprod_le c x).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hprod : ∏ i, ‖x k i‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hx k i)
    simpa using mul_le_mul_of_nonneg_left hprod (norm_nonneg (c k))
  refine le_antisymm (le_csInf hne hlb) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨r, c, x, hx, hsum, hlt⟩ :=
    exists_unit_weighted_decomp_lt (lt_add_of_pos_right (projectiveNorm T) hε)
  exact (csInf_le ⟨projectiveNorm T, hlb⟩ ⟨r, c, x, hx, hsum, rfl⟩).trans hlt.le

end ProjectiveRCLike

section InjectiveAndPairing

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
variable {V : ι → Type*} [∀ i, SeminormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]

/-- Evaluation of a tuple of continuous linear functionals `α : ∀ i, StrongDual 𝕜 (V i)` on
`⨂[𝕜] i, V i`, sending `⨂ₜ[𝕜] i, x i` to `∏ i, α i (x i)`. -/
noncomputable def dualEval (α : ∀ i, StrongDual 𝕜 (V i)) : (⨂[𝕜] i, V i) →ₗ[𝕜] 𝕜 :=
  PiTensorProduct.lift <|
    (MultilinearMap.mkPiAlgebra 𝕜 ι 𝕜).compLinearMap fun i ↦ (α i).toLinearMap

@[simp]
theorem dualEval_tprod (α : ∀ i, StrongDual 𝕜 (V i)) (x : ∀ i, V i) :
    dualEval α (⨂ₜ[𝕜] i, x i) = ∏ i, α i (x i) := by
  simp [dualEval]

/-- Bounding `‖dualEval α T‖` by the product of dual norms times the projective norm of `T`. -/
theorem norm_dualEval_le (α : ∀ i, StrongDual 𝕜 (V i)) (T : ⨂[𝕜] i, V i) :
    ‖dualEval α T‖ ≤ (∏ i, ‖α i‖) * projectiveNorm T := by
  have h := PiTensorProduct.seminorm_lift_le (fun i ↦ normSeminorm 𝕜 (V i))
    (normSeminorm 𝕜 𝕜)
    ((MultilinearMap.mkPiAlgebra 𝕜 ι 𝕜).compLinearMap fun i ↦ (α i).toLinearMap)
    (C := ∏ i, ‖α i‖) (Finset.prod_nonneg fun i _ ↦ norm_nonneg (α i)) ?_ T
  · simpa [dualEval, projectiveNorm] using h
  · intro x
    simp only [coe_normSeminorm, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.coe_coe, norm_prod,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ (α i).le_opNorm (x i)

/-- The canonical bilinear pairing between `⨂[𝕜] i, StrongDual 𝕜 (V i)` and `⨂[𝕜] i, V i`,
mapping `(⨂ₜ i, α i, ⨂ₜ i, x i)` to `∏ i, α i (x i)`. -/
noncomputable def tensorPairing :
    (⨂[𝕜] i, StrongDual 𝕜 (V i)) →ₗ[𝕜] (⨂[𝕜] i, V i) →ₗ[𝕜] 𝕜 :=
  PiTensorProduct.lift
    { toFun := fun α ↦ dualEval α
      map_update_add' := fun α i f g ↦ by
        classical
        apply PiTensorProduct.ext
        ext x
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, dualEval_tprod]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [Function.update_self, add_apply]
        have h1 : ∀ j ∈ Finset.univ.erase i,
            Function.update α i (f + g) j (x j) = α j (x j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have h2 : ∀ j ∈ Finset.univ.erase i,
            Function.update α i f j (x j) = α j (x j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have h3 : ∀ j ∈ Finset.univ.erase i,
            Function.update α i g j (x j) = α j (x j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2, Finset.prod_congr rfl h3, add_mul]
      map_update_smul' := fun α i c f ↦ by
        classical
        apply PiTensorProduct.ext
        ext x
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, dualEval_tprod,
          smul_eq_mul]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [Function.update_self, smul_apply, smul_eq_mul]
        have h1 : ∀ j ∈ Finset.univ.erase i,
            Function.update α i (c • f) j (x j) = α j (x j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have h2 : ∀ j ∈ Finset.univ.erase i,
            Function.update α i f j (x j) = α j (x j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2]
        simp only [RingHom.id_apply]
        ring }

@[simp]
theorem tensorPairing_tprod_left (α : ∀ i, StrongDual 𝕜 (V i)) :
    tensorPairing (⨂ₜ[𝕜] i, α i) = dualEval α := by
  simp [tensorPairing]

theorem tensorPairing_tprod (α : ∀ i, StrongDual 𝕜 (V i)) (x : ∀ i, V i) :
    tensorPairing (⨂ₜ[𝕜] i, α i) (⨂ₜ[𝕜] i, x i) = ∏ i, α i (x i) := by
  simp

private noncomputable def injectiveNormVal (T : ⨂[𝕜] i, V i) : ℝ :=
  sSup { r : ℝ | ∃ α : ∀ i, StrongDual 𝕜 (V i), (∀ i, ‖α i‖ ≤ 1) ∧ r = ‖dualEval α T‖ }

private theorem injectiveNormVal_nonempty (T : ⨂[𝕜] i, V i) :
    { r : ℝ | ∃ α : ∀ i, StrongDual 𝕜 (V i), (∀ i, ‖α i‖ ≤ 1) ∧ r = ‖dualEval α T‖ }.Nonempty :=
  ⟨‖dualEval 0 T‖, 0, fun _ ↦ by simp, rfl⟩

private theorem injectiveNormVal_bddAbove (T : ⨂[𝕜] i, V i) :
    BddAbove
      { r : ℝ | ∃ α : ∀ i, StrongDual 𝕜 (V i), (∀ i, ‖α i‖ ≤ 1) ∧ r = ‖dualEval α T‖ } := by
  refine ⟨projectiveNorm T, ?_⟩
  rintro r ⟨α, hα, rfl⟩
  refine (norm_dualEval_le α T).trans ?_
  have hprod : ∏ i, ‖α i‖ ≤ 1 := Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hα i)
  exact (mul_le_mul_of_nonneg_right hprod (apply_nonneg projectiveNorm T)).trans_eq (one_mul _)

private theorem injectiveNormVal_le_iff {T : ⨂[𝕜] i, V i} {C : ℝ} :
    injectiveNormVal T ≤ C ↔
      ∀ α : ∀ i, StrongDual 𝕜 (V i), (∀ i, ‖α i‖ ≤ 1) → ‖dualEval α T‖ ≤ C := by
  constructor
  · intro h α hα
    exact (le_csSup (injectiveNormVal_bddAbove T) ⟨α, hα, rfl⟩).trans h
  · intro h
    refine csSup_le (injectiveNormVal_nonempty T) ?_
    rintro r ⟨α, hα, rfl⟩
    exact h α hα

private theorem injectiveNormVal_nonneg (T : ⨂[𝕜] i, V i) : 0 ≤ injectiveNormVal T :=
  (norm_nonneg _).trans (le_csSup (injectiveNormVal_bddAbove T) ⟨0, fun _ ↦ by simp, rfl⟩)

/-- The injective (spectral) tensor norm on `⨂[𝕜] i, V i` (`eq:def-injective-norm`,
`main.tex:236-242`). -/
noncomputable def injectiveNorm : Seminorm 𝕜 (⨂[𝕜] i, V i) where
  toFun := injectiveNormVal
  map_zero' := le_antisymm
    (injectiveNormVal_le_iff.mpr fun α _ ↦ by simp)
    (injectiveNormVal_nonneg 0)
  add_le' T₁ T₂ := injectiveNormVal_le_iff.mpr fun α hα ↦ by
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add
      (injectiveNormVal_le_iff.mp le_rfl α hα)
      (injectiveNormVal_le_iff.mp le_rfl α hα))
  neg' T := le_antisymm
    (injectiveNormVal_le_iff.mpr fun α hα ↦ by
      rw [map_neg, norm_neg]; exact injectiveNormVal_le_iff.mp le_rfl α hα)
    (injectiveNormVal_le_iff.mpr fun α hα ↦ by
      have h := injectiveNormVal_le_iff.mp (le_refl (injectiveNormVal (-T))) α hα
      simpa [map_neg, norm_neg] using h)
  smul' c T := by
    by_cases hc : c = 0
    · subst hc
      simp only [zero_smul, norm_zero, zero_mul]
      exact le_antisymm (injectiveNormVal_le_iff.mpr fun _ _ ↦ by simp)
        (injectiveNormVal_nonneg 0)
    · refine le_antisymm
        (injectiveNormVal_le_iff.mpr fun α hα ↦ by
          rw [map_smul, norm_smul]
          exact mul_le_mul_of_nonneg_left (injectiveNormVal_le_iff.mp le_rfl α hα) (norm_nonneg c))
        ?_
      have hle : injectiveNormVal T ≤ ‖c‖⁻¹ * injectiveNormVal (c • T) := by
        refine injectiveNormVal_le_iff.mpr fun α hα ↦ ?_
        have h := injectiveNormVal_le_iff.mp (le_refl (injectiveNormVal (c • T))) α hα
        rw [map_smul, norm_smul] at h
        exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mpr h
      have hmul := mul_le_mul_of_nonneg_left hle (norm_nonneg c)
      rwa [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul] at hmul

/-- Explicit supremum formula matching Definition 2 (`eq:def-injective-norm`, `main.tex:239`). -/
theorem injectiveNorm_eq_sSup (T : ⨂[𝕜] i, V i) :
    injectiveNorm T =
      sSup { r : ℝ | ∃ α : ∀ i, StrongDual 𝕜 (V i),
        (∀ i, ‖α i‖ ≤ 1) ∧ r = ‖dualEval α T‖ } := by
  rfl

/-- Characterization of upper bounds on `injectiveNorm`. -/
theorem injectiveNorm_le_iff {T : ⨂[𝕜] i, V i} {C : ℝ} :
    injectiveNorm T ≤ C ↔
      ∀ α : ∀ i, StrongDual 𝕜 (V i), (∀ i, ‖α i‖ ≤ 1) → ‖dualEval α T‖ ≤ C :=
  injectiveNormVal_le_iff

/-- Evaluating a tuple of functionals of arbitrary norms is controlled by `injectiveNorm`. -/
theorem norm_dualEval_le_injectiveNorm (α : ∀ i, StrongDual 𝕜 (V i)) (T : ⨂[𝕜] i, V i) :
    ‖dualEval α T‖ ≤ (∏ i, ‖α i‖) * injectiveNorm T := by
  classical
  by_cases h0 : ∃ i, ‖α i‖ = 0
  · obtain ⟨i₀, hi₀⟩ := h0
    have hα0 : α i₀ = 0 :=
      ContinuousLinearMap.ext fun v ↦ norm_le_zero_iff.mp <|
        ((α i₀).le_opNorm v).trans (by simp [hi₀])
    have hd : dualEval α T = 0 := by
      rw [← tensorPairing_tprod_left, (PiTensorProduct.tprod 𝕜).map_coord_zero i₀ hα0, map_zero,
        LinearMap.zero_apply]
    have hp : ∏ i, ‖α i‖ = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
    simp [hd, hp]
  · push Not at h0
    let β : ∀ i, StrongDual 𝕜 (V i) := fun i ↦ ((‖α i‖⁻¹ : ℝ) : 𝕜) • α i
    have hβ : ∀ i, ‖β i‖ ≤ 1 := fun i ↦ by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (h0 i)]
    have heval : dualEval α T = (∏ i, ((‖α i‖ : ℝ) : 𝕜)) * dualEval β T := by
      have ht : (⨂ₜ[𝕜] i, α i) = (∏ i, ((‖α i‖ : ℝ) : 𝕜)) • ⨂ₜ[𝕜] i, β i := by
        have hα : α = fun i ↦ ((‖α i‖ : ℝ) : 𝕜) • β i := funext fun i ↦ by
          dsimp only [β]
          rw [smul_smul, ← RCLike.ofReal_mul,
            mul_inv_cancel₀ (h0 i), RCLike.ofReal_one, one_smul]
        conv_lhs => rw [hα]
        simpa using (PiTensorProduct.tprod 𝕜).map_smul_univ (fun i ↦ ((‖α i‖ : ℝ) : 𝕜)) β
      rw [← tensorPairing_tprod_left, ht, map_smul, LinearMap.smul_apply,
        tensorPairing_tprod_left, smul_eq_mul]
    rw [heval, norm_mul, norm_prod]
    simp only [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (injectiveNorm_le_iff.mp le_rfl β hβ)
      (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)

/-- The injective norm is bounded above by the projective norm (`main.tex:251`). -/
theorem injectiveNorm_le_projectiveNorm (T : ⨂[𝕜] i, V i) :
    injectiveNorm T ≤ projectiveNorm T :=
  injectiveNorm_le_iff.mpr fun α hα ↦
    (norm_dualEval_le α T).trans <| by
      have hp : ∏ i, ‖α i‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hα i)
      exact (mul_le_mul_of_nonneg_right hp (apply_nonneg projectiveNorm T)).trans_eq (one_mul _)

/-- Cross-norm factorization of the injective norm on simple tensors (`main.tex:244`). -/
theorem injectiveNorm_tprod (x : ∀ i, V i) :
    injectiveNorm (⨂ₜ[𝕜] i, x i) = ∏ i, ‖x i‖ := by
  refine le_antisymm
    ((injectiveNorm_le_projectiveNorm _).trans_eq (PiTensorProduct.norm_tprod x)) ?_
  choose α hα hαx using fun i ↦ exists_dual_vector'' 𝕜 (x i)
  have hle := injectiveNorm_le_iff.mp (le_refl (injectiveNorm (⨂ₜ[𝕜] i, x i))) α hα
  simpa [dualEval_tprod, hαx, norm_prod, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    using hle

/-- Bound on `tensorPairing` by projective norm of the dual tensor times injective norm of `T`. -/
theorem norm_tensorPairing_le_projective_mul_injective
    (α : ⨂[𝕜] i, StrongDual 𝕜 (V i)) (T : ⨂[𝕜] i, V i) :
    ‖tensorPairing α T‖ ≤ projectiveNorm α * injectiveNorm T := by
  let g : MultilinearMap (RingHom.id 𝕜) (fun i ↦ StrongDual 𝕜 (V i)) 𝕜 :=
    (tensorPairing.flip T).compMultilinearMap (PiTensorProduct.tprod 𝕜)
  have h := PiTensorProduct.seminorm_lift_le (fun i ↦ normSeminorm 𝕜 (StrongDual 𝕜 (V i)))
    (normSeminorm 𝕜 𝕜) g (C := injectiveNorm T) (apply_nonneg injectiveNorm T) ?_ α
  · have heq : PiTensorProduct.lift g = tensorPairing.flip T := by
      apply PiTensorProduct.ext; ext β; simp [g]
    simpa [heq, mul_comm, projectiveNorm] using h
  · intro β
    simpa [g, mul_comm] using norm_dualEval_le_injectiveNorm β T

/-- Bound on `tensorPairing` by injective norm of the dual tensor times projective norm of `T`. -/
theorem norm_tensorPairing_le_injective_mul_projective
    (α : ⨂[𝕜] i, StrongDual 𝕜 (V i)) (T : ⨂[𝕜] i, V i) :
    ‖tensorPairing α T‖ ≤ injectiveNorm α * projectiveNorm T := by
  let g : MultilinearMap (RingHom.id 𝕜) V 𝕜 :=
    (tensorPairing α).compMultilinearMap (PiTensorProduct.tprod 𝕜)
  have h := PiTensorProduct.seminorm_lift_le (fun i ↦ normSeminorm 𝕜 (V i))
    (normSeminorm 𝕜 𝕜) g (C := injectiveNorm α) (apply_nonneg injectiveNorm α) ?_ T
  · have heq : PiTensorProduct.lift g = tensorPairing α := by
      apply PiTensorProduct.ext; ext x; simp [g]
    simpa [heq, projectiveNorm] using h
  · intro x
    let ev : ∀ i, StrongDual 𝕜 (StrongDual 𝕜 (V i)) :=
      fun i ↦ NormedSpace.inclusionInDoubleDual 𝕜 (V i) (x i)
    have hev : dualEval ev α = tensorPairing α (⨂ₜ[𝕜] i, x i) := by
      induction α using PiTensorProduct.induction_on with
      | smul_tprod c β =>
        simp [map_smul, dualEval_tprod, ev, NormedSpace.dual_def]
      | add a b ha hb =>
        simp [map_add, ha, hb]
    have hnorm : ∀ i, ‖ev i‖ ≤ ‖x i‖ := fun i ↦ NormedSpace.double_dual_bound 𝕜 (V i) (x i)
    change ‖tensorPairing α (⨂ₜ[𝕜] i, x i)‖ ≤ injectiveNorm α * ∏ i, ‖x i‖
    rw [← hev]
    refine (norm_dualEval_le_injectiveNorm ev α).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg injectiveNorm α)
    exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hnorm i

/-- Duality expressing the injective norm as the supremum over unit projective-norm dual tensors
(`main.tex:248`). -/
theorem injectiveNorm_eq_sSup_dual_projective (T : ⨂[𝕜] i, V i) :
    injectiveNorm T = sSup { r : ℝ | ∃ α : ⨂[𝕜] i, StrongDual 𝕜 (V i),
      projectiveNorm α ≤ 1 ∧ r = ‖tensorPairing α T‖ } := by
  set S : Set ℝ := { r : ℝ | ∃ α : ⨂[𝕜] i, StrongDual 𝕜 (V i),
    projectiveNorm α ≤ 1 ∧ r = ‖tensorPairing α T‖ }
  have hne : S.Nonempty := ⟨0, 0, by simp, by simp⟩
  have hbdd : BddAbove S := by
    refine ⟨injectiveNorm T, ?_⟩
    rintro r ⟨α, hα, rfl⟩
    calc ‖tensorPairing α T‖ ≤ projectiveNorm α * injectiveNorm T :=
          norm_tensorPairing_le_projective_mul_injective α T
      _ ≤ 1 * injectiveNorm T :=
          mul_le_mul_of_nonneg_right hα (apply_nonneg injectiveNorm T)
      _ = injectiveNorm T := one_mul _
  refine le_antisymm ?_ (csSup_le hne fun r hr ↦ ?_)
  · refine injectiveNorm_le_iff.mpr fun α hα ↦ ?_
    refine le_csSup hbdd ⟨⨂ₜ[𝕜] i, α i, ?_, by simp⟩
    rw [coe_normSeminorm, PiTensorProduct.norm_tprod]
    exact Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hα i)
  · rcases hr with ⟨α, hα, rfl⟩
    calc ‖tensorPairing α T‖ ≤ projectiveNorm α * injectiveNorm T :=
          norm_tensorPairing_le_projective_mul_injective α T
      _ ≤ 1 * injectiveNorm T :=
          mul_le_mul_of_nonneg_right hα (apply_nonneg injectiveNorm T)
      _ = injectiveNorm T := one_mul _

/-- A seminorm `q` on `⨂[𝕜] i, V i` is a **reasonable crossnorm** (Ryan 2002, §6.1;
`main.tex:250-251`) if `q(x₁ ⊗ ⋯ ⊗ x_m) ≤ ∏ ‖x_i‖` and `‖(α₁ ⊗ ⋯ ⊗ α_m)(T)‖ ≤ (∏ ‖α_i‖) q(T)`. -/
structure IsReasonableCrossnorm (q : Seminorm 𝕜 (⨂[𝕜] i, V i)) : Prop where
  /-- Upper crossnorm bound on simple tensors. -/
  tprod_le : ∀ x : ∀ i, V i, q (⨂ₜ[𝕜] i, x i) ≤ ∏ i, ‖x i‖
  /-- Dual crossnorm bound on elementary dual functionals. -/
  dualEval_le : ∀ (α : ∀ i, StrongDual 𝕜 (V i)) (T : ⨂[𝕜] i, V i),
    ‖dualEval α T‖ ≤ (∏ i, ‖α i‖) * q T

/-- Extremality (lower bound): the injective norm is the smallest reasonable crossnorm
(`main.tex:251`, citing Ryan 2002, p. 127). -/
theorem injectiveNorm_le_of_isReasonableCrossnorm {q : Seminorm 𝕜 (⨂[𝕜] i, V i)}
    (hq : IsReasonableCrossnorm q) (T : ⨂[𝕜] i, V i) :
    injectiveNorm T ≤ q T :=
  injectiveNorm_le_iff.mpr fun α hα ↦
    (hq.dualEval_le α T).trans <| by
      have hp : ∏ i, ‖α i‖ ≤ 1 := Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hα i)
      simpa using mul_le_mul_of_nonneg_right hp (apply_nonneg q T)

/-- Extremality (upper bound): the projective norm is the largest reasonable crossnorm
(`main.tex:251`, citing Ryan 2002, p. 127). -/
theorem le_projectiveNorm_of_isReasonableCrossnorm {q : Seminorm 𝕜 (⨂[𝕜] i, V i)}
    (hq : IsReasonableCrossnorm q) (T : ⨂[𝕜] i, V i) :
    q T ≤ projectiveNorm T := by
  have h := (PiTensorProduct.le_projectiveSeminormOf_iff (fun i ↦ normSeminorm 𝕜 (V i)) q).mpr
    hq.tprod_le T
  rw [PiTensorProduct.projectiveSeminormOf_normSeminorm] at h
  exact h

/-- Every reasonable crossnorm factorizes on simple tensors. -/
theorem IsReasonableCrossnorm.tprod_eq {q : Seminorm 𝕜 (⨂[𝕜] i, V i)}
    (hq : IsReasonableCrossnorm q) (x : ∀ i, V i) :
    q (⨂ₜ[𝕜] i, x i) = ∏ i, ‖x i‖ :=
  le_antisymm (hq.tprod_le x)
    ((injectiveNorm_tprod x).symm.le.trans (injectiveNorm_le_of_isReasonableCrossnorm hq _))

/-- The projective norm is a reasonable crossnorm. -/
theorem isReasonableCrossnorm_projectiveNorm :
    IsReasonableCrossnorm (projectiveNorm (ι := ι) (𝕜 := 𝕜) (V := V)) where
  tprod_le x := PiTensorProduct.projectiveSeminorm_tprod_le x
  dualEval_le := norm_dualEval_le

/-- The injective norm is a reasonable crossnorm. -/
theorem isReasonableCrossnorm_injectiveNorm :
    IsReasonableCrossnorm (injectiveNorm (ι := ι) (𝕜 := 𝕜) (V := V)) where
  tprod_le x := (injectiveNorm_tprod x).le
  dualEval_le := norm_dualEval_le_injectiveNorm

end InjectiveAndPairing

section FiniteDimensionalDuality

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
variable {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]
variable [∀ i, FiniteDimensional 𝕜 (V i)]

private theorem tensorPairing_bijective :
    Function.Bijective (tensorPairing (ι := ι) (𝕜 := 𝕜) (V := V)) := by
  classical
  let b : ∀ i, Basis (Fin (finrank 𝕜 (V i))) 𝕜 (V i) := fun i ↦ Module.finBasis 𝕜 (V i)
  let c : ∀ i, Module.Dual 𝕜 (V i) ≃ₗ[𝕜] StrongDual 𝕜 (V i) :=
    fun _ ↦ LinearMap.toContinuousLinearMap
  let bD : ∀ i, Basis (Fin (finrank 𝕜 (V i))) 𝕜 (StrongDual 𝕜 (V i)) :=
    fun i ↦ (b i).dualBasis.map (c i)
  let B := Basis.piTensorProduct b
  let BD := Basis.piTensorProduct bD
  have hmap : ∀ p, tensorPairing (BD p) = B.dualBasis p := fun p ↦ by
    apply B.ext
    intro q
    rw [Basis.dualBasis_apply_self]
    simp only [BD, B, Basis.piTensorProduct_apply, tensorPairing_tprod, bD, Basis.map_apply,
      c, LinearMap.coe_toContinuousLinearMap', Basis.dualBasis_apply_self]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : ∃ i, p i ≠ q i := by
        by_contra h
        push Not at h
        exact hpq (funext h)
      obtain ⟨i₀, hi₀⟩ := hne
      rw [ite_eq_right_iff.mpr fun h ↦ (hpq h.symm).elim]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀.symm])
  have heq : (tensorPairing (ι := ι) (𝕜 := 𝕜) (V := V)) =
      (BD.equiv B.dualBasis (Equiv.refl _)).toLinearMap := by
    apply BD.ext
    intro p
    simpa using hmap p
  rw [heq]
  exact (BD.equiv B.dualBasis (Equiv.refl _)).bijective

/-- In finite dimensions, `tensorPairing` induces a linear equivalence between
`⨂[𝕜] i, StrongDual 𝕜 (V i)` and `Module.Dual 𝕜 (⨂[𝕜] i, V i)`. -/
noncomputable def tensorPairingEquiv :
    (⨂[𝕜] i, StrongDual 𝕜 (V i)) ≃ₗ[𝕜] Module.Dual 𝕜 (⨂[𝕜] i, V i) :=
  LinearEquiv.ofBijective tensorPairing tensorPairing_bijective

@[simp]
theorem tensorPairingEquiv_apply (α : ⨂[𝕜] i, StrongDual 𝕜 (V i)) :
    tensorPairingEquiv α = tensorPairing α := by
  rfl

/-- In finite dimensions, `injectiveNorm` is a definite norm. -/
theorem injectiveNorm_eq_zero_iff {T : ⨂[𝕜] i, V i} : injectiveNorm T = 0 ↔ T = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hzero : ∀ α : ∀ i, StrongDual 𝕜 (V i), dualEval α T = 0 := fun α ↦ by
    have hle := norm_dualEval_le_injectiveNorm α T
    rw [h, mul_zero] at hle
    exact norm_le_zero_iff.mp hle
  have hall : ∀ α : ⨂[𝕜] i, StrongDual 𝕜 (V i), tensorPairing α T = 0 := fun α ↦ by
    induction α using PiTensorProduct.induction_on with
    | smul_tprod c β => simp [map_smul, hzero β]
    | add a b ha hb => simp [map_add, LinearMap.add_apply, ha, hb]
  let b : ∀ i, Basis (Fin (finrank 𝕜 (V i))) 𝕜 (V i) := fun i ↦ Module.finBasis 𝕜 (V i)
  let B := Basis.piTensorProduct b
  apply B.ext_elem
  intro p
  obtain ⟨α, hα⟩ := (tensorPairingEquiv (V := V)).surjective (B.dualBasis p)
  have h0 := hall α
  rw [← tensorPairingEquiv_apply, hα] at h0
  simpa [Basis.dualBasis_apply] using h0

/-- In finite dimensions, `projectiveNorm` is a definite norm. -/
theorem projectiveNorm_eq_zero_iff {T : ⨂[𝕜] i, V i} : projectiveNorm T = 0 ↔ T = 0 :=
  ⟨fun h ↦ injectiveNorm_eq_zero_iff.mp <|
    le_antisymm ((injectiveNorm_le_projectiveNorm T).trans_eq h) (apply_nonneg injectiveNorm T),
    fun h ↦ by simp [h]⟩

/-- In finite dimensions over `ℝ` or `ℂ`, the canonical map into the double strong dual is
surjective. -/
private theorem inclusionInDoubleDual_surjective (W : Type*) [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 W) := by
  let f := (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := W)).toLinearMap
  have hinj : Function.Injective f := (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := W)).injective
  have hdim : finrank 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 W)) = finrank 𝕜 W := by
    have e1 : Module.Dual 𝕜 W ≃ₗ[𝕜] StrongDual 𝕜 W := LinearMap.toContinuousLinearMap
    have : FiniteDimensional 𝕜 (StrongDual 𝕜 W) := e1.finiteDimensional
    have e2 : Module.Dual 𝕜 (StrongDual 𝕜 W) ≃ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 W) :=
      LinearMap.toContinuousLinearMap
    rw [← e2.finrank_eq, Subspace.dual_finrank_eq, ← e1.finrank_eq, Subspace.dual_finrank_eq]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).mp hinj

/-- Duality expressing the projective norm as the supremum over unit injective-norm dual tensors
(`main.tex:247`). -/
theorem projectiveNorm_eq_sSup_dual_injective (T : ⨂[𝕜] i, V i) :
    projectiveNorm T = sSup { r : ℝ | ∃ α : ⨂[𝕜] i, StrongDual 𝕜 (V i),
      injectiveNorm α ≤ 1 ∧ r = ‖tensorPairing α T‖ } := by
  set S : Set ℝ := { r : ℝ | ∃ α : ⨂[𝕜] i, StrongDual 𝕜 (V i),
    injectiveNorm α ≤ 1 ∧ r = ‖tensorPairing α T‖ }
  have hne : S.Nonempty := ⟨0, 0, by simp, by simp⟩
  have hbdd : BddAbove S := by
    refine ⟨projectiveNorm T, ?_⟩
    rintro r ⟨α, hα, rfl⟩
    calc ‖tensorPairing α T‖ ≤ injectiveNorm α * projectiveNorm T :=
          norm_tensorPairing_le_injective_mul_projective α T
      _ ≤ 1 * projectiveNorm T :=
          mul_le_mul_of_nonneg_right hα (apply_nonneg projectiveNorm T)
      _ = projectiveNorm T := one_mul _
  refine le_antisymm ?_ (csSup_le hne fun r hr ↦ ?_)
  · obtain ⟨φ, hφ_norm, hφT⟩ := exists_dual_vector'' 𝕜 T
    obtain ⟨α, hα⟩ := (tensorPairingEquiv (V := V)).surjective φ.toLinearMap
    have hα_inj : injectiveNorm α ≤ 1 := by
      refine injectiveNorm_le_iff.mpr fun β hβ ↦ ?_
      choose x hx using fun i ↦ inclusionInDoubleDual_surjective (𝕜 := 𝕜) (V i) (β i)
      have hxn : ∀ i, ‖x i‖ ≤ 1 := fun i ↦ by
        have hi := (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := V i)).norm_map (x i)
        change ‖NormedSpace.inclusionInDoubleDual 𝕜 (V i) (x i)‖ = ‖x i‖ at hi
        rw [← hi, hx i]
        exact hβ i
      have heval : ∀ α' : ⨂[𝕜] i, StrongDual 𝕜 (V i),
          dualEval β α' = tensorPairing α' (⨂ₜ[𝕜] i, x i) := fun α' ↦ by
        induction α' using PiTensorProduct.induction_on with
        | smul_tprod c γ =>
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, dualEval_tprod,
            tensorPairing_tprod]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← hx i]
          rfl
        | add a b ha hb =>
          rw [map_add, map_add, LinearMap.add_apply, ha, hb]
      rw [heval α, ← tensorPairingEquiv_apply, hα]
      change ‖φ (⨂ₜ[𝕜] i, x i)‖ ≤ 1
      calc ‖φ (⨂ₜ[𝕜] i, x i)‖ ≤ ‖φ‖ * ‖⨂ₜ[𝕜] i, x i‖ := φ.le_opNorm _
        _ ≤ 1 * ∏ i, ‖x i‖ := by
            rw [PiTensorProduct.norm_tprod]
            exact mul_le_mul_of_nonneg_right hφ_norm (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left
            (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hxn i)) zero_le_one
        _ = 1 := one_mul 1
    have hT : ‖tensorPairing α T‖ = projectiveNorm T := by
      rw [← tensorPairingEquiv_apply, hα]
      change ‖φ T‖ = ‖T‖
      rw [hφT, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg T)]
    exact hT ▸ le_csSup hbdd ⟨α, hα_inj, rfl⟩
  · rcases hr with ⟨α, hα, rfl⟩
    calc ‖tensorPairing α T‖ ≤ injectiveNorm α * projectiveNorm T :=
          norm_tensorPairing_le_injective_mul_projective α T
      _ ≤ 1 * projectiveNorm T :=
          mul_le_mul_of_nonneg_right hα (apply_nonneg projectiveNorm T)
      _ = projectiveNorm T := one_mul _

/-- In finite dimensions, the projective unit ball equals the real convex hull of unit-ball
weighted simple tensors. -/
theorem projectiveUnitBall_eq_convexHull :
    { T : ⨂[𝕜] i, V i | projectiveNorm T ≤ 1 } =
      convexHull ℝ { T : ⨂[𝕜] i, V i | ∃ (c : 𝕜) (x : ∀ i, V i),
        ‖c‖ ≤ 1 ∧ (∀ i, ‖x i‖ ≤ 1) ∧ T = c • ⨂ₜ[𝕜] i, x i } := by
  classical
  have : ∀ i, ProperSpace (V i) := fun i ↦ FiniteDimensional.proper_rclike 𝕜 (V i)
  set S : Set (⨂[𝕜] i, V i) :=
    { T | ∃ (c : 𝕜) (x : ∀ i, V i), ‖c‖ ≤ 1 ∧ (∀ i, ‖x i‖ ≤ 1) ∧ T = c • ⨂ₜ[𝕜] i, x i }
  set B : Set (⨂[𝕜] i, V i) := { T | projectiveNorm T ≤ 1 }
  have hSB : S ⊆ B := by
    rintro _ ⟨c, x, hc, hx, rfl⟩
    change projectiveNorm (c • ⨂ₜ[𝕜] i, x i) ≤ 1
    rw [map_smul_eq_mul, projectiveNorm_tprod]
    calc ‖c‖ * ∏ i, ‖x i‖ ≤ 1 * 1 := mul_le_mul hc
          (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hx i))
          (Finset.prod_nonneg fun i _ ↦ norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hBconv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    change projectiveNorm (a • x + b • y) ≤ 1
    calc projectiveNorm (a • x + b • y)
        ≤ projectiveNorm (a • x) + projectiveNorm (b • y) := map_add_le_add _ _ _
      _ = projectiveNorm ((a : 𝕜) • x) + projectiveNorm ((b : 𝕜) • y) := by
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      _ = ‖(a : 𝕜)‖ * projectiveNorm x + ‖(b : 𝕜)‖ * projectiveNorm y := by
          rw [map_smul_eq_mul, map_smul_eq_mul]
      _ = a * projectiveNorm x + b * projectiveNorm y := by
          rw [RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  refine Set.Subset.antisymm ?_ (convexHull_min hSB hBconv)
  -- Transport to a finite-dimensional coordinate space to apply `IsCompact.convexHull`.
  let b : ∀ i, Basis (Fin (finrank 𝕜 (V i))) 𝕜 (V i) := fun i ↦ Module.finBasis 𝕜 (V i)
  let Bbasis := Basis.piTensorProduct b
  let e : (⨂[𝕜] i, V i) ≃ₗ[𝕜] (∀ i, Fin (finrank 𝕜 (V i))) → 𝕜 := Bbasis.equivFun
  let eR : (⨂[𝕜] i, V i) ≃ₗ[ℝ] (∀ i, Fin (finrank 𝕜 (V i))) → 𝕜 := e.restrictScalars ℝ
  let Φ : (𝕜 × ∀ i, V i) → (∀ i, Fin (finrank 𝕜 (V i))) → 𝕜 :=
    fun p q ↦ p.1 * ∏ i, (b i).repr (p.2 i) (q i)
  have hΦ_eq : ∀ (c : 𝕜) (x : ∀ i, V i), Φ (c, x) = e (c • ⨂ₜ[𝕜] i, x i) := fun c x ↦ by
    ext q
    simp [Φ, e, Bbasis, Basis.equivFun_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun q ↦ Continuous.mul continuous_fst ?_
    have hcoord : ∀ i, Continuous (fun p : 𝕜 × ∀ j, V j ↦ (b i).repr (p.2 i) (q i)) := fun i ↦ by
      have hrepr : Continuous (fun v : V i ↦ (b i).repr v (q i)) :=
        ((Finsupp.lapply (q i)).comp (b i).repr.toLinearMap).continuous_of_finiteDimensional
      exact hrepr.comp ((continuous_apply i).comp continuous_snd)
    fun_prop
  have hK0 : IsCompact (Metric.closedBall (0 : 𝕜) 1 ×ˢ
      Set.univ.pi (fun i ↦ Metric.closedBall (0 : V i) 1)) :=
    (isCompact_closedBall 0 1).prod (isCompact_univ_pi fun i ↦ isCompact_closedBall 0 1)
  have heS : e '' S = Φ '' (Metric.closedBall (0 : 𝕜) 1 ×ˢ
      Set.univ.pi (fun i ↦ Metric.closedBall (0 : V i) 1)) := by
    ext z
    constructor
    · rintro ⟨T, ⟨c, x, hc, hx, rfl⟩, rfl⟩
      exact ⟨(c, x), ⟨by simpa using hc, fun i _ ↦ by simpa using hx i⟩, hΦ_eq c x⟩
    · rintro ⟨⟨c, x⟩, ⟨hc, hx⟩, rfl⟩
      exact ⟨c • ⨂ₜ[𝕜] i, x i, ⟨c, x, by simpa using hc, fun i ↦ by simpa using hx i (mem_univ i),
        rfl⟩, (hΦ_eq c x).symm⟩
  have hKclosed : IsClosed (convexHull ℝ (e '' S)) :=
    (heS ▸ hK0.image hΦ_cont).convexHull.isClosed
  have hzeroS : (0 : ⨂[𝕜] i, V i) ∈ S :=
    ⟨0, 0, by simp, fun _ ↦ by simp, by simp⟩
  intro T hT
  have heT : e T ∈ convexHull ℝ (e '' S) := by
    have hseq : ∀ n : ℕ, (((n : ℝ) + 2) / ((n : ℝ) + 3)) • e T ∈ convexHull ℝ (e '' S) := by
      intro n
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hpos : (0 : ℝ) < ((n : ℝ) + 3) / ((n : ℝ) + 2) := by positivity
      have hlt : projectiveNorm T < ((n : ℝ) + 3) / ((n : ℝ) + 2) :=
        hT.trans_lt (by rw [one_lt_div hn]; linarith)
      obtain ⟨r, c, x, hx, hsum, hcost⟩ := exists_unit_weighted_decomp_lt hlt
      set M : ℝ := ((n : ℝ) + 3) / ((n : ℝ) + 2)
      have hM : 0 < M := hpos
      have hM_inv : M⁻¹ = ((n : ℝ) + 2) / ((n : ℝ) + 3) := by simp [M]
      let w : Fin r → ℝ := fun k ↦ ‖c k‖ / M
      let z : Fin r → ⨂[𝕜] i, V i := fun k ↦
        (if c k = 0 then (0 : 𝕜) else ((‖c k‖⁻¹ : ℝ) : 𝕜) * c k) • ⨂ₜ[𝕜] i, x k i
      have hw0 : ∀ k, 0 ≤ w k := fun k ↦ div_nonneg (norm_nonneg _) hM.le
      have hwsum : ∑ k : Fin r, w k ≤ 1 := by
        have hsd : ∑ k : Fin r, ‖c k‖ / M = (∑ k : Fin r, ‖c k‖) / M := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        rw [show ∑ k : Fin r, w k = (∑ k : Fin r, ‖c k‖) / M from hsd, div_le_one hM]
        exact hcost.le
      have hzS : ∀ k, z k ∈ S := fun k ↦ by
        refine ⟨if c k = 0 then 0 else ((‖c k‖⁻¹ : ℝ) : 𝕜) * c k, x k, ?_, hx k, rfl⟩
        split_ifs with hc0
        · simp
        · rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0)]
      have hcomb : (M⁻¹ : ℝ) • T =
          (∑ k : Fin r, w k • z k) + (1 - ∑ k : Fin r, w k) • (0 : ⨂[𝕜] i, V i) := by
        rw [smul_zero, add_zero, ← hsum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [w, z]
        by_cases hc0 : c k = 0
        · simp [hc0]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hc0 h).elim),
            RCLike.real_smul_eq_coe_smul (K := 𝕜),
            RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, smul_smul]
          congr 1
          rw [div_eq_mul_inv, RCLike.ofReal_mul, mul_comm ((‖c k‖ : ℝ) : 𝕜), mul_assoc,
            ← mul_assoc ((‖c k‖ : ℝ) : 𝕜), ← RCLike.ofReal_mul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc0), RCLike.ofReal_one, one_mul]
      have hmem : (M⁻¹ : ℝ) • T ∈ convexHull ℝ S := by
        rw [hcomb]
        let s' : Finset (Option (Fin r)) := Finset.univ
        let w' : Option (Fin r) → ℝ := fun o ↦ match o with
          | none => 1 - ∑ k : Fin r, w k
          | some k => w k
        let z' : Option (Fin r) → ⨂[𝕜] i, V i := fun o ↦ match o with
          | none => 0
          | some k => z k
        have hconv := (convex_convexHull ℝ S).sum_mem (t := s') (w := w') (z := z')
          (fun o _ ↦ by cases o with | none => linarith | some k => exact hw0 k)
          (by simp [s', w', Fintype.sum_option])
          (fun o _ ↦ subset_convexHull ℝ S (by cases o with
            | none => exact hzeroS
            | some k => exact hzS k))
        simpa [s', w', z', Fintype.sum_option, add_comm] using hconv
      rw [← hM_inv]
      have hmap : eR.toLinearMap ((M⁻¹ : ℝ) • T) ∈ eR.toLinearMap '' convexHull ℝ S :=
        ⟨_, hmem, rfl⟩
      rw [LinearMap.image_convexHull] at hmap
      simpa [eR, map_smul] using hmap
    have htend : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2) / ((n : ℝ) + 3)) • e T)
        atTop (𝓝 ((1 : ℝ) • e T)) := by
      refine Tendsto.smul_const ?_ (e T)
      have hrew : ∀ n : ℕ, ((n : ℝ) + 2) / ((n : ℝ) + 3) =
          1 - 1 / (((n + 2 : ℕ) : ℝ) + 1) := fun n ↦ by
        push_cast
        have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
        field_simp [h3]
        ring
      simp_rw [hrew]
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 2 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
      simpa using tendsto_const_nhds.sub h0
    simpa only [one_smul] using hKclosed.mem_of_tendsto htend (Eventually.of_forall hseq)
  have hmem' : eR.toLinearMap T ∈ eR.toLinearMap '' convexHull ℝ S := by
    rw [LinearMap.image_convexHull]
    exact heT
  obtain ⟨U, hU, hUe⟩ := hmem'
  exact eR.injective hUe ▸ hU

/-- Finite-dimensional attainment of the projective norm: every tensor `T` decomposes as a finite
positive combination of unit-norm simple tensors whose weights sum to `projectiveNorm T`. -/
theorem exists_optimal_projective_decomp (T : ⨂[𝕜] i, V i) :
    ∃ (r : ℕ) (w : Fin r → ℝ) (c : Fin r → 𝕜) (x : Fin r → ∀ i, V i),
      (∀ k, 0 < w k) ∧ (∑ k : Fin r, w k = projectiveNorm T) ∧
      (∀ k, ‖c k‖ = 1) ∧ (∀ k i, ‖x k i‖ = 1) ∧
      T = ∑ k : Fin r, ((w k : 𝕜) * c k) • ⨂ₜ[𝕜] i, x k i := by
  classical
  by_cases hT : T = 0
  · subst hT
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun k ↦ k.elim0, by simp,
      fun k ↦ k.elim0, fun k ↦ k.elim0, by simp⟩
  have hpos : 0 < projectiveNorm T :=
    lt_of_le_of_ne (apply_nonneg projectiveNorm T) (Ne.symm (mt projectiveNorm_eq_zero_iff.mp hT))
  have hmem : ((projectiveNorm T)⁻¹ : ℝ) • T ∈
      { U : ⨂[𝕜] i, V i | projectiveNorm U ≤ 1 } := by
    change projectiveNorm (((projectiveNorm T)⁻¹ : ℝ) • T) ≤ 1
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul_eq_mul, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  rw [projectiveUnitBall_eq_convexHull] at hmem
  obtain ⟨ι', _, z, a, hzS, _, ha_pos, ha_sum, hz_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem
  let e := Fintype.equivFin ι'
  let r := Fintype.card ι'
  let a' : Fin r → ℝ := fun k ↦ a (e.symm k)
  let z' : Fin r → ⨂[𝕜] i, V i := fun k ↦ z (e.symm k)
  have ha'_pos : ∀ k, 0 < a' k := fun k ↦ ha_pos (e.symm k)
  have ha'_sum : ∑ k : Fin r, a' k = 1 :=
    (Fintype.sum_equiv e.symm a' a fun _ ↦ rfl).trans ha_sum
  have hz'_eq : ∑ k : Fin r, a' k • z' k = ((projectiveNorm T)⁻¹ : ℝ) • T :=
    (Fintype.sum_equiv e.symm (fun k ↦ a' k • z' k) (fun k ↦ a k • z k) fun _ ↦ rfl).trans hz_eq
  have hz'_S : ∀ k, ∃ (c : 𝕜) (x : ∀ i, V i), ‖c‖ ≤ 1 ∧ (∀ i, ‖x i‖ ≤ 1) ∧
      z' k = c • ⨂ₜ[𝕜] i, x i := fun k ↦ hzS (Set.mem_range_self (e.symm k))
  choose c x hc hx hz'_val using hz'_S
  have hnorm_z : ∀ k, projectiveNorm (z' k) = 1 := by
    have hle : ∀ k, projectiveNorm (z' k) ≤ 1 := fun k ↦ by
      rw [hz'_val k, map_smul_eq_mul, projectiveNorm_tprod]
      calc ‖c k‖ * ∏ i, ‖x k i‖ ≤ 1 * 1 := mul_le_mul (hc k)
            (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hx k i))
            (Finset.prod_nonneg fun i _ ↦ norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hsum1 : 1 ≤ ∑ k : Fin r, a' k * projectiveNorm (z' k) := by
      have h1 : projectiveNorm (((projectiveNorm T)⁻¹ : ℝ) • T) = 1 := by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul_eq_mul, RCLike.norm_ofReal,
          abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      rw [← h1, ← hz'_eq, coe_normSeminorm]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      change projectiveNorm (a' k • z' k) ≤ _
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul_eq_mul, RCLike.norm_ofReal,
        abs_of_nonneg (ha'_pos k).le]
      rfl
    have hsum_eq : ∑ k : Fin r, a' k * (1 - projectiveNorm (z' k)) = 0 := by
      have h0 : 0 ≤ ∑ k : Fin r, a' k * (1 - projectiveNorm (z' k)) :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha'_pos k).le (sub_nonneg.mpr (hle k))
      refine le_antisymm ?_ h0
      calc ∑ k : Fin r, a' k * (1 - projectiveNorm (z' k))
          = (∑ k : Fin r, a' k) - ∑ k : Fin r, a' k * projectiveNorm (z' k) := by
            simp [mul_sub, Finset.sum_sub_distrib]
        _ = 1 - ∑ k : Fin r, a' k * projectiveNorm (z' k) := by rw [ha'_sum]
        _ ≤ 0 := by linarith
    intro k
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (ha'_pos j).le (sub_nonneg.mpr (hle j))).mp hsum_eq k (Finset.mem_univ k)
    have hsub : 1 - projectiveNorm (z' k) = 0 := (mul_eq_zero.mp hk0).resolve_left (ha'_pos k).ne'
    linarith
  have hc1 : ∀ k, ‖c k‖ = 1 := fun k ↦ by
    have h1 := hnorm_z k
    rw [hz'_val k, map_smul_eq_mul, projectiveNorm_tprod] at h1
    have hp : ∏ i, ‖x k i‖ ≤ 1 := Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hx k i)
    refine le_antisymm (hc k) ?_
    nlinarith [norm_nonneg (c k), Finset.prod_nonneg (s := Finset.univ)
      (f := fun i ↦ ‖x k i‖) (fun i _ ↦ norm_nonneg _)]
  have hx1 : ∀ k i, ‖x k i‖ = 1 := fun k i ↦ by
    have h1 := hnorm_z k
    rw [hz'_val k, map_smul_eq_mul, projectiveNorm_tprod, hc1 k, one_mul] at h1
    refine le_antisymm (hx k i) ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h1
    have hp : ∏ j ∈ Finset.univ.erase i, ‖x k j‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) (fun j _ ↦ hx k j)
    nlinarith [norm_nonneg (x k i), Finset.prod_nonneg (s := Finset.univ.erase i)
      (f := fun j ↦ ‖x k j‖) (fun j _ ↦ norm_nonneg _)]
  refine ⟨r, fun k ↦ projectiveNorm T * a' k, c, x, fun k ↦ mul_pos hpos (ha'_pos k), ?_,
    hc1, hx1, ?_⟩
  · rw [← Finset.mul_sum, ha'_sum, mul_one]
  · have hT_eq : T = projectiveNorm T • (((projectiveNorm T)⁻¹ : ℝ) • T) := by
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    calc T = projectiveNorm T • (((projectiveNorm T)⁻¹ : ℝ) • T) := hT_eq
      _ = projectiveNorm T • ∑ k : Fin r, a' k • z' k := by rw [hz'_eq]
      _ = ∑ k : Fin r, projectiveNorm T • (a' k • z' k) := Finset.smul_sum
      _ = ∑ k : Fin r, (((projectiveNorm T * a' k : ℝ) : 𝕜) * c k) • ⨂ₜ[𝕜] i, x k i := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hz'_val k, smul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul]

/-- Attainment of the projective norm with unit simple tensors and positive real weights for
any nonempty factor index set `ι`. -/
theorem exists_optimal_projective_decomp_nonempty [Nonempty ι] (T : ⨂[𝕜] i, V i) :
    ∃ (r : ℕ) (w : Fin r → ℝ) (x : Fin r → ∀ i, V i),
      (∀ k, 0 < w k) ∧ (∑ k : Fin r, w k = projectiveNorm T) ∧
      (∀ k i, ‖x k i‖ = 1) ∧
      T = ∑ k : Fin r, (w k : 𝕜) • ⨂ₜ[𝕜] i, x k i := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨r, w, c, x, hw, hwsum, hc, hx, hT⟩ := exists_optimal_projective_decomp T
  let y : Fin r → ∀ i, V i := fun k ↦ Function.update (x k) i₀ (c k • x k i₀)
  refine ⟨r, w, y, hw, hwsum, fun k i ↦ ?_, ?_⟩
  · dsimp only [y]
    by_cases hi : i = i₀
    · subst hi
      rw [Function.update_self, norm_smul, hc k, hx k i, mul_one]
    · rw [Function.update_of_ne hi, hx k i]
  · rw [hT]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul]
    congr 1
    change c k • (PiTensorProduct.tprod 𝕜) (x k) =
      (PiTensorProduct.tprod 𝕜) (Function.update (x k) i₀ (c k • x k i₀))
    rw [(PiTensorProduct.tprod 𝕜).map_update_smul, Function.update_eq_self]
    rfl

end FiniteDimensionalDuality

section TensorRankBasic

variable {ι 𝕜 : Type*} [Nonempty ι] [CommSemiring 𝕜]
variable {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module 𝕜 (V i)]

/-- A tensor `T` has CP decomposition of length `r` if it is a sum of `r` simple tensors. -/
def HasTensorDecomp (T : ⨂[𝕜] i, V i) (r : ℕ) : Prop :=
  ∃ x : Fin r → ∀ i, V i, (∑ k : Fin r, ⨂ₜ[𝕜] i, x k i) = T

/-- Every element of `⨂[𝕜] i, V i` (with nonempty `ι`) admits a finite simple-tensor
decomposition. -/
theorem exists_hasTensorDecomp (T : ⨂[𝕜] i, V i) : ∃ r : ℕ, HasTensorDecomp T r := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  induction T using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    refine ⟨1, fun _ ↦ Function.update x i₀ (c • x i₀), ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change (PiTensorProduct.tprod 𝕜) (Function.update x i₀ (c • x i₀)) = _
    rw [(PiTensorProduct.tprod 𝕜).map_update_smul, Function.update_eq_self]
    rfl
  | add T₁ T₂ h₁ h₂ =>
    obtain ⟨r₁, x₁, hx₁⟩ := h₁
    obtain ⟨r₂, x₂, hx₂⟩ := h₂
    refine ⟨r₁ + r₂, Fin.addCases x₁ x₂, ?_⟩
    rw [Fin.sum_univ_add, ← hx₁, ← hx₂]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by simp [Fin.addCases_left]
    · exact Finset.sum_congr rfl fun k _ ↦ by simp [Fin.addCases_right]

/-- The **tensor rank** `r(T)` of `T ∈ ⨂[𝕜] i, V i`: the minimum number of simple tensors summing
to `T` (`main.tex:314, 324`). -/
noncomputable def tensorRank (T : ⨂[𝕜] i, V i) : ℕ := by
  classical
  exact Nat.find (exists_hasTensorDecomp T)

theorem tensorRank_le_of_hasTensorDecomp {T : ⨂[𝕜] i, V i} {r : ℕ} (h : HasTensorDecomp T r) :
    tensorRank T ≤ r := by
  classical
  unfold tensorRank
  exact Nat.find_min' (exists_hasTensorDecomp T) h

theorem hasTensorDecomp_tensorRank (T : ⨂[𝕜] i, V i) :
    HasTensorDecomp T (tensorRank T) := by
  classical
  unfold tensorRank
  exact Nat.find_spec (exists_hasTensorDecomp T)

end TensorRankBasic

section TensorRankBound

variable {ι 𝕜 : Type*} [Fintype ι] [Nonempty ι] [Field 𝕜]
variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module 𝕜 (V i)]

/-- Strong upper bound on the tensor rank (`main.tex:324`, citing [BFZ23]):
`r(T) * max_i d i ≤ ∏ i, d i`. -/
theorem tensorRank_mul_max_le_prod [∀ i, FiniteDimensional 𝕜 (V i)] (T : ⨂[𝕜] i, V i) :
    tensorRank T * (Finset.univ.sup fun i ↦ finrank 𝕜 (V i)) ≤ ∏ i, finrank 𝕜 (V i) := by
  classical
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ finrank 𝕜 (V i)) Finset.univ_nonempty
  have hsup : (Finset.univ.sup fun i ↦ finrank 𝕜 (V i)) = finrank 𝕜 (V i₀) :=
    le_antisymm (Finset.sup_le fun i _ ↦ hi₀ i (Finset.mem_univ i))
      (Finset.le_sup (f := fun i ↦ finrank 𝕜 (V i)) (Finset.mem_univ i₀))
  rw [hsup]
  let b : ∀ i, Basis (Fin (finrank 𝕜 (V i))) 𝕜 (V i) := fun i ↦ Module.finBasis 𝕜 (V i)
  let B := Basis.piTensorProduct b
  -- Group basis terms by all coordinates except `i₀`; each fiber sums to a single simple tensor.
  let Rest := ∀ i : {j : ι // j ≠ i₀}, Fin (finrank 𝕜 (V i.1))
  let fiber : Rest → V i₀ := fun p ↦
    ∑ a : Fin (finrank 𝕜 (V i₀)),
      B.repr T (fun i ↦ if h : i = i₀ then h ▸ a else p ⟨i, h⟩) • b i₀ a
  let vec : Rest → ∀ i, V i := fun p i ↦
    if h : i = i₀ then h ▸ fiber p else b i (p ⟨i, h⟩)
  have hdecomp : ∑ p : Rest, (⨂ₜ[𝕜] i, vec p i) = T := by
    have hsplit : ∀ p : Rest,
        (⨂ₜ[𝕜] i, vec p i) =
          ∑ a : Fin (finrank 𝕜 (V i₀)),
            B.repr T (fun i ↦ if h : i = i₀ then h ▸ a else p ⟨i, h⟩) •
              ⨂ₜ[𝕜] i, b i (if h : i = i₀ then h ▸ a else p ⟨i, h⟩) := by
      intro p
      have hvec : vec p = Function.update (vec p) i₀ (fiber p) := by
        ext i
        by_cases h : i = i₀
        · subst h; simp [vec]
        · simp [h, vec]
      rw [hvec]
      change (PiTensorProduct.tprod 𝕜) (Function.update (vec p) i₀ (∑ a, _)) = _
      rw [(PiTensorProduct.tprod 𝕜).map_update_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [(PiTensorProduct.tprod 𝕜).map_update_smul]
      congr 1
      apply congrArg (PiTensorProduct.tprod 𝕜)
      ext i
      by_cases h : i = i₀
      · subst h; simp
      · simp [h, vec]
    simp_rw [hsplit]
    let e : (Rest × Fin (finrank 𝕜 (V i₀))) ≃ (∀ i, Fin (finrank 𝕜 (V i))) :=
      { toFun := fun ⟨p, a⟩ i ↦ if h : i = i₀ then h ▸ a else p ⟨i, h⟩
        invFun := fun f ↦ (fun j ↦ f j.1, f i₀)
        left_inv := fun ⟨p, a⟩ ↦ by
          ext i
          · simp [i.2]
          · simp
        right_inv := fun f ↦ by
          ext i
          by_cases h : i = i₀
          · subst h; simp
          · simp [h] }
    rw [← Fintype.sum_prod_type', Fintype.sum_equiv e _
      (fun f ↦ B.repr T f • ⨂ₜ[𝕜] i, b i (f i)) (fun ⟨p, a⟩ ↦ rfl)]
    simpa [B, Basis.piTensorProduct_apply, Finsupp.sum_fintype] using B.sum_repr T
  let eR := Fintype.equivFin Rest
  have hhas : HasTensorDecomp T (Fintype.card Rest) :=
    ⟨fun k ↦ vec (eR.symm k), (Fintype.sum_equiv eR.symm _ _ fun _ ↦ rfl).trans hdecomp⟩
  have hcard : Fintype.card Rest * finrank 𝕜 (V i₀) = ∏ i, finrank 𝕜 (V i) := by
    have hrest : Fintype.card Rest = ∏ i ∈ Finset.univ.erase i₀, finrank 𝕜 (V i) := by
      simp only [Rest, Fintype.card_pi, Fintype.card_fin]
      exact (Finset.prod_subtype (Finset.univ.erase i₀) (p := fun j ↦ j ≠ i₀)
        (fun x ↦ by simp) (fun i ↦ finrank 𝕜 (V i))).symm
    rw [hrest, mul_comm]
    exact Finset.mul_prod_erase Finset.univ (fun i ↦ finrank 𝕜 (V i)) (Finset.mem_univ i₀)
  rw [← hcard]
  exact Nat.mul_le_mul_right _ (tensorRank_le_of_hasTensorDecomp hhas)

/-- Exact division form of the tensor-rank upper bound (`main.tex:324`):
`r(T) ≤ (∏ i, finrank 𝕜 (V i)) / max_i (finrank 𝕜 (V i))`. -/
theorem tensorRank_le_prod_div_max [∀ i, FiniteDimensional 𝕜 (V i)]
    (hpos : ∃ i, 0 < finrank 𝕜 (V i)) (T : ⨂[𝕜] i, V i) :
    tensorRank T ≤ (∏ i, finrank 𝕜 (V i)) / (Finset.univ.sup fun i ↦ finrank 𝕜 (V i)) := by
  obtain ⟨i, hi⟩ := hpos
  have hsup_pos : 0 < Finset.univ.sup fun j ↦ finrank 𝕜 (V j) :=
    lt_of_lt_of_le hi (Finset.le_sup (f := fun j ↦ finrank 𝕜 (V j)) (Finset.mem_univ i))
  exact (Nat.le_div_iff_mul_le hsup_pos).mpr (tensorRank_mul_max_le_prod T)

end TensorRankBound

end Papers.arxiv_2508_07933
