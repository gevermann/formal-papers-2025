module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Geometry.Manifold.Instances.Stiefel

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Permuted Tensor Eigenproblem and Injective Norm

This module formalizes the permuted eigenvalue problem and the injective norm for real totally
antisymmetric order-`p` tensors on `ℝ^N`, modeled canonically as
`AlternatingMap ℝ (EuclideanSpace ℝ (Fin N)) ℝ (Fin p)`:

* contraction operator `eigenOp` and unnormalized residual `eigenResidual`, together with their
  Riesz inner-product characterizations and Levi-Civita / order-`3` coordinate formulas;
* equality of per-flavour eigenvalues on unit-norm tuples, orthonormality and Stiefel manifold
  membership (`TauCeti.stiefel (EuclideanSpace ℝ (Fin N)) p`) of nonzero unit eigenpairs, common
  norms of residual zeros, and sign-flip symmetry;
* the rescaling bijection `rescalingEquiv` (`3 ≤ p`) between positive unit eigenpairs `(z, w)`
  and nonzero solutions `v` of `eigenResidual T v = 0` via `z = (‖v_i‖ ^ (p - 2))⁻¹`;
* the injective norm `injectiveNorm`, compactness attainment on `(S^{N - 1})^p`, the variational
  proof that maximizers form unit eigenpairs, and the identifications of `injectiveNorm T` with
  the largest positive eigenvalue and inverse `(p - 2)`-th power of the smallest eigenvector norm;
* concrete verification on the determinant `3`-tensor `detTensor3` on `ℝ^3`.

## Main declarations

* `Papers.arxiv_2510_20398.AntisymTensor`
* `Papers.arxiv_2510_20398.eigenOp`, `Papers.arxiv_2510_20398.eigenOp_eq_leviCivita_sum`,
  `Papers.arxiv_2510_20398.eigenOp_three_eq`
* `Papers.arxiv_2510_20398.eigenResidual`, `Papers.arxiv_2510_20398.IsUnitEigenpair`
* `Papers.arxiv_2510_20398.eigenvalues_all_equal`,
  `Papers.arxiv_2510_20398.unitEigenpair_orthonormal`,
  `Papers.arxiv_2510_20398.unitEigenpair_mem_stiefel`,
  `Papers.arxiv_2510_20398.eigenResidual_eq_zero_orthonormal`,
  `Papers.arxiv_2510_20398.unitEigenpair_sign_flip`
* `Papers.arxiv_2510_20398.rescalingEquiv`
* `Papers.arxiv_2510_20398.injectiveNorm`,
  `Papers.arxiv_2510_20398.isUnitEigenpair_of_attains_injectiveNorm`,
  `Papers.arxiv_2510_20398.injectiveNorm_eq_sSup_eigenvalue`,
  `Papers.arxiv_2510_20398.injectiveNorm_eq_inv_sInf_norm_pow`
* `Papers.arxiv_2510_20398.detTensor3`,
  `Papers.arxiv_2510_20398.detTensor3_unitEigenpair_and_injectiveNorm`

## Source correspondence

* `arXiv:2510.20398v1`, `sec:eigenprob` (`main.tex:189–247`): `eigenproblem-lambda-system`,
  `eq:eigenvalues-all-equal`, `eq:original-diagonal-property`, `eq:norm-to-eigenval`,
  `eq:eigenproblem-condensed-form`, `eq:lamvecrel`.
* `arXiv:2510.20398v1`, `sec:randomtensor` (`main.tex:260–264`): `eq:fia-def`.
* `arXiv:2510.20398v1`, `sec:genuinerhovandedge` (`main.tex:1858–1872`): injective norm definition
  and variational identification with largest eigenvalue and inverse smallest eigenvector norm.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_20398

open scoped InnerProductSpace

/-- Real totally antisymmetric order-`p` tensor on `ℝ^N`, represented canonically as an
`ℝ`-multilinear alternating form on `p` copies of `EuclideanSpace ℝ (Fin N)`. -/
abbrev AntisymTensor (N p : ℕ) : Type :=
  AlternatingMap ℝ (EuclideanSpace ℝ (Fin N)) ℝ (Fin p)

private lemma euclidean_eq_sum_single {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) :
    w = ∑ a : Fin N, w a • EuclideanSpace.single a (1 : ℝ) := by
  ext b; simp [Pi.single_apply]

private lemma alternating_eq_sum_single {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    T v = ∑ f : Fin p → Fin N,
      (∏ k : Fin p, v k (f k)) * T (fun k ↦ EuclideanSpace.single (f k) 1) := by
  have hv : v = fun k ↦ ∑ a : Fin N, v k a • EuclideanSpace.single a (1 : ℝ) :=
    funext fun k ↦ euclidean_eq_sum_single (v k)
  conv_lhs => rw [hv]
  change T.toMultilinearMap (fun k ↦ ∑ a : Fin N, v k a • EuclideanSpace.single a (1 : ℝ)) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simpa [smul_eq_mul] using
    T.map_smul_univ (fun k ↦ v k (f k)) (fun k ↦ EuclideanSpace.single (f k) (1 : ℝ))

private lemma continuous_alternatingMap {N p : ℕ} (T : AntisymTensor N p) : Continuous T := by
  have h_eq : (T : (Fin p → EuclideanSpace ℝ (Fin N)) → ℝ) = fun v ↦
      ∑ f : Fin p → Fin N,
        (∏ k : Fin p, (EuclideanSpace.proj (f k) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (v k)) *
          T (fun k ↦ EuclideanSpace.single (f k) 1) := by
    ext v; exact alternating_eq_sum_single T v
  rw [h_eq]; fun_prop

private lemma card_perm_apply_eq {p : ℕ} (hp : 1 ≤ p) (i₀ i : Fin p) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ σ i₀ = i).card = (p - 1).factorial := by
  have hfib : ∀ j : Fin p,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ σ i₀ = j).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ σ i₀ = i).card := fun j ↦ by
    refine Finset.card_bij (fun σ _ ↦ Equiv.swap i j * σ) ?_ ?_ ?_
    · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; simp [hσ]
    · intro _ _ _ _ hmul; exact mul_left_cancel hmul
    · intro σ hσ
      refine ⟨Equiv.swap i j * σ, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; simp [hσ]
  have hsum : ∑ j : Fin p,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ σ i₀ = j).card = p.factorial := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin p))))
      (t := (Finset.univ : Finset (Fin p))) (f := fun σ ↦ σ i₀) (fun _ _ ↦ Finset.mem_univ _)
    simpa [Fintype.card_perm, Fintype.card_fin] using hcard.symm
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hfac : p.factorial = p * (p - 1).factorial := by
    cases p with | zero => omega | succ n => simp [Nat.factorial_succ]
  exact Nat.eq_of_mul_eq_mul_left hp (hsum.trans hfac)

/-! ### Permuted Contraction Operator `eigenOp` -/

/-- The `i`-th permuted contraction vector `eigenOp T v i` in `ℝ^N` associated to `T` and `v`,
characterized by `⟪w, eigenOp T v i⟫_ℝ = T (Function.update v i w)`. -/
noncomputable def eigenOp {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm fun a ↦
    T (Function.update v i (EuclideanSpace.single a 1))

/-- Explicit coordinate formula defining `eigenOp`. -/
theorem eigenOp_def {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) :
    eigenOp T v i = (EuclideanSpace.equiv (Fin N) ℝ).symm fun a ↦
      T (Function.update v i (EuclideanSpace.single a 1)) := by rfl

/-- Evaluating coordinate `a` of `eigenOp T v i` contracts slot `i` against `e_a`. -/
@[simp]
theorem eigenOp_apply_coord {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) (a : Fin N) :
    eigenOp T v i a = T (Function.update v i (EuclideanSpace.single a 1)) := by rfl

/-- Riesz characterization of `eigenOp` in the right inner-product slot. -/
@[simp]
theorem inner_eigenOp {N p : ℕ} (T : AntisymTensor N p) (v : Fin p → EuclideanSpace ℝ (Fin N))
    (i : Fin p) (w : EuclideanSpace ℝ (Fin N)) :
    ⟪w, eigenOp T v i⟫_ℝ = T (Function.update v i w) := by
  conv_rhs => rw [euclidean_eq_sum_single w]
  rw [T.map_update_sum, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [T.map_update_smul, mul_comm]

/-- Riesz characterization of `eigenOp` in the left inner-product slot. -/
@[simp]
theorem eigenOp_inner {N p : ℕ} (T : AntisymTensor N p) (v : Fin p → EuclideanSpace ℝ (Fin N))
    (i : Fin p) (w : EuclideanSpace ℝ (Fin N)) :
    ⟪eigenOp T v i, w⟫_ℝ = T (Function.update v i w) := by
  rw [real_inner_comm, inner_eigenOp]

/-- Contracting `eigenOp T v i` against `v i` recovers `T v` independently of `i`. -/
theorem inner_eigenOp_self {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) : ⟪v i, eigenOp T v i⟫_ℝ = T v := by
  rw [inner_eigenOp, Function.update_eq_self]

/-- Contracting `eigenOp T v i` against `v j` for `i ≠ j` vanishes by antisymmetry of `T`. -/
theorem inner_eigenOp_of_ne {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) {i j : Fin p} (hij : i ≠ j) :
    ⟪v j, eigenOp T v i⟫_ℝ = 0 := by
  rw [inner_eigenOp]; exact T.map_update_self v hij

/-- Homogeneous degree-`(p - 1)` scaling of `eigenOp` under uniform rescaling of `v`. -/
theorem eigenOp_smul {N p : ℕ} (T : AntisymTensor N p) (c : ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) :
    eigenOp T (c • v) i = c ^ (p - 1) • eigenOp T v i := by
  ext a; simp only [eigenOp_apply_coord, PiLp.smul_apply, smul_eq_mul]
  have hupd : Function.update (c • v) i (EuclideanSpace.single a 1) =
      fun j ↦ (if j = i then (1 : ℝ) else c) •
        Function.update v i (EuclideanSpace.single a 1) j := by
    ext j b; by_cases hji : j = i <;> simp [hji]
  rw [hupd, T.map_smul_univ, smul_eq_mul]; congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ if j = i then (1 : ℝ) else c)
    (Finset.mem_univ i)]
  simp only [↓reduceIte, one_mul]
  have hprod : (∏ j ∈ (Finset.univ : Finset (Fin p)).erase i, if j = i then (1 : ℝ) else c) =
      ∏ _j ∈ (Finset.univ : Finset (Fin p)).erase i, c :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

private lemma eigenOp_update_self {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) (u : EuclideanSpace ℝ (Fin N)) :
    eigenOp T (Function.update v i u) i = eigenOp T v i := by ext a; simp

private lemma eigenOp_update_neg_of_ne {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) {i j : Fin p} (hij : i ≠ j) :
    eigenOp T (Function.update v i (-v i)) j = -eigenOp T v j := by
  ext a; simp only [eigenOp_apply_coord, PiLp.neg_apply]
  rw [Function.update_comm hij (-v i) (EuclideanSpace.single a 1) v, T.map_update_neg]
  congr 2; ext k b; by_cases hki : k = i
  · subst hki; simp [hij]
  · simp [hki]

/-! ### Levi-Civita and Order-3 Coordinate Correspondence -/

/-- Equivalence between `eigenOp` and the normalized Levi-Civita permutation contraction
`(1 / (p - 1)!) ∑_{σ(0) = i} sign(σ) T(e_a, v^{σ(1)}, ..., v^{σ(p - 1)})`. -/
theorem eigenOp_eq_leviCivita_sum {N p : ℕ} (hp : 1 ≤ p) (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) (a : Fin N) :
    (eigenOp T v i).ofLp a =
      (1 / ((p - 1).factorial : ℝ)) *
        ∑ σ : Equiv.Perm (Fin p),
          if σ ⟨0, hp⟩ = i then
            (Equiv.Perm.sign σ : ℝ) *
              T (fun k ↦ if k = ⟨0, hp⟩ then EuclideanSpace.single a 1 else v (σ k))
          else 0 := by
  rw [eigenOp_apply_coord, ← Finset.sum_filter]
  let i₀ : Fin p := ⟨0, hp⟩
  have hsum : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin p) ↦ σ i₀ = i),
      (Equiv.Perm.sign σ : ℝ) *
        T (fun k ↦ if k = i₀ then EuclideanSpace.single a 1 else v (σ k))) =
      ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin p) ↦ σ i₀ = i),
        T (Function.update v i (EuclideanSpace.single a 1)) := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hσi : σ i₀ = i := (Finset.mem_filter.mp hσ).2
    have hfun : (fun k ↦ if k = i₀ then EuclideanSpace.single a 1 else v (σ k)) =
        Function.update v i (EuclideanSpace.single a 1) ∘ σ := by
      ext k b; by_cases hk : k = i₀
      · subst hk; simp [hσi]
      · simp [hk, ← hσi, σ.injective.ne hk]
    rw [hfun, T.map_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  rw [hsum, Finset.sum_const, card_perm_apply_eq hp i₀ i, nsmul_eq_mul]
  have hfac_ne : ((p - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac_ne]

/-- Full Einstein-summation coordinate expansion of `eigenOp` matching
`(1 / (p - 1)!) ε^{i i_2 ... i_p} T_{a a_2 ... a_p} v^{i_2}_{a_2} ... v^{i_p}_{a_p}`. -/
theorem eigenOp_eq_leviCivita_coord_sum {N p : ℕ} (hp : 1 ≤ p) (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) (a : Fin N) :
    (eigenOp T v i).ofLp a =
      (1 / ((p - 1).factorial : ℝ)) *
        ∑ σ : Equiv.Perm (Fin p),
          if σ ⟨0, hp⟩ = i then
            ∑ b : Fin p → Fin N,
              if b ⟨0, hp⟩ = a then
                (Equiv.Perm.sign σ : ℝ) * T (fun k ↦ EuclideanSpace.single (b k) 1) *
                  ∏ k ∈ (Finset.univ : Finset (Fin p)).erase ⟨0, hp⟩, v (σ k) (b k)
              else 0
          else 0 := by
  rw [eigenOp_eq_leviCivita_sum hp T v i a]; congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  split_ifs with hσ
  · rw [alternating_eq_sum_single T, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    let i₀ : Fin p := ⟨0, hp⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hhead : (if i₀ = i₀ then EuclideanSpace.single a (1 : ℝ) else v (σ i₀)) (b i₀) =
        if b i₀ = a then 1 else 0 := by simp [eq_comm]
    have htail : (∏ k ∈ (Finset.univ : Finset (Fin p)).erase i₀,
        (if k = i₀ then EuclideanSpace.single a (1 : ℝ) else v (σ k)) (b k)) =
        ∏ k ∈ (Finset.univ : Finset (Fin p)).erase i₀, v (σ k) (b k) :=
      Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
    rw [hhead, htail]; split_ifs with hb <;> ring
  · rfl

private lemma apply_three_single_right {N : ℕ} (T : AntisymTensor N 3)
    (x y z : EuclideanSpace ℝ (Fin N)) :
    T ![x, y, z] = ∑ b : Fin N, ∑ c : Fin N,
      T ![x, EuclideanSpace.single b 1, EuclideanSpace.single c 1] * y b * z c := by
  have hstep : ∀ c : Fin N,
      T (Function.update ![x, y, 0] 2 (z c • EuclideanSpace.single c 1)) =
        ∑ b : Fin N,
          T ![x, EuclideanSpace.single b 1, EuclideanSpace.single c 1] * y b * z c := fun c ↦ by
    rw [T.map_update_smul, smul_eq_mul]
    have h2 : Function.update ![x, y, 0] 2 (EuclideanSpace.single c (1 : ℝ)) =
        Function.update ![x, 0, EuclideanSpace.single c 1] 1 y := by
      ext k d; fin_cases k <;> simp
    conv_lhs => rw [h2, euclidean_eq_sum_single y, T.map_update_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [T.map_update_smul, smul_eq_mul]
    have h3 : Function.update ![x, 0, EuclideanSpace.single c 1] 1
        (EuclideanSpace.single b (1 : ℝ)) =
        ![x, EuclideanSpace.single b 1, EuclideanSpace.single c 1] := by
      ext k d; fin_cases k <;> simp
    rw [h3]; ring
  have h1 : ![x, y, z] = Function.update ![x, y, 0] 2 z := by ext k d; fin_cases k <;> simp
  conv_lhs => rw [h1, euclidean_eq_sum_single z, T.map_update_sum]
  simp_rw [hstep]
  exact Finset.sum_comm

/-- Explicit coordinate expansion of `eigenOp` for order `p = 3`, matching the three cyclic
equations `T_{abc} w^2_b w^3_c`, `T_{abc} w^3_b w^1_c`, and `T_{abc} w^1_b w^2_c`. -/
theorem eigenOp_three_eq {N : ℕ} (T : AntisymTensor N 3)
    (w : Fin 3 → EuclideanSpace ℝ (Fin N)) (a : Fin N) :
    (eigenOp T w 0).ofLp a =
        (∑ b : Fin N, ∑ c : Fin N,
          T ![EuclideanSpace.single a 1, EuclideanSpace.single b 1, EuclideanSpace.single c 1] *
            w 1 b * w 2 c) ∧
      (eigenOp T w 1).ofLp a =
        (∑ b : Fin N, ∑ c : Fin N,
          T ![EuclideanSpace.single a 1, EuclideanSpace.single b 1, EuclideanSpace.single c 1] *
            w 2 b * w 0 c) ∧
      (eigenOp T w 2).ofLp a =
        (∑ b : Fin N, ∑ c : Fin N,
          T ![EuclideanSpace.single a 1, EuclideanSpace.single b 1, EuclideanSpace.single c 1] *
            w 0 b * w 1 c) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eigenOp_apply_coord]
    have h0 : Function.update w 0 (EuclideanSpace.single a 1) =
        ![EuclideanSpace.single a 1, w 1, w 2] := by ext k d; fin_cases k <;> simp
    rw [h0, apply_three_single_right]
  · rw [eigenOp_apply_coord]
    have h1 : Function.update w 1 (EuclideanSpace.single a 1) =
        (![EuclideanSpace.single a 1, w 2, w 0] ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 1 := by
      ext k d; fin_cases k <;> rfl
    rw [h1, T.map_swap _ (by decide), T.map_swap _ (by decide), neg_neg, apply_three_single_right]
  · rw [eigenOp_apply_coord]
    have h2 : Function.update w 2 (EuclideanSpace.single a 1) =
        (![EuclideanSpace.single a 1, w 0, w 1] ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 2 := by
      ext k d; fin_cases k <;> rfl
    rw [h2, T.map_swap _ (by decide), T.map_swap _ (by decide), neg_neg, apply_three_single_right]

/-! ### Residual Map `eigenResidual` and Unit Eigenpairs `IsUnitEigenpair` -/

/-- Unnormalized permuted eigenproblem residual `f^i_a = v^i_a - (eigenOp T v i)_a`. -/
noncomputable def eigenResidual {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) : Fin p → EuclideanSpace ℝ (Fin N) :=
  fun i ↦ v i - eigenOp T v i

/-- Function-level unfolding of `eigenResidual`. -/
theorem eigenResidual_def {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    eigenResidual T v = fun i ↦ v i - eigenOp T v i := by rfl

/-- Flavourwise evaluation of `eigenResidual`. -/
@[simp]
theorem eigenResidual_apply {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) :
    eigenResidual T v i = v i - eigenOp T v i := by rfl

/-- `eigenResidual T v = 0` holds if and only if `eigenOp T v i = v i` for every flavour `i`. -/
theorem eigenResidual_eq_zero_iff {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    eigenResidual T v = 0 ↔ ∀ i, eigenOp T v i = v i := by
  simp [funext_iff, sub_eq_zero, eq_comm]

/-- Normalized permuted eigenpair predicate: unit norms and `eigenOp T w i = z • w i`. -/
def IsUnitEigenpair {N p : ℕ} (T : AntisymTensor N p)
    (z : ℝ) (w : Fin p → EuclideanSpace ℝ (Fin N)) : Prop :=
  (∀ i, ‖w i‖ = 1) ∧ ∀ i, eigenOp T w i = z • w i

/-- Unfolding equality for `IsUnitEigenpair`. -/
theorem isUnitEigenpair_def {N p : ℕ} (T : AntisymTensor N p)
    (z : ℝ) (w : Fin p → EuclideanSpace ℝ (Fin N)) :
    IsUnitEigenpair T z w = ((∀ i, ‖w i‖ = 1) ∧ ∀ i, eigenOp T w i = z • w i) := by rfl

/-- Logical characterization of `IsUnitEigenpair`. -/
@[simp]
theorem isUnitEigenpair_iff {N p : ℕ} (T : AntisymTensor N p)
    (z : ℝ) (w : Fin p → EuclideanSpace ℝ (Fin N)) :
    IsUnitEigenpair T z w ↔ (∀ i, ‖w i‖ = 1) ∧ ∀ i, eigenOp T w i = z • w i := by rfl

/-! ### Equal-Eigenvalues, Orthonormality, Stiefel Membership, and Sign Symmetry -/

/-- For any tuple `w` of unit vectors satisfying `eigenOp T w i = z i • w i`, every per-flavour
scalar `z i` equals `T w`, and hence all per-flavour eigenvalues coincide. -/
theorem eigenvalues_all_equal {N p : ℕ} (T : AntisymTensor N p) {z : Fin p → ℝ}
    {w : Fin p → EuclideanSpace ℝ (Fin N)} (hw : ∀ i, ‖w i‖ = 1)
    (heig : ∀ i, eigenOp T w i = z i • w i) : (∀ i, z i = T w) ∧ ∀ i j, z i = z j := by
  have hz : ∀ i, z i = T w := fun i ↦ by
    have hinner := inner_eigenOp_self T w i
    rw [heig i, real_inner_smul_right, real_inner_self_eq_norm_sq, hw i, one_pow, mul_one] at hinner
    exact hinner
  exact ⟨hz, fun i j ↦ (hz i).trans (hz j).symm⟩

/-- Every unit eigenpair `(z, w)` with `z ≠ 0` has an orthonormal tuple `w`. -/
theorem unitEigenpair_orthonormal {N p : ℕ} {T : AntisymTensor N p} {z : ℝ}
    {w : Fin p → EuclideanSpace ℝ (Fin N)} (hw : IsUnitEigenpair T z w) (hz : z ≠ 0) :
    Orthonormal ℝ w := by
  rw [orthonormal_iff_ite]; intro i j; by_cases hij : i = j
  · subst hij; simp [hw.1 i]
  · simp only [hij, ↓reduceIte]
    have horth := inner_eigenOp_of_ne T w (Ne.symm hij)
    rw [hw.2 j, real_inner_smul_right] at horth
    exact (mul_eq_zero.mp horth).resolve_left hz

/-- Every unit eigenpair `(z, w)` with `z ≠ 0` lies in the Stiefel manifold
`TauCeti.stiefel (EuclideanSpace ℝ (Fin N)) p`. -/
theorem unitEigenpair_mem_stiefel {N p : ℕ} {T : AntisymTensor N p} {z : ℝ}
    {w : Fin p → EuclideanSpace ℝ (Fin N)} (hw : IsUnitEigenpair T z w) (hz : z ≠ 0) :
    w ∈ TauCeti.stiefel (EuclideanSpace ℝ (Fin N)) p := by
  exact TauCeti.mem_stiefel_iff.mpr (unitEigenpair_orthonormal hw hz)

/-- Any zero `v` of `eigenResidual T` consists of pairwise orthogonal vectors whose squared norms
all equal `T v`, so all vectors `v i` share a common Euclidean norm. -/
theorem eigenResidual_eq_zero_orthonormal {N p : ℕ} {T : AntisymTensor N p}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : eigenResidual T v = 0) :
    (∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0) ∧
      (∀ i, ‖v i‖ ^ 2 = T v) ∧ ∀ i j, ‖v i‖ = ‖v j‖ := by
  have heq : ∀ i, eigenOp T v i = v i := (eigenResidual_eq_zero_iff T v).mp hv
  have horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0 := fun i j hij ↦ by
    rw [← heq j]; exact inner_eigenOp_of_ne T v hij.symm
  have hsq : ∀ i, ‖v i‖ ^ 2 = T v := fun i ↦ by
    rw [← real_inner_self_eq_norm_sq, ← inner_eigenOp_self T v i, heq i]
  refine ⟨horth, hsq, fun i j ↦ ?_⟩
  have hsq_eq : ‖v i‖ ^ 2 = ‖v j‖ ^ 2 := (hsq i).trans (hsq j).symm
  nlinarith [norm_nonneg (v i), norm_nonneg (v j)]

/-- Flipping `w ⟨0, hp⟩ ↦ -w ⟨0, hp⟩` negates the eigenvalue `z`. -/
theorem unitEigenpair_sign_flip {N p : ℕ} (hp : 1 ≤ p) {T : AntisymTensor N p} {z : ℝ}
    {w : Fin p → EuclideanSpace ℝ (Fin N)} (hw : IsUnitEigenpair T z w) :
    IsUnitEigenpair T (-z) (Function.update w ⟨0, hp⟩ (-w ⟨0, hp⟩)) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hj : j = ⟨0, hp⟩
    · subst hj; rw [Function.update_self, norm_neg, hw.1]
    · rw [Function.update_of_ne hj, hw.1]
  · by_cases hj : j = ⟨0, hp⟩
    · subst hj; rw [eigenOp_update_self, hw.2, Function.update_self, neg_smul, smul_neg, neg_neg]
    · rw [eigenOp_update_neg_of_ne T w (Ne.symm hj), hw.2 j, Function.update_of_ne hj, neg_smul]

/-! ### Rescaling Equivalence (`3 ≤ p`) -/

/-- Normalizing a positive-norm zero `v` of `eigenResidual T` yields a positive unit eigenpair
`(z, w)` with `w = ν⁻¹ • v` and `z = (ν ^ (p - 2))⁻¹`. -/
theorem isUnitEigenpair_of_eigenResidual_eq_zero {N p : ℕ} (hp : 3 ≤ p) {T : AntisymTensor N p}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} {ν : ℝ}
    (hv : eigenResidual T v = 0) (hnorm : ∀ i, ‖v i‖ = ν) (hν : 0 < ν) :
    0 < (ν ^ (p - 2))⁻¹ ∧ IsUnitEigenpair T (ν ^ (p - 2))⁻¹ (ν⁻¹ • v) := by
  have heq : ∀ i, eigenOp T v i = v i := (eigenResidual_eq_zero_iff T v).mp hv
  refine ⟨inv_pos.mpr (pow_pos hν _), fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hν), hnorm i,
      inv_mul_cancel₀ hν.ne']
  · rw [eigenOp_smul, heq i, Pi.smul_apply, smul_smul]; congr 1
    have hp1 : p - 1 = (p - 2) + 1 := by omega
    rw [hp1, pow_succ, inv_pow, mul_inv_eq_iff_eq_mul₀ hν.ne', mul_assoc,
      inv_mul_cancel₀ hν.ne', mul_one]

/-- Rescaling a positive unit eigenpair `(z, w)` by `ν = z ^ (-1 / (p - 2))` yields a zero
`v = ν • w` of `eigenResidual T` of common positive norm `ν` satisfying `z = (ν ^ (p - 2))⁻¹`. -/
theorem eigenResidual_eq_zero_of_isUnitEigenpair {N p : ℕ} (hp : 3 ≤ p) {T : AntisymTensor N p}
    {z : ℝ} {w : Fin p → EuclideanSpace ℝ (Fin N)} (hw : IsUnitEigenpair T z w) (hz : 0 < z) :
    let ν := z ^ (-(1 : ℝ) / ((p : ℝ) - 2))
    0 < ν ∧ eigenResidual T (ν • w) = 0 ∧ (∀ i, ‖(ν • w) i‖ = ν) ∧ z = (ν ^ (p - 2))⁻¹ := by
  intro ν
  have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hν_pos : 0 < ν := Real.rpow_pos_of_pos hz _
  have hcast : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := Nat.cast_sub (by omega)
  have hz_eq : z = (ν ^ (p - 2))⁻¹ := by
    rw [← Real.rpow_natCast ν (p - 2), hcast]; dsimp only [ν]; rw [← Real.rpow_mul hz.le]
    have hexp : -(1 : ℝ) / ((p : ℝ) - 2) * ((p : ℝ) - 2) = -1 := by field_simp [hp2_pos.ne']
    rw [hexp, Real.rpow_neg_one, inv_inv]
  have hnorm : ∀ i, ‖(ν • w) i‖ = ν := fun i ↦ by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hν_pos, hw.1 i, mul_one]
  refine ⟨hν_pos, (eigenResidual_eq_zero_iff T (ν • w)).mpr fun i ↦ ?_, hnorm, hz_eq⟩
  rw [eigenOp_smul, hw.2 i, Pi.smul_apply, smul_smul]; congr 1
  have hp1 : p - 1 = (p - 2) + 1 := by omega
  rw [hp1, pow_succ, hz_eq, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hν_pos.ne'), one_mul]

/-- Canonical rescaling bijection (`3 ≤ p`) between positive unit eigenpairs `(z, w)` of `T` and
nonzero solutions `v` of `eigenResidual T v = 0`. -/
noncomputable def rescalingEquiv {N p : ℕ} (hp : 3 ≤ p) (T : AntisymTensor N p) :
    { q : ℝ × (Fin p → EuclideanSpace ℝ (Fin N)) // 0 < q.1 ∧ IsUnitEigenpair T q.1 q.2 } ≃
      { v : Fin p → EuclideanSpace ℝ (Fin N) // eigenResidual T v = 0 ∧ v ≠ 0 } where
  toFun q :=
    ⟨q.1.1 ^ (-(1 : ℝ) / ((p : ℝ) - 2)) • q.1.2, by
      obtain ⟨hpos, hres, hnorm, _⟩ := eigenResidual_eq_zero_of_isUnitEigenpair hp q.2.2 q.2.1
      refine ⟨hres, fun hzero ↦ ?_⟩
      have h0 := hnorm ⟨0, by omega⟩
      rw [hzero, Pi.zero_apply, norm_zero] at h0; linarith⟩
  invFun v :=
    ⟨((‖v.1 ⟨0, by omega⟩‖ ^ (p - 2))⁻¹, ‖v.1 ⟨0, by omega⟩‖⁻¹ • v.1), by
      have horth := (eigenResidual_eq_zero_orthonormal v.2.1).2.2
      have hν : 0 < ‖v.1 ⟨0, by omega⟩‖ := by
        by_contra! hle; apply v.2.2; funext j
        exact norm_eq_zero.mp ((horth j ⟨0, by omega⟩).trans (le_antisymm hle (norm_nonneg _)))
      exact isUnitEigenpair_of_eigenResidual_eq_zero hp v.2.1
        (fun j ↦ horth j ⟨0, by omega⟩) hν⟩
  left_inv q := by
    obtain ⟨⟨z, w⟩, hz, hw⟩ := q
    obtain ⟨hν, _, hnorm, hz_eq⟩ := eigenResidual_eq_zero_of_isUnitEigenpair hp hw hz
    apply Subtype.ext; apply Prod.ext <;> dsimp only
    · rw [hnorm ⟨0, by omega⟩, ← hz_eq]
    · rw [hnorm ⟨0, by omega⟩, smul_smul, inv_mul_cancel₀ hν.ne', one_smul]
  right_inv v := by
    obtain ⟨u, hres, hne⟩ := v
    have horth := (eigenResidual_eq_zero_orthonormal hres).2.2
    have hν : 0 < ‖u ⟨0, by omega⟩‖ := by
      by_contra! hle; apply hne; funext j
      exact norm_eq_zero.mp ((horth j ⟨0, by omega⟩).trans (le_antisymm hle (norm_nonneg _)))
    have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hcast : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := Nat.cast_sub (by omega)
    apply Subtype.ext; dsimp only
    have hpow : ((‖u ⟨0, by omega⟩‖ ^ (p - 2))⁻¹) ^ (-(1 : ℝ) / ((p : ℝ) - 2)) =
        ‖u ⟨0, by omega⟩‖ := by
      rw [← Real.rpow_natCast ‖u ⟨0, by omega⟩‖ (p - 2), hcast, ← Real.rpow_neg hν.le,
        ← Real.rpow_mul hν.le]
      have hexp : -((p : ℝ) - 2) * (-(1 : ℝ) / ((p : ℝ) - 2)) = 1 := by field_simp [hp2_pos.ne']
      rw [hexp, Real.rpow_one]
    rw [hpow, smul_smul, mul_inv_cancel₀ hν.ne', one_smul]

/-- Forward evaluation of `rescalingEquiv` on a positive unit eigenpair. -/
@[simp]
theorem rescalingEquiv_apply_coe {N p : ℕ} (hp : 3 ≤ p) (T : AntisymTensor N p)
    (q : { q : ℝ × (Fin p → EuclideanSpace ℝ (Fin N)) // 0 < q.1 ∧ IsUnitEigenpair T q.1 q.2 }) :
    (rescalingEquiv hp T q : Fin p → EuclideanSpace ℝ (Fin N)) =
      q.1.1 ^ (-(1 : ℝ) / ((p : ℝ) - 2)) • q.1.2 := by rfl

/-- Eigenvalue component of `(rescalingEquiv hp T).symm` on a nonzero residual zero. -/
@[simp]
theorem rescalingEquiv_symm_apply_fst {N p : ℕ} (hp : 3 ≤ p) (T : AntisymTensor N p)
    (v : { v : Fin p → EuclideanSpace ℝ (Fin N) // eigenResidual T v = 0 ∧ v ≠ 0 }) :
    ((rescalingEquiv hp T).symm v).1.1 = (‖v.1 ⟨0, by omega⟩‖ ^ (p - 2))⁻¹ := by rfl

/-- Unit eigentuple component of `(rescalingEquiv hp T).symm` on a nonzero residual zero. -/
@[simp]
theorem rescalingEquiv_symm_apply_snd {N p : ℕ} (hp : 3 ≤ p) (T : AntisymTensor N p)
    (v : { v : Fin p → EuclideanSpace ℝ (Fin N) // eigenResidual T v = 0 ∧ v ≠ 0 }) :
    ((rescalingEquiv hp T).symm v).1.2 = ‖v.1 ⟨0, by omega⟩‖⁻¹ • v.1 := by rfl

/-! ### Injective Norm and Variational Eigenvalue Identification -/

/-- The injective norm `‖T‖_inj` of a real alternating order-`p` tensor on `ℝ^N`. -/
noncomputable def injectiveNorm {N p : ℕ} (T : AntisymTensor N p) : ℝ :=
  sSup { r : ℝ | ∃ w : Fin p → EuclideanSpace ℝ (Fin N), (∀ i, ‖w i‖ = 1) ∧ r = T w }

/-- Unfolding equality for `injectiveNorm`. -/
theorem injectiveNorm_def {N p : ℕ} (T : AntisymTensor N p) :
    injectiveNorm T =
      sSup { r : ℝ | ∃ w : Fin p → EuclideanSpace ℝ (Fin N), (∀ i, ‖w i‖ = 1) ∧ r = T w } := by rfl

private lemma unitSphereTuple_eq_image {N p : ℕ} (T : AntisymTensor N p) :
    { r : ℝ | ∃ w : Fin p → EuclideanSpace ℝ (Fin N), (∀ i, ‖w i‖ = 1) ∧ r = T w } =
      T '' Set.pi Set.univ (fun _ : Fin p ↦ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  ext r; simp [Set.mem_pi, eq_comm]

private lemma isCompact_unitSphereTuple (N p : ℕ) :
    IsCompact (Set.pi Set.univ
      (fun _ : Fin p ↦ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) :=
  isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1

/-- Every tuple `w` of unit vectors satisfies `T w ≤ injectiveNorm T`. -/
theorem le_injectiveNorm {N p : ℕ} (T : AntisymTensor N p)
    {w : Fin p → EuclideanSpace ℝ (Fin N)} (hw : ∀ i, ‖w i‖ = 1) : T w ≤ injectiveNorm T := by
  rw [injectiveNorm_def, unitSphereTuple_eq_image]
  have hbdd : BddAbove (T '' Set.pi Set.univ
      (fun _ : Fin p ↦ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) :=
    ((isCompact_unitSphereTuple N p).image (continuous_alternatingMap T)).bddAbove
  exact le_csSup hbdd ⟨w, by simp [Set.mem_pi, hw], rfl⟩

/-- For `1 ≤ p`, `injectiveNorm T` is nonnegative by sign-flip symmetry. -/
theorem injectiveNorm_nonneg {N p : ℕ} (hp : 1 ≤ p) (T : AntisymTensor N p) :
    0 ≤ injectiveNorm T := by
  cases N with
  | zero =>
    have hempty : { r : ℝ | ∃ w : Fin p → EuclideanSpace ℝ (Fin 0),
        (∀ i, ‖w i‖ = 1) ∧ r = T w } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro w hw _; have h0 := hw ⟨0, hp⟩
      rw [Subsingleton.elim (w ⟨0, hp⟩) 0, norm_zero] at h0; norm_num at h0
    rw [injectiveNorm_def, hempty, Real.sSup_empty]
  | succ n =>
    let w : Fin p → EuclideanSpace ℝ (Fin (n + 1)) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    have hw : ∀ i, ‖w i‖ = 1 := fun _ ↦ by simp [w]
    let w' := Function.update w ⟨0, hp⟩ (-w ⟨0, hp⟩)
    have hw' : ∀ i, ‖w' i‖ = 1 := fun i ↦ by
      by_cases hi : i = ⟨0, hp⟩
      · subst hi; simp [w', hw]
      · simp [w', hi, hw]
    have hneg : T w' = -T w := by dsimp only [w']; rw [T.map_update_neg, Function.update_eq_self]
    linarith [le_injectiveNorm T hw, le_injectiveNorm T hw']

/-- For `1 ≤ N`, the supremum defining `injectiveNorm T` is attained on `(S^{N - 1})^p`. -/
theorem exists_attains_injectiveNorm {N p : ℕ} (hN : 1 ≤ N) (T : AntisymTensor N p) :
    ∃ w : Fin p → EuclideanSpace ℝ (Fin N), (∀ i, ‖w i‖ = 1) ∧ T w = injectiveNorm T := by
  let S := Set.pi Set.univ (fun _ : Fin p ↦ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hS_ne : S.Nonempty :=
    ⟨fun _ ↦ EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ), by simp [S, Set.mem_pi]⟩
  have hmem := ((isCompact_unitSphereTuple N p).image
    (continuous_alternatingMap T)).sSup_mem (hS_ne.image T)
  rw [← unitSphereTuple_eq_image, ← injectiveNorm_def] at hmem
  rcases hmem with ⟨w, hw, hw_eq⟩; exact ⟨w, hw, hw_eq.symm⟩

/-- Equivalence of `injectiveNorm T` with the Levi-Civita averaged maximum formula
`max_{|w^i| = 1} (1 / p!) ε^{i_1 ... i_p} T(w^{i_1}, ..., w^{i_p})`. -/
theorem injectiveNorm_eq_avg_leviCivita {N p : ℕ} (T : AntisymTensor N p) :
    injectiveNorm T =
      sSup { r : ℝ | ∃ w : Fin p → EuclideanSpace ℝ (Fin N), (∀ i, ‖w i‖ = 1) ∧
        r = (1 / (p.factorial : ℝ)) *
          ∑ σ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ : ℝ) * T (w ∘ σ) } := by
  rw [injectiveNorm_def]; congr 1; ext r
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  have hterm : ∀ σ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ : ℝ) * T (w ∘ σ) = T w := fun σ ↦ by
    rw [T.map_perm]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  rw [← mul_assoc, one_div_mul_cancel hfac, one_mul]

/-- For `1 ≤ p`, `injectiveNorm T` is strictly positive if and only if `T ≠ 0`. -/
theorem injectiveNorm_pos_iff {N p : ℕ} (hp : 1 ≤ p) (T : AntisymTensor N p) :
    0 < injectiveNorm T ↔ T ≠ 0 := by
  constructor
  · rintro hpos rfl
    have hle : injectiveNorm (0 : AntisymTensor N p) ≤ 0 := by
      rw [injectiveNorm_def]
      rcases Set.eq_empty_or_nonempty { r : ℝ | ∃ w : Fin p → EuclideanSpace ℝ (Fin N),
          (∀ i, ‖w i‖ = 1) ∧ r = (0 : AntisymTensor N p) w } with he | hne
      · rw [he, Real.sSup_empty]
      · exact csSup_le hne fun r ⟨_, _, hr⟩ ↦ by simp [hr]
    linarith
  · intro hT
    have hex : ∃ f : Fin p → Fin N, T (fun k ↦ EuclideanSpace.single (f k) 1) ≠ 0 := by
      by_contra! hall; apply hT; ext v; simp [alternating_eq_sum_single T v, hall]
    rcases hex with ⟨f, hf⟩
    let w : Fin p → EuclideanSpace ℝ (Fin N) := fun k ↦ EuclideanSpace.single (f k) 1
    have hw : ∀ k, ‖w k‖ = 1 := fun _ ↦ by simp [w]
    rcases lt_or_gt_of_ne hf with hlt | hgt
    · let w' := Function.update w ⟨0, hp⟩ (-w ⟨0, hp⟩)
      have hw' : ∀ k, ‖w' k‖ = 1 := fun k ↦ by
        by_cases hk : k = ⟨0, hp⟩
        · subst hk; simp [w', hw]
        · simp [w', hk, hw]
      have hval : T w' = -T w := by dsimp only [w']; rw [T.map_update_neg, Function.update_eq_self]
      linarith [le_injectiveNorm T hw']
    · exact hgt.trans_le (le_injectiveNorm T hw)

/-- Any tuple `w` of unit vectors attaining `T w = injectiveNorm T` is a unit eigenpair of `T`
with eigenvalue `injectiveNorm T`. -/
theorem isUnitEigenpair_of_attains_injectiveNorm {N p : ℕ} (hp : 1 ≤ p) {T : AntisymTensor N p}
    {w : Fin p → EuclideanSpace ℝ (Fin N)} (hw : ∀ i, ‖w i‖ = 1) (hmax : T w = injectiveNorm T) :
    IsUnitEigenpair T (injectiveNorm T) w := by
  have hB_nonneg : 0 ≤ T w := hmax ▸ injectiveNorm_nonneg hp T
  refine ⟨hw, fun i ↦ ?_⟩
  have horth_vanish : ∀ u : EuclideanSpace ℝ (Fin N), ⟪u, w i⟫_ℝ = 0 →
      ⟪u, eigenOp T w i⟫_ℝ = 0 := fun u hu ↦ by
    rw [inner_eigenOp]; by_cases hu0 : u = 0
    · simp [hu0]
    · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let uhat : EuclideanSpace ℝ (Fin N) := ‖u‖⁻¹ • u
      have huhat_norm : ‖uhat‖ = 1 := by simp [uhat, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have huhat_orth : ⟪w i, uhat⟫_ℝ = 0 := by
        rw [real_inner_comm, real_inner_smul_left, hu, mul_zero]
      have hA_ineq : ∀ t : ℝ, t * T (Function.update w i uhat) ≤ t ^ 2 * T w := fun t ↦ by
        have hden : 0 < 1 + t ^ 2 := by positivity
        let a : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
        let b : ℝ := (2 * t) / (1 + t ^ 2)
        let γ : EuclideanSpace ℝ (Fin N) := a • w i + b • uhat
        have hγ_norm : ‖γ‖ = 1 := by
          have hsq : ‖γ‖ ^ 2 = 1 := by
            rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              hw i, huhat_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
              real_inner_smul_right, huhat_orth]
            dsimp only [a, b]; field_simp [hden.ne']; ring
          nlinarith [norm_nonneg γ]
        let w' := Function.update w i γ
        have hw' : ∀ j, ‖w' j‖ = 1 := fun j ↦ by
          by_cases hj : j = i
          · subst hj; simpa [w'] using hγ_norm
          · simp [w', hj, hw j]
        have hle : T w' ≤ T w := hmax ▸ le_injectiveNorm T hw'
        have hexp : T w' = a * T w + b * T (Function.update w i uhat) := by
          dsimp only [w', γ]
          rw [T.map_update_add, T.map_update_smul, T.map_update_smul, Function.update_eq_self]
          simp [smul_eq_mul]
        rw [hexp] at hle; dsimp only [a, b] at hle
        have hmul := mul_le_mul_of_nonneg_right hle hden.le
        have hsimp1 : ((1 - t ^ 2) / (1 + t ^ 2) * T w +
            2 * t / (1 + t ^ 2) * T (Function.update w i uhat)) * (1 + t ^ 2) =
            (1 - t ^ 2) * T w + 2 * t * T (Function.update w i uhat) := by field_simp [hden.ne']
        rw [hsimp1] at hmul; linarith
      have hD : 0 < 2 * (T w + 1) := by linarith
      have hA_zero : T (Function.update w i uhat) = 0 := by
        set A := T (Function.update w i uhat)
        have hspec := hA_ineq (A / (2 * (T w + 1)))
        have hmul := mul_le_mul_of_nonneg_right hspec (sq_nonneg (2 * (T w + 1)))
        have h1 : A / (2 * (T w + 1)) * A * (2 * (T w + 1)) ^ 2 = 2 * (T w + 1) * A ^ 2 := by
          field_simp [hD.ne']
        have h2 : (A / (2 * (T w + 1))) ^ 2 * T w * (2 * (T w + 1)) ^ 2 = T w * A ^ 2 := by
          field_simp [hD.ne']
        rw [h1, h2] at hmul
        exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg A))
      have hu_eq : u = ‖u‖ • uhat := by simp [uhat, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
      rw [hu_eq, T.map_update_smul, smul_eq_mul, hA_zero, mul_zero]
  let u : EuclideanSpace ℝ (Fin N) := eigenOp T w i - ⟪w i, eigenOp T w i⟫_ℝ • w i
  have hu_orth : ⟪u, w i⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw i, one_pow, mul_one,
      real_inner_comm (w i), sub_self]
  have hu_op : ⟪u, eigenOp T w i⟫_ℝ = 0 := horth_vanish u hu_orth
  have hu_self : ⟪u, u⟫_ℝ = 0 := by
    change ⟪u, eigenOp T w i - ⟪w i, eigenOp T w i⟫_ℝ • w i⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right, hu_op, hu_orth, mul_zero, sub_zero]
  have heq : eigenOp T w i = ⟪w i, eigenOp T w i⟫_ℝ • w i :=
    sub_eq_zero.mp (inner_self_eq_zero.mp hu_self)
  rw [heq, inner_eigenOp_self, hmax]

private lemma one_le_dim_of_ne_zero {N p : ℕ} (hp : 1 ≤ p) {T : AntisymTensor N p} (hT : T ≠ 0) :
    1 ≤ N := by
  cases N with
  | zero => exfalso; apply hT; ext v; exact T.map_coord_zero ⟨0, hp⟩ (Subsingleton.elim _ _)
  | succ _ => omega

/-- For any nonzero alternating tensor `T` of order `1 ≤ p`, `injectiveNorm T` equals the supremum
(and maximum) of positive unit eigenvalues `z` of `T`. -/
theorem injectiveNorm_eq_sSup_eigenvalue {N p : ℕ} (hp : 1 ≤ p) {T : AntisymTensor N p}
    (hT : T ≠ 0) : injectiveNorm T = sSup { z : ℝ | 0 < z ∧ ∃ w, IsUnitEigenpair T z w } := by
  have hN : 1 ≤ N := one_le_dim_of_ne_zero hp hT
  have hpos : 0 < injectiveNorm T := (injectiveNorm_pos_iff hp T).mpr hT
  obtain ⟨w₀, hw₀_norm, hw₀_eq⟩ := exists_attains_injectiveNorm hN T
  have hw₀_eig := isUnitEigenpair_of_attains_injectiveNorm hp hw₀_norm hw₀_eq
  symm; refine IsGreatest.csSup_eq ⟨⟨hpos, w₀, hw₀_eig⟩, fun z ⟨_, w, hw⟩ ↦ ?_⟩
  have hz_eq : z = T w := (eigenvalues_all_equal T (z := fun _ ↦ z) hw.1 hw.2).1 ⟨0, hp⟩
  exact hz_eq ▸ le_injectiveNorm T hw.1

/-- For any nonzero alternating tensor `T` of order `3 ≤ p`, `injectiveNorm T` equals the inverse
`(p - 2)`-th power of the infimum (and minimum) norm among positive-norm zeros of
`eigenResidual T`. -/
theorem injectiveNorm_eq_inv_sInf_norm_pow {N p : ℕ} (hp : 3 ≤ p) {T : AntisymTensor N p}
    (hT : T ≠ 0) :
    injectiveNorm T =
      ((sInf { ν : ℝ | 0 < ν ∧ ∃ v, eigenResidual T v = 0 ∧ ∀ i, ‖v i‖ = ν }) ^ (p - 2))⁻¹ := by
  have hp1 : 1 ≤ p := by omega
  have hN : 1 ≤ N := one_le_dim_of_ne_zero hp1 hT
  have hpos : 0 < injectiveNorm T := (injectiveNorm_pos_iff hp1 T).mpr hT
  obtain ⟨w₀, hw₀_norm, hw₀_eq⟩ := exists_attains_injectiveNorm hN T
  have hw₀_eig := isUnitEigenpair_of_attains_injectiveNorm hp1 hw₀_norm hw₀_eq
  obtain ⟨hν₀_pos, hv₀_res, hv₀_norm, hM_eq⟩ :=
    eigenResidual_eq_zero_of_isUnitEigenpair hp hw₀_eig hpos
  let ν₀ := injectiveNorm T ^ (-(1 : ℝ) / ((p : ℝ) - 2))
  have hleast : IsLeast
      { ν : ℝ | 0 < ν ∧ ∃ v, eigenResidual T v = 0 ∧ ∀ i, ‖v i‖ = ν } ν₀ := by
    refine ⟨⟨hν₀_pos, ν₀ • w₀, hv₀_res, hv₀_norm⟩, fun ν ⟨hν_pos, v, hv_res, hv_norm⟩ ↦ ?_⟩
    obtain ⟨_, hv_eig⟩ := isUnitEigenpair_of_eigenResidual_eq_zero hp hv_res hv_norm hν_pos
    have hz_eq : (ν ^ (p - 2))⁻¹ = T (ν⁻¹ • v) :=
      (eigenvalues_all_equal T (z := fun _ ↦ (ν ^ (p - 2))⁻¹) hv_eig.1 hv_eig.2).1 ⟨0, hp1⟩
    have hle_M : (ν ^ (p - 2))⁻¹ ≤ (ν₀ ^ (p - 2))⁻¹ := by
      rw [← hM_eq, hz_eq]; exact le_injectiveNorm T hv_eig.1
    have hpow_le : ν₀ ^ (p - 2) ≤ ν ^ (p - 2) :=
      (inv_le_inv₀ (pow_pos hν_pos _) (pow_pos hν₀_pos _)).mp hle_M
    exact (pow_le_pow_iff_left₀ hν₀_pos.le hν_pos.le (by omega : p - 2 ≠ 0)).mp hpow_le
  rw [hleast.csInf_eq, hM_eq]

/-! ### Intended-Domain Non-Vacuity: Determinant 3-Tensor on `ℝ^3` -/

/-- The standard determinant `3`-tensor on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def detTensor3 : AntisymTensor 3 3 :=
  Matrix.detRowAlternating.compLinearMap (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap

/-- Unfolding equality for `detTensor3`. -/
theorem detTensor3_def : detTensor3 =
    Matrix.detRowAlternating.compLinearMap (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap := by rfl

/-- Evaluation of `detTensor3` as the `3 × 3` row determinant. -/
@[simp]
theorem detTensor3_apply (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    detTensor3 v = Matrix.det (Matrix.of fun i j : Fin 3 ↦ v i j) := by rfl

/-- Standard orthonormal frame `(e_0, e_1, e_2)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def stdFrame3 : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ EuclideanSpace.single i 1

/-- Unfolding equality for `stdFrame3`. -/
theorem stdFrame3_def : stdFrame3 = fun i : Fin 3 ↦ EuclideanSpace.single i (1 : ℝ) := by rfl

/-- Evaluation of `stdFrame3` at index `i`. -/
@[simp]
theorem stdFrame3_apply (i : Fin 3) : stdFrame3 i = EuclideanSpace.single i 1 := by rfl

/-- Concrete verification on `detTensor3`: `detTensor3 ≠ 0`, `(1, stdFrame3)` is a unit eigenpair
with zero residual, and `injectiveNorm detTensor3 = 1`. -/
theorem detTensor3_unitEigenpair_and_injectiveNorm :
    detTensor3 ≠ 0 ∧ IsUnitEigenpair detTensor3 1 stdFrame3 ∧
      eigenResidual detTensor3 stdFrame3 = 0 ∧ injectiveNorm detTensor3 = 1 := by
  have hdet_std : detTensor3 stdFrame3 = 1 := by
    rw [detTensor3_apply]
    have hmat : (Matrix.of fun i j : Fin 3 ↦ stdFrame3 i j) = 1 := by
      ext i j; simp [Matrix.one_apply, eq_comm]
    rw [hmat, Matrix.det_one]
  have hne : detTensor3 ≠ 0 := fun h0 ↦ by
    have : detTensor3 stdFrame3 = 0 := by simp [h0]
    linarith
  have heig : IsUnitEigenpair detTensor3 1 stdFrame3 := by
    refine ⟨fun i ↦ by simp, fun i ↦ ?_⟩
    ext a; rw [eigenOp_apply_coord, one_smul, ← stdFrame3_apply a]
    by_cases hai : a = i
    · subst hai; rw [Function.update_eq_self, hdet_std]; simp
    · rw [detTensor3.map_update_self stdFrame3 (Ne.symm hai)]; simp [hai]
  have hres : eigenResidual detTensor3 stdFrame3 = 0 :=
    (eigenResidual_eq_zero_iff _ _).mpr fun i ↦ by simpa using heig.2 i
  have hinj : injectiveNorm detTensor3 = 1 := by
    have hge : 1 ≤ injectiveNorm detTensor3 := hdet_std ▸ le_injectiveNorm detTensor3 heig.1
    obtain ⟨w, hw_norm, hw_eq⟩ := exists_attains_injectiveNorm (by decide : 1 ≤ 3) detTensor3
    have hw_eig := isUnitEigenpair_of_attains_injectiveNorm (by decide : 1 ≤ 3) hw_norm hw_eq
    have hw_ortho : Orthonormal ℝ w := unitEigenpair_orthonormal hw_eig (by linarith)
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ w i j
    have hMMt : M * M.transpose = 1 := by
      ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
      have hip : ⟪w k, w i⟫_ℝ = ∑ j : Fin 3, w i j * w k j := by simp [PiLp.inner_apply]
      rw [orthonormal_iff_ite.mp hw_ortho k i] at hip; simpa [M, eq_comm] using hip.symm
    have hdet_sq : M.det ^ 2 = 1 := by
      calc M.det ^ 2 = M.det * M.transpose.det := by rw [sq, Matrix.det_transpose]
        _ = (M * M.transpose).det := (Matrix.det_mul M M.transpose).symm
        _ = 1 := by rw [hMMt, Matrix.det_one]
    have hM_eq : M.det = injectiveNorm detTensor3 := hw_eq
    nlinarith
  exact ⟨hne, heig, hres, hinj⟩

end Papers.arxiv_2510_20398
