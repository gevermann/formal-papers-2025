module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Vojtěch Rödl, Marcelo
   Sales, Mathias Schacht, "Relative Tur\'an densities of ordered graphs", arXiv:2501.06853,
   https://arxiv.org/abs/2501.06853v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.StdSimplex

/-!
# Quadratic Simplex Potential Inequality

This module formalizes the standard-simplex quadratic potential `h_d(α)` and its recursive
midpoint inequality from `arXiv:2501.06853v1`, together with the Euclidean Cauchy--Schwarz lower
bound on the simplex and the sublinear growth bound on harmonic numbers used in the upper-bound
construction for relative Turán densities of monotone paths. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_06853.harmonicSum`: the harmonic sum `∑_{r=1}^d 1 / r`.
* `Papers.arxiv_2501_06853.simplexNormSq`: squared Euclidean `L²` norm `‖ξ‖²` on `Fin k → ℝ`
  via `EuclideanSpace ℝ (Fin k)`.
* `Papers.arxiv_2501_06853.pathPotential`: the potential
  `h_d(α) = (d + 2)(1 - ‖α‖²) + k ∑_{r=1}^d 1 / r`.
* `Papers.arxiv_2501_06853.pathPotential_midpoint_ineq`: recursive midpoint inequality for
  `h_d` on the standard simplex.
* `Papers.arxiv_2501_06853.inv_le_simplexNormSq_of_mem_stdSimplex`: Euclidean norm squared on
  the `(k - 1)`-dimensional standard simplex is at least `1 / k`, with equality at the uniform
  distribution (`simplexNormSq_uniform`).
* `Papers.arxiv_2501_06853.exists_harmonicSum_linear_bound` and
  `Papers.arxiv_2501_06853.pathPotential_le_of_mem_stdSimplex`: linear upper bound on `h_d(α)`
  for large `d`.

## Source correspondence

* Section 3, definition of `Δ_k` and `h_d`: `Convexity.StdSimplex ℝ (Fin k)`, `harmonicSum`,
  `simplexNormSq`, `pathPotential`.
* Section 3, Lemma 3.1 (`\label{lem:hd-rek}` and Equation `(3.1)` / `\eqref{eq:1648}`):
  `simplexNormSq_parallelogram`, `pathPotential_midpoint_ineq`.
* Section 3, proof of Lemma 3.3 (`\eqref{eq:2305}` and final display):
  `inv_le_simplexNormSq_of_mem_stdSimplex`, `exists_harmonicSum_linear_bound`,
  `pathPotential_le_of_mem_stdSimplex`.
-/

public section

namespace Papers.arxiv_2501_06853

open Convexity

/-! ### Harmonic sums -/

/-- The `d`-th harmonic number `∑_{r=1}^d 1 / r` valued in `ℝ`. -/
noncomputable def harmonicSum (d : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 d, (1 : ℝ) / (r : ℝ)

theorem harmonicSum_def (d : ℕ) :
    harmonicSum d = ∑ r ∈ Finset.Icc 1 d, (1 : ℝ) / (r : ℝ) := by
  rfl

@[simp]
theorem harmonicSum_zero : harmonicSum 0 = 0 := by
  simp [harmonicSum]

theorem harmonicSum_succ (d : ℕ) :
    harmonicSum (d + 1) = harmonicSum d + 1 / ((d + 1 : ℕ) : ℝ) := by
  simpa [harmonicSum] using
    Finset.sum_Icc_succ_top (Nat.succ_pos d) (fun r ↦ (1 : ℝ) / (r : ℝ))

theorem harmonicSum_pred_add_inv {d : ℕ} (hd : 1 ≤ d) :
    harmonicSum (d - 1) + 1 / (d : ℝ) = harmonicSum d := by
  have hsucc := harmonicSum_succ (d - 1)
  have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel hd
  rw [hd_eq] at hsucc
  linarith

theorem harmonicSum_nonneg (d : ℕ) : 0 ≤ harmonicSum d := by
  rw [harmonicSum]
  exact Finset.sum_nonneg fun r _ ↦ by positivity

theorem harmonicSum_mono : Monotone harmonicSum := by
  intro a b hab
  rw [harmonicSum, harmonicSum]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right hab) (fun r _ _ ↦ by positivity)

/-! ### Euclidean squared norm and standard-simplex properties -/

/-- Squared Euclidean `L²` norm `‖ξ‖²` of `ξ : Fin k → ℝ`, defined via `EuclideanSpace`. -/
noncomputable def simplexNormSq {k : ℕ} (ξ : Fin k → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin k))‖ ^ 2

theorem simplexNormSq_def {k : ℕ} (ξ : Fin k → ℝ) :
    simplexNormSq ξ = ‖(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by
  rfl

@[simp]
theorem simplexNormSq_apply {k : ℕ} (ξ : Fin k → ℝ) :
    simplexNormSq ξ = ∑ i : Fin k, ξ i ^ 2 := by
  rw [simplexNormSq, EuclideanSpace.real_norm_sq_eq]

theorem norm_sq_toEuclidean_eq_simplexNormSq {k : ℕ} (ξ : Fin k → ℝ) :
    ‖(WithLp.equiv 2 (Fin k → ℝ)).symm ξ‖ ^ 2 = simplexNormSq ξ := by
  rw [WithLp.equiv_symm_apply, simplexNormSq_def]

theorem simplexNormSq_nonneg {k : ℕ} (ξ : Fin k → ℝ) : 0 ≤ simplexNormSq ξ := by
  rw [simplexNormSq]
  exact sq_nonneg _

theorem simplexNormSq_zero (k : ℕ) : simplexNormSq (0 : Fin k → ℝ) = 0 := by
  simp

/-- Parallelogram identity `‖α + η‖² + ‖α - η‖² = 2 (‖α‖² + ‖η‖²)` in `ℝ^k`. -/
theorem simplexNormSq_parallelogram {k : ℕ} (α η : Fin k → ℝ) :
    simplexNormSq (α + η) + simplexNormSq (α - η) =
      2 * (simplexNormSq α + simplexNormSq η) := by
  simp only [simplexNormSq_apply, Pi.add_apply, Pi.sub_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem simplexNormSq_le_one_of_mem_stdSimplex {k : ℕ} {α : Fin k → ℝ}
    (hα : α ∈ Set.range fun t : StdSimplex ℝ (Fin k) ↦ ⇑t.weights) :
    simplexNormSq α ≤ 1 := by
  obtain ⟨hnonneg, hsum⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hα
  have hle_one : ∀ i : Fin k, α i ≤ 1 := fun i ↦ by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
  rw [simplexNormSq_apply, ← hsum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  nlinarith [hnonneg i, hle_one i]

/-! ### Potential function `h_d(α)` -/

/-- The quadratic simplex potential `h_d(α) = (d + 2)(1 - ‖α‖²) + k ∑_{r=1}^d 1 / r`. -/
noncomputable def pathPotential (k d : ℕ) (α : Fin k → ℝ) : ℝ :=
  ((d : ℝ) + 2) * (1 - simplexNormSq α) + (k : ℝ) * harmonicSum d

theorem pathPotential_def (k d : ℕ) (α : Fin k → ℝ) :
    pathPotential k d α =
      ((d : ℝ) + 2) * (1 - simplexNormSq α) + (k : ℝ) * harmonicSum d := by
  rfl

@[simp]
theorem pathPotential_zero (k : ℕ) (α : Fin k → ℝ) :
    pathPotential k 0 α = 2 * (1 - simplexNormSq α) := by
  simp [pathPotential]

theorem pathPotential_nonneg_of_mem_stdSimplex {k d : ℕ} {α : Fin k → ℝ}
    (hα : α ∈ Set.range fun t : StdSimplex ℝ (Fin k) ↦ ⇑t.weights) :
    0 ≤ pathPotential k d α := by
  rw [pathPotential]
  have hsq : simplexNormSq α ≤ 1 := simplexNormSq_le_one_of_mem_stdSimplex hα
  have hharm : 0 ≤ harmonicSum d := harmonicSum_nonneg d
  have hd : 0 ≤ (d : ℝ) + 2 := by positivity
  have hk : 0 ≤ (k : ℝ) := by positivity
  nlinarith

/-! ### Recursive midpoint inequality -/

/-- Expansion `(∑_i ξ_i)² = ‖ξ‖² + 2 ∑_{i < j} ξ_i ξ_j` on `Fin k → ℝ`. -/
private lemma sq_sum_eq_simplexNormSq_add_two_upper {k : ℕ} (ξ : Fin k → ℝ) :
    (∑ i : Fin k, ξ i) ^ 2 =
      simplexNormSq ξ + 2 * ∑ i : Fin k, ∑ j : Fin k with i < j, ξ i * ξ j := by
  have hsq : (∑ i : Fin k, ξ i) ^ 2 = ∑ i : Fin k, ∑ j : Fin k, ξ i * ξ j := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [hsq]
  have hsplit : ∀ i : Fin k,
      ∑ j : Fin k, ξ i * ξ j =
        (∑ j : Fin k with j < i, ξ i * ξ j) +
          (ξ i ^ 2 + ∑ j : Fin k with i < j, ξ i * ξ j) := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ j < i)]
    congr 1
    have hfilter : Finset.univ.filter (fun j : Fin k ↦ ¬ j < i) =
        insert i (Finset.univ.filter (fun j : Fin k ↦ i < j)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
      exact ⟨fun h ↦ (eq_or_lt_of_le h).imp Eq.symm id,
        fun h ↦ h.elim (fun h' ↦ h'.symm.le) le_of_lt⟩
    rw [hfilter, Finset.sum_insert]
    · rw [sq]
    · simp
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin k, ∑ j : Fin k with j < i, ξ i * ξ j) =
        ∑ i : Fin k, ∑ j : Fin k with i < j, ξ i * ξ j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · exact mul_comm (ξ i) (ξ j)
    · rfl
  rw [hswap, simplexNormSq_apply]
  ring

/-- Bilinear cross-term identity for `(α_i + η_i)(α_j - η_j)` summed over `i < j`. -/
private lemma two_sum_upper_add_mul_sub {k : ℕ} (α η : Fin k → ℝ)
    (hα_sum : ∑ i : Fin k, α i = 1) (hη_sum : ∑ i : Fin k, η i = 0) :
    2 * ∑ i : Fin k, ∑ j : Fin k with i < j, (α i + η i) * (α j - η j) =
      (1 - simplexNormSq α + simplexNormSq η) +
        2 * ∑ i : Fin k,
          ((∑ j : Fin k with i < j, α j) - (∑ j : Fin k with j < i, α j)) * η i := by
  have hα_upper : 2 * ∑ i : Fin k, ∑ j : Fin k with i < j, α i * α j =
      1 - simplexNormSq α := by
    have h := sq_sum_eq_simplexNormSq_add_two_upper α
    rw [hα_sum] at h
    linarith
  have hη_upper : 2 * ∑ i : Fin k, ∑ j : Fin k with i < j, η i * η j =
      -simplexNormSq η := by
    have h := sq_sum_eq_simplexNormSq_add_two_upper η
    rw [hη_sum] at h
    linarith
  have hexp :
      (∑ i : Fin k, ∑ j : Fin k with i < j, (α i + η i) * (α j - η j)) =
        (∑ i : Fin k, ∑ j : Fin k with i < j, α i * α j) -
          (∑ i : Fin k, ∑ j : Fin k with i < j, η i * η j) +
          (∑ i : Fin k, ∑ j : Fin k with i < j, η i * α j) -
          (∑ i : Fin k, ∑ j : Fin k with i < j, α i * η j) := by
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcross₁ :
      (∑ i : Fin k, ∑ j : Fin k with i < j, η i * α j) =
        ∑ i : Fin k, (∑ j : Fin k with i < j, α j) * η i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (η i) (α j)
  have hcross₂ :
      (∑ i : Fin k, ∑ j : Fin k with i < j, α i * η j) =
        ∑ i : Fin k, (∑ j : Fin k with j < i, α j) * η i := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have hcross :
      (∑ i : Fin k, ∑ j : Fin k with i < j, η i * α j) -
          (∑ i : Fin k, ∑ j : Fin k with i < j, α i * η j) =
        ∑ i : Fin k,
          ((∑ j : Fin k with i < j, α j) - (∑ j : Fin k with j < i, α j)) * η i := by
    rw [hcross₁, hcross₂, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith [hexp, hcross, hα_upper, hη_upper]

/-- Bound `|(∑_{j > i} α_j) - (∑_{j < i} α_j)|² ≤ 1` for `α` in the standard simplex. -/
private lemma tail_diff_sq_le_one {k : ℕ} {α : Fin k → ℝ}
    (hnonneg : ∀ j : Fin k, 0 ≤ α j) (hsum : ∑ j : Fin k, α j = 1) (i : Fin k) :
    ((∑ j : Fin k with i < j, α j) - (∑ j : Fin k with j < i, α j)) ^ 2 ≤ 1 := by
  set A : ℝ := ∑ j : Fin k with i < j, α j
  set B : ℝ := ∑ j : Fin k with j < i, α j
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ ↦ hnonneg j
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ hnonneg j
  have hdisj : Disjoint
      (Finset.univ.filter fun j : Fin k ↦ i < j)
      (Finset.univ.filter fun j : Fin k ↦ j < i) := by
    rw [Finset.disjoint_filter]
    intro j _ hij hji
    exact lt_asymm hij hji
  have hAB : A + B ≤ 1 := by
    rw [← Finset.sum_union hdisj, ← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hnonneg j
  have hlo : -1 ≤ A - B := by linarith
  have hhi : A - B ≤ 1 := by linarith
  nlinarith [sq_abs (A - B), abs_le.mpr ⟨hlo, hhi⟩]

/-- Recursive midpoint inequality for `pathPotential` on the standard simplex: if `α, β, γ ∈ Δ_k`
satisfy `2 α = β + γ` and `1 ≤ d`, then
`h_{d-1}(β) + h_{d-1}(γ) + 4 ∑_{i < j} β_i γ_j ≤ 2 h_d(α)`. -/
theorem pathPotential_midpoint_ineq {k d : ℕ} {α β γ : Fin k → ℝ}
    (hα : α ∈ Set.range fun t : StdSimplex ℝ (Fin k) ↦ ⇑t.weights)
    (hβ : β ∈ Set.range fun t : StdSimplex ℝ (Fin k) ↦ ⇑t.weights)
    (hγ : γ ∈ Set.range fun t : StdSimplex ℝ (Fin k) ↦ ⇑t.weights)
    (hmid : 2 • α = β + γ) (hd : 1 ≤ d) :
    pathPotential k (d - 1) β + pathPotential k (d - 1) γ +
        4 * ∑ i : Fin k, ∑ j : Fin k with i < j, β i * γ j ≤
      2 * pathPotential k d α := by
  obtain ⟨hα_nn, hα_sum⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hα
  obtain ⟨_, hβ_sum⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hβ
  obtain ⟨_, hγ_sum⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hγ
  let η : Fin k → ℝ := fun i ↦ (β i - γ i) / 2
  have hβ_eq : β = α + η := by
    ext i
    have hmi : α i + α i = β i + γ i := by simpa [two_smul] using congr_fun hmid i
    simp only [Pi.add_apply, η]
    linarith
  have hγ_eq : γ = α - η := by
    ext i
    have hmi : α i + α i = β i + γ i := by simpa [two_smul] using congr_fun hmid i
    simp only [Pi.sub_apply, η]
    linarith
  have hη_sum : ∑ i : Fin k, η i = 0 := by
    simp only [η, sub_div]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hβ_sum, hγ_sum, sub_self]
  have hpar : simplexNormSq β + simplexNormSq γ = 2 * (simplexNormSq α + simplexNormSq η) := by
    rw [hβ_eq, hγ_eq]
    exact simplexNormSq_parallelogram α η
  let lam : Fin k → ℝ := fun i ↦
    (∑ j : Fin k with i < j, α j) - (∑ j : Fin k with j < i, α j)
  have hlam_sq_sum : ∑ i : Fin k, lam i ^ 2 ≤ (k : ℝ) := by
    calc
      ∑ i : Fin k, lam i ^ 2 ≤ ∑ _i : Fin k, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ tail_diff_sq_le_one hα_nn hα_sum i
      _ = (k : ℝ) := by simp
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hquad : 2 * ∑ i : Fin k, lam i * η i ≤
      (d : ℝ) * simplexNormSq η + (k : ℝ) / (d : ℝ) := by
    have hsq_nonneg :
        0 ≤ (d : ℝ) * ∑ i : Fin k, (η i - lam i / (d : ℝ)) ^ 2 :=
      mul_nonneg hd_pos.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have hsq_expand :
        (d : ℝ) * ∑ i : Fin k, (η i - lam i / (d : ℝ)) ^ 2 =
          (d : ℝ) * simplexNormSq η - 2 * (∑ i : Fin k, lam i * η i) +
            (∑ i : Fin k, lam i ^ 2) / (d : ℝ) := by
      rw [simplexNormSq_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hd_ne]
      ring
    have hdiv_le : (∑ i : Fin k, lam i ^ 2) / (d : ℝ) ≤ (k : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right hlam_sq_sum hd_pos.le
    linarith
  have hprod :
      2 * ∑ i : Fin k, ∑ j : Fin k with i < j, β i * γ j =
        (1 - simplexNormSq α + simplexNormSq η) + 2 * ∑ i : Fin k, lam i * η i := by
    have hbg :
        (∑ i : Fin k, ∑ j : Fin k with i < j, β i * γ j) =
          ∑ i : Fin k, ∑ j : Fin k with i < j, (α i + η i) * (α j - η j) := by
      rw [hβ_eq, hγ_eq]
      rfl
    rw [hbg]
    exact two_sum_upper_add_mul_sub α η hα_sum hη_sum
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    simp [Nat.cast_sub hd]
  have hharm : harmonicSum d = harmonicSum (d - 1) + 1 / (d : ℝ) :=
    (harmonicSum_pred_add_inv hd).symm
  have hpot_diff :
      2 * pathPotential k d α -
          (pathPotential k (d - 1) β + pathPotential k (d - 1) γ) =
        2 * ((1 - simplexNormSq α) + ((d : ℝ) + 1) * simplexNormSq η +
          (k : ℝ) / (d : ℝ)) := by
    simp only [pathPotential, hd_cast, hharm, div_eq_mul_inv]
    linear_combination ((d : ℝ) + 1) * hpar
  linarith [hquad, hprod, hpot_diff]

/-! ### Simplex Cauchy--Schwarz and asymptotic harmonic bounds -/

/-- On the `(k - 1)`-dimensional standard simplex (`1 ≤ k`), the squared Euclidean norm satisfies
`1 / k ≤ ‖α‖²`. -/
theorem inv_le_simplexNormSq_of_mem_stdSimplex {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα : α ∈ Set.range fun t : StdSimplex ℝ (Fin k) ↦ ⇑t.weights) :
    1 / (k : ℝ) ≤ simplexNormSq α := by
  obtain ⟨_, hα_sum⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hα
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hsq_nonneg : 0 ≤ ∑ i : Fin k, (α i - 1 / (k : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hsq_eq : ∑ i : Fin k, (α i - 1 / (k : ℝ)) ^ 2 = simplexNormSq α - 1 / (k : ℝ) := by
    have hterm : ∀ i : Fin k,
        (α i - 1 / (k : ℝ)) ^ 2 =
          α i ^ 2 - (2 / (k : ℝ)) * α i + (1 / (k : ℝ)) ^ 2 := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hα_sum,
      ← simplexNormSq_apply]
    field_simp [hk_ne]
    ring
  linarith

/-- Sharpness of `inv_le_simplexNormSq_of_mem_stdSimplex`: the uniform vector `(1/k, …, 1/k)` lies
in the standard simplex and achieves `‖α‖² = 1 / k`. -/
theorem simplexNormSq_uniform {k : ℕ} (hk : 1 ≤ k) :
    (fun _ : Fin k ↦ (1 : ℝ) / (k : ℝ)) ∈
        (Set.range fun t : StdSimplex ℝ (Fin k) ↦ ⇑t.weights) ∧
      simplexNormSq (fun _ : Fin k ↦ (1 : ℝ) / (k : ℝ)) = 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  refine ⟨StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨fun _ ↦ by positivity, ?_⟩, ?_⟩
  · simp [hk_ne]
  · rw [simplexNormSq_apply]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk_ne]

/-- Elementary upper bound `harmonicSum d ≤ M + d / M` for every positive cutoff `1 ≤ M`. -/
private lemma harmonicSum_le_cutoff_add_div (d : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    harmonicSum d ≤ (M : ℝ) + (d : ℝ) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  rw [harmonicSum]
  have hpt : ∀ r ∈ Finset.Icc 1 d,
      (1 : ℝ) / (r : ℝ) ≤ (if r ≤ M then (1 : ℝ) else 0) + 1 / (M : ℝ) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hr1)
    split_ifs with hrM
    · have h1 : (1 : ℝ) / (r : ℝ) ≤ 1 := by
        rw [div_le_one hr_pos]
        exact_mod_cast hr1
      have h2 : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
      linarith
    · rw [zero_add]
      have hMr : (M : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast le_of_lt (lt_of_not_ge hrM)
      exact one_div_le_one_div_of_le hM_pos hMr
  calc
    ∑ r ∈ Finset.Icc 1 d, (1 : ℝ) / (r : ℝ)
      ≤ ∑ r ∈ Finset.Icc 1 d, ((if r ≤ M then (1 : ℝ) else 0) + 1 / (M : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = (∑ r ∈ Finset.Icc 1 d, if r ≤ M then (1 : ℝ) else 0) +
          ∑ _r ∈ Finset.Icc 1 d, (1 : ℝ) / (M : ℝ) :=
        Finset.sum_add_distrib
    _ ≤ (M : ℝ) + (d : ℝ) / (M : ℝ) := by
        have hhead : (∑ r ∈ Finset.Icc 1 d, if r ≤ M then (1 : ℝ) else 0) ≤ (M : ℝ) := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hsub : (Finset.Icc 1 d).filter (fun r ↦ r ≤ M) ⊆ Finset.Icc 1 M := by
            intro r hr
            simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
            exact ⟨hr.1.1, hr.2⟩
          have hcard : ((Finset.Icc 1 d).filter (fun r ↦ r ≤ M)).card ≤ M := by
            calc
              ((Finset.Icc 1 d).filter (fun r ↦ r ≤ M)).card ≤ (Finset.Icc 1 M).card :=
                Finset.card_le_card hsub
              _ = M := by simp
          exact Nat.cast_le.mpr hcard
        have htail : (∑ _r ∈ Finset.Icc 1 d, (1 : ℝ) / (M : ℝ)) = (d : ℝ) / (M : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
        linarith

/-- Since `∑_{r=1}^d 1 / r = o(d)`, for every `k : ℕ` and `ε > 0` there exists `d ≥ 1` with
`2 + k * harmonicSum d ≤ ε * d`. -/
theorem exists_harmonicSum_linear_bound (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 1 ≤ d ∧ 2 + (k : ℝ) * harmonicSum d ≤ ε * (d : ℝ) := by
  let M : ℕ := Nat.ceil (2 * (k : ℝ) / ε) + 1
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM1)
  have hkM : (k : ℝ) / (M : ℝ) ≤ ε / 2 := by
    have hceil : 2 * (k : ℝ) / ε ≤ (M : ℝ) := by
      calc
        2 * (k : ℝ) / ε ≤ (Nat.ceil (2 * (k : ℝ) / ε) : ℝ) := Nat.le_ceil _
        _ ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
    rw [div_le_iff₀ hM_pos]
    have hmul : 2 * (k : ℝ) ≤ (M : ℝ) * ε := (div_le_iff₀ hε).mp hceil
    linarith
  let d : ℕ := max 1 (Nat.ceil (2 * (2 + (k : ℝ) * (M : ℝ)) / ε))
  refine ⟨d, le_max_left 1 _, ?_⟩
  have hd_ge : 2 * (2 + (k : ℝ) * (M : ℝ)) / ε ≤ (d : ℝ) := by
    calc
      2 * (2 + (k : ℝ) * (M : ℝ)) / ε
        ≤ (Nat.ceil (2 * (2 + (k : ℝ) * (M : ℝ)) / ε) : ℝ) := Nat.le_ceil _
      _ ≤ (d : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
  have hconst_le : 2 + (k : ℝ) * (M : ℝ) ≤ (ε / 2) * (d : ℝ) := by
    have hmul : 2 * (2 + (k : ℝ) * (M : ℝ)) ≤ (d : ℝ) * ε := (div_le_iff₀ hε).mp hd_ge
    linarith
  have hharm := harmonicSum_le_cutoff_add_div d hM1
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hkharm :
      (k : ℝ) * harmonicSum d ≤ (k : ℝ) * (M : ℝ) + ((k : ℝ) / (M : ℝ)) * (d : ℝ) := by
    calc
      (k : ℝ) * harmonicSum d ≤ (k : ℝ) * ((M : ℝ) + (d : ℝ) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hharm hk_nn
      _ = (k : ℝ) * (M : ℝ) + ((k : ℝ) / (M : ℝ)) * (d : ℝ) := by ring
  have hslope : ((k : ℝ) / (M : ℝ)) * (d : ℝ) ≤ (ε / 2) * (d : ℝ) :=
    mul_le_mul_of_nonneg_right hkM hd_nn
  linarith

/-- Whenever `α ∈ Δ_k` (`1 ≤ k`) and `2 + k * harmonicSum d ≤ ε * d`, the potential satisfies
`h_d(α) ≤ d * ((k - 1) / k + ε)`. -/
theorem pathPotential_le_of_mem_stdSimplex {k d : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    {α : Fin k → ℝ}
    (hα : α ∈ Set.range fun t : StdSimplex ℝ (Fin k) ↦ ⇑t.weights)
    (hd : 2 + (k : ℝ) * harmonicSum d ≤ ε * (d : ℝ)) :
    pathPotential k d α ≤ (d : ℝ) * (((k : ℝ) - 1) / (k : ℝ) + ε) := by
  have hk_ne : (k : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)).ne'
  have hnorm_lb : 1 / (k : ℝ) ≤ simplexNormSq α :=
    inv_le_simplexNormSq_of_mem_stdSimplex hk hα
  have hnorm_nn : 0 ≤ simplexNormSq α := simplexNormSq_nonneg α
  have h1_sub : 1 - simplexNormSq α ≤ ((k : ℝ) - 1) / (k : ℝ) := by
    have h1 : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by
      field_simp [hk_ne]
    linarith
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hmain : (d : ℝ) * (1 - simplexNormSq α) ≤ (d : ℝ) * (((k : ℝ) - 1) / (k : ℝ)) :=
    mul_le_mul_of_nonneg_left h1_sub hd_nn
  have htwo : 2 * (1 - simplexNormSq α) ≤ 2 := by linarith
  rw [pathPotential]
  calc
    ((d : ℝ) + 2) * (1 - simplexNormSq α) + (k : ℝ) * harmonicSum d
      = (d : ℝ) * (1 - simplexNormSq α) + 2 * (1 - simplexNormSq α) +
          (k : ℝ) * harmonicSum d := by ring
    _ ≤ (d : ℝ) * (((k : ℝ) - 1) / (k : ℝ)) + 2 + (k : ℝ) * harmonicSum d := by linarith
    _ ≤ (d : ℝ) * (((k : ℝ) - 1) / (k : ℝ)) + ε * (d : ℝ) := by linarith
    _ = (d : ℝ) * (((k : ℝ) - 1) / (k : ℝ) + ε) := by ring

end Papers.arxiv_2501_06853
