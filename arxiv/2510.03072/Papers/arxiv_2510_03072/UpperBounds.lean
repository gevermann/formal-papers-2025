module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. Van Parys,
   "Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors",
   arXiv:2510.03072, https://arxiv.org/abs/2510.03072v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens and Bart P. G. Van Parys,
"Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors",
arXiv:2510.03072 (v1), https://arxiv.org/abs/2510.03072v1.
Original paper copyright (c) 2025 Martijn Gösgens, Bart P. G. Van Parys, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2510_03072/README.md for full attribution details.
-/
public import Papers.arxiv_2510_03072.Admissible
import Mathlib.Analysis.Matrix.PosDef

/-!
# Semidefinite Upper Bounds and Normalized Optimal Factor `u_N^𝕊`

Semidefinite performance estimation matrix `Λ(ν, τ, β)` and worst-case suboptimality bound `E(α)`,
and the optimal semidefinite normalized factor `u_N^𝕊(σ)` together with existence of an optimal
conic profile, noiseless optimality on `admissibleClass (alphaNoiseless R L N)`, and full-corruption
evaluation `u_N^𝕊(√N) = √(N + 1)`.

## Main declarations

- **Semidefinite performance program**:
  `Papers.arxiv_2510_03072.UpperHeadIdx`,
  `Papers.arxiv_2510_03072.UpperIdx`,
  `Papers.arxiv_2510_03072.upperBlockA`,
  `Papers.arxiv_2510_03072.upperBlockB`,
  `Papers.arxiv_2510_03072.upperLambdaMatrix`,
  `Papers.arxiv_2510_03072.isHermitian_upperLambdaMatrix`,
  `Papers.arxiv_2510_03072.sdpFeasibleSet`,
  `Papers.arxiv_2510_03072.sdpFeasibleSet_nonempty`,
  `Papers.arxiv_2510_03072.sdpPerfEstimate`,
  `Papers.arxiv_2510_03072.suboptimality_le_sdpPerfEstimate`.
- **Optimal SDP factor `u_N^𝕊(σ)` and noiseless / full-corruption regimes**:
  `Papers.arxiv_2510_03072.uSBound`,
  `Papers.arxiv_2510_03072.one_le_uSBound`,
  `Papers.arxiv_2510_03072.uSBound_mul_le_sdpPerfEstimate`,
  `Papers.arxiv_2510_03072.sdpPerfEstimate_alphaNoiseless_zero`,
  `Papers.arxiv_2510_03072.suboptimality_alphaNoiseless_le`,
  `Papers.arxiv_2510_03072.suboptimality_zamaniSchedule_le`,
  `Papers.arxiv_2510_03072.uSBound_zero_eq_one`,
  `Papers.arxiv_2510_03072.exists_opt_conicComb_uSBound`,
  `Papers.arxiv_2510_03072.suboptimality_le_uSBound`,
  `Papers.arxiv_2510_03072.uSBound_sqrt_nat_eq`.

## Source correspondence

Read against `nonsmooth.tex` (`arXiv:2510.03072v1`):
- Section 2.1;
- Section 2.2 (`u_N^𝕊(√N) = √(N + 1)` and noiseless optimality).

## Formalization Notes

None in this module; see `Papers/arxiv_2510_03072/QuadRecursion.lean` for errata in the
quadratic-recursion appendix.
-/

@[expose] public section

open Set BigOperators Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2510_03072

/-! ### 1. Semidefinite performance matrix `Λ(ν, τ, β)` and main SDP upper bound -/

/-- Head index type `⋆ ⊕ {0, ..., N}` of cardinality `N + 2` indexing `x₀ - x_⋆` and stage
subgradients `g_0, ..., g_N` in the semidefinite matrix `Λ`. -/
abbrev UpperHeadIdx (N : ℕ) : Type := Unit ⊕ Fin (N + 1)

/-- Full index type `(⋆ ⊕ {0, ..., N}) ⊕ {0, ..., N - 1}` of cardinality `2 N + 2` indexing
`(x₀ - x_⋆, g_0, ..., g_N, e_0, ..., e_{N-1})` in `Λ`. -/
abbrev UpperIdx (N : ℕ) : Type := UpperHeadIdx N ⊕ Fin N

/-- Upper-left `(N + 2) × (N + 2)` symmetric block `A(ν_⋆, ν, β)` of `Λ(ν, τ, β)`. -/
noncomputable def upperBlockA {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ) (β : Fin N → ℝ) :
    Matrix (UpperHeadIdx N) (UpperHeadIdx N) ℝ :=
  Matrix.of fun p q ↦
    match p, q with
    | Sum.inl (), Sum.inl () => νStar
    | Sum.inl (), Sum.inr _ => -1 / (2 * (N + 1 : ℝ))
    | Sum.inr _, Sum.inl () => -1 / (2 * (N + 1 : ℝ))
    | Sum.inr i, Sum.inr k =>
      if hik : i = k then ν i
      else
        let m : Fin N := ⟨min i.val k.val, by have := Fin.val_ne_of_ne hik; omega⟩
        β m / (2 * (N - m.val : ℝ))

/-- Definitional unfolding of `upperBlockA`. -/
theorem upperBlockA_def {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ) (β : Fin N → ℝ) :
    upperBlockA νStar ν β =
      Matrix.of fun p q ↦
        match p, q with
        | Sum.inl (), Sum.inl () => νStar
        | Sum.inl (), Sum.inr _ => -1 / (2 * (N + 1 : ℝ))
        | Sum.inr _, Sum.inl () => -1 / (2 * (N + 1 : ℝ))
        | Sum.inr i, Sum.inr k =>
          if hik : i = k then ν i
          else
            let m : Fin N := ⟨min i.val k.val, by have := Fin.val_ne_of_ne hik; omega⟩
            β m / (2 * (N - m.val : ℝ)) := rfl

@[simp, grind =]
theorem upperBlockA_inl_inl {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ) (β : Fin N → ℝ) :
    upperBlockA νStar ν β (Sum.inl ()) (Sum.inl ()) = νStar := rfl

@[simp, grind =]
theorem upperBlockA_inl_inr {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ) (β : Fin N → ℝ)
    (k : Fin (N + 1)) :
    upperBlockA νStar ν β (Sum.inl ()) (Sum.inr k) = -1 / (2 * (N + 1 : ℝ)) := rfl

@[simp, grind =]
theorem upperBlockA_inr_inl {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ) (β : Fin N → ℝ)
    (i : Fin (N + 1)) :
    upperBlockA νStar ν β (Sum.inr i) (Sum.inl ()) = -1 / (2 * (N + 1 : ℝ)) := rfl

@[simp, grind =]
theorem upperBlockA_inr_inr_same {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ) (β : Fin N → ℝ)
    (i : Fin (N + 1)) :
    upperBlockA νStar ν β (Sum.inr i) (Sum.inr i) = ν i := by
  simp [upperBlockA_def]

theorem upperBlockA_inr_inr_of_ne {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ) (β : Fin N → ℝ)
    {i k : Fin (N + 1)} (hik : i ≠ k) :
    upperBlockA νStar ν β (Sum.inr i) (Sum.inr k) =
      β ⟨min i.val k.val, by have := Fin.val_ne_of_ne hik; omega⟩ /
        (2 * (N - (min i.val k.val : ℕ) : ℝ)) := by
  simp [upperBlockA_def, hik]

/-- Upper-right `(N + 2) × N` coupling block `B(β)` of `Λ(ν, τ, β)` linking stage subgradients
`g_i` (`i > j`) to error vectors `e_j`. -/
noncomputable def upperBlockB {N : ℕ} (β : Fin N → ℝ) :
    Matrix (UpperHeadIdx N) (Fin N) ℝ :=
  Matrix.of fun p j ↦
    match p with
    | Sum.inl () => 0
    | Sum.inr i => if j.val < i.val then β j / (2 * (N - j.val : ℝ)) else 0

/-- Definitional unfolding of `upperBlockB`. -/
theorem upperBlockB_def {N : ℕ} (β : Fin N → ℝ) :
    upperBlockB β =
      Matrix.of fun p j ↦
        match p with
        | Sum.inl () => 0
        | Sum.inr i => if j.val < i.val then β j / (2 * (N - j.val : ℝ)) else 0 := rfl

@[simp, grind =]
theorem upperBlockB_inl {N : ℕ} (β : Fin N → ℝ) (j : Fin N) :
    upperBlockB β (Sum.inl ()) j = 0 := rfl

@[simp, grind =]
theorem upperBlockB_inr {N : ℕ} (β : Fin N → ℝ) (i : Fin (N + 1)) (j : Fin N) :
    upperBlockB β (Sum.inr i) j =
      if j.val < i.val then β j / (2 * (N - j.val : ℝ)) else 0 := rfl

/-- Full `(2 N + 2) × (2 N + 2)` semidefinite performance matrix
`Λ(ν, τ, β) = [[A, B], [Bᵀ, τ I]]`. -/
noncomputable def upperLambdaMatrix {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ) (τ : ℝ)
    (β : Fin N → ℝ) : Matrix (UpperIdx N) (UpperIdx N) ℝ :=
  Matrix.fromBlocks (upperBlockA νStar ν β) (upperBlockB β) (upperBlockB β)ᵀ (τ • 1)

/-- Definitional unfolding of `upperLambdaMatrix`. -/
theorem upperLambdaMatrix_def {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ) (τ : ℝ) (β : Fin N → ℝ) :
    upperLambdaMatrix νStar ν τ β =
      Matrix.fromBlocks (upperBlockA νStar ν β) (upperBlockB β) (upperBlockB β)ᵀ (τ • 1) := rfl

@[simp, grind =]
theorem upperLambdaMatrix_inl_inl {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ) (τ : ℝ)
    (β : Fin N → ℝ) (p q : UpperHeadIdx N) :
    upperLambdaMatrix νStar ν τ β (Sum.inl p) (Sum.inl q) = upperBlockA νStar ν β p q := rfl

@[simp, grind =]
theorem upperLambdaMatrix_inl_inr {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ) (τ : ℝ)
    (β : Fin N → ℝ) (p : UpperHeadIdx N) (j : Fin N) :
    upperLambdaMatrix νStar ν τ β (Sum.inl p) (Sum.inr j) = upperBlockB β p j := rfl

@[simp, grind =]
theorem upperLambdaMatrix_inr_inl {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ) (τ : ℝ)
    (β : Fin N → ℝ) (j : Fin N) (p : UpperHeadIdx N) :
    upperLambdaMatrix νStar ν τ β (Sum.inr j) (Sum.inl p) = upperBlockB β p j := rfl

@[simp, grind =]
theorem upperLambdaMatrix_inr_inr {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ) (τ : ℝ)
    (β : Fin N → ℝ) (j₁ j₂ : Fin N) :
    upperLambdaMatrix νStar ν τ β (Sum.inr j₁) (Sum.inr j₂) = if j₁ = j₂ then τ else 0 := by
  simp [upperLambdaMatrix_def, Matrix.one_apply]

/-- Symmetry of the head block `upperBlockA`. -/
theorem isSymm_upperBlockA {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ) (β : Fin N → ℝ) :
    (upperBlockA νStar ν β).IsSymm := by
  ext p q
  rcases p with ⟨⟨⟩⟩ | i <;> rcases q with ⟨⟨⟩⟩ | k
  · rfl
  · rfl
  · rfl
  · simp only [Matrix.transpose_apply]
    by_cases hik : i = k
    · subst hik; rfl
    · rw [upperBlockA_inr_inr_of_ne _ _ _ (Ne.symm hik), upperBlockA_inr_inr_of_ne _ _ _ hik]
      have hmin : min k.val i.val = min i.val k.val := Nat.min_comm k.val i.val
      congr 2
      · exact Fin.ext hmin
      · simp [hmin]

/-- Symmetry of `upperLambdaMatrix`. -/
theorem isSymm_upperLambdaMatrix {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ) (τ : ℝ)
    (β : Fin N → ℝ) : (upperLambdaMatrix νStar ν τ β).IsSymm := by
  rw [Matrix.IsSymm, upperLambdaMatrix_def, Matrix.fromBlocks_transpose,
    (isSymm_upperBlockA νStar ν β).eq, Matrix.transpose_transpose, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- Hermitianness (`IsHermitian`) of `upperLambdaMatrix` over `ℝ`. -/
theorem isHermitian_upperLambdaMatrix {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ) (τ : ℝ)
    (β : Fin N → ℝ) : (upperLambdaMatrix νStar ν τ β).IsHermitian :=
  isSymm_upperLambdaMatrix νStar ν τ β

/-- Bilinear expansion of `∑_{p, q} Λ_{p q} ⟪v_p, v_q⟫` for `upperLambdaMatrix`. -/
lemma sum_upperLambdaMatrix_inner_eq {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ) (τ : ℝ)
    (β : Fin N → ℝ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : UpperIdx N → E) :
    (∑ p : UpperIdx N, ∑ q : UpperIdx N, upperLambdaMatrix νStar ν τ β p q * ⟪v p, v q⟫_ℝ) =
      νStar * ‖v (Sum.inl (Sum.inl ()))‖ ^ 2 -
        (∑ k : Fin (N + 1),
          (1 / (N + 1 : ℝ)) * ⟪v (Sum.inl (Sum.inr k)), v (Sum.inl (Sum.inl ()))⟫_ℝ) +
        (∑ k : Fin (N + 1), ν k * ‖v (Sum.inl (Sum.inr k))‖ ^ 2) +
        (∑ k : Fin (N + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
            (β j / (N - j.val : ℝ)) *
              ⟪v (Sum.inl (Sum.inr k)),
                v (Sum.inl (Sum.inr j.castSucc)) + v (Sum.inr j)⟫_ℝ) +
        τ * ∑ j : Fin N, ‖v (Sum.inr j)‖ ^ 2 := by
  set vStar : E := v (Sum.inl (Sum.inl ()))
  set vg : Fin (N + 1) → E := fun k ↦ v (Sum.inl (Sum.inr k))
  set ve : Fin N → E := fun j ↦ v (Sum.inr j)
  have hsplit_sum :
      (∑ p : UpperIdx N, ∑ q : UpperIdx N, upperLambdaMatrix νStar ν τ β p q * ⟪v p, v q⟫_ℝ) =
      νStar * ⟪vStar, vStar⟫_ℝ +
        (∑ k : Fin (N + 1), (-1 / (2 * (N + 1 : ℝ))) * ⟪vStar, vg k⟫_ℝ) +
        (∑ k : Fin (N + 1), (-1 / (2 * (N + 1 : ℝ))) * ⟪vg k, vStar⟫_ℝ) +
        (∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
          upperBlockA νStar ν β (Sum.inr i) (Sum.inr k) * ⟪vg i, vg k⟫_ℝ) +
        ((∑ k : Fin (N + 1), ∑ j : Fin N,
          (if j.val < k.val then β j / (2 * (N - j.val : ℝ)) else 0) * ⟪vg k, ve j⟫_ℝ) +
          (∑ j : Fin N, ∑ k : Fin (N + 1),
            (if j.val < k.val then β j / (2 * (N - j.val : ℝ)) else 0) * ⟪ve j, vg k⟫_ℝ)) +
        (∑ j₁ : Fin N, ∑ j₂ : Fin N, (if j₁ = j₂ then τ else 0) * ⟪ve j₁, ve j₂⟫_ℝ) := by
    simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, upperLambdaMatrix_inl_inl, upperLambdaMatrix_inl_inr,
      upperLambdaMatrix_inr_inl, upperLambdaMatrix_inr_inr, upperBlockA_inl_inl,
      upperBlockA_inl_inr, upperBlockA_inr_inl, upperBlockB_inl, upperBlockB_inr,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, Finset.sum_add_distrib]
    dsimp only [vStar, vg, ve]
    ring
  rw [hsplit_sum]
  have hstar_self : νStar * ⟪vStar, vStar⟫_ℝ = νStar * ‖vStar‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
  have hstar_g :
      (∑ k : Fin (N + 1), (-1 / (2 * (N + 1 : ℝ))) * ⟪vStar, vg k⟫_ℝ) +
        (∑ k : Fin (N + 1), (-1 / (2 * (N + 1 : ℝ))) * ⟪vg k, vStar⟫_ℝ) =
      -(∑ k : Fin (N + 1), (1 / (N + 1 : ℝ)) * ⟪vg k, vStar⟫_ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm (vg k) vStar]
    have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hN1]; ring
  have hve_diag :
      (∑ j₁ : Fin N, ∑ j₂ : Fin N, (if j₁ = j₂ then τ else 0) * ⟪ve j₁, ve j₂⟫_ℝ) =
        τ * ∑ j : Fin N, ‖ve j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hB_pair :
      (∑ k : Fin (N + 1), ∑ j : Fin N,
          (if j.val < k.val then β j / (2 * (N - j.val : ℝ)) else 0) * ⟪vg k, ve j⟫_ℝ) +
        (∑ j : Fin N, ∑ k : Fin (N + 1),
          (if j.val < k.val then β j / (2 * (N - j.val : ℝ)) else 0) * ⟪ve j, vg k⟫_ℝ) =
      ∑ k : Fin (N + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
          (β j / (N - j.val : ℝ)) * ⟪vg k, ve j⟫_ℝ := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hjk
    · rw [real_inner_comm (vg k) (ve j)]
      have hd : (N - j.val : ℝ) ≠ 0 := by
        linarith [show (j.val : ℝ) < (N : ℝ) by exact_mod_cast j.isLt]
      field_simp [hd]; ring
    · simp
  have hA_gg :
      (∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
          upperBlockA νStar ν β (Sum.inr i) (Sum.inr k) * ⟪vg i, vg k⟫_ℝ) =
      (∑ k : Fin (N + 1), ν k * ‖vg k‖ ^ 2) +
        ∑ k : Fin (N + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
            (β j / (N - j.val : ℝ)) * ⟪vg k, vg j.castSucc⟫_ℝ := by
    let coeffOff (i : Fin (N + 1)) : ℝ :=
      if hi : i.val < N then β ⟨i.val, hi⟩ / (N - i.val : ℝ) else 0
    have hsplit : ∀ i k : Fin (N + 1),
        upperBlockA νStar ν β (Sum.inr i) (Sum.inr k) * ⟪vg i, vg k⟫_ℝ =
          (if i = k then ν i * ‖vg i‖ ^ 2 else 0) +
          (if i.val < k.val then (coeffOff i / 2) * ⟪vg i, vg k⟫_ℝ else 0) +
          (if k.val < i.val then (coeffOff k / 2) * ⟪vg i, vg k⟫_ℝ else 0) := by
      intro i k
      rcases lt_trichotomy i.val k.val with hlt | heq | hgt
      · have hik : i ≠ k := Fin.ne_of_val_ne hlt.ne
        have hiN : i.val < N := Nat.lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp k.isLt)
        have hng : ¬ k.val < i.val := not_lt_of_gt hlt
        rw [upperBlockA_inr_inr_of_ne _ _ _ hik]
        simp only [hik, ↓reduceIte, hlt, hng, Nat.min_eq_left hlt.le, zero_add, add_zero,
          coeffOff, hiN, ↓reduceDIte]
        have hne : (N - (i.val : ℝ)) ≠ 0 := by
          linarith [show (i.val : ℝ) < (N : ℝ) by exact_mod_cast hiN]
        field_simp [hne]
      · have hik : i = k := Fin.ext heq; subst hik; simp
      · have hik : i ≠ k := Fin.ne_of_val_ne hgt.ne'
        have hkN : k.val < N := Nat.lt_of_lt_of_le hgt (Nat.lt_succ_iff.mp i.isLt)
        have hnl : ¬ i.val < k.val := not_lt_of_gt hgt
        rw [upperBlockA_inr_inr_of_ne _ _ _ hik]
        simp only [hik, ↓reduceIte, hnl, hgt, Nat.min_eq_right hgt.le, zero_add,
          coeffOff, hkN, ↓reduceDIte]
        have hne : (N - (k.val : ℝ)) ≠ 0 := by
          linarith [show (k.val : ℝ) < (N : ℝ) by exact_mod_cast hkN]
        field_simp [hne]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hdiag : (∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
        if i = k then ν i * ‖vg i‖ ^ 2 else 0) = ∑ k : Fin (N + 1), ν k * ‖vg k‖ ^ 2 := by
      simp
    have htri :
        (∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
            if i.val < k.val then (coeffOff i / 2) * ⟪vg i, vg k⟫_ℝ else 0) +
          (∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
            if k.val < i.val then (coeffOff k / 2) * ⟪vg i, vg k⟫_ℝ else 0) =
        ∑ k : Fin (N + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
            (β j / (N - j.val : ℝ)) * ⟪vg k, vg j.castSucc⟫_ℝ := by
      rw [Finset.sum_comm (f := fun i k ↦
        if i.val < k.val then (coeffOff i / 2) * ⟪vg i, vg k⟫_ℝ else 0)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      have hbij :
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
              (β j / (N - j.val : ℝ)) * ⟪vg k, vg j.castSucc⟫_ℝ) =
          ∑ i : Fin (N + 1),
            if i.val < k.val then coeffOff i * ⟪vg k, vg i⟫_ℝ else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ ↦ j.castSucc) ?_
          (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) ?_ ?_
        · intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        · intro i hi
          have hik := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩,
            Fin.ext rfl⟩
        · intro j _
          simp [coeffOff]
      rw [hbij]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · rw [real_inner_comm (vg k) (vg i)]; ring
      · simp
    rw [hdiag, add_assoc, htri]
  have hmerge_off :
      (∑ k : Fin (N + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
            (β j / (N - j.val : ℝ)) * ⟪vg k, vg j.castSucc⟫_ℝ) +
        (∑ k : Fin (N + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
            (β j / (N - j.val : ℝ)) * ⟪vg k, ve j⟫_ℝ) =
      ∑ k : Fin (N + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
          (β j / (N - j.val : ℝ)) * ⟪vg k, vg j.castSucc + ve j⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_add_right, mul_add]
  linarith [hstar_self, hstar_g, hve_diag, hB_pair, hA_gg, hmerge_off]

/-- Quadratic form expansion of `w ⬝ᵥ (upperLambdaMatrix νStar ν τ β *ᵥ w)` on `ℝ`. -/
lemma dotProduct_upperLambdaMatrix_mulVec {N : ℕ} (νStar : ℝ) (ν : Fin (N + 1) → ℝ)
    (τ : ℝ) (β : Fin N → ℝ) (w : UpperIdx N → ℝ) :
    star w ⬝ᵥ (upperLambdaMatrix νStar ν τ β *ᵥ w) =
      νStar * w (Sum.inl (Sum.inl ())) ^ 2 -
        (∑ k : Fin (N + 1),
          (1 / (N + 1 : ℝ)) * (w (Sum.inl (Sum.inr k)) * w (Sum.inl (Sum.inl ())))) +
        (∑ k : Fin (N + 1), ν k * w (Sum.inl (Sum.inr k)) ^ 2) +
        (∑ k : Fin (N + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
            (β j / (N - j.val : ℝ)) *
              (w (Sum.inl (Sum.inr k)) *
                (w (Sum.inl (Sum.inr j.castSucc)) + w (Sum.inr j)))) +
        τ * ∑ j : Fin N, w (Sum.inr j) ^ 2 := by
  have hlhs : star w ⬝ᵥ (upperLambdaMatrix νStar ν τ β *ᵥ w) =
      ∑ p : UpperIdx N, ∑ q : UpperIdx N, upperLambdaMatrix νStar ν τ β p q * ⟪w p, w q⟫_ℝ := by
    simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hlhs, sum_upperLambdaMatrix_inner_eq]
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  simp_rw [mul_comm (w (Sum.inl (Sum.inl ()))) _, mul_comm (_ + w (Sum.inr _)) _]

private lemma posSemidef_sum_inner_nonneg {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : ι → E) :
    0 ≤ ∑ p : ι, ∑ q : ι, M p q * ⟪v p, v q⟫_ℝ := by
  classical
  let U : Matrix ι ι ℝ := hM.1.eigenvectorUnitary
  let d : ι → ℝ := hM.1.eigenvalues
  have hM_eq : ∀ p q : ι, M p q = ∑ r : ι, d r * (U p r * U q r) := fun p q ↦ by
    have hspec := congr_fun (congr_fun hM.1.spectral_theorem p) q
    rw [Unitary.conjStarAlgAut_apply] at hspec
    change M p q = (U * Matrix.diagonal d * star U) p q at hspec
    rw [hspec, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.diagonal_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      RCLike.star_def, conj_trivial]
    ring
  have hexp : (∑ r : ι, d r * ‖∑ p : ι, U p r • v p‖ ^ 2) =
      ∑ p : ι, ∑ q : ι, M p q * ⟪v p, v q⟫_ℝ := by
    have hnorm : ∀ r : ι, ‖∑ p : ι, U p r • v p‖ ^ 2 =
        ∑ p : ι, ∑ q : ι, (U p r * U q r) * ⟪v p, v q⟫_ℝ := fun r ↦ by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    simp_rw [hnorm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hM_eq p q, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [← hexp]
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hM.eigenvalues_nonneg r) (sq_nonneg _)

/-- Feasible dual set `{(τ, ν_⋆, ν) | τ ≥ 0, ν_⋆ ≥ 0, ν ≥ 0, Λ(ν, τ, β) ⪰ 0}` of the semidefinite
performance estimation problem at normalized profile `β`. -/
def sdpFeasibleSet (N : ℕ) (β : Fin N → ℝ) : Set (ℝ × ℝ × (Fin (N + 1) → ℝ)) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ (∀ k : Fin (N + 1), 0 ≤ p.2.2 k) ∧
    (upperLambdaMatrix p.2.1 p.2.2 p.1 β).PosSemidef}

/-- Definitional unfolding of `sdpFeasibleSet`. -/
theorem sdpFeasibleSet_def (N : ℕ) (β : Fin N → ℝ) :
    sdpFeasibleSet N β =
      {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ (∀ k : Fin (N + 1), 0 ≤ p.2.2 k) ∧
        (upperLambdaMatrix p.2.1 p.2.2 p.1 β).PosSemidef} := rfl

@[simp, grind =]
theorem mem_sdpFeasibleSet_iff {N : ℕ} {β : Fin N → ℝ} {p : ℝ × ℝ × (Fin (N + 1) → ℝ)} :
    p ∈ sdpFeasibleSet N β ↔
      0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ (∀ k : Fin (N + 1), 0 ≤ p.2.2 k) ∧
        (upperLambdaMatrix p.2.1 p.2.2 p.1 β).PosSemidef := Iff.rfl

private lemma posSemidef_add_diag_dom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₀ : Matrix ι ι ℝ} (hSymm : M₀.IsSymm) {C : ℝ}
    (hC : (∑ p : ι, ∑ q : ι, |M₀ p q|) ≤ C) :
    (M₀ + C • (1 : Matrix ι ι ℝ)).PosSemidef := by
  have hHerm : (M₀ + C • (1 : Matrix ι ι ℝ)).IsHermitian :=
    hSymm.add (Matrix.isSymm_one.smul C)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun w ↦ ?_⟩
  have hexp : star w ⬝ᵥ ((M₀ + C • (1 : Matrix ι ι ℝ)) *ᵥ w) =
      (∑ p : ι, ∑ q : ι, M₀ p q * (w p * w q)) + C * ∑ p : ι, w p ^ 2 := by
    simp only [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    congr 1
    · simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, conj_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    · congr 1
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hexp]
  have hterm : ∀ p q : ι, -(|M₀ p q| * ((w p ^ 2 + w q ^ 2) / 2)) ≤ M₀ p q * (w p * w q) := by
    intro p q
    have h2 : |w p * w q| ≤ (w p ^ 2 + w q ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|w p| - |w q|), sq_abs (w p), sq_abs (w q)]
    have h3 : |M₀ p q * (w p * w q)| ≤ |M₀ p q| * ((w p ^ 2 + w q ^ 2) / 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have h4 := neg_abs_le (M₀ p q * (w p * w q))
    linarith
  have hsum_neg : -(∑ p : ι, ∑ q : ι, |M₀ p q| * ((w p ^ 2 + w q ^ 2) / 2)) ≤
      ∑ p : ι, ∑ q : ι, M₀ p q * (w p * w q) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun q _ ↦ hterm p q
  have hsym_sum : (∑ p : ι, ∑ q : ι, |M₀ p q| * ((w p ^ 2 + w q ^ 2) / 2)) =
      ∑ p : ι, (∑ q : ι, |M₀ p q|) * w p ^ 2 := by
    have h1 : ∀ p q : ι, |M₀ p q| * ((w p ^ 2 + w q ^ 2) / 2) =
        (|M₀ p q| * w p ^ 2) / 2 + (|M₀ p q| * w q ^ 2) / 2 := fun _ _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib]
    have hswap : (∑ p : ι, ∑ q : ι, (|M₀ p q| * w q ^ 2) / 2) =
        ∑ p : ι, ∑ q : ι, (|M₀ p q| * w p ^ 2) / 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      have heq : M₀ p q = M₀ q p := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm q) p
      rw [heq]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hdom : (∑ p : ι, (∑ q : ι, |M₀ p q|) * w p ^ 2) ≤ C * ∑ p : ι, w p ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc (∑ q : ι, |M₀ p q|)
        ≤ ∑ i : ι, (∑ q : ι, |M₀ i q|) :=
          Finset.single_le_sum (f := fun i : ι ↦ ∑ q : ι, |M₀ i q|)
            (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)
      _ ≤ C := hC
  linarith

/-- Nonemptiness of `sdpFeasibleSet N β` for every normalized profile `β : Fin N → ℝ`. -/
theorem sdpFeasibleSet_nonempty (N : ℕ) (β : Fin N → ℝ) : (sdpFeasibleSet N β).Nonempty := by
  let M₀ : Matrix (UpperIdx N) (UpperIdx N) ℝ := upperLambdaMatrix 0 0 0 β
  let C : ℝ := ∑ p : UpperIdx N, ∑ q : UpperIdx N, |M₀ p q|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨(C, C, fun _ ↦ C), hC_nn, hC_nn, fun _ ↦ hC_nn, ?_⟩
  have heq : upperLambdaMatrix C (fun _ ↦ C) C β =
      M₀ + C • (1 : Matrix (UpperIdx N) (UpperIdx N) ℝ) := by
    ext p q
    rcases p with (⟨⟨⟩⟩ | i) | j₁ <;> rcases q with (⟨⟨⟩⟩ | k) | j₂
    · simp [M₀]
    · simp [M₀]
    · simp [M₀]
    · simp [M₀]
    · by_cases hik : i = k
      · subst hik; simp [M₀]
      · simp [M₀, upperBlockA_inr_inr_of_ne _ _ _ hik, hik]
    · simp [M₀]
    · simp [M₀]
    · simp [M₀]
    · by_cases hj : j₁ = j₂ <;> simp [M₀, hj]
  rw [heq]
  exact posSemidef_add_diag_dom (isSymm_upperLambdaMatrix 0 0 0 β) le_rfl

/-- Semidefinite performance estimate
`E(α) = R L inf_{(τ, ν_⋆, ν) ∈ sdpFeasibleSet N (α L / R)} (τ (γ / L)^2 + ν_⋆ + ∑_{k=0}^N ν_k)`. -/
noncomputable def sdpPerfEstimate (R L γ : ℝ) {N : ℕ} (α : Fin N → ℝ) : ℝ :=
  R * L *
    sInf ((fun p : ℝ × ℝ × (Fin (N + 1) → ℝ) ↦
      p.1 * (γ / L) ^ 2 + p.2.1 + ∑ k : Fin (N + 1), p.2.2 k) ''
        sdpFeasibleSet N (fun k ↦ α k * L / R))

/-- Definitional unfolding of `sdpPerfEstimate`. -/
theorem sdpPerfEstimate_def (R L γ : ℝ) {N : ℕ} (α : Fin N → ℝ) :
    sdpPerfEstimate R L γ α =
      R * L *
        sInf ((fun p : ℝ × ℝ × (Fin (N + 1) → ℝ) ↦
          p.1 * (γ / L) ^ 2 + p.2.1 + ∑ k : Fin (N + 1), p.2.2 k) ''
            sdpFeasibleSet N (fun k ↦ α k * L / R)) := rfl

lemma bddBelow_sdpObj_image (N : ℕ) (β : Fin N → ℝ) (σ : ℝ) :
    BddBelow ((fun p : ℝ × ℝ × (Fin (N + 1) → ℝ) ↦
      p.1 * σ ^ 2 + p.2.1 + ∑ k : Fin (N + 1), p.2.2 k) '' sdpFeasibleSet N β) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨τ, νStar, ν⟩, ⟨hτ, hνStar, hν, _⟩, rfl⟩
  exact add_nonneg (add_nonneg (mul_nonneg hτ (sq_nonneg σ)) hνStar)
    (Finset.sum_nonneg fun k _ ↦ hν k)

/-- **Semidefinite Upper Bound on Adversarial Subgradient Descent**: for `0 < R`, `0 < L`,
any schedule `s ∈ admissibleClass α`, objective `f ∈ problemClass R L x₀`, and adversarial
trajectory `(x, g, e)` within error budget `∑_{j=0}^{N-1} ‖e_j‖^2 ≤ γ^2`,
`f(x_{N+1}) - minVal f ≤ sdpPerfEstimate R L γ α`. -/
theorem suboptimality_le_sdpPerfEstimate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} {R L γ : ℝ} (hR : 0 < R) (hL : 0 < L)
    {α : Fin N → ℝ} {s : StepSchedule N} (hs : s ∈ admissibleClass α) {x₀ : E} {f : E → ℝ}
    (hf : f ∈ problemClass R L x₀) {x g : Fin (N + 2) → E} {e : Fin N → E}
    (htraj : IsAdversarialSubgradTraj f s x₀ x g e)
    (hbudget : ∑ j : Fin N, ‖e j‖ ^ 2 ≤ γ ^ 2) :
    f (x (Fin.last (N + 1))) - minVal f ≤ sdpPerfEstimate R L γ α := by
  obtain ⟨_, _, hb, xStar, hmin, hdist⟩ := mem_problemClass_iff.mp hf
  have hinner := suboptimality_minVal_le_admissible_inner_bound hs hmin htraj
  have htraj_sub := (isAdversarialSubgradTraj_iff.mp htraj).2.2.2
  let β : Fin N → ℝ := fun k ↦ α k * L / R
  have hRL_pos : 0 < R * L := mul_pos hR hL
  rw [sdpPerfEstimate_def, ← div_le_iff₀' hRL_pos]
  refine le_csInf ((sdpFeasibleSet_nonempty N β).image _) ?_
  rintro _ ⟨⟨τ, νStar, ν⟩, ⟨hτ, hνStar, hν, hpsd⟩, rfl⟩
  let v : UpperIdx N → E := fun p ↦
    match p with
    | Sum.inl (Sum.inl ()) => R⁻¹ • (x₀ - xStar)
    | Sum.inl (Sum.inr k) => L⁻¹ • g k.castSucc
    | Sum.inr j => L⁻¹ • e j
  have hgram := posSemidef_sum_inner_nonneg hpsd v
  rw [sum_upperLambdaMatrix_inner_eq] at hgram
  have hv_star : ‖v (Sum.inl (Sum.inl ()))‖ ^ 2 ≤ 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), norm_sub_rev, mul_pow,
      inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hR), mul_one]
    exact sq_le_sq' (by linarith [norm_nonneg (xStar - x₀)]) hdist
  have hv_g : ∀ k : Fin (N + 1), ‖v (Sum.inl (Sum.inr k))‖ ^ 2 ≤ 1 := fun k ↦ by
    dsimp [v]
    have hgk : ‖g k.castSucc‖ ≤ L :=
      hb (x k.castSucc) (mem_univ _) _ (htraj_sub k.castSucc)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_pow, inv_pow,
      inv_mul_le_iff₀ (sq_pos_of_pos hL), mul_one]
    exact sq_le_sq' (by linarith [norm_nonneg (g k.castSucc)]) hgk
  have hv_e : ∑ j : Fin N, ‖v (Sum.inr j)‖ ^ 2 ≤ (γ / L) ^ 2 := by
    have h1 : (∑ j : Fin N, ‖v (Sum.inr j)‖ ^ 2) = L⁻¹ ^ 2 * ∑ j : Fin N, ‖e j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [v]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_pow]
    rw [h1, div_pow, inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hbudget (sq_nonneg L)
  have hlin1 :
      (∑ k : Fin (N + 1),
        (1 / (N + 1 : ℝ)) * ⟪v (Sum.inl (Sum.inr k)), v (Sum.inl (Sum.inl ()))⟫_ℝ) =
      (R * L)⁻¹ * ∑ k : Fin (N + 1), (1 / (N + 1 : ℝ)) * ⟪g k.castSucc, x₀ - xStar⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [v]
    rw [real_inner_smul_left, real_inner_smul_right, _root_.mul_inv_rev]; ring
  have hlin2 :
      (∑ k : Fin (N + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
          (β j / (N - j.val : ℝ)) *
            ⟪v (Sum.inl (Sum.inr k)),
              v (Sum.inl (Sum.inr j.castSucc)) + v (Sum.inr j)⟫_ℝ) =
      (R * L)⁻¹ * ∑ k : Fin (N + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
          (α j / (N - j.val : ℝ)) * ⟪g k.castSucc, g j.castSucc.castSucc + e j⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [v, β]
    rw [← smul_add, real_inner_smul_left, real_inner_smul_right]
    field_simp [hR.ne', hL.ne']
  have hup_star : νStar * ‖v (Sum.inl (Sum.inl ()))‖ ^ 2 ≤ νStar :=
    (mul_le_mul_of_nonneg_left hv_star hνStar).trans_eq (mul_one _)
  have hup_g : (∑ k : Fin (N + 1), ν k * ‖v (Sum.inl (Sum.inr k))‖ ^ 2) ≤ ∑ k : Fin (N + 1), ν k :=
    Finset.sum_le_sum fun k _ ↦ (mul_le_mul_of_nonneg_left (hv_g k) (hν k)).trans_eq (mul_one _)
  have hup_e : τ * ∑ j : Fin N, ‖v (Sum.inr j)‖ ^ 2 ≤ τ * (γ / L) ^ 2 :=
    mul_le_mul_of_nonneg_left hv_e hτ
  rw [hlin1, hlin2] at hgram
  have hcomb : (R * L)⁻¹ *
      ((∑ k : Fin (N + 1), (1 / (N + 1 : ℝ)) * ⟪g k.castSucc, x₀ - xStar⟫_ℝ) -
        ∑ k : Fin (N + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
            (α j / (N - j.val : ℝ)) * ⟪g k.castSucc, g j.castSucc.castSucc + e j⟫_ℝ) ≤
      τ * (γ / L) ^ 2 + νStar + ∑ k : Fin (N + 1), ν k := by
    linarith
  rw [div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hRL_pos.le)).trans hcomb

/-! ### 2. Normalized SDP factor `u_N^𝕊(σ)` and optimal conic profile -/

/-- Normalized semidefinite performance factor
`u_N^𝕊(σ) = √(N + 1) inf {τ σ^2 + ν_⋆ + ∑ ν_k | β ≥ 0, (τ, ν_⋆, ν) ∈ sdpFeasibleSet N β}`. -/
noncomputable def uSBound (N : ℕ) (σ : ℝ) : ℝ :=
  Real.sqrt (N + 1) *
    sInf ((fun q : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) ↦
      q.2.1 * σ ^ 2 + q.2.2.1 + ∑ k : Fin (N + 1), q.2.2.2 k) ''
        {q | (∀ j : Fin N, 0 ≤ q.1 j) ∧ q.2 ∈ sdpFeasibleSet N q.1})

/-- Definitional unfolding of `uSBound`. -/
theorem uSBound_def (N : ℕ) (σ : ℝ) :
    uSBound N σ =
      Real.sqrt (N + 1) *
        sInf ((fun q : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) ↦
          q.2.1 * σ ^ 2 + q.2.2.1 + ∑ k : Fin (N + 1), q.2.2.2 k) ''
            {q | (∀ j : Fin N, 0 ≤ q.1 j) ∧ q.2 ∈ sdpFeasibleSet N q.1}) := rfl

private lemma jointSdpSet_nonempty (N : ℕ) :
    ({q : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) |
      (∀ j : Fin N, 0 ≤ q.1 j) ∧ q.2 ∈ sdpFeasibleSet N q.1}).Nonempty := by
  obtain ⟨p, hp⟩ := sdpFeasibleSet_nonempty N 0
  exact ⟨(0, p), fun _ ↦ le_rfl, hp⟩

private lemma sdpObj_ge_inv_sqrt {N : ℕ} {β : Fin N → ℝ} {p : ℝ × ℝ × (Fin (N + 1) → ℝ)}
    (hp : p ∈ sdpFeasibleSet N β) (σ : ℝ) :
    1 / Real.sqrt (N + 1) ≤ p.1 * σ ^ 2 + p.2.1 + ∑ k : Fin (N + 1), p.2.2 k := by
  obtain ⟨hτ, _, _, hpsd⟩ := hp
  set M : ℝ := (N + 1 : ℝ)
  have hM : 0 < M := by positivity
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hrow : ∀ i : Fin (N + 1),
      1 / (M * Real.sqrt M) ≤ p.2.1 / M + p.2.2 i := fun i ↦ by
    let w : UpperIdx N → ℝ := fun idx ↦
      match idx with
      | Sum.inl (Sum.inl ()) => 1 / Real.sqrt M
      | Sum.inl (Sum.inr k) => if k = i then 1 else 0
      | Sum.inr _ => 0
    have hw := hpsd.dotProduct_mulVec_nonneg w
    rw [dotProduct_upperLambdaMatrix_mulVec] at hw
    have hw_star : p.2.1 * w (Sum.inl (Sum.inl ())) ^ 2 = p.2.1 / M := by
      dsimp [w]; rw [div_pow, one_pow, Real.sq_sqrt hM.le]; ring
    have hw_lin : (∑ k : Fin (N + 1),
        (1 / M) * (w (Sum.inl (Sum.inr k)) * w (Sum.inl (Sum.inl ())))) =
        1 / (M * Real.sqrt M) := by
      have h1 : ∀ k : Fin (N + 1),
          (1 / M) * (w (Sum.inl (Sum.inr k)) * w (Sum.inl (Sum.inl ()))) =
          if k = i then 1 / (M * Real.sqrt M) else 0 := fun k ↦ by
        dsimp [w]; split_ifs
        · field_simp [hM.ne', hsM.ne']
        · ring
      simp_rw [h1]; simp
    have hw_diag : (∑ k : Fin (N + 1), p.2.2 k * w (Sum.inl (Sum.inr k)) ^ 2) = p.2.2 i := by
      have h1 : ∀ k : Fin (N + 1), p.2.2 k * w (Sum.inl (Sum.inr k)) ^ 2 =
          if k = i then p.2.2 k else 0 := fun k ↦ by
        dsimp [w]; split_ifs <;> ring
      simp_rw [h1]; simp
    have hw_off : (∑ k : Fin (N + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
          (β j / (N - j.val : ℝ)) *
            (w (Sum.inl (Sum.inr k)) *
              (w (Sum.inl (Sum.inr j.castSucc)) + w (Sum.inr j)))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j.val < k.val := (Finset.mem_filter.mp hj).2
      dsimp [w]
      rw [add_zero]
      split_ifs with hk hji
      · exfalso; subst hk; subst hji; exact Nat.lt_irrefl _ hjk
      · ring
      · ring
      · ring
    have hw_e : p.1 * ∑ j : Fin N, w (Sum.inr j) ^ 2 = 0 := by simp [w]
    change 0 ≤ p.2.1 * w (Sum.inl (Sum.inl ())) ^ 2 -
      (∑ k : Fin (N + 1), (1 / M) * (w (Sum.inl (Sum.inr k)) * w (Sum.inl (Sum.inl ())))) +
      (∑ k : Fin (N + 1), p.2.2 k * w (Sum.inl (Sum.inr k)) ^ 2) +
      (∑ k : Fin (N + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
          (β j / (N - j.val : ℝ)) *
            (w (Sum.inl (Sum.inr k)) *
              (w (Sum.inl (Sum.inr j.castSucc)) + w (Sum.inr j)))) +
      p.1 * ∑ j : Fin N, w (Sum.inr j) ^ 2 at hw
    rw [hw_star, hw_lin, hw_diag, hw_off, hw_e] at hw
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hrow i
  have hcard : (Fintype.card (Fin (N + 1)) : ℝ) = M := by simp [M]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hcard] at hsum
  have hlhs : M * (1 / (M * Real.sqrt M)) = 1 / Real.sqrt M := by field_simp [hM.ne', hsM.ne']
  have hrhs : M * (p.2.1 / M) = p.2.1 := mul_div_cancel₀ _ hM.ne'
  have hτ_nn : 0 ≤ p.1 * σ ^ 2 := mul_nonneg hτ (sq_nonneg σ)
  linarith

/-- Lower bound `1 ≤ uSBound N σ` for every horizon `N` and normalized noise ratio `σ`. -/
theorem one_le_uSBound (N : ℕ) (σ : ℝ) : 1 ≤ uSBound N σ := by
  rw [uSBound_def]
  have hsM : 0 < Real.sqrt (N + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [← div_le_iff₀' hsM]
  refine le_csInf ((jointSdpSet_nonempty N).image _) ?_
  rintro _ ⟨q, ⟨_, hq2⟩, rfl⟩
  exact sdpObj_ge_inv_sqrt hq2 σ

/-- Every nonnegative conic profile `α ≥ 0` has SDP performance estimate bounded below by
`(R * L / √(N + 1)) * uSBound N (γ / L)`. -/
theorem uSBound_mul_le_sdpPerfEstimate {N : ℕ} {R L : ℝ} (hR : 0 < R) (hL : 0 < L) (γ : ℝ)
    {α : Fin N → ℝ} (hα : ∀ k : Fin N, 0 ≤ α k) :
    (R * L / Real.sqrt (N + 1)) * uSBound N (γ / L) ≤ sdpPerfEstimate R L γ α := by
  rw [uSBound_def, sdpPerfEstimate_def]
  have hsM : (Real.sqrt (N + 1) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcancel : (R * L / Real.sqrt (N + 1)) * (Real.sqrt (N + 1) *
      sInf ((fun q : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) ↦
        q.2.1 * (γ / L) ^ 2 + q.2.2.1 + ∑ k : Fin (N + 1), q.2.2.2 k) ''
          {q | (∀ j : Fin N, 0 ≤ q.1 j) ∧ q.2 ∈ sdpFeasibleSet N q.1})) =
      R * L * sInf ((fun q : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) ↦
        q.2.1 * (γ / L) ^ 2 + q.2.2.1 + ∑ k : Fin (N + 1), q.2.2.2 k) ''
          {q | (∀ j : Fin N, 0 ≤ q.1 j) ∧ q.2 ∈ sdpFeasibleSet N q.1}) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hsM, mul_assoc]
  rw [hcancel]
  refine mul_le_mul_of_nonneg_left (csInf_le_csInf ?_ ((sdpFeasibleSet_nonempty N _).image _) ?_)
    (mul_pos hR hL).le
  · refine ⟨0, ?_⟩
    rintro _ ⟨q, ⟨_, hτ, hνStar, hν, _⟩, rfl⟩
    exact add_nonneg (add_nonneg (mul_nonneg hτ (sq_nonneg _)) hνStar)
      (Finset.sum_nonneg fun k _ ↦ hν k)
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(fun k ↦ α k * L / R, p), ⟨fun k ↦ div_nonneg (mul_nonneg (hα k) hL.le) hR.le, hp⟩, rfl⟩

/-- Exact noiseless SDP performance estimate `sdpPerfEstimate R L 0 (alphaNoiseless R L N) =
R * L / √(N + 1)` for `0 < R` and `0 < L`. -/
theorem sdpPerfEstimate_alphaNoiseless_zero {N : ℕ} {R L : ℝ} (hR : 0 < R) (hL : 0 < L) :
    sdpPerfEstimate R L 0 (alphaNoiseless R L N) = R * L / Real.sqrt (N + 1) := by
  have hα_nn : ∀ k : Fin N, 0 ≤ alphaNoiseless R L N k := fun k ↦ by
    rw [alphaNoiseless_apply]
    exact div_nonneg (mul_nonneg hR.le (sub_nonneg.mpr (by exact_mod_cast k.isLt.le)))
      (by positivity)
  refine le_antisymm ?_ ?_
  · rw [sdpPerfEstimate_def]
    set M : ℝ := (N + 1 : ℝ)
    have hM : 0 < M := by positivity
    have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
    have hRL_pos : 0 < R * L := mul_pos hR hL
    rw [show R * L / Real.sqrt (N + 1) = R * L * (1 / Real.sqrt M) by dsimp [M]; ring]
    refine mul_le_mul_of_nonneg_left ?_ hRL_pos.le
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε : ℝ := δ / (M + 1)
    have hε : 0 < ε := div_pos hδ (by positivity)
    let β : Fin N → ℝ := fun k ↦ alphaNoiseless R L N k * L / R
    have hβ_div : ∀ j : Fin N, β j / (N - j.val : ℝ) = 1 / (M * Real.sqrt M) := fun j ↦ by
      dsimp [β]
      have hd : (N - j.val : ℝ) ≠ 0 := by
        linarith [show (j.val : ℝ) < (N : ℝ) by exact_mod_cast j.isLt]
      have hpow3 : Real.sqrt (N + 1) ^ 3 = M * Real.sqrt M := by
        dsimp [M]; rw [pow_succ, Real.sq_sqrt hM.le]
      rw [hpow3]
      field_simp [hR.ne', hL.ne', hd, hM.ne', hsM.ne']
    set c : ℝ := 1 / (2 * M * Real.sqrt M)
    set νStar₀ : ℝ := 1 / (2 * Real.sqrt M)
    set K : ℝ := (N : ℝ) * (M * c) ^ 2 / ε + 1
    have hK_pos : 0 < K := by positivity
    have hfeas : (K, νStar₀ + ε, fun _ : Fin (N + 1) ↦ c + ε) ∈ sdpFeasibleSet N β := by
      refine ⟨hK_pos.le, by positivity, fun _ ↦ by positivity, ?_⟩
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_upperLambdaMatrix _ _ _ _, fun w ↦ ?_⟩
      rw [dotProduct_upperLambdaMatrix_mulVec]
      set wStar : ℝ := w (Sum.inl (Sum.inl ()))
      set wg : Fin (N + 1) → ℝ := fun k ↦ w (Sum.inl (Sum.inr k))
      set we : Fin N → ℝ := fun j ↦ w (Sum.inr j)
      simp_rw [hβ_div]
      have hoff_g :
          (∑ k : Fin (N + 1), c * wg k ^ 2) +
            (∑ k : Fin (N + 1),
              ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
                (1 / (M * Real.sqrt M)) * (wg k * wg j.castSucc)) =
          c * (∑ k : Fin (N + 1), wg k) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        have hpair : ∀ i k : Fin (N + 1), c * (wg i * wg k) =
            (if i = k then c * wg i ^ 2 else 0) +
            (if i.val < k.val then c * (wg k * wg i) else 0) +
            (if k.val < i.val then c * (wg i * wg k) else 0) := fun i k ↦ by
          rcases lt_trichotomy i.val k.val with hlt | heq | hgt
          · have hik : i ≠ k := Fin.ne_of_val_ne hlt.ne
            have hng : ¬ k.val < i.val := not_lt_of_gt hlt
            simp only [hik, ↓reduceIte, hlt, hng, zero_add, add_zero]; ring
          · have hik : i = k := Fin.ext heq; subst hik; simp [sq]
          · have hik : i ≠ k := Fin.ne_of_val_ne hgt.ne'
            have hnl : ¬ i.val < k.val := not_lt_of_gt hgt
            simp only [hik, ↓reduceIte, hnl, hgt, zero_add]
        symm
        calc (∑ i : Fin (N + 1), ∑ k : Fin (N + 1), c * (wg i * wg k))
            = ∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
                ((if i = k then c * wg i ^ 2 else 0) +
                (if i.val < k.val then c * (wg k * wg i) else 0) +
                (if k.val < i.val then c * (wg i * wg k) else 0)) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ hpair i k
          _ = (∑ i : Fin (N + 1), ∑ k : Fin (N + 1), if i = k then c * wg i ^ 2 else 0) +
                (∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
                  if i.val < k.val then c * (wg k * wg i) else 0) +
                (∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
                  if k.val < i.val then c * (wg i * wg k) else 0) := by
              simp only [Finset.sum_add_distrib]
        have hd1 : (∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
            if i = k then c * wg i ^ 2 else 0) = ∑ k : Fin (N + 1), c * wg k ^ 2 := by simp
        rw [hd1, add_assoc]
        congr 1
        rw [Finset.sum_comm (f := fun i k ↦ if i.val < k.val then c * (wg k * wg i) else 0),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        have hbij :
            (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
                (1 / (M * Real.sqrt M)) * (wg k * wg j.castSucc)) =
            ∑ i : Fin (N + 1),
              if i.val < k.val then (2 * c) * (wg k * wg i) else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ ↦ j.castSucc) ?_
            (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) ?_ (fun j _ ↦ ?_)
          · intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
          · intro i hi
            have hik := (Finset.mem_filter.mp hi).2
            exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩,
              Fin.ext rfl⟩
          · dsimp [c]; field_simp [hM.ne', hsM.ne']
        rw [hbij]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
      have hsplit_off :
          (∑ k : Fin (N + 1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
              (1 / (M * Real.sqrt M)) * (wg k * (wg j.castSucc + we j))) =
          (∑ k : Fin (N + 1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
              (1 / (M * Real.sqrt M)) * (wg k * wg j.castSucc)) +
          ∑ j : Fin N, 2 * c *
            (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k) * we j := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        have h1 : (∑ k : Fin (N + 1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
              (1 / (M * Real.sqrt M)) * (wg k * we j)) =
            ∑ k : Fin (N + 1), ∑ j : Fin N,
              if j.val < k.val then (2 * c) * wg k * we j else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs
          · dsimp [c]; field_simp [hM.ne', hsM.ne']
          · rfl
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> ring
      have hrank1 : 0 ≤ νStar₀ * wStar ^ 2 -
          (∑ k : Fin (N + 1), (1 / M) * (wg k * wStar)) + c * (∑ k : Fin (N + 1), wg k) ^ 2 := by
        have hsum_lin : (∑ k : Fin (N + 1), (1 / M) * (wg k * wStar)) =
            (1 / M) * wStar * (∑ k : Fin (N + 1), wg k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum_lin]
        have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
        have hid : νStar₀ * wStar ^ 2 - (1 / M) * wStar * (∑ k : Fin (N + 1), wg k) +
            c * (∑ k : Fin (N + 1), wg k) ^ 2 =
            νStar₀ * (wStar - (1 / Real.sqrt M) * ∑ k : Fin (N + 1), wg k) ^ 2 := by
          dsimp [νStar₀, c]
          generalize Real.sqrt M = s at hsM hsq ⊢
          rw [← hsq]
          field_simp [hsM.ne']
          ring
        rw [hid]
        exact mul_nonneg (by positivity) (sq_nonneg _)
      have htail_cs : ∀ j : Fin N,
          (c * ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k) ^ 2 ≤
            (M * c) ^ 2 * ∑ k : Fin (N + 1), wg k ^ 2 := fun j ↦ by
        set Sj := Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Sj (fun _ ↦ (1 : ℝ)) wg
        simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hcs
        have hcard_le : (Sj.card : ℝ) ≤ M := by
          have : Sj.card ≤ Fintype.card (Fin (N + 1)) := Finset.card_le_univ Sj
          simpa [M] using (Nat.cast_le (α := ℝ).mpr this)
        have hsub : (∑ k ∈ Sj, wg k ^ 2) ≤ ∑ k : Fin (N + 1), wg k ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
        have h1 : (c * ∑ k ∈ Sj, wg k) ^ 2 ≤ c ^ 2 * (M * ∑ k : Fin (N + 1), wg k ^ 2) := by
          calc (c * ∑ k ∈ Sj, wg k) ^ 2
              = c ^ 2 * (∑ k ∈ Sj, wg k) ^ 2 := mul_pow _ _ 2
            _ ≤ c ^ 2 * ((Sj.card : ℝ) * ∑ k ∈ Sj, wg k ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
            _ ≤ c ^ 2 * (M * ∑ k : Fin (N + 1), wg k ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hcard_le hsub (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hM.le)
                  (sq_nonneg c)
        have hM1 : 1 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) N]
        have hMM : M ≤ M ^ 2 := by nlinarith
        have hwg : 0 ≤ ∑ k : Fin (N + 1), wg k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have h2 : c ^ 2 * (M * ∑ k : Fin (N + 1), wg k ^ 2) ≤
            (M * c) ^ 2 * ∑ k : Fin (N + 1), wg k ^ 2 := by
          rw [mul_pow]
          calc c ^ 2 * (M * ∑ k : Fin (N + 1), wg k ^ 2)
              = M * (c ^ 2 * ∑ k : Fin (N + 1), wg k ^ 2) := by ring
            _ ≤ M ^ 2 * (c ^ 2 * ∑ k : Fin (N + 1), wg k ^ 2) :=
                mul_le_mul_of_nonneg_right hMM (mul_nonneg (sq_nonneg c) hwg)
            _ = M ^ 2 * c ^ 2 * ∑ k : Fin (N + 1), wg k ^ 2 := by ring
        exact h1.trans h2
      have he_comp :
          0 ≤ ε * (∑ k : Fin (N + 1), wg k ^ 2) +
            (∑ j : Fin N, 2 * c *
              (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k) * we j) +
            K * ∑ j : Fin N, we j ^ 2 := by
        have hsq_j : ∀ j : Fin N,
            -(c * ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k) ^ 2 / K ≤
              2 * c * (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k) *
                we j + K * we j ^ 2 := fun j ↦ by
          set tj : ℝ := c * ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k
          have hnn : 0 ≤ K * (we j + tj / K) ^ 2 := mul_nonneg hK_pos.le (sq_nonneg _)
          have hexp : K * (we j + tj / K) ^ 2 = K * we j ^ 2 + 2 * tj * we j + tj ^ 2 / K := by
            field_simp [hK_pos.ne']; ring
          have htj : 2 * c *
              (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k) *
              we j = 2 * tj * we j := by dsimp [tj]; ring
          have hle_j : -tj ^ 2 / K ≤ 2 * tj * we j + K * we j ^ 2 := by
            have h1 : 0 ≤ K * we j ^ 2 + 2 * tj * we j + tj ^ 2 / K := hnn.trans_eq hexp
            have h2 : -tj ^ 2 / K = -(tj ^ 2 / K) := neg_div _ _
            linarith
          rw [htj]; exact hle_j
        have hsum_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hsq_j j
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_j
        have hsum_bd :
            (∑ j : Fin N,
              (c * ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k) ^ 2 / K) ≤
            ε * ∑ k : Fin (N + 1), wg k ^ 2 := by
          have h1 : (∑ j : Fin N,
              (c * ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k) ^ 2 / K) ≤
              ∑ _j : Fin N, ((M * c) ^ 2 * ∑ k : Fin (N + 1), wg k ^ 2) / K :=
            Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right (htail_cs j) hK_pos.le
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
          refine h1.trans ?_
          rw [← mul_div_assoc, div_le_iff₀ hK_pos]
          have hK_ge : (N : ℝ) * (M * c) ^ 2 / ε ≤ K := by dsimp [K]; linarith
          have hK_mul : (N : ℝ) * (M * c) ^ 2 ≤ K * ε := (div_le_iff₀ hε).mp hK_ge
          have hwg_nn : 0 ≤ ∑ k : Fin (N + 1), wg k ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          nlinarith
        have hneg_sum :
            (∑ j : Fin N,
              -(c * ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k) ^ 2 /
                K) =
            -(∑ j : Fin N,
              (c * ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ j.val < k.val), wg k) ^ 2 /
                K) := by
          simp_rw [neg_div, Finset.sum_neg_distrib]
        linarith
      have hdiag_split : (∑ k : Fin (N + 1), (c + ε) * wg k ^ 2) =
          (∑ k : Fin (N + 1), c * wg k ^ 2) + ε * ∑ k : Fin (N + 1), wg k ^ 2 := by
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      change 0 ≤ (νStar₀ + ε) * wStar ^ 2 -
        (∑ k : Fin (N + 1), (1 / M) * (wg k * wStar)) +
        (∑ k : Fin (N + 1), (c + ε) * wg k ^ 2) +
        (∑ k : Fin (N + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
            (1 / (M * Real.sqrt M)) * (wg k * (wg j.castSucc + we j))) +
        K * ∑ j : Fin N, we j ^ 2
      have hε_star : 0 ≤ ε * wStar ^ 2 := mul_nonneg hε.le (sq_nonneg _)
      linarith [hoff_g, hsplit_off, hrank1, he_comp, hdiag_split, hε_star]
    have hle := csInf_le (bddBelow_sdpObj_image N β (0 / L)) ⟨(K, νStar₀ + ε, fun _ ↦ c + ε),
      hfeas, rfl⟩
    have hcard : (Fintype.card (Fin (N + 1)) : ℝ) = M := by simp [M]
    have hobj : K * (0 / L) ^ 2 + (νStar₀ + ε) + (∑ _k : Fin (N + 1), (c + ε)) =
        1 / Real.sqrt M + δ := by
      simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      dsimp [νStar₀, c, ε]
      have hMp1 : M + 1 ≠ 0 := by positivity
      field_simp [hM.ne', hsM.ne', hMp1]; ring
    linarith
  · have h := uSBound_mul_le_sdpPerfEstimate hR hL 0 hα_nn
    have h1 := one_le_uSBound N (0 / L)
    nlinarith [div_pos (mul_pos hR hL) (Real.sqrt_pos.mpr (by positivity : 0 < (N + 1 : ℝ)))]

/-- **Noiseless Optimal Suboptimality Guarantee on `admissibleClass (alphaNoiseless R L N)`**:
every schedule `s ∈ admissibleClass (alphaNoiseless R L N)` achieves
`f(x_{N+1}) - minVal f ≤ R * L / √(N + 1)` on any uncorrupted trajectory (`e = 0`). -/
theorem suboptimality_alphaNoiseless_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    {s : StepSchedule N} (hs : s ∈ admissibleClass (alphaNoiseless R L N)) {x₀ : E} {f : E → ℝ}
    (hf : f ∈ problemClass R L x₀) {x g : Fin (N + 2) → E}
    (htraj : IsAdversarialSubgradTraj f s x₀ x g 0) :
    f (x (Fin.last (N + 1))) - minVal f ≤ R * L / Real.sqrt (N + 1) := by
  rw [← sdpPerfEstimate_alphaNoiseless_zero hR hL]
  exact suboptimality_le_sdpPerfEstimate hR hL hs hf htraj (by simp)

/-- **Zamani–Glineur Last-Iterate Suboptimality Guarantee**: along any uncorrupted trajectory
generated by `zamaniSchedule R L N` with `0 < R` and `0 < L`,
`f(x_{N+1}) - minVal f ≤ R * L / √(N + 1)`. -/
theorem suboptimality_zamaniSchedule_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} {R L : ℝ} (hR : 0 < R) (hL : 0 < L) {x₀ : E} {f : E → ℝ}
    (hf : f ∈ problemClass R L x₀) {x g : Fin (N + 2) → E}
    (htraj : IsAdversarialSubgradTraj f (zamaniSchedule R L N) x₀ x g 0) :
    f (x (Fin.last (N + 1))) - minVal f ≤ R * L / Real.sqrt (N + 1) :=
  suboptimality_alphaNoiseless_le hR hL (zamaniSchedule_mem_admissibleClass hR.le hL) hf htraj

/-- At `σ = 0`, the normalized SDP factor equals `1`. -/
@[simp, grind =]
theorem uSBound_zero_eq_one (N : ℕ) : uSBound N 0 = 1 := by
  refine le_antisymm ?_ (one_le_uSBound N 0)
  have h1 := uSBound_mul_le_sdpPerfEstimate zero_lt_one zero_lt_one 0
    (α := alphaNoiseless 1 1 N) (fun k ↦ by
      rw [alphaNoiseless_apply]
      exact div_nonneg (mul_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast k.isLt.le)))
        (by positivity))
  rw [sdpPerfEstimate_alphaNoiseless_zero zero_lt_one zero_lt_one, zero_div, one_mul] at h1
  have hsM : 0 < Real.sqrt (N + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 hsM.le
  have hlhs : Real.sqrt (N + 1) * (1 / Real.sqrt (N + 1) * uSBound N 0) = uSBound N 0 := by
    field_simp [hsM.ne']
  have hrhs : Real.sqrt (N + 1) * (1 / Real.sqrt (N + 1)) = 1 := by field_simp [hsM.ne']
  linarith

/-- **Existence of an Optimal SDP Conic Profile**: for `0 < R`, `0 < L`, and `0 ≤ γ`, there exists
a nonnegative conic combination `αStar : Fin N → ℝ` attaining
`sdpPerfEstimate R L γ αStar = (R * L / √(N + 1)) * uSBound N (γ / L)`. -/
theorem exists_opt_conicComb_uSBound {N : ℕ} {R L γ : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hγ : 0 ≤ γ) :
    ∃ αStar : Fin N → ℝ, (∀ k : Fin N, 0 ≤ αStar k) ∧
      sdpPerfEstimate R L γ αStar = (R * L / Real.sqrt (N + 1)) * uSBound N (γ / L) := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · refine ⟨alphaNoiseless R L N, fun k ↦ ?_, ?_⟩
    · rw [alphaNoiseless_apply]
      exact div_nonneg (mul_nonneg hR.le (sub_nonneg.mpr (by exact_mod_cast k.isLt.le)))
        (by positivity)
    · rw [sdpPerfEstimate_alphaNoiseless_zero hR hL, zero_div, uSBound_zero_eq_one, mul_one]
  · set σ : ℝ := γ / L
    have hσ : 0 < σ := div_pos hγ_pos hL
    let obj : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) → ℝ :=
      fun q ↦ q.2.1 * σ ^ 2 + q.2.2.1 + ∑ k : Fin (N + 1), q.2.2.2 k
    let objP : ℝ × ℝ × (Fin (N + 1) → ℝ) → ℝ :=
      fun p ↦ p.1 * σ ^ 2 + p.2.1 + ∑ k : Fin (N + 1), p.2.2 k
    let S : Set ((Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ)) :=
      {q | (∀ j : Fin N, 0 ≤ q.1 j) ∧ q.2 ∈ sdpFeasibleSet N q.1}
    obtain ⟨q₀, hq₀⟩ := jointSdpSet_nonempty N
    set M₀ : ℝ := obj q₀
    let K : Set ((Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ)) := {q ∈ S | obj q ≤ M₀}
    have hcont_obj : Continuous obj := by dsimp [obj]; fun_prop
    have hcont_lam : Continuous (fun q : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) ↦
        upperLambdaMatrix q.2.2.1 q.2.2.2 q.2.1 q.1) := by
      refine continuous_matrix fun p p' ↦ ?_
      rcases p with (⟨⟨⟩⟩ | i) | j₁ <;> rcases p' with (⟨⟨⟩⟩ | k) | j₂
      · exact continuous_snd.snd.fst
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
      · by_cases hik : i = k
        · subst hik
          simp only [upperLambdaMatrix_inl_inl, upperBlockA_inr_inr_same]
          fun_prop
        · simp only [upperLambdaMatrix_inl_inl, upperBlockA_inr_inr_of_ne _ _ _ hik]
          exact ((continuous_apply _).comp continuous_fst).div_const _
      · simp only [upperLambdaMatrix_inl_inr, upperBlockB_inr]
        split_ifs
        · exact ((continuous_apply _).comp continuous_fst).div_const _
        · exact continuous_const
      · exact continuous_const
      · simp only [upperLambdaMatrix_inr_inl, upperBlockB_inr]
        split_ifs
        · exact ((continuous_apply _).comp continuous_fst).div_const _
        · exact continuous_const
      · simp only [upperLambdaMatrix_inr_inr]
        split_ifs
        · exact continuous_snd.fst
        · exact continuous_const
    have hclosed_S : IsClosed S := by
      have h1 : IsClosed {q : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) | ∀ j, 0 ≤ q.1 j} := by
        have : {q : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) | ∀ j, 0 ≤ q.1 j} =
            ⋂ j : Fin N, {q | 0 ≤ q.1 j} := by ext q; simp
        rw [this]
        exact isClosed_iInter fun j ↦
          isClosed_le continuous_const ((continuous_apply j).comp continuous_fst)
      have h2 : IsClosed {q : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) | 0 ≤ q.2.1} :=
        isClosed_le continuous_const continuous_snd.fst
      have h3 : IsClosed {q : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) | 0 ≤ q.2.2.1} :=
        isClosed_le continuous_const continuous_snd.snd.fst
      have h4 : IsClosed {q : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) | ∀ k, 0 ≤ q.2.2.2 k} := by
        have : {q : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) | ∀ k, 0 ≤ q.2.2.2 k} =
            ⋂ k : Fin (N + 1), {q | 0 ≤ q.2.2.2 k} := by ext q; simp
        rw [this]
        exact isClosed_iInter fun k ↦
          isClosed_le continuous_const ((continuous_apply k).comp continuous_snd.snd.snd)
      have h5 : IsClosed {q : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) |
          (upperLambdaMatrix q.2.2.1 q.2.2.2 q.2.1 q.1).PosSemidef} := by
        have hset : {q : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) |
            (upperLambdaMatrix q.2.2.1 q.2.2.2 q.2.1 q.1).PosSemidef} =
            ⋂ w : UpperIdx N → ℝ,
              {q | 0 ≤ star w ⬝ᵥ (upperLambdaMatrix q.2.2.1 q.2.2.2 q.2.1 q.1 *ᵥ w)} := by
          ext q
          simp only [Set.mem_ofPred_eq, mem_iInter, Matrix.posSemidef_iff_dotProduct_mulVec,
            isHermitian_upperLambdaMatrix, true_and]
        rw [hset]
        refine isClosed_iInter fun w ↦ isClosed_le continuous_const ?_
        fun_prop
      have heq : S = {q | ∀ j, 0 ≤ q.1 j} ∩ ({q | 0 ≤ q.2.1} ∩ ({q | 0 ≤ q.2.2.1} ∩
          ({q | ∀ k, 0 ≤ q.2.2.2 k} ∩
            {q | (upperLambdaMatrix q.2.2.1 q.2.2.2 q.2.1 q.1).PosSemidef}))) := by
        ext q; simp [S, mem_sdpFeasibleSet_iff]
      rw [heq]
      exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
    have hclosed_K : IsClosed K := hclosed_S.inter (isClosed_le hcont_obj continuous_const)
    let box : Set ((Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ)) :=
      (Set.pi Set.univ fun _ : Fin N ↦ Set.Icc 0 (2 * (N : ℝ) * M₀)) ×ˢ
        (Set.Icc 0 (M₀ / σ ^ 2) ×ˢ
          (Set.Icc 0 M₀ ×ˢ (Set.pi Set.univ fun _ : Fin (N + 1) ↦ Set.Icc 0 M₀)))
    have hcomp_box : IsCompact box :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)))
    have hsub_box : K ⊆ box := by
      intro q ⟨⟨hβ, hτ, hνStar, hν, hpsd⟩, hle⟩
      have hsum_ν : ∑ k : Fin (N + 1), q.2.2.2 k ≤ M₀ := by
        dsimp [obj] at hle; linarith [mul_nonneg hτ (sq_nonneg σ)]
      have hν_le : ∀ k : Fin (N + 1), q.2.2.2 k ≤ M₀ := fun k ↦
        (Finset.single_le_sum (fun i _ ↦ hν i) (Finset.mem_univ k)).trans hsum_ν
      refine ⟨fun j _ ↦ ⟨hβ j, ?_⟩, ⟨hτ, ?_⟩, ⟨hνStar, ?_⟩, fun k _ ↦ ⟨hν k, hν_le k⟩⟩
      · let w : UpperIdx N → ℝ := fun idx ↦
          match idx with
          | Sum.inl (Sum.inl ()) => 0
          | Sum.inl (Sum.inr k) =>
            if k = j.castSucc then 1 else if k = j.succ then -1 else 0
          | Sum.inr _ => 0
        have hw := hpsd.dotProduct_mulVec_nonneg w
        rw [dotProduct_upperLambdaMatrix_mulVec] at hw
        have hw_star : q.2.2.1 * w (Sum.inl (Sum.inl ())) ^ 2 = 0 := by simp [w]
        have hw_lin : (∑ k : Fin (N + 1),
            (1 / (N + 1 : ℝ)) * (w (Sum.inl (Sum.inr k)) * w (Sum.inl (Sum.inl ())))) = 0 := by
          simp [w]
        have hne_cs : j.castSucc ≠ j.succ := Fin.ne_of_lt j.castSucc_lt_succ
        have hw_diag : (∑ k : Fin (N + 1), q.2.2.2 k * w (Sum.inl (Sum.inr k)) ^ 2) =
            q.2.2.2 j.castSucc + q.2.2.2 j.succ := by
          have h1 : ∀ k : Fin (N + 1), q.2.2.2 k * w (Sum.inl (Sum.inr k)) ^ 2 =
              (if k = j.castSucc then q.2.2.2 k else 0) +
              (if k = j.succ then q.2.2.2 k else 0) := fun k ↦ by
            dsimp [w]
            by_cases h1 : k = j.castSucc
            · subst h1; simp [hne_cs]
            · by_cases h2 : k = j.succ
              · subst h2; simp [Ne.symm hne_cs]
              · simp [h1, h2]
          simp_rw [h1, Finset.sum_add_distrib]; simp
        have hw_off : (∑ k : Fin (N + 1),
            ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val),
              (q.1 i / (N - i.val : ℝ)) *
                (w (Sum.inl (Sum.inr k)) *
                  (w (Sum.inl (Sum.inr i.castSucc)) + w (Sum.inr i)))) =
            -(q.1 j / (N - j.val : ℝ)) := by
          have hk_val : ∀ k : Fin (N + 1),
              (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val),
                (q.1 i / (N - i.val : ℝ)) *
                  (w (Sum.inl (Sum.inr k)) *
                    (w (Sum.inl (Sum.inr i.castSucc)) + w (Sum.inr i)))) =
              if k = j.succ then -(q.1 j / (N - j.val : ℝ)) else 0 := fun k ↦ by
            by_cases hk1 : k = j.castSucc
            · subst hk1
              simp only [hne_cs, ↓reduceIte]
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              have hij : i.val < j.val := (Finset.mem_filter.mp hi).2
              have hne1 : i.castSucc ≠ j.castSucc := Fin.ne_of_val_ne hij.ne
              have hne2 : i.castSucc ≠ j.succ := Fin.ne_of_val_ne (by simp; omega)
              dsimp [w]; simp [hne1, hne2]
            · by_cases hk2 : k = j.succ
              · subst hk2
                simp only [↓reduceIte]
                have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < j.succ.val),
                    (q.1 i / (N - i.val : ℝ)) *
                      (w (Sum.inl (Sum.inr j.succ)) *
                        (w (Sum.inl (Sum.inr i.castSucc)) + w (Sum.inr i))) =
                    if i = j then -(q.1 j / (N - j.val : ℝ)) else 0 := fun i hi ↦ by
                  have hij : i.val < j.val + 1 := (Finset.mem_filter.mp hi).2
                  have hne_is : i.castSucc ≠ j.succ := Fin.ne_of_val_ne (by simp; omega)
                  dsimp [w]
                  simp only [Ne.symm hne_cs, ↓reduceIte, add_zero, Fin.castSucc_inj, hne_is]
                  split_ifs with hij_eq
                  · subst hij_eq; ring
                  · ring
                rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
                simp
              · simp only [hk2, ↓reduceIte]
                refine Finset.sum_eq_zero fun i _ ↦ ?_
                dsimp [w]; simp [hk1, hk2]
          simp_rw [hk_val]; simp
        have hw_e : q.2.1 * ∑ i : Fin N, w (Sum.inr i) ^ 2 = 0 := by simp [w]
        rw [hw_star, hw_lin, hw_diag, hw_off, hw_e] at hw
        have hd : 0 < (N - j.val : ℝ) := by
          linarith [show (j.val : ℝ) < (N : ℝ) by exact_mod_cast j.isLt]
        have hβ_le : q.1 j ≤ (N - j.val : ℝ) * (q.2.2.2 j.castSucc + q.2.2.2 j.succ) := by
          rw [← div_le_iff₀' hd]; linarith
        have hsum2 : q.2.2.2 j.castSucc + q.2.2.2 j.succ ≤ 2 * M₀ := by
          linarith [hν_le j.castSucc, hν_le j.succ]
        calc q.1 j ≤ (N - j.val : ℝ) * (q.2.2.2 j.castSucc + q.2.2.2 j.succ) := hβ_le
          _ ≤ (N : ℝ) * (2 * M₀) := by
              refine mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) j.val]) hsum2 ?_
                (Nat.cast_nonneg N)
              linarith [hν j.castSucc, hν j.succ]
          _ = 2 * (N : ℝ) * M₀ := by ring
      · rw [le_div_iff₀ (sq_pos_of_pos hσ)]
        dsimp [obj] at hle
        linarith [hνStar, Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hν k]
      · dsimp [obj] at hle
        linarith [mul_nonneg hτ (sq_nonneg σ),
          Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hν k]
    have hcomp_K : IsCompact K := IsCompact.of_isClosed_subset hcomp_box hclosed_K hsub_box
    obtain ⟨qStar, hqStar_K, hqStar_min⟩ :=
      hcomp_K.exists_isMinOn ⟨q₀, hq₀, le_rfl⟩ hcont_obj.continuousOn
    have hqStar_S : qStar ∈ S := hqStar_K.1
    have hqStar_le_all : ∀ q ∈ S, obj qStar ≤ obj q := fun q hq ↦ by
      by_cases hle : obj q ≤ M₀
      · exact hqStar_min ⟨hq, hle⟩
      · exact (hqStar_min ⟨hq₀, le_rfl⟩).trans (le_of_lt (not_le.mp hle))
    have hsInf_eq : sInf (obj '' S) = obj qStar := by
      refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨qStar, hqStar_S, rfl⟩)
        (le_csInf ⟨obj qStar, qStar, hqStar_S, rfl⟩ ?_)
      · rintro _ ⟨q, ⟨_, hτ, hνStar, hν, _⟩, rfl⟩
        exact add_nonneg (add_nonneg (mul_nonneg hτ (sq_nonneg σ)) hνStar)
          (Finset.sum_nonneg fun k _ ↦ hν k)
      · rintro _ ⟨q, hq, rfl⟩; exact hqStar_le_all q hq
    let αStar : Fin N → ℝ := fun k ↦ qStar.1 k * R / L
    have hα_nn : ∀ k : Fin N, 0 ≤ αStar k :=
      fun k ↦ div_nonneg (mul_nonneg (hqStar_S.1 k) hR.le) hL.le
    refine ⟨αStar, hα_nn, le_antisymm ?_ (uSBound_mul_le_sdpPerfEstimate hR hL γ hα_nn)⟩
    have hβ_eq : (fun k ↦ αStar k * L / R) = qStar.1 := by
      ext k; dsimp [αStar]; field_simp [hR.ne', hL.ne']
    rw [sdpPerfEstimate_def, uSBound_def, hβ_eq]
    change R * L * sInf (objP '' sdpFeasibleSet N qStar.1) ≤
      (R * L / Real.sqrt (N + 1)) * (Real.sqrt (N + 1) * sInf (obj '' S))
    have hsM : (Real.sqrt (N + 1) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hrhs : (R * L / Real.sqrt (N + 1)) * (Real.sqrt (N + 1) * sInf (obj '' S)) =
        R * L * obj qStar := by
      rw [hsInf_eq, ← mul_assoc, div_mul_cancel₀ _ hsM]
    rw [hrhs]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hR hL).le
    exact csInf_le (bddBelow_sdpObj_image N qStar.1 σ) ⟨qStar.2, hqStar_S.2, rfl⟩

/-- **Optimal SDP Suboptimality Guarantee (`u_N^𝕊(γ / L)`)**: for `0 < R`, `0 < L`, and `0 ≤ γ`,
there exists a nonnegative conic combination `αStar : Fin N → ℝ` (with `admissibleClass αStar`
nonempty) such that every schedule `s ∈ admissibleClass αStar` guarantees
`f(x_{N+1}) - minVal f ≤ (R * L / √(N + 1)) * uSBound N (γ / L)` along all adversarial trajectories
within budget `γ`. -/
theorem suboptimality_le_uSBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} {R L γ : ℝ} (hR : 0 < R) (hL : 0 < L) (hγ : 0 ≤ γ) :
    ∃ αStar : Fin N → ℝ, (∀ k : Fin N, 0 ≤ αStar k) ∧ (admissibleClass αStar).Nonempty ∧
      ∀ {s : StepSchedule N}, s ∈ admissibleClass αStar →
        ∀ {x₀ : E} {f : E → ℝ}, f ∈ problemClass R L x₀ →
          ∀ {x g : Fin (N + 2) → E} {e : Fin N → E},
            IsAdversarialSubgradTraj f s x₀ x g e →
            (∑ j : Fin N, ‖e j‖ ^ 2 ≤ γ ^ 2) →
            f (x (Fin.last (N + 1))) - minVal f ≤
              (R * L / Real.sqrt (N + 1)) * uSBound N (γ / L) := by
  obtain ⟨αStar, hα_nn, hopt⟩ := exists_opt_conicComb_uSBound hR hL hγ
  refine ⟨αStar, hα_nn, nonempty_admissibleClass_iff.mpr hα_nn, ?_⟩
  intro s hs x₀ f hf x g e htraj hbudget
  rw [← hopt]
  exact suboptimality_le_sdpPerfEstimate hR hL hs hf htraj hbudget

/-- Full-corruption evaluation `uSBound N (√N) = √(N + 1)`, matching the trivial initial
suboptimality bound `R * L` when `γ = L √N`. -/
@[simp, grind =]
theorem uSBound_sqrt_nat_eq (N : ℕ) : uSBound N (Real.sqrt N) = Real.sqrt (N + 1) := by
  rw [uSBound_def]
  set M : ℝ := (N + 1 : ℝ)
  have hM : 0 < M := by positivity
  suffices hsInf : sInf ((fun q : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) ↦
      q.2.1 * Real.sqrt N ^ 2 + q.2.2.1 + ∑ k : Fin (N + 1), q.2.2.2 k) ''
        {q | (∀ j : Fin N, 0 ≤ q.1 j) ∧ q.2 ∈ sdpFeasibleSet N q.1}) = 1 by
    rw [hsInf, mul_one]
  refine le_antisymm ?_ ?_
  · let q₀ : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) :=
      (0, 0, 1 / 2, fun _ ↦ 1 / (2 * M))
    have hfeas : (∀ j : Fin N, 0 ≤ q₀.1 j) ∧ q₀.2 ∈ sdpFeasibleSet N q₀.1 := by
      refine ⟨fun _ ↦ le_rfl, le_rfl, by norm_num, fun _ ↦ by positivity, ?_⟩
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_upperLambdaMatrix _ _ _ _, fun w ↦ ?_⟩
      rw [dotProduct_upperLambdaMatrix_mulVec]
      dsimp [q₀]
      simp only [zero_div, zero_mul, Finset.sum_const_zero, add_zero]
      have hcard : (Fintype.card (Fin (N + 1)) : ℝ) = M := by simp [M]
      have hsos :
          (1 / 2 : ℝ) * w (Sum.inl (Sum.inl ())) ^ 2 -
            (∑ k : Fin (N + 1),
              (1 / M) * (w (Sum.inl (Sum.inr k)) * w (Sum.inl (Sum.inl ())))) +
            (∑ k : Fin (N + 1), (1 / (2 * M)) * w (Sum.inl (Sum.inr k)) ^ 2) =
          ∑ k : Fin (N + 1),
            (1 / (2 * M)) * (w (Sum.inl (Sum.inl ())) - w (Sum.inl (Sum.inr k))) ^ 2 := by
        have h1 : ∀ k : Fin (N + 1),
            (1 / (2 * M)) * (w (Sum.inl (Sum.inl ())) - w (Sum.inl (Sum.inr k))) ^ 2 =
            (1 / (2 * M)) * w (Sum.inl (Sum.inl ())) ^ 2 -
              (1 / M) * (w (Sum.inl (Sum.inr k)) * w (Sum.inl (Sum.inl ()))) +
              (1 / (2 * M)) * w (Sum.inl (Sum.inr k)) ^ 2 := fun k ↦ by
          field_simp [hM.ne']; ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, hcard]
        have h2 : M * (1 / (2 * M) * w (Sum.inl (Sum.inl ())) ^ 2) =
            1 / 2 * w (Sum.inl (Sum.inl ())) ^ 2 := by field_simp [hM.ne']
        rw [h2]
      change 0 ≤ (1 / 2 : ℝ) * w (Sum.inl (Sum.inl ())) ^ 2 -
        (∑ k : Fin (N + 1), (1 / M) * (w (Sum.inl (Sum.inr k)) * w (Sum.inl (Sum.inl ())))) +
        (∑ k : Fin (N + 1), (1 / (2 * M)) * w (Sum.inl (Sum.inr k)) ^ 2)
      rw [hsos]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
    have hbdd : BddBelow ((fun q : (Fin N → ℝ) × ℝ × ℝ × (Fin (N + 1) → ℝ) ↦
        q.2.1 * Real.sqrt N ^ 2 + q.2.2.1 + ∑ k : Fin (N + 1), q.2.2.2 k) ''
          {q | (∀ j : Fin N, 0 ≤ q.1 j) ∧ q.2 ∈ sdpFeasibleSet N q.1}) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨_, hq2⟩ := hq
      obtain ⟨hτ, hνStar, hν, _⟩ := mem_sdpFeasibleSet_iff.mp hq2
      exact add_nonneg (add_nonneg (mul_nonneg hτ (sq_nonneg _)) hνStar)
        (Finset.sum_nonneg fun k _ ↦ hν k)
    have hle := csInf_le hbdd ⟨q₀, hfeas, rfl⟩
    have hcard : (Fintype.card (Fin (N + 1)) : ℝ) = M := by simp [M]
    have hval : q₀.2.1 * Real.sqrt N ^ 2 + q₀.2.2.1 + ∑ k : Fin (N + 1), q₀.2.2.2 k = 1 := by
      dsimp [q₀]
      simp only [zero_mul, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      field_simp [hM.ne']; ring
    linarith
  · refine le_csInf ((jointSdpSet_nonempty N).image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨_, hq2⟩ := hq
    obtain ⟨hτ, hνStar, hν, hpsd⟩ := mem_sdpFeasibleSet_iff.mp hq2
    let w : UpperIdx N → ℝ := fun idx ↦
      match idx with
      | Sum.inl (Sum.inl ()) => 1
      | Sum.inl (Sum.inr _) => 1
      | Sum.inr _ => -1
    have hw := hpsd.dotProduct_mulVec_nonneg w
    rw [dotProduct_upperLambdaMatrix_mulVec] at hw
    dsimp [w] at hw
    simp only [one_pow, mul_one, add_neg_cancel, mul_zero, Finset.sum_const_zero, add_zero,
      even_two, Even.neg_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fin] at hw
    have hw' : 0 ≤ q.2.2.1 - (N + 1 : ℝ) * (1 / (N + 1 : ℝ)) +
        (∑ k : Fin (N + 1), q.2.2.2 k) + q.2.1 * (N : ℝ) := by
      simpa [M] using hw
    rw [mul_one_div_cancel hM.ne'] at hw'
    change 1 ≤ q.2.1 * Real.sqrt N ^ 2 + q.2.2.1 + ∑ k : Fin (N + 1), q.2.2.2 k
    rw [Real.sq_sqrt (Nat.cast_nonneg N)]
    linarith

end Papers.arxiv_2510_03072
