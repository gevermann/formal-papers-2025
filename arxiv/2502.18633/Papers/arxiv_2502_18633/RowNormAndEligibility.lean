module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Wang, Lei-Hong Zhang, Ren-Cang Li, "An
   NEPv Approach for Feature Selection via Orthogonal OCCA with the (2,1)-norm Regularization",
   arXiv:2502.18633v1, https://arxiv.org/abs/2502.18633v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18633.Defs
public import PaperLib.Analysis.Matrix.StiefelTraceOptimization

/-!
# Row Norm Lower Bounds and NEPv–KKT Eligibility Conditions

Row-norm estimates on the Stiefel manifold, existence of descending row-norm rearrangements,
symmetry of the unperturbed and perturbed NEPv operators, the fundamental NEPv–gradient matrix
identities, and the KKT/NEPv eligibility characterizations for Wang, Zhang, and Li, *An NEPv
Approach for Feature Selection via Orthogonal OCCA with the `(2,1)`-norm Regularization*
(`arXiv:2502.18633`).

## Main declarations

- **Row norm bounds and lower bound on descending row norms**:
  `rowL2Norm_le_one`, `sum_rowL2Norm_sq_eq`, `exists_antitone_rowL2Norm_equiv`,
  `rowL2Norm_descending_lower_bound`.
- **Symmetry of NEPv matrix-valued operators**:
  `nepvMatrixUnperturbed_isSymm`, `nepvMatrixPerturbed_isSymm`.
- **Fundamental NEPv–gradient matrix identities**:
  `nepvMatrixUnperturbed_mul_sub_gradUnperturbed`,
  `nepvMatrixPerturbed_mul_sub_gradPerturbed`.
- **KKT and NEPv eligibility equivalences and zero-scaling counterexample**:
  `isKKTPoint_of_isNEPvSolution_of_isSymm`, `isKKTPoint_iff_isNEPvSolution_and_isSymm`,
  `isKKTPointEps_of_isNEPvSolutionEps_of_isSymm`,
  `isKKTPointEps_iff_isNEPvSolutionEps_and_isSymm`,
  `eligibility_zero_scaling_counterexample`.

## Source correspondence

- `OLSRL21V2.tex` (`arXiv:2502.18633`), Section 3:
  Theorem 3.1 (`thm:not-small`), Equations `(3.6)` (`eq:H(p)-scrH(P)`) and `(3.12)`
  (`eq:H(p)-scrH(P)-eps`), and Theorems 3.2 (`thm:H(P)-eligibility`) and 3.4
  (`thm:H(P)-eligibility-eps`).

## Formalization notes

- Theorems 3.2 (`thm:H(P)-eligibility`) and 3.4 (`thm:H(P)-eligibility-eps`) require the
  nonvanishing scaling ratio hypothesis `h(P) = tr(Pᵀ D) / tr(Pᵀ A P) ≠ 0` (in addition to
  symmetry of `A`). When `h(P) = 0`, every KKT point is automatically an NEPv solution with
  `Ω = Λ` even when `Dᵀ P` is not symmetric, as demonstrated by
  `eligibility_zero_scaling_counterexample` (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2502_18633

open Matrix

/-! ### 1. Row Norm Bounds on the Stiefel Manifold -/

private lemma transpose_mul_eq_one_of_mem_stiefel {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) : Pᵀ * P = 1 :=
  isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hP)

private lemma row_sq_sum_le_one_of_mem_stiefel {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) (i : Fin n) :
    ∑ j : Fin k, P i j ^ 2 ≤ 1 := by
  have hPP : Pᵀ * P = 1 := transpose_mul_eq_one_of_mem_stiefel hP
  let G : Matrix (Fin n) (Fin n) ℝ := P * Pᵀ
  have hG_idem : G * G = G := by
    calc G * G = P * (Pᵀ * P) * Pᵀ := by simp only [G, Matrix.mul_assoc]
      _ = P * (1 : Matrix (Fin k) (Fin k) ℝ) * Pᵀ := by rw [hPP]
      _ = G := by rw [Matrix.mul_one]
  have hG_diag : G i i = ∑ j : Fin k, P i j ^ 2 := by
    simp [G, Matrix.mul_apply, sq]
  have hG_sq_diag : (G * G) i i = ∑ m : Fin n, G i m ^ 2 := by
    simp [G, Matrix.mul_apply, transpose_apply, sq, mul_comm]
  have hsplit : ∑ m : Fin n, G i m ^ 2 =
      G i i ^ 2 + ∑ m ∈ Finset.univ.erase i, G i m ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun m ↦ G i m ^ 2) (Finset.mem_univ i)).symm
  have hrest_nonneg : 0 ≤ ∑ m ∈ Finset.univ.erase i, G i m ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hidem_ii : (G * G) i i = G i i := congrFun (congrFun hG_idem i) i
  rw [← hG_diag]
  nlinarith

/-- Every row of a Stiefel matrix `P ∈ 𝕆^{n × k}` has Euclidean `2`-norm at most `1`. -/
theorem rowL2Norm_le_one {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) (i : Fin n) :
    P.rowL2Norm i ≤ 1 := by
  rw [Matrix.rowL2Norm_def, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (row_sq_sum_le_one_of_mem_stiefel hP i)

/-- For any Stiefel matrix `P ∈ 𝕆^{n × k}`, the squared row norms sum to `k`. -/
theorem sum_rowL2Norm_sq_eq {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    ∑ i : Fin n, P.rowL2Norm i ^ 2 = (k : ℝ) := by
  have hPP : Pᵀ * P = 1 := transpose_mul_eq_one_of_mem_stiefel hP
  calc ∑ i : Fin n, P.rowL2Norm i ^ 2
      = ∑ i : Fin n, ∑ j : Fin k, P i j ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ Matrix.rowL2Norm_sq P i
    _ = ∑ j : Fin k, ∑ i : Fin n, P i j ^ 2 := Finset.sum_comm
    _ = ∑ j : Fin k, (Pᵀ * P) j j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Matrix.mul_apply, sq]
    _ = (k : ℝ) := by simp [hPP]

private lemma exists_antitone_fin_equiv :
    ∀ (n : ℕ) (f : Fin n → ℝ), ∃ σ : Fin n ≃ Fin n, Antitone (fun i : Fin n ↦ f (σ i))
  | 0, _ => ⟨Equiv.refl (Fin 0), fun i ↦ i.elim0⟩
  | m + 1, f => by
      obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
      let τ₀ : Option (Fin m) ≃ Fin (m + 1) :=
        (finSuccEquiv' (0 : Fin (m + 1))).symm.trans (Equiv.swap (0 : Fin (m + 1)) i_max)
      obtain ⟨σ_sub, hσ_sub⟩ := exists_antitone_fin_equiv m (fun j ↦ f (τ₀ (some j)))
      let σ : Fin (m + 1) ≃ Fin (m + 1) :=
        (finSuccEquiv' (0 : Fin (m + 1))).trans ((Equiv.optionCongr σ_sub).trans τ₀)
      refine ⟨σ, fun a b hab ↦ ?_⟩
      cases a using Fin.cases with
      | zero =>
          cases b using Fin.cases with
          | zero => exact le_rfl
          | succ b' =>
              have h0 : σ 0 = i_max := by simp [σ, τ₀]
              dsimp only
              rw [h0]
              exact hmax _ (Finset.mem_univ _)
      | succ a' =>
          cases b using Fin.cases with
          | zero =>
              exfalso
              exact Nat.not_lt_of_ge hab (Fin.succ_pos a')
          | succ b' =>
              have hab' : a' ≤ b' := Fin.succ_le_succ_iff.mp hab
              have ha_eq : σ a'.succ = τ₀ (some (σ_sub a')) := by simp [σ]
              have hb_eq : σ b'.succ = τ₀ (some (σ_sub b')) := by simp [σ]
              dsimp only
              rw [ha_eq, hb_eq]
              exact hσ_sub hab'

/-- Every matrix `P : Matrix (Fin n) (Fin k) ℝ` admits a permutation `σ : Fin n ≃ Fin n`
arranging its Euclidean row norms `‖P_{(σ(i),:)}‖_2` in nonincreasing order (`thm:not-small`). -/
theorem exists_antitone_rowL2Norm_equiv {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) :
    ∃ σ : Fin n ≃ Fin n, Antitone (fun i : Fin n ↦ P.rowL2Norm (σ i)) :=
  exists_antitone_fin_equiv n (fun i ↦ P.rowL2Norm i)

/-- **Row norm lower bound on the Stiefel manifold** (Theorem 3.1, `thm:not-small`): if
`P ∈ 𝕆^{n × k}` with `k ≤ n` and `σ : Fin n ≃ Fin n` sorts the row norms `‖P_{(i,:)}‖_2` in
nonincreasing order, then for every `0 ≤ j < k`,
`1 / √(n - k + 1) ≤ √((k - j) / (n - j)) ≤ ‖P_{(σ(j),:)}‖_2`. -/
theorem rowL2Norm_descending_lower_bound {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) (hkn : k ≤ n)
    {σ : Fin n ≃ Fin n} (hσ : Antitone (fun i : Fin n ↦ P.rowL2Norm (σ i))) (j : Fin k) :
    1 / Real.sqrt (((n - k + 1 : ℕ) : ℝ)) ≤
        Real.sqrt (((k - (j : ℕ) : ℕ) : ℝ) / ((n - (j : ℕ) : ℕ) : ℝ)) ∧
      Real.sqrt (((k - (j : ℕ) : ℕ) : ℝ) / ((n - (j : ℕ) : ℕ) : ℝ)) ≤
        P.rowL2Norm (σ ⟨j, Nat.lt_of_lt_of_le j.2 hkn⟩) := by
  have hj_lt_n : (j : ℕ) < n := Nat.lt_of_lt_of_le j.2 hkn
  let j₀ : Fin n := ⟨j, hj_lt_n⟩
  let r : Fin n → ℝ := fun i ↦ P.rowL2Norm (σ i)
  have hr_nonneg (i : Fin n) : 0 ≤ r i := P.rowL2Norm_nonneg (σ i)
  have hr_le_one (i : Fin n) : r i ≤ 1 := rowL2Norm_le_one hP (σ i)
  have hr_sq_le_one (i : Fin n) : r i ^ 2 ≤ 1 := by
    have h0 := hr_nonneg i
    have h1 := hr_le_one i
    nlinarith
  have hsum_k : ∑ i : Fin n, r i ^ 2 = (k : ℝ) := by
    have hperm : ∑ i : Fin n, r i ^ 2 = ∑ i : Fin n, P.rowL2Norm i ^ 2 :=
      Equiv.sum_comp σ (fun i ↦ P.rowL2Norm i ^ 2)
    rw [hperm, sum_rowL2Norm_sq_eq hP]
  let S₁ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (j : ℕ))
  let S₂ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < (j : ℕ))
  have hS₁_card : S₁.card = (j : ℕ) := by
    have hbij : Finset.card (Finset.univ : Finset (Fin (j : ℕ))) = S₁.card := by
      refine Finset.card_bij (fun m _ ↦ (⟨m, by omega⟩ : Fin n))
        (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩)
        (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
        (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simpa using hbij.symm
  have hS₂_card : S₂.card = n - (j : ℕ) := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ (i : ℕ) < (j : ℕ))
    simp only [Finset.card_univ, Fintype.card_fin] at htot
    change S₁.card + S₂.card = n at htot
    omega
  have hS₁_le : ∑ i ∈ S₁, r i ^ 2 ≤ ((j : ℕ) : ℝ) := by
    calc ∑ i ∈ S₁, r i ^ 2
        ≤ ∑ _ ∈ S₁, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hr_sq_le_one i
      _ = ((j : ℕ) : ℝ) := by simp [hS₁_card]
  have hS₂_le : ∑ i ∈ S₂, r i ^ 2 ≤ ((n - (j : ℕ) : ℕ) : ℝ) * r j₀ ^ 2 := by
    calc ∑ i ∈ S₂, r i ^ 2
        ≤ ∑ _ ∈ S₂, r j₀ ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hnot : ¬ (i : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hi).2
          have hle_idx : j₀ ≤ i := Fin.mk_le_mk.mpr (by omega)
          have hle_r : r i ≤ r j₀ := hσ hle_idx
          have h0 := hr_nonneg i
          nlinarith
      _ = ((n - (j : ℕ) : ℕ) : ℝ) * r j₀ ^ 2 := by simp [hS₂_card]
  have hk_le : (k : ℝ) ≤ ((j : ℕ) : ℝ) + ((n - (j : ℕ) : ℕ) : ℝ) * r j₀ ^ 2 := by
    have hsplit : ∑ i : Fin n, r i ^ 2 = ∑ i ∈ S₁, r i ^ 2 + ∑ i ∈ S₂, r i ^ 2 :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < (j : ℕ))
        (fun i ↦ r i ^ 2)).symm
    linarith
  have hd_pos : (0 : ℝ) < ((n - (j : ℕ) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_kj : ((k - (j : ℕ) : ℕ) : ℝ) = (k : ℝ) - ((j : ℕ) : ℝ) :=
    Nat.cast_sub (le_of_lt j.2)
  have hquot_le_sq : ((k - (j : ℕ) : ℕ) : ℝ) / ((n - (j : ℕ) : ℕ) : ℝ) ≤ r j₀ ^ 2 := by
    rw [div_le_iff₀ hd_pos]
    linarith
  refine ⟨?_, ?_⟩
  · have hcross : ((n - (j : ℕ) : ℕ) : ℝ) ≤
        ((k - (j : ℕ) : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) := by
      have hsub_nj : ((n - (j : ℕ) : ℕ) : ℝ) = (n : ℝ) - ((j : ℕ) : ℝ) :=
        Nat.cast_sub (le_of_lt hj_lt_n)
      have hsub_nk : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hkn]
      have hj_add_one : ((j : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.2
      have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      rw [hsub_nj, hsub_kj, hsub_nk]
      nlinarith
    have hfrac_le : 1 / ((n - k + 1 : ℕ) : ℝ) ≤
        ((k - (j : ℕ) : ℕ) : ℝ) / ((n - (j : ℕ) : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hb_pos hd_pos, one_mul]
      exact hcross
    calc 1 / Real.sqrt (((n - k + 1 : ℕ) : ℝ))
        = Real.sqrt (1 / ((n - k + 1 : ℕ) : ℝ)) := by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      _ ≤ Real.sqrt (((k - (j : ℕ) : ℕ) : ℝ) / ((n - (j : ℕ) : ℕ) : ℝ)) :=
          Real.sqrt_le_sqrt hfrac_le
  · calc Real.sqrt (((k - (j : ℕ) : ℕ) : ℝ) / ((n - (j : ℕ) : ℕ) : ℝ))
        ≤ Real.sqrt (r j₀ ^ 2) := Real.sqrt_le_sqrt hquot_le_sq
      _ = r j₀ := Real.sqrt_sq (hr_nonneg j₀)

/-! ### 2. Symmetry of NEPv Matrix-Valued Operators -/

private lemma rankOneBasis_isSymm (n : ℕ) (i : Fin n) : (rankOneBasis n i).IsSymm := by
  rw [Matrix.IsSymm, rankOneBasis_def, transpose_mul, transpose_transpose]

private lemma weighted_rankOneBasis_sum_isSymm {n : ℕ} (w : Fin n → ℝ) :
    (∑ i : Fin n, w i • rankOneBasis n i).IsSymm := by
  rw [Matrix.IsSymm, transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [transpose_smul, (rankOneBasis_isSymm n i).eq]

private lemma nepv_template_isSymm {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (D : Matrix (Fin n) (Fin k) ℝ) (α h : ℝ) (P : Matrix (Fin n) (Fin k) ℝ)
    (w : Fin n → ℝ) :
    ((2 * h) • ((D * Pᵀ + P * Dᵀ) - h • A) - α • ∑ i : Fin n, w i • rankOneBasis n i).IsSymm := by
  rw [Matrix.IsSymm, transpose_sub, transpose_smul, transpose_sub, transpose_add,
    transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, transpose_smul,
    hA.eq, add_comm (P * Dᵀ) (D * Pᵀ), transpose_smul, (weighted_rankOneBasis_sum_isSymm w).eq]

/-- When `A` is symmetric, the unperturbed NEPv matrix `H(P)` (`eq:opt-OLSR+L21:H(P)`) is
symmetric for every `P ∈ ℝ^{n × k}`. -/
theorem nepvMatrixUnperturbed_isSymm {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (D : Matrix (Fin n) (Fin k) ℝ) (α : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    (nepvMatrixUnperturbed A D α P).IsSymm := by
  rw [nepvMatrixUnperturbed_def]
  exact nepv_template_isSymm hA D α (optimalScaling A D P) P _

/-- When `A` is symmetric, the perturbed NEPv matrix `H_{ε₀}(P)` (`eq:opt-OLSR+L21:H(P)-eps`) is
symmetric for every `P ∈ ℝ^{n × k}`. -/
theorem nepvMatrixPerturbed_isSymm {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    (nepvMatrixPerturbed A D α ε₀ P).IsSymm := by
  rw [nepvMatrixPerturbed_def]
  exact nepv_template_isSymm hA D α (optimalScaling A D P) P _

/-! ### 3. Fundamental NEPv–Gradient Matrix Identities -/

private lemma nepv_template_mul_sub_grad_template {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ) (α h : ℝ)
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (w : Fin n → ℝ) :
    ((2 * h) • ((D * Pᵀ + P * Dᵀ) - h • A) - α • ∑ i : Fin n, w i • rankOneBasis n i) * P -
      ((2 * h) • (D - h • (A * P)) - α • ∑ i : Fin n, w i • (rankOneBasis n i * P)) =
    P * ((2 * h) • (Dᵀ * P)) := by
  have hPP : Pᵀ * P = 1 := transpose_mul_eq_one_of_mem_stiefel hP
  have hsum_mul : (∑ i : Fin n, w i • rankOneBasis n i) * P =
      ∑ i : Fin n, w i • (rankOneBasis n i * P) := by
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul]
  have hlin_mul : ((D * Pᵀ + P * Dᵀ) - h • A) * P =
      (D - h • (A * P)) + P * (Dᵀ * P) := by
    calc ((D * Pᵀ + P * Dᵀ) - h • A) * P
        = D * (Pᵀ * P) + P * (Dᵀ * P) - h • (A * P) := by
          rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = D * (1 : Matrix (Fin k) (Fin k) ℝ) + P * (Dᵀ * P) - h • (A * P) := by rw [hPP]
      _ = (D - h • (A * P)) + P * (Dᵀ * P) := by
          rw [Matrix.mul_one]
          abel
  calc ((2 * h) • ((D * Pᵀ + P * Dᵀ) - h • A) - α • ∑ i : Fin n, w i • rankOneBasis n i) * P -
        ((2 * h) • (D - h • (A * P)) - α • ∑ i : Fin n, w i • (rankOneBasis n i * P))
      = (2 * h) • (((D * Pᵀ + P * Dᵀ) - h • A) * P) -
          α • ((∑ i : Fin n, w i • rankOneBasis n i) * P) -
          ((2 * h) • (D - h • (A * P)) - α • ∑ i : Fin n, w i • (rankOneBasis n i * P)) := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
    _ = ((2 * h) • (D - h • (A * P)) + (2 * h) • (P * (Dᵀ * P))) -
          α • ∑ i : Fin n, w i • (rankOneBasis n i * P) -
          ((2 * h) • (D - h • (A * P)) - α • ∑ i : Fin n, w i • (rankOneBasis n i * P)) := by
        rw [hlin_mul, smul_add, hsum_mul]
    _ = (2 * h) • (P * (Dᵀ * P)) := by abel
    _ = P * ((2 * h) • (Dᵀ * P)) := by rw [Matrix.mul_smul]

/-- **Fundamental unperturbed NEPv–gradient identity** (`eq:H(p)-scrH(P)`): for every
`P ∈ 𝕆^{n × k}`, `H(P) P - ℋ(P) = P (2 h(P) Dᵀ P)`. -/
theorem nepvMatrixUnperturbed_mul_sub_gradUnperturbed {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ) (α : ℝ)
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    nepvMatrixUnperturbed A D α P * P - gradUnperturbed A D α P =
      P * ((2 * optimalScaling A D P) • (Dᵀ * P)) := by
  rw [nepvMatrixUnperturbed_def, gradUnperturbed_def]
  exact nepv_template_mul_sub_grad_template A D α (optimalScaling A D P) hP _

/-- **Fundamental perturbed NEPv–gradient identity** (`eq:H(p)-scrH(P)-eps`): for every
`P ∈ 𝕆^{n × k}`, `H_{ε₀}(P) P - ℋ_{ε₀}(P) = P (2 h(P) Dᵀ P)`. -/
theorem nepvMatrixPerturbed_mul_sub_gradPerturbed {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ)
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    nepvMatrixPerturbed A D α ε₀ P * P - gradPerturbed A D α ε₀ P =
      P * ((2 * optimalScaling A D P) • (Dᵀ * P)) := by
  rw [nepvMatrixPerturbed_def, gradPerturbed_def]
  exact nepv_template_mul_sub_grad_template A D α (optimalScaling A D P) hP _

/-! ### 4. Theorems 3.2 & 3.4: NEPv–KKT Eligibility and Zero-Scaling Counterexample -/

/-- Backward implication of Theorem 3.2 (`thm:H(P)-eligibility`): every unperturbed NEPv solution
`P ∈ 𝕆^{n × k}` with symmetric `Dᵀ P` is an unperturbed KKT point, unconditionally on `h(P)`. -/
theorem isKKTPoint_of_isNEPvSolution_of_isSymm {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {D : Matrix (Fin n) (Fin k) ℝ} {α : ℝ}
    {P : Matrix (Fin n) (Fin k) ℝ}
    (hNEPv : IsNEPvSolution A D α P) (hSymm : (Dᵀ * P).IsSymm) :
    IsKKTPoint A D α P := by
  rw [isNEPvSolution_iff] at hNEPv
  rw [isKKTPoint_iff]
  rcases hNEPv with ⟨hP, Ω, hΩ_symm, hHP⟩
  refine ⟨hP, Ω - (2 * optimalScaling A D P) • (Dᵀ * P), ?_, ?_⟩
  · rw [Matrix.IsSymm, transpose_sub, transpose_smul, hΩ_symm.eq, hSymm.eq]
  · have hid := nepvMatrixUnperturbed_mul_sub_gradUnperturbed A D α hP
    rw [Matrix.mul_sub]
    calc gradUnperturbed A D α P
        = nepvMatrixUnperturbed A D α P * P - P * ((2 * optimalScaling A D P) • (Dᵀ * P)) := by
          rw [← hid]
          abel
      _ = P * Ω - P * ((2 * optimalScaling A D P) • (Dᵀ * P)) := by rw [hHP]

/-- **Unperturbed NEPv–KKT eligibility equivalence** (Theorem 3.2, `thm:H(P)-eligibility`,
repaired with `h(P) ≠ 0`): for symmetric `A` and `P` with `h(P) ≠ 0`, `P` is a KKT point of
`(3.3)` if and only if `P` solves the NEPv `(3.5)` and `Dᵀ P` is symmetric. -/
theorem isKKTPoint_iff_isNEPvSolution_and_isSymm {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {D : Matrix (Fin n) (Fin k) ℝ} {α : ℝ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hh : optimalScaling A D P ≠ 0) :
    IsKKTPoint A D α P ↔ IsNEPvSolution A D α P ∧ (Dᵀ * P).IsSymm := by
  refine ⟨fun hKKT ↦ ?_, fun ⟨hNEPv, hSymm⟩ ↦
    isKKTPoint_of_isNEPvSolution_of_isSymm hNEPv hSymm⟩
  rw [isKKTPoint_iff] at hKKT
  rw [isNEPvSolution_iff]
  rcases hKKT with ⟨hP, Λ, hΛ_symm, hgrad⟩
  have hPP : Pᵀ * P = 1 := transpose_mul_eq_one_of_mem_stiefel hP
  have hid := nepvMatrixUnperturbed_mul_sub_gradUnperturbed A D α hP
  let Ω : Matrix (Fin k) (Fin k) ℝ := Λ + (2 * optimalScaling A D P) • (Dᵀ * P)
  have hHP : nepvMatrixUnperturbed A D α P * P = P * Ω := by
    calc nepvMatrixUnperturbed A D α P * P
        = gradUnperturbed A D α P + P * ((2 * optimalScaling A D P) • (Dᵀ * P)) := by
          rw [← hid]
          abel
      _ = P * Λ + P * ((2 * optimalScaling A D P) • (Dᵀ * P)) := by rw [hgrad]
      _ = P * Ω := by rw [← Matrix.mul_add]
  have hΩ_eq : Ω = Pᵀ * (nepvMatrixUnperturbed A D α P * P) := by
    calc Ω = 1 * Ω := (Matrix.one_mul Ω).symm
      _ = (Pᵀ * P) * Ω := by rw [hPP]
      _ = Pᵀ * (P * Ω) := Matrix.mul_assoc Pᵀ P Ω
      _ = Pᵀ * (nepvMatrixUnperturbed A D α P * P) := by rw [hHP]
  have hΩ_symm : Ω.IsSymm := by
    rw [Matrix.IsSymm, hΩ_eq, transpose_mul, transpose_mul, transpose_transpose,
      (nepvMatrixUnperturbed_isSymm hA D α P).eq, Matrix.mul_assoc]
  have hscaled_symm : ((2 * optimalScaling A D P) • (Dᵀ * P)).IsSymm := by
    have hdiff : (2 * optimalScaling A D P) • (Dᵀ * P) = Ω - Λ := by
      dsimp only [Ω]
      abel
    rw [Matrix.IsSymm, hdiff, transpose_sub, hΩ_symm.eq, hΛ_symm.eq]
  have h2h_ne : 2 * optimalScaling A D P ≠ 0 := mul_ne_zero two_ne_zero hh
  have hDP_symm : (Dᵀ * P).IsSymm := by
    rw [Matrix.IsSymm]
    have ht := hscaled_symm.eq
    rw [transpose_smul] at ht
    calc (Dᵀ * P)ᵀ
        = (2 * optimalScaling A D P)⁻¹ • ((2 * optimalScaling A D P) • (Dᵀ * P)ᵀ) := by
          rw [smul_smul, inv_mul_cancel₀ h2h_ne, one_smul]
      _ = (2 * optimalScaling A D P)⁻¹ • ((2 * optimalScaling A D P) • (Dᵀ * P)) := by
          rw [ht]
      _ = Dᵀ * P := by rw [smul_smul, inv_mul_cancel₀ h2h_ne, one_smul]
  exact ⟨⟨hP, Ω, hΩ_symm, hHP⟩, hDP_symm⟩

/-- Backward implication of Theorem 3.4 (`thm:H(P)-eligibility-eps`): every perturbed NEPv
solution `P ∈ 𝕆^{n × k}` with symmetric `Dᵀ P` is a perturbed KKT point, unconditionally on
`h(P)`. -/
theorem isKKTPointEps_of_isNEPvSolutionEps_of_isSymm {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {D : Matrix (Fin n) (Fin k) ℝ} {α ε₀ : ℝ}
    {P : Matrix (Fin n) (Fin k) ℝ}
    (hNEPv : IsNEPvSolutionEps A D α ε₀ P) (hSymm : (Dᵀ * P).IsSymm) :
    IsKKTPointEps A D α ε₀ P := by
  rw [isNEPvSolutionEps_iff] at hNEPv
  rw [isKKTPointEps_iff]
  rcases hNEPv with ⟨hP, Ω, hΩ_symm, hHP⟩
  refine ⟨hP, Ω - (2 * optimalScaling A D P) • (Dᵀ * P), ?_, ?_⟩
  · rw [Matrix.IsSymm, transpose_sub, transpose_smul, hΩ_symm.eq, hSymm.eq]
  · have hid := nepvMatrixPerturbed_mul_sub_gradPerturbed A D α ε₀ hP
    rw [Matrix.mul_sub]
    calc gradPerturbed A D α ε₀ P
        = nepvMatrixPerturbed A D α ε₀ P * P - P * ((2 * optimalScaling A D P) • (Dᵀ * P)) := by
          rw [← hid]
          abel
      _ = P * Ω - P * ((2 * optimalScaling A D P) • (Dᵀ * P)) := by rw [hHP]

/-- **Perturbed NEPv–KKT eligibility equivalence** (Theorem 3.4, `thm:H(P)-eligibility-eps`,
repaired with `h(P) ≠ 0`): for symmetric `A` and `P` with `h(P) ≠ 0`, `P` is a perturbed KKT
point of `(3.11)` if and only if `P` solves the perturbed NEPv `(3.13)` and `Dᵀ P` is
symmetric. -/
theorem isKKTPointEps_iff_isNEPvSolutionEps_and_isSymm {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {D : Matrix (Fin n) (Fin k) ℝ} {α ε₀ : ℝ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hh : optimalScaling A D P ≠ 0) :
    IsKKTPointEps A D α ε₀ P ↔ IsNEPvSolutionEps A D α ε₀ P ∧ (Dᵀ * P).IsSymm := by
  refine ⟨fun hKKT ↦ ?_, fun ⟨hNEPv, hSymm⟩ ↦
    isKKTPointEps_of_isNEPvSolutionEps_of_isSymm hNEPv hSymm⟩
  rw [isKKTPointEps_iff] at hKKT
  rw [isNEPvSolutionEps_iff]
  rcases hKKT with ⟨hP, Λ, hΛ_symm, hgrad⟩
  have hPP : Pᵀ * P = 1 := transpose_mul_eq_one_of_mem_stiefel hP
  have hid := nepvMatrixPerturbed_mul_sub_gradPerturbed A D α ε₀ hP
  let Ω : Matrix (Fin k) (Fin k) ℝ := Λ + (2 * optimalScaling A D P) • (Dᵀ * P)
  have hHP : nepvMatrixPerturbed A D α ε₀ P * P = P * Ω := by
    calc nepvMatrixPerturbed A D α ε₀ P * P
        = gradPerturbed A D α ε₀ P + P * ((2 * optimalScaling A D P) • (Dᵀ * P)) := by
          rw [← hid]
          abel
      _ = P * Λ + P * ((2 * optimalScaling A D P) • (Dᵀ * P)) := by rw [hgrad]
      _ = P * Ω := by rw [← Matrix.mul_add]
  have hΩ_eq : Ω = Pᵀ * (nepvMatrixPerturbed A D α ε₀ P * P) := by
    calc Ω = 1 * Ω := (Matrix.one_mul Ω).symm
      _ = (Pᵀ * P) * Ω := by rw [hPP]
      _ = Pᵀ * (P * Ω) := Matrix.mul_assoc Pᵀ P Ω
      _ = Pᵀ * (nepvMatrixPerturbed A D α ε₀ P * P) := by rw [hHP]
  have hΩ_symm : Ω.IsSymm := by
    rw [Matrix.IsSymm, hΩ_eq, transpose_mul, transpose_mul, transpose_transpose,
      (nepvMatrixPerturbed_isSymm hA D α ε₀ P).eq, Matrix.mul_assoc]
  have hscaled_symm : ((2 * optimalScaling A D P) • (Dᵀ * P)).IsSymm := by
    have hdiff : (2 * optimalScaling A D P) • (Dᵀ * P) = Ω - Λ := by
      dsimp only [Ω]
      abel
    rw [Matrix.IsSymm, hdiff, transpose_sub, hΩ_symm.eq, hΛ_symm.eq]
  have h2h_ne : 2 * optimalScaling A D P ≠ 0 := mul_ne_zero two_ne_zero hh
  have hDP_symm : (Dᵀ * P).IsSymm := by
    rw [Matrix.IsSymm]
    have ht := hscaled_symm.eq
    rw [transpose_smul] at ht
    calc (Dᵀ * P)ᵀ
        = (2 * optimalScaling A D P)⁻¹ • ((2 * optimalScaling A D P) • (Dᵀ * P)ᵀ) := by
          rw [smul_smul, inv_mul_cancel₀ h2h_ne, one_smul]
      _ = (2 * optimalScaling A D P)⁻¹ • ((2 * optimalScaling A D P) • (Dᵀ * P)) := by
          rw [ht]
      _ = Dᵀ * P := by rw [smul_smul, inv_mul_cancel₀ h2h_ne, one_smul]
  exact ⟨⟨hP, Ω, hΩ_symm, hHP⟩, hDP_symm⟩

/-- **Counterexample to unguarded forward eligibility when `h(P) = 0`**: for `n = k = 2`, `α = 1`,
`ε₀ = 1`, `A = I_2`, `D = [[0, 1], [-1, 0]]`, and `P = I_2`, all standing assumptions
(`A ⪰ 0`, `rank(A) > n - k`, `P ∈ 𝕆^{2 × 2}`, and `HasNoZeroRows P`) hold, `h(P) = 0`, and `P`
is both an unperturbed and a perturbed KKT point, yet `Dᵀ P = Dᵀ` is skew-symmetric and not
symmetric. -/
theorem eligibility_zero_scaling_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; -1, 0]
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : ℝ := 1
    let ε₀ : ℝ := 1
    A.PosSemidef ∧ 2 - 2 < A.rank ∧ P ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) ∧
      HasNoZeroRows P ∧ optimalScaling A D P = 0 ∧
      IsKKTPoint A D α P ∧ IsKKTPointEps A D α ε₀ P ∧ ¬ (Dᵀ * P).IsSymm := by
  intro A D P α ε₀
  have hP_stiefel : P ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    simp [P]
  have hP_rows : HasNoZeroRows P := by
    rw [hasNoZeroRows_iff]
    intro i
    fin_cases i <;> simp [P, Matrix.rowL2Norm_def, Fin.sum_univ_two]
  have hh_zero : optimalScaling A D P = 0 := by
    rw [optimalScaling_def]
    have htr : (Pᵀ * D).trace = 0 := by
      simp [P, D, Matrix.trace]
    rw [htr, zero_div]
  have hgrad_symm : (gradUnperturbed A D α P).IsSymm := by
    rw [Matrix.IsSymm, gradUnperturbed_def, hh_zero]
    simp only [mul_zero, zero_smul, zero_sub, transpose_neg, transpose_smul, transpose_sum, P,
      Matrix.mul_one]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(rankOneBasis_isSymm 2 i).eq]
  have hgradEps_symm : (gradPerturbed A D α ε₀ P).IsSymm := by
    rw [Matrix.IsSymm, gradPerturbed_def, hh_zero]
    simp only [mul_zero, zero_smul, zero_sub, transpose_neg, transpose_smul, transpose_sum, P,
      Matrix.mul_one]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(rankOneBasis_isSymm 2 i).eq]
  refine ⟨Matrix.PosSemidef.one, ?_, hP_stiefel, hP_rows, hh_zero, ?_, ?_, ?_⟩
  · simp [A, Matrix.rank_one]
  · rw [isKKTPoint_iff]
    exact ⟨hP_stiefel, gradUnperturbed A D α P, hgrad_symm, by simp [P]⟩
  · rw [isKKTPointEps_iff]
    exact ⟨hP_stiefel, gradPerturbed A D α ε₀ P, hgradEps_symm, by simp [P]⟩
  · rw [Matrix.IsSymm]
    intro hsymm
    have h01 := congrFun (congrFun hsymm 0) 1
    simp [D, P] at h01
    norm_num at h01

end Papers.arxiv_2502_18633
