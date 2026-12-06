module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Sonnentag, Fabian Michel, Markus
   Siegle, "The Arnoldi Aggregation for Approximate Transient Distributions of Markov Chains",
   arXiv:2508.02078 (v1), https://arxiv.org/abs/2508.02078v1 (DOI: 10.1007/978-3-032-23901-3_7).
   Original paper copyright (c) 2025 Patrick Sonnentag, Fabian Michel, Markus Siegle, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2508_02078.Defs

/-!
# Row Krylov Subspaces, Row Arnoldi Relations, and MGS Inner-Loop Complexity (`arXiv:2508.02078v1`)

Row Krylov subspaces, right-multiplication invariance, row-action Modified Gram–Schmidt Arnoldi
iteration, general and reduced row Arnoldi relations, and inner-loop operation counts for
Sonnentag, Michel, and Siegle, *The Arnoldi Aggregation for Approximate Transient Distributions of
Markov Chains* (`arXiv:2508.02078v1`), formalized under standard Lean axioms.
-/

public section
noncomputable section
open scoped Asymptotics BigOperators Matrix
open ProbabilityTheory

namespace Papers.arxiv_2508_02078

/-! ### 1. Row Krylov Subspaces and Row-Invariance -/

section RowKrylov
variable {n : ℕ}

@[simp, grind =] theorem rowKrylovSubspace_zero (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    rowKrylovSubspace v M 0 = ⊥ := by simp [rowKrylovSubspace_def]
@[simp, grind =] theorem rowKrylovSubspace_one (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    rowKrylovSubspace v M 1 = ℝ ∙ v := by
  rw [rowKrylovSubspace_def, show Set.Iio (1 : ℕ) = {0} by ext; simp, Set.image_singleton,
    pow_zero, Matrix.vecMul_one]
@[simp, grind =] theorem rowKrylovSubspace_zero_left (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    rowKrylovSubspace (0 : Fin n → ℝ) M j = ⊥ := by
  rw [rowKrylovSubspace_def, Submodule.span_eq_bot]
  rintro _ ⟨r, -, rfl⟩; exact Matrix.zero_vecMul (M ^ r)

/-- Every row Krylov iterate $v^\top M^r$ ($r < j$) belongs to `rowKrylovSubspace v M j`. -/
theorem vecMul_pow_mem_rowKrylovSubspace (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    {r j : ℕ} (hr : r < j) : v ᵥ* (M ^ r) ∈ rowKrylovSubspace v M j :=
  Submodule.subset_span ⟨r, hr, rfl⟩
/-- When $1 \le j$, the initial vector $v$ belongs to `rowKrylovSubspace v M j`. -/
theorem mem_rowKrylovSubspace_self {v : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ} {j : ℕ}
    (hj : 1 ≤ j) : v ∈ rowKrylovSubspace v M j := by
  simpa using vecMul_pow_mem_rowKrylovSubspace v M hj
/-- Every $k$-step transient distribution $p_k$ ($k < j$) lies in `rowKrylovSubspace p₀ P j`. -/
theorem transientDist_mem_rowKrylovSubspace (P : Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin n → ℝ)
    {k j : ℕ} (hk : k < j) : transientDist P p₀ k ∈ rowKrylovSubspace p₀ P j := by
  rw [transientDist_def]; exact vecMul_pow_mem_rowKrylovSubspace p₀ P hk
/-- Monotonicity of `rowKrylovSubspace v M j` in the order $j$. -/
theorem rowKrylovSubspace_mono (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) {j k : ℕ}
    (hjk : j ≤ k) : rowKrylovSubspace v M j ≤ rowKrylovSubspace v M k :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hjk))
private lemma toEuclideanLin_transpose_apply (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    Mᵀ.toEuclideanLin (WithLp.toLp 2 w) = WithLp.toLp 2 (w ᵥ* M) := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_transpose]
private lemma toEuclideanLin_transpose_pow_apply (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (r : ℕ) : (Mᵀ.toEuclideanLin ^ r) (WithLp.toLp 2 v) = WithLp.toLp 2 (v ᵥ* (M ^ r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : (Mᵀ.toEuclideanLin ^ (r + 1)) (WithLp.toLp 2 v) =
        Mᵀ.toEuclideanLin ((Mᵀ.toEuclideanLin ^ r) (WithLp.toLp 2 v)) := by rw [pow_succ']; rfl
    rw [hstep, ih, toEuclideanLin_transpose_apply, Matrix.vecMul_vecMul, ← pow_succ]
/-- `(WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm` maps `rowKrylovSubspace v M j` onto
`Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 v) j`. -/
theorem map_toLp_rowKrylovSubspace (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    (rowKrylovSubspace v M j).map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap =
      Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 v) j := by
  rw [rowKrylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span, ← Set.image_comp]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_Iio, Function.comp_apply]
  exact ⟨fun ⟨r, hr, hx⟩ ↦ ⟨r, hr, by rwa [toEuclideanLin_transpose_pow_apply]⟩,
    fun ⟨r, hr, hx⟩ ↦ ⟨r, hr, by rwa [toEuclideanLin_transpose_pow_apply] at hx⟩⟩
/-- `WithLp.linearEquiv 2 ℝ (Fin n → ℝ)` maps the Euclidean column Krylov subspace of $M^\top$ onto
`rowKrylovSubspace v M j`. -/
theorem map_ofLp_krylovSubspace_transpose (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    (Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 v) j).map
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap = rowKrylovSubspace v M j := by
  rw [← map_toLp_rowKrylovSubspace v M j, ← Submodule.map_comp]
  have hid : (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap = LinearMap.id := by ext x; rfl
  rw [hid, Submodule.map_id]
/-- Linear isomorphism between `rowKrylovSubspace v M j` and the Euclidean column Krylov subspace
of `(Mᵀ, WithLp.toLp 2 v)`. -/
@[expose] def rowKrylovSubspaceEquiv (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    rowKrylovSubspace v M j ≃ₗ[ℝ]
      Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 v) j where
  toFun w := ⟨WithLp.toLp 2 w.1, by
    rw [← map_toLp_rowKrylovSubspace]; exact Submodule.mem_map_of_mem w.2⟩
  invFun x := ⟨x.1.ofLp, by
    rw [← map_ofLp_krylovSubspace_transpose]; exact Submodule.mem_map_of_mem x.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
attribute [nolint defsWithUnderscore] rowKrylovSubspaceEquiv
@[simp, grind =] theorem coe_rowKrylovSubspaceEquiv_apply (v : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (w : rowKrylovSubspace v M j) :
    (rowKrylovSubspaceEquiv v M j w : EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 (w : Fin n → ℝ) := rfl
@[simp, grind =] theorem coe_rowKrylovSubspaceEquiv_symm_apply (v : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ)
    (x : Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 v) j) :
    ((rowKrylovSubspaceEquiv v M j).symm x : Fin n → ℝ) =
      (x : EuclideanSpace ℝ (Fin n)).ofLp := rfl
/-- Dimension bridge identifying `Module.finrank` of `rowKrylovSubspace v M j` with that of the
Euclidean column Krylov subspace of $M^\top$. -/
theorem finrank_rowKrylovSubspace_eq (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    Module.finrank ℝ (rowKrylovSubspace v M j) =
      Module.finrank ℝ (Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 v) j) :=
  (rowKrylovSubspaceEquiv v M j).finrank_eq
private lemma rowKrylovSubspace_eq_iff_krylovSubspace_eq (v : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (j k : ℕ) :
    rowKrylovSubspace v M j = rowKrylovSubspace v M k ↔
      Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 v) j =
        Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 v) k :=
  ⟨fun h ↦ by rw [← map_toLp_rowKrylovSubspace v M j, ← map_toLp_rowKrylovSubspace v M k, h],
    fun h ↦ by
      rw [← map_ofLp_krylovSubspace_transpose v M j, ← map_ofLp_krylovSubspace_transpose v M k, h]⟩
private lemma rowKrylovSubspace_lt_iff_krylovSubspace_lt (v : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (j k : ℕ) :
    rowKrylovSubspace v M j < rowKrylovSubspace v M k ↔
      Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 v) j <
        Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 v) k := by
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have hle : rowKrylovSubspace v M j ≤ rowKrylovSubspace v M k ↔
      Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 v) j ≤
        Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 v) k := by
    rw [← map_toLp_rowKrylovSubspace v M j, ← map_toLp_rowKrylovSubspace v M k]
    exact (Submodule.map_le_map_iff_of_injective e.symm.injective
      (rowKrylovSubspace v M j) (rowKrylovSubspace v M k)).symm
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, Ne, Ne]
  exact and_congr hle (not_congr (rowKrylovSubspace_eq_iff_krylovSubspace_eq v M j k))
/-- The dimension of `rowKrylovSubspace v M j` is at most $j$. -/
theorem finrank_rowKrylovSubspace_le (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    Module.finrank ℝ (rowKrylovSubspace v M j) ≤ j := by
  have hrange : ((fun r : ℕ ↦ v ᵥ* (M ^ r)) '' Set.Iio j) =
      Set.range fun r : Fin j ↦ v ᵥ* (M ^ (r : ℕ)) := by ext w; simp [Fin.exists_iff]
  rw [rowKrylovSubspace_def, hrange]
  exact (finrank_range_le_card _).trans_eq (Fintype.card_fin j)
/-- For any nonzero vector $v \in \mathbb{R}^n$, $\dim_{\mathbb{R}} \mathcal{K}^1(v, M) = 1$. -/
theorem finrank_rowKrylovSubspace_one_of_ne_zero {v : Fin n → ℝ} (hv : v ≠ 0)
    (M : Matrix (Fin n) (Fin n) ℝ) : Module.finrank ℝ (rowKrylovSubspace v M 1) = 1 := by
  rw [rowKrylovSubspace_one]; exact finrank_span_singleton hv
/-- For any `IsProbWeight p₀` on `Fin n`, $\dim_{\mathbb{R}} \mathcal{K}^1(p_0, P) = 1$. -/
theorem finrank_rowKrylovSubspace_one_of_isProbWeight {p₀ : Fin n → ℝ} (hp₀ : IsProbWeight p₀)
    (P : Matrix (Fin n) (Fin n) ℝ) : Module.finrank ℝ (rowKrylovSubspace p₀ P 1) = 1 := by
  refine finrank_rowKrylovSubspace_one_of_ne_zero (fun h0 ↦ ?_) P
  have hsum := ((isProbWeight_iff p₀).mp hp₀).2; simp [h0] at hsum
/-- Full-dimensionality $\dim_{\mathbb{R}} \mathcal{K}^j(v, M) = j$ implies $j \le n$. -/
theorem le_of_finrank_rowKrylovSubspace_eq {v : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    {j : ℕ} (hdim : Module.finrank ℝ (rowKrylovSubspace v M j) = j) : j ≤ n := by
  simpa [hdim] using (Submodule.finrank_le (rowKrylovSubspace v M j))
/-- Full-dimensionality $\dim_{\mathbb{R}} \mathcal{K}^j(v, M) = j$ ($1 \le j$) gives $v \ne 0$. -/
theorem ne_zero_of_finrank_rowKrylovSubspace_eq {v : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    {j : ℕ} (hj : 1 ≤ j) (hdim : Module.finrank ℝ (rowKrylovSubspace v M j) = j) : v ≠ 0 := by
  rintro rfl; rw [rowKrylovSubspace_zero_left, finrank_bot ℝ (Fin n → ℝ)] at hdim; omega

/-- Strict expansion $\mathcal{K}^j < \mathcal{K}^{j+1}$ yields $\dim \mathcal{K}^j = j$ and
$\dim \mathcal{K}^{j+1} = j + 1$. -/
theorem finrank_rowKrylovSubspace_of_lt {v : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ} {j : ℕ}
    (hlt : rowKrylovSubspace v M j < rowKrylovSubspace v M (j + 1)) :
    Module.finrank ℝ (rowKrylovSubspace v M j) = j ∧
      Module.finrank ℝ (rowKrylovSubspace v M (j + 1)) = j + 1 := by
  have hv : v ≠ 0 := by rintro rfl; simp at hlt
  have hstep_lt : ∀ r : ℕ, 1 ≤ r → r ≤ j →
      rowKrylovSubspace v M r < rowKrylovSubspace v M (r + 1) := fun r _ hrj ↦ by
    refine lt_of_le_of_ne (rowKrylovSubspace_mono v M (Nat.le_succ r)) fun heq ↦ hlt.ne ?_
    have heq' := (rowKrylovSubspace_eq_iff_krylovSubspace_eq v M (r + 1) r).mp heq.symm
    exact (rowKrylovSubspace_eq_iff_krylovSubspace_eq v M j (j + 1)).mpr
      ((Module.End.krylovSubspace_eq_of_succ_eq heq' hrj).trans
        (Module.End.krylovSubspace_eq_of_succ_eq heq' (Nat.le_succ_of_le hrj)).symm)
  have hge : ∀ r : ℕ, r ≤ j + 1 → r ≤ Module.finrank ℝ (rowKrylovSubspace v M r) := fun r ↦ by
    induction r with
    | zero => intro _; exact Nat.zero_le _
    | succ r ih =>
      intro hr; rcases eq_or_ne r 0 with rfl | hr0
      · simp [finrank_rowKrylovSubspace_one_of_ne_zero hv M]
      · exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hr)).trans_lt
          (Submodule.finrank_lt_finrank_of_lt
            (hstep_lt r (Nat.pos_of_ne_zero hr0) (Nat.le_of_succ_le_succ hr))))
  exact ⟨le_antisymm (finrank_rowKrylovSubspace_le v M j) (hge j (Nat.le_succ j)),
    le_antisymm (finrank_rowKrylovSubspace_le v M (j + 1)) (hge (j + 1) le_rfl)⟩

/-- For $1 \le j$, $\mathcal{K}^j(v, M)$ is row-invariant under $M$ iff
$\mathcal{K}^{j+1}(v, M) = \mathcal{K}^j(v, M)$. -/
theorem isRowInvariant_rowKrylovSubspace_iff_succ_eq {v : Fin n → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {j : ℕ} (hj : 1 ≤ j) :
    IsRowInvariant M (rowKrylovSubspace v M j) ↔
      rowKrylovSubspace v M (j + 1) = rowKrylovSubspace v M j := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  rw [rowKrylovSubspace_eq_iff_krylovSubspace_eq,
    Module.End.krylovSubspace_succ_eq_self_iff hj,
    ← map_toLp_rowKrylovSubspace v M j, Submodule.map_le_iff_le_comap]
  refine ⟨fun h x hx ↦ ?_, fun h w hw ↦ ?_⟩
  · rcases Submodule.mem_map.mp hx with ⟨w, hw, rfl⟩
    rw [Submodule.mem_comap, show e w = WithLp.toLp 2 w from rfl, toEuclideanLin_transpose_apply]
    exact Submodule.mem_map_of_mem (h w hw)
  · have himg : Mᵀ.toEuclideanLin (WithLp.toLp 2 w) ∈ (rowKrylovSubspace v M j).map e :=
      h (Submodule.mem_map_of_mem hw)
    rw [toEuclideanLin_transpose_apply] at himg
    rcases Submodule.mem_map.mp himg with ⟨u, hu, heq⟩
    exact ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.injective heq) ▸ hu

/-- Under `IsRowInvariant M (rowKrylovSubspace v M j)` ($1 \le j$), all iterates $v^\top M^k$ lie
in `rowKrylovSubspace v M j`. -/
theorem IsRowInvariant.vecMul_pow_mem_rowKrylovSubspace {v : Fin n → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hinv : IsRowInvariant M (rowKrylovSubspace v M j)) (k : ℕ) :
    v ᵥ* (M ^ k) ∈ rowKrylovSubspace v M j := by
  induction k with
  | zero => simpa using mem_rowKrylovSubspace_self hj
  | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul]; exact hinv _ ih
end RowKrylov
/-! ### 2. Row Arnoldi Iteration and Row Arnoldi Relations -/
section RowArnoldi
variable {n : ℕ}

private lemma toLp_rowArnoldiVec (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    WithLp.toLp 2 (rowArnoldiVec v M r) = Matrix.arnoldiVec Mᵀ (WithLp.toLp 2 v) r := by
  rw [rowArnoldiVec_def]
private lemma toLp_rowArnoldiRes (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    WithLp.toLp 2 (rowArnoldiRes v M r) = Matrix.arnoldiRes Mᵀ (WithLp.toLp 2 v) r := by
  rw [rowArnoldiRes_def]
private lemma finrank_krylov_transpose_of_eq {v : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    {j : ℕ} (hdim : Module.finrank ℝ (rowKrylovSubspace v M j) = j) :
    Module.finrank ℝ (Module.End.krylovSubspace Mᵀ.toEuclideanLin (WithLp.toLp 2 v) j) = j := by
  rwa [← finrank_rowKrylovSubspace_eq]
/-- Initial row Arnoldi vector: $q_1 = \|v\|_2^{-1} v$. -/
@[simp, grind =] theorem rowArnoldiVec_zero (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    rowArnoldiVec v M 0 = ‖WithLp.toLp 2 v‖⁻¹ • v := by
  rw [rowArnoldiVec_def, Matrix.arnoldiVec_zero]; rfl
/-- Stepwise row Arnoldi vector normalization: $q_{r+2} = h_{r+1, r+2}^{-1} r_{r+2}$. -/
@[simp, grind =] theorem rowArnoldiVec_succ (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) : rowArnoldiVec v M (r + 1) = (rowArnoldiSubdiag v M r)⁻¹ • rowArnoldiRes v M r := by
  ext i; simp [rowArnoldiVec_def, Matrix.arnoldiVec_succ, rowArnoldiSubdiag_def, rowArnoldiRes_def]
@[simp, grind =] theorem rowArnoldiQ_apply (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ)
    (r : Fin j) (i : Fin n) : rowArnoldiQ v M j r i = rowArnoldiVec v M r i := by
  rw [rowArnoldiQ_def, Matrix.transpose_apply, Matrix.arnoldiQ_apply, rowArnoldiVec_def]
/-- Row $r$ of `rowArnoldiQ v M j` equals `rowArnoldiVec v M r`. -/
theorem rowArnoldiQ_row (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (r : Fin j) :
    rowArnoldiQ v M j r = rowArnoldiVec v M r := by ext i; exact rowArnoldiQ_apply v M j r i
/-- Initial $1 \times n$ basis matrix row: $Q_1$ has sole row $q_1^\top$. -/
@[simp, grind =] theorem rowArnoldiQ_one_zero (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    rowArnoldiQ v M 1 0 = rowArnoldiVec v M 0 := rowArnoldiQ_row v M 1 0
/-- Leading $j$ rows of $Q_{j+1}$ coincide with $Q_j$. -/
@[simp, grind =] theorem rowArnoldiQ_castSucc (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (j : ℕ) (r : Fin j) : rowArnoldiQ v M (j + 1) r.castSucc = rowArnoldiQ v M j r := by ext i; simp
/-- Bottom row of $Q_{j+1}$ equals the newly normalized vector $q_{j+1}^\top$. -/
@[simp, grind =] theorem rowArnoldiQ_last (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    rowArnoldiQ v M (j + 1) (Fin.last j) = rowArnoldiVec v M j :=
  rowArnoldiQ_row v M (j + 1) (Fin.last j)
private lemma rowArnoldiInnerRes_eq_mgsRes (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) (k : Fin (r + 2)) :
    rowArnoldiInnerRes v M r k =
      (InnerProductSpace.mgsRes ℝ
        (fun s : Fin (r + 1) ↦ Matrix.arnoldiVec Mᵀ (WithLp.toLp 2 v) s)
        (Mᵀ.toEuclideanLin (Matrix.arnoldiVec Mᵀ (WithLp.toLp 2 v) r)) k).ofLp := by
  induction k using Fin.induction with
  | zero =>
    rw [rowArnoldiInnerRes_zero, InnerProductSpace.mgsRes_zero, ← toLp_rowArnoldiVec,
      toEuclideanLin_transpose_apply]
  | succ i ih =>
    rw [rowArnoldiInnerRes_succ, InnerProductSpace.mgsRes_succ, InnerProductSpace.mgsCoeff_def, ih]
    ext idx; simp [PiLp.inner_apply, dotProduct, rowArnoldiVec_def]
/-- Inner-loop projection identity: $h_{r+1, i+1} = \langle r_{i+1}, q_{i+1} \rangle$. -/
theorem rowArnoldiCoeff_eq_dotProduct (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ)
    (i : Fin (r + 1)) :
    rowArnoldiCoeff v M r i = rowArnoldiInnerRes v M r i.castSucc ⬝ᵥ rowArnoldiVec v M i := by
  rw [rowArnoldiCoeff_def, Matrix.arnoldiColCoeff_apply, InnerProductSpace.mgsCoeff_def,
    rowArnoldiInnerRes_eq_mgsRes, PiLp.inner_apply, rowArnoldiVec_def]; simp [dotProduct]
/-- Inner-loop residual update: $r_{i+2} = r_{i+1} - h_{r+1, i+1} q_{i+1}$. -/
theorem rowArnoldiInnerRes_succ_eq_sub (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ)
    (i : Fin (r + 1)) :
    rowArnoldiInnerRes v M r i.succ =
      rowArnoldiInnerRes v M r i.castSucc - rowArnoldiCoeff v M r i • rowArnoldiVec v M i := by
  rw [rowArnoldiInnerRes_succ, rowArnoldiCoeff_eq_dotProduct]
/-- Final inner-loop residual equals `rowArnoldiRes v M r`. -/
theorem rowArnoldiRes_eq_innerRes_last (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    rowArnoldiRes v M r = rowArnoldiInnerRes v M r (Fin.last (r + 1)) := by
  rw [rowArnoldiRes_def, Matrix.arnoldiRes_def, InnerProductSpace.mgsFinalRes_def,
    rowArnoldiInnerRes_eq_mgsRes]
/-- Superdiagonal norm identity: $h_{r+1, r+2} = \|r_{r+2}\|_2$. -/
theorem rowArnoldiSubdiag_eq_norm (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    rowArnoldiSubdiag v M r = ‖WithLp.toLp 2 (rowArnoldiRes v M r)‖ := by
  rw [rowArnoldiSubdiag_def, Matrix.arnoldiSubdiag_def, toLp_rowArnoldiRes]
/-- Every superdiagonal norm `rowArnoldiSubdiag v M r` is nonnegative. -/
theorem rowArnoldiSubdiag_nonneg (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    0 ≤ rowArnoldiSubdiag v M r := by rw [rowArnoldiSubdiag_eq_norm]; exact norm_nonneg _
@[simp, grind =] theorem rowArnoldiSubdiag_eq_zero_iff {v : Fin n → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {r : ℕ} :
    rowArnoldiSubdiag v M r = 0 ↔ rowArnoldiRes v M r = 0 := by
  rw [rowArnoldiSubdiag_eq_norm, norm_eq_zero, WithLp.toLp_eq_zero]
/-- Unconditional scalar-residual identity $h_{r+1, r+2} q_{r+2} = r_{r+2}$. -/
theorem rowArnoldiSubdiag_smul_rowArnoldiVec_succ (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) : rowArnoldiSubdiag v M r • rowArnoldiVec v M (r + 1) = rowArnoldiRes v M r := by
  rw [rowArnoldiVec_succ]
  rcases eq_or_ne (rowArnoldiRes v M r) 0 with h0 | hne
  · simp [h0]
  · exact smul_inv_smul₀ (mt rowArnoldiSubdiag_eq_zero_iff.mp hne) _
/-- Entrywise characterization of `rowArnoldiH v M j`. -/
theorem rowArnoldiH_apply (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (r c : Fin j) :
    rowArnoldiH v M j r c =
      if h : (c : ℕ) ≤ (r : ℕ) then rowArnoldiCoeff v M r ⟨c, Nat.lt_succ_of_le h⟩
      else if (c : ℕ) = (r : ℕ) + 1 then rowArnoldiSubdiag v M r else 0 := by
  rw [rowArnoldiH_def, Matrix.transpose_apply, Matrix.arnoldiH_apply, rowArnoldiCoeff_def,
    rowArnoldiSubdiag_def]; simp
/-- Base $1 \times 1$ case of $H_j$: $H_1 = (h_{1, 1})$. -/
@[simp, grind =] theorem rowArnoldiH_one_zero_zero (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    rowArnoldiH v M 1 0 0 = rowArnoldiCoeff v M 0 0 := by simp [rowArnoldiH_apply]
@[simp, grind =] theorem rowArnoldiH_castSucc_castSucc (v : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) (r c : Fin j) :
    rowArnoldiH v M (j + 1) r.castSucc c.castSucc = rowArnoldiH v M j r c := by
  rw [rowArnoldiH_def, rowArnoldiH_def, Matrix.transpose_apply, Matrix.transpose_apply,
    Matrix.arnoldiH_castSucc_castSucc]
@[simp, grind =] theorem rowArnoldiH_castSucc_last (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (j : ℕ) (s : Fin j) :
    rowArnoldiH v M (j + 1) s.castSucc (Fin.last j) =
      if (s : ℕ) + 1 = j then rowArnoldiSubdiag v M (j - 1) else 0 := by
  rw [rowArnoldiH_def, Matrix.transpose_apply, Matrix.arnoldiH_last_castSucc,
    rowArnoldiSubdiag_def]; simp
@[simp, grind =] theorem rowArnoldiH_last_left (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (j : ℕ) (c : Fin (j + 1)) :
    rowArnoldiH v M (j + 1) (Fin.last j) c = rowArnoldiCoeff v M j c := by
  rw [rowArnoldiH_def, Matrix.transpose_apply, Matrix.arnoldiH_last_right, rowArnoldiCoeff_def]
/-- Block-extension recurrence of $H_{j+1}$ from $H_j$, $h_{j, j+1}$, and bottom row. -/
theorem rowArnoldiH_succ (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    rowArnoldiH v M (j + 1) = Matrix.of fun r c ↦
      Fin.lastCases (rowArnoldiCoeff v M j c)
        (fun s ↦ Fin.lastCases
          (if (s : ℕ) + 1 = j then rowArnoldiSubdiag v M (j - 1) else 0)
          (fun c' ↦ rowArnoldiH v M j s c') c) r := by
  ext r c; cases r using Fin.lastCases with
  | last => simp
  | cast s => cases c using Fin.lastCases <;> simp
/-- Lower-Hessenberg vanishing of `rowArnoldiH` strictly above the first superdiagonal. -/
theorem rowArnoldiH_apply_of_lt_succ (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) {j : ℕ}
    {r c : Fin j} (h : (r : ℕ) + 1 < (c : ℕ)) : rowArnoldiH v M j r c = 0 := by
  rw [rowArnoldiH_def, Matrix.transpose_apply]
  exact Matrix.arnoldiH_apply_of_gt_succ Mᵀ (WithLp.toLp 2 v) h
/-- For every $j \in \mathbb{N}$, `(rowArnoldiH v M j)ᵀ` is upper Hessenberg. -/
theorem isUpperHessenberg_transpose_rowArnoldiH (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (j : ℕ) : (rowArnoldiH v M j)ᵀ.IsUpperHessenberg := by
  rw [rowArnoldiH_def, Matrix.transpose_transpose]
  exact Matrix.isUpperHessenberg_arnoldiH Mᵀ (WithLp.toLp 2 v) j
/-- Non-breakdown equivalence: for $1 \le j$, $\dim \mathcal{K}^j = j$ iff $v \ne 0$ and
$0 < h_{r+1, r+2}$ for $r + 1 < j$. -/
theorem finrank_rowKrylovSubspace_eq_iff_rowArnoldiSubdiag_pos {v : Fin n → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {j : ℕ} (hj : 1 ≤ j) :
    Module.finrank ℝ (rowKrylovSubspace v M j) = j ↔
      v ≠ 0 ∧ ∀ r : ℕ, r + 1 < j → 0 < rowArnoldiSubdiag v M r := by
  rw [finrank_rowKrylovSubspace_eq, Matrix.finrank_krylovSubspace_eq_iff_arnoldiSubdiag_pos hj]
  refine and_congr
    ⟨fun h hv ↦ h (by simp [hv]), fun hv h ↦ hv (congr_arg (WithLp.ofLp (p := 2)) h)⟩ ?_
  exact forall_congr' fun r ↦ imp_congr_right fun _ ↦ by rw [rowArnoldiSubdiag_def]
/-- Under $\dim \mathcal{K}^j(v, M) = j$, the first $j$ row Arnoldi vectors are orthonormal. -/
theorem orthonormal_rowArnoldiVec {v : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ} {j : ℕ}
    (hdim : Module.finrank ℝ (rowKrylovSubspace v M j) = j) :
    Orthonormal ℝ (fun r : Fin j ↦ WithLp.toLp 2 (rowArnoldiVec v M r)) :=
  Matrix.orthonormal_arnoldiVec (finrank_krylov_transpose_of_eq hdim)
/-- Under $\dim_{\mathbb{R}} \mathcal{K}^j(v, M) = j$, $Q_j Q_j^\top = I_j$. -/
theorem rowArnoldiQ_mul_transpose_self {v : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ} {j : ℕ}
    (hdim : Module.finrank ℝ (rowKrylovSubspace v M j) = j) :
    rowArnoldiQ v M j * (rowArnoldiQ v M j)ᵀ = 1 := by
  rw [rowArnoldiQ_def, Matrix.transpose_transpose]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.conjTranspose_arnoldiQ_mul_self (finrank_krylov_transpose_of_eq hdim)
/-- Under $\dim \mathcal{K}^j(v, M) = j$, the rows of `rowArnoldiQ v M j` span the Krylov space. -/
theorem rowSpan_rowArnoldiQ_eq_rowKrylovSubspace {v : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    {j : ℕ} (hdim : Module.finrank ℝ (rowKrylovSubspace v M j) = j) :
    Submodule.span ℝ (Set.range (rowArnoldiQ v M j)) = rowKrylovSubspace v M j := by
  have hmap := congr_arg (Submodule.map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)
    (Matrix.span_arnoldiVec_eq_krylovSubspace (finrank_krylov_transpose_of_eq hdim))
  rw [map_ofLp_krylovSubspace_transpose, Submodule.map_span, ← Set.range_comp] at hmap
  have hcomp : ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap ∘
      fun r : Fin j ↦ Matrix.arnoldiVec Mᵀ (WithLp.toLp 2 v) r) = rowArnoldiQ v M j := by
    ext r i; exact (rowArnoldiQ_apply v M j r i).symm
  rwa [hcomp] at hmap

/-- Unconditional row Arnoldi identity $H_j Q_j + h_{j, j+1} e_j q_{j+1}^\top = Q_j M$. -/
theorem rowArnoldiH_mul_rowArnoldiQ_add_eq (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (j : ℕ) :
    rowArnoldiH v M j * rowArnoldiQ v M j +
        rowArnoldiSubdiag v M (j - 1) •
          Matrix.vecMulVec (lastBasisVec j) (rowArnoldiVec v M j) =
      rowArnoldiQ v M j * M := by
  have hcol := congr_arg Matrix.transpose (Matrix.mul_arnoldiQ_eq Mᵀ (WithLp.toLp 2 v) j)
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_add,
    Matrix.transpose_mul, ← rowArnoldiQ_def, ← rowArnoldiH_def] at hcol
  rw [hcol]; congr 1; ext c i
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, lastBasisVec_apply, smul_eq_mul,
    Matrix.transpose_apply, Matrix.of_apply, ← rowArnoldiSubdiag_def, ← rowArnoldiVec_def,
    RCLike.ofReal_real_eq_id, id_eq]
  split_ifs <;> ring

/-- General non-breakdown $j$-step row Arnoldi relation ($1 \le j$,
$\dim_{\mathbb{R}} \mathcal{K}^j(v, M) = j$): $Q_j Q_j^\top = I_j$, $Q_j q_{j+1} = 0$, $H_j$ is
lower Hessenberg, and $H_j Q_j + (h_{j, j+1} e_j) q_{j+1}^\top = Q_j M$. -/
theorem rowArnoldi_relation_general {v : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ} {j : ℕ}
    (hj : 1 ≤ j) (hdim : Module.finrank ℝ (rowKrylovSubspace v M j) = j) :
    rowArnoldiQ v M j * (rowArnoldiQ v M j)ᵀ = 1 ∧
      rowArnoldiQ v M j *ᵥ rowArnoldiVec v M j = 0 ∧
      (rowArnoldiH v M j)ᵀ.IsUpperHessenberg ∧
      rowArnoldiH v M j * rowArnoldiQ v M j +
          Matrix.vecMulVec (rowArnoldiSubdiag v M (j - 1) • lastBasisVec j)
            (rowArnoldiVec v M j) =
        rowArnoldiQ v M j * M := by
  have hdec := (Matrix.isArnoldiDecomp_iff.mp
    (Matrix.isArnoldiDecomp_arnoldi hj (finrank_krylov_transpose_of_eq hdim))).2.1
  have horth : rowArnoldiQ v M j *ᵥ rowArnoldiVec v M j = 0 := by
    simpa [rowArnoldiQ_def, rowArnoldiVec_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.conjTranspose_eq_transpose_of_trivial] using congr_arg (WithLp.ofLp (p := 2)) hdec
  have hvec : Matrix.vecMulVec (rowArnoldiSubdiag v M (j - 1) • lastBasisVec j)
      (rowArnoldiVec v M j) =
      rowArnoldiSubdiag v M (j - 1) • Matrix.vecMulVec (lastBasisVec j) (rowArnoldiVec v M j) := by
    ext c i; simp [Matrix.vecMulVec_apply]
  exact ⟨rowArnoldiQ_mul_transpose_self hdim, horth,
    isUpperHessenberg_transpose_rowArnoldiH v M j,
    by rw [hvec, rowArnoldiH_mul_rowArnoldiQ_add_eq]⟩

/-- Strict-continuation row Arnoldi relation: when $1 \le j$,
$\dim_{\mathbb{R}} \mathcal{K}^j(v, M) = j$, and
$\mathcal{K}^j(v, M) < \mathcal{K}^{j+1}(v, M)$, we have $0 < h_{j, j+1}$, $\|q_{j+1}\|_2 = 1$,
orthonormality of $(q_1, \dots, q_{j+1})$, and $H_j Q_j + h_{j, j+1} e_j q_{j+1}^\top = Q_j M$. -/
theorem rowArnoldi_relation {v : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ} {j : ℕ}
    (hj : 1 ≤ j) (hdim : Module.finrank ℝ (rowKrylovSubspace v M j) = j)
    (hlt : rowKrylovSubspace v M j < rowKrylovSubspace v M (j + 1)) :
    0 < rowArnoldiSubdiag v M (j - 1) ∧
      ‖WithLp.toLp 2 (rowArnoldiVec v M j)‖ = 1 ∧
      Orthonormal ℝ (fun r : Fin (j + 1) ↦ WithLp.toLp 2 (rowArnoldiVec v M r)) ∧
      rowArnoldiH v M j * rowArnoldiQ v M j +
          rowArnoldiSubdiag v M (j - 1) •
            Matrix.vecMulVec (lastBasisVec j) (rowArnoldiVec v M j) =
        rowArnoldiQ v M j * M := by
  have hdim' := finrank_krylov_transpose_of_eq hdim
  have hlt' := (rowKrylovSubspace_lt_iff_krylovSubspace_lt v M j (j + 1)).mp hlt
  refine ⟨?_, ?_, Matrix.orthonormal_arnoldiVec_succ_of_krylovSubspace_lt hdim' hlt',
    rowArnoldiH_mul_rowArnoldiQ_add_eq v M j⟩
  · rw [rowArnoldiSubdiag_def]; exact Matrix.arnoldiSubdiag_pos_of_krylovSubspace_lt hj hdim' hlt'
  · rw [toLp_rowArnoldiVec]; exact Matrix.norm_arnoldiVec_eq_one_of_krylovSubspace_lt hdim' hlt'
/-- Strict-continuation row Arnoldi relation without an explicit dimension hypothesis:
$\mathcal{K}^j(v, M) < \mathcal{K}^{j+1}(v, M)$ ($1 \le j$) automatically implies
$\dim_{\mathbb{R}} \mathcal{K}^j(v, M) = j$. -/
theorem rowArnoldi_relation_of_lt {v : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ} {j : ℕ}
    (hj : 1 ≤ j) (hlt : rowKrylovSubspace v M j < rowKrylovSubspace v M (j + 1)) :
    0 < rowArnoldiSubdiag v M (j - 1) ∧
      ‖WithLp.toLp 2 (rowArnoldiVec v M j)‖ = 1 ∧
      Orthonormal ℝ (fun r : Fin (j + 1) ↦ WithLp.toLp 2 (rowArnoldiVec v M r)) ∧
      rowArnoldiH v M j * rowArnoldiQ v M j +
          rowArnoldiSubdiag v M (j - 1) •
            Matrix.vecMulVec (lastBasisVec j) (rowArnoldiVec v M j) =
        rowArnoldiQ v M j * M :=
  rowArnoldi_relation hj (finrank_rowKrylovSubspace_of_lt hlt).1 hlt
private lemma rowArnoldiRes_eq_zero_of_vec_eq_zero {v : Fin n → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {r : ℕ} (hvec : rowArnoldiVec v M r = 0) :
    rowArnoldiRes v M r = 0 := by
  rw [rowArnoldiRes_eq_innerRes_last]
  suffices ∀ k : Fin (r + 2), rowArnoldiInnerRes v M r k = 0 from this _
  intro k; induction k using Fin.induction with
  | zero => rw [rowArnoldiInnerRes_zero, hvec, Matrix.zero_vecMul]
  | succ i ih => rw [rowArnoldiInnerRes_succ, ih, zero_dotProduct, zero_smul, sub_zero]
private lemma rowArnoldiRes_eq_zero_of_le {v : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    {r m : ℕ} (hr : rowArnoldiRes v M r = 0) (hrm : r ≤ m) :
    rowArnoldiRes v M m = 0 := by
  induction m, hrm using Nat.le_induction with
  | base => exact hr
  | succ m _ ih =>
    refine rowArnoldiRes_eq_zero_of_vec_eq_zero ?_
    rw [rowArnoldiVec_succ, ih, smul_zero]
private lemma reduced_rowArnoldi_relation_of_finrank_eq {v : Fin n → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hdim : Module.finrank ℝ (rowKrylovSubspace v M j) = j)
    (heq : rowKrylovSubspace v M j = rowKrylovSubspace v M (j + 1)) :
    rowArnoldiSubdiag v M (j - 1) = 0 ∧
      rowArnoldiRes v M (j - 1) = 0 ∧
      rowArnoldiH v M j * rowArnoldiQ v M j = rowArnoldiQ v M j * M := by
  have heq' := (rowKrylovSubspace_eq_iff_krylovSubspace_eq v M (j + 1) j).mp heq.symm
  have hsub : rowArnoldiSubdiag v M (j - 1) = 0 := by
    rw [rowArnoldiSubdiag_def]
    exact (Matrix.krylovSubspace_succ_eq_self_iff_arnoldiSubdiag_eq_zero hj
      (finrank_krylov_transpose_of_eq hdim)).mp heq'
  have hrel := rowArnoldiH_mul_rowArnoldiQ_add_eq v M j
  rw [hsub, zero_smul, add_zero] at hrel
  exact ⟨hsub, rowArnoldiSubdiag_eq_zero_iff.mp hsub, hrel⟩

/-- Reduced row Arnoldi relation on a stabilized Krylov subspace: whenever $1 \le j$ and
$\mathcal{K}^j(v, M) = \mathcal{K}^{j+1}(v, M)$ (even after an earlier breakdown), we have
$h_{j, j+1} = 0$, $r_{j+1} = 0$, and $H_j Q_j = Q_j M$. -/
theorem reduced_rowArnoldi_relation {v : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ} {j : ℕ}
    (hj : 1 ≤ j) (heq : rowKrylovSubspace v M j = rowKrylovSubspace v M (j + 1)) :
    rowArnoldiSubdiag v M (j - 1) = 0 ∧
      rowArnoldiRes v M (j - 1) = 0 ∧
      rowArnoldiH v M j * rowArnoldiQ v M j = rowArnoldiQ v M j * M := by
  classical
  suffices hsub : rowArnoldiSubdiag v M (j - 1) = 0 by
    have hrel := rowArnoldiH_mul_rowArnoldiQ_add_eq v M j
    rw [hsub, zero_smul, add_zero] at hrel
    exact ⟨hsub, rowArnoldiSubdiag_eq_zero_iff.mp hsub, hrel⟩
  rcases eq_or_ne v 0 with rfl | hv
  · apply rowArnoldiSubdiag_eq_zero_iff.mpr
    refine rowArnoldiRes_eq_zero_of_le (r := 0) ?_ (Nat.zero_le _)
    exact rowArnoldiRes_eq_zero_of_vec_eq_zero (by rw [rowArnoldiVec_zero, smul_zero])
  · set d := Module.finrank ℝ (rowKrylovSubspace v M j)
    rcases lt_or_eq_of_le (finrank_rowKrylovSubspace_le v M j) with hd_lt | hd_eq
    · have hd_pos : 1 ≤ d := by
        rw [← finrank_rowKrylovSubspace_one_of_ne_zero hv M]
        exact Submodule.finrank_mono (rowKrylovSubspace_mono v M hj)
      have hstab_prev : rowKrylovSubspace v M (j - 1) = rowKrylovSubspace v M (j - 1 + 1) := by
        refine le_antisymm (rowKrylovSubspace_mono v M (Nat.le_succ _)) ?_
        by_contra hnot
        have hlt : rowKrylovSubspace v M (j - 1) < rowKrylovSubspace v M (j - 1 + 1) :=
          lt_of_le_of_ne (rowKrylovSubspace_mono v M (Nat.le_succ _)) fun h_eq ↦ hnot h_eq.ge
        have hfin := (finrank_rowKrylovSubspace_of_lt hlt).2
        rw [Nat.sub_add_cancel hj] at hfin; omega
      have hex : ∃ r : ℕ, 1 ≤ r ∧ rowKrylovSubspace v M r = rowKrylovSubspace v M (r + 1) :=
        ⟨j - 1, by omega, hstab_prev⟩
      let r := Nat.find hex
      have hr : 1 ≤ r ∧ rowKrylovSubspace v M r = rowKrylovSubspace v M (r + 1) := Nat.find_spec hex
      have hr_le : r ≤ j - 1 := Nat.find_min' hex ⟨by omega, hstab_prev⟩
      have hdim_r : Module.finrank ℝ (rowKrylovSubspace v M r) = r := by
        rcases eq_or_lt_of_le hr.1 with hr1_eq | hr1
        · rw [← hr1_eq]; exact finrank_rowKrylovSubspace_one_of_ne_zero hv M
        · have hnot_prev : ¬ (1 ≤ r - 1 ∧
              rowKrylovSubspace v M (r - 1) = rowKrylovSubspace v M (r - 1 + 1)) :=
            Nat.find_min hex (by omega)
          have hlt_prev : rowKrylovSubspace v M (r - 1) < rowKrylovSubspace v M (r - 1 + 1) :=
            lt_of_le_of_ne (rowKrylovSubspace_mono v M (Nat.le_succ _))
              fun heq' ↦ hnot_prev ⟨by omega, heq'⟩
          have hfin := (finrank_rowKrylovSubspace_of_lt hlt_prev).2
          rwa [Nat.sub_add_cancel hr.1] at hfin
      exact rowArnoldiSubdiag_eq_zero_iff.mpr
        (rowArnoldiRes_eq_zero_of_le
          (reduced_rowArnoldi_relation_of_finrank_eq hr.1 hdim_r hr.2).2.1 (by omega))
    · exact (reduced_rowArnoldi_relation_of_finrank_eq hj hd_eq heq).1

/-- Reduced row Arnoldi relation under `IsRowInvariant M (rowKrylovSubspace v M j)` ($1 \le j$). -/
theorem reduced_rowArnoldi_relation_of_isRowInvariant {v : Fin n → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hinv : IsRowInvariant M (rowKrylovSubspace v M j)) :
    rowArnoldiSubdiag v M (j - 1) = 0 ∧
      rowArnoldiRes v M (j - 1) = 0 ∧
      rowArnoldiH v M j * rowArnoldiQ v M j = rowArnoldiQ v M j * M :=
  reduced_rowArnoldi_relation hj ((isRowInvariant_rowKrylovSubspace_iff_succ_eq hj).mp hinv).symm
end RowArnoldi
/-! ### 3. MGS Inner-Loop Operation Count and Asymptotic Complexity -/
section InnerLoopComplexity

/-- The total number of inner-loop Modified Gram–Schmidt projections across $j$ outer steps of
`rowArnoldi` equals `Matrix.fullArnoldiInnerProdCount j`. -/
theorem rowArnoldi_innerLoop_count_eq_fullArnoldiInnerProdCount (j : ℕ) :
    ∑ r ∈ Finset.range j, Fintype.card (Fin (r + 1)) = Matrix.fullArnoldiInnerProdCount j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, Fintype.card_fin, Matrix.fullArnoldiInnerProdCount_succ]
/-- Closed-form triangular identity `2 * Matrix.fullArnoldiInnerProdCount j = j * (j + 1)`. -/
theorem two_mul_fullArnoldiInnerProdCount (j : ℕ) :
    2 * Matrix.fullArnoldiInnerProdCount j = j * (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Matrix.fullArnoldiInnerProdCount_succ, mul_add, ih]; ring
/-- Average number of inner-loop iterations per outer step across $j \ge 1$ outer steps of
`rowArnoldi`: $\frac{1}{j} \sum_{r=0}^{j-1} (r + 1) = \frac{j + 1}{2}$. -/
theorem rowArnoldi_avg_innerLoop_count {j : ℕ} (hj : 1 ≤ j) :
    ((∑ r ∈ Finset.range j, Fintype.card (Fin (r + 1)) : ℕ) : ℝ) / (j : ℝ) =
      ((j : ℝ) + 1) / 2 := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hj)
  rw [rowArnoldi_innerLoop_count_eq_fullArnoldiInnerProdCount]
  have hreal : (2 : ℝ) * (Matrix.fullArnoldiInnerProdCount j : ℝ) = (j : ℝ) * ((j : ℝ) + 1) := by
    exact_mod_cast two_mul_fullArnoldiInnerProdCount j
  field_simp [hj0]; linarith
/-- Quadratic asymptotic complexity $\sum_{r=0}^{j-1} (r + 1) = O(j^2)$ as $j \to \infty$ for the
Modified Gram–Schmidt inner-loop projection count. -/
theorem fullArnoldiInnerProdCount_isBigO_sq :
    (fun j : ℕ ↦ (Matrix.fullArnoldiInnerProdCount j : ℝ)) =O[Filter.atTop]
      fun j : ℕ ↦ (j : ℝ) ^ 2 := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun j ↦ ?_)
  have hnat : Matrix.fullArnoldiInnerProdCount j ≤ j ^ 2 := by
    have h2 := two_mul_fullArnoldiInnerProdCount j
    rcases Nat.eq_zero_or_pos j with rfl | hj <;> [simp; nlinarith]
  have hreal : (Matrix.fullArnoldiInnerProdCount j : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast hnat
  rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul, Real.norm_of_nonneg (sq_nonneg _)]

end InnerLoopComplexity

end Papers.arxiv_2508_02078
end
end
