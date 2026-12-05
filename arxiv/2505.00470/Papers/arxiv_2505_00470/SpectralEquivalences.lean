module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "On incomplete Gamma and Beta
   integrals", arXiv:2505.00470 (v1), https://arxiv.org/abs/2505.00470. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00470.MatrixNormalPDF

/-!
# Spectral Characterizations and Covariance Equivalences for Section 3

Formalization of Table 1 (`\label{tab: equivalent conditions}`, rows 1–4) and Proposition 3.2
(`\label{prop: sd}`, items 2–4, together with the exact projected-column covariance formula for
item 1) from Haoming Wang, *"On incomplete Gamma and Beta integrals"* (`arXiv:2505.00470`,
Section 3).

## Main declarations

* `Papers.arxiv_2505_00470.isTypeT1_iff_blockPrecision_diag_mulVec` — Table 1 row 1 (`T₁`).
* `Papers.arxiv_2505_00470.isTypeT1Half_iff_blockPrecision_mulVec` — Table 1 row 2 (`T_{1½}`).
* `Papers.arxiv_2505_00470.isTypeT2_iff_mulVec_kroneckerVec` — Table 1 row 3 (`T₂`).
* `Papers.arxiv_2505_00470.isTypeT3_iff_mulVec_kroneckerVec` — Table 1 row 4 (`T₃`).
* `Papers.arxiv_2505_00470.cov_rowVecMatrixNormalMeasure_proj` — exact projected-column
  covariance $\mathrm{Cov}((Zb)_i, (Zb')_{i'}) = b^\top (\varTheta^{-1})_{ii'} b'$.
* `Papers.arxiv_2505_00470.isTypeT1Half_iff_cov_proj_eq_zero` — Proposition 3.2 item 2.
* `Papers.arxiv_2505_00470.isTypeT2_iff_cov_biProj_eq_zero` — Proposition 3.2 item 3.
* `Papers.arxiv_2505_00470.isTypeT3_iff_cov_biProj_separable` — Proposition 3.2 item 4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Kronecker Matrix ENNReal RealInnerProductSpace

namespace Papers.arxiv_2505_00470

section OrthonormalLinearAlgebra

variable {n p : ℕ}

private theorem rankOneMat_mulVec {m : ℕ} (v w : Fin m → ℝ) :
    (rankOneMat v).mulVec w = (v ⬝ᵥ w) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, rankOneMat_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem rankOneMat_mul_rankOneMat {m : ℕ} (u v : Fin m → ℝ) :
    rankOneMat u * rankOneMat v = (u ⬝ᵥ v) • outerMat u v := by
  ext r s
  simp only [Matrix.mul_apply, rankOneMat_apply, Matrix.smul_apply, outerMat_apply, dotProduct,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => by ring

private theorem dotProduct_outerMat_mulVec {m : ℕ} (w u v z : Fin m → ℝ) :
    w ⬝ᵥ (outerMat u v).mulVec z = (w ⬝ᵥ u) * (v ⬝ᵥ z) := by
  simp only [dotProduct, Matrix.mulVec, outerMat_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

private theorem mul_rankOneMat_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    M * rankOneMat v = outerMat (M.mulVec v) v := by
  ext r s
  simp only [Matrix.mul_apply, rankOneMat_apply, outerMat_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem finsupp_quad_eq_dotProduct {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (u : ι →₀ ℝ) :
    (u.sum fun i xi => u.sum fun j xj => star xi * M i j * xj) =
      (u : ι → ℝ) ⬝ᵥ M.mulVec (u : ι → ℝ) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp [Finsupp.sum])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem posDef_dotProduct_mulVec_pos {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ M.mulVec x := by
  classical
  let u : ι →₀ ℝ := Finsupp.equivFunOnFinite.symm x
  have hu : u ≠ 0 := fun h0 => hx (by
    ext i
    simpa [u] using DFunLike.congr_fun h0 i)
  have hpos := hM.2 hu
  rwa [finsupp_quad_eq_dotProduct] at hpos

private theorem posDef_of_dotProduct_mulVec_pos {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hSymm : M.IsSymm)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M.mulVec x) :
    M.PosDef := by
  classical
  have hHerm : M.IsHermitian := by
    ext i j
    simpa using congrFun (congrFun hSymm i) j
  refine ⟨hHerm, fun u hu => ?_⟩
  rw [finsupp_quad_eq_dotProduct]
  exact hpos u (DFunLike.coe_injective.ne hu)

private theorem eq_sum_outerMat_of_isOrthonormalFamily
    (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) {b : Fin p → Fin p → ℝ}
    (hb : IsOrthonormalFamily b) :
    Θ = ∑ j : Fin p, ∑ j' : Fin p,
      (Matrix.of fun k l => b j ⬝ᵥ (blockPrecision Θ k l).mulVec (b j')) ⊗ₖ
        outerMat (b j) (b j') := by
  have hsum := sum_rankOneMat_eq_one hb
  ext ⟨k, u⟩ ⟨l, v⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.of_apply, dotProduct,
    Matrix.mulVec, blockPrecision_apply, outerMat_apply, Finset.mul_sum, Finset.sum_mul]
  have hrearr :
      (∑ j : Fin p, ∑ j' : Fin p, ∑ r : Fin p, ∑ s : Fin p,
        b j r * (Θ (k, r) (l, s) * b j' s) * (b j u * b j' v)) =
        ∑ r : Fin p, ∑ s : Fin p,
          Θ (k, r) (l, s) * ((∑ j : Fin p, b j u * b j r) * (∑ j' : Fin p, b j' v * b j' s)) := by
    rw [Finset.sum_comm]; conv_lhs => enter [2, j']; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; conv_lhs => enter [2, r]; rw [Finset.sum_comm]
    conv_lhs => enter [2, r, 2, j']; rw [Finset.sum_comm]
    conv_lhs => enter [2, r]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  rw [hrearr]
  have hdelta : ∀ a c : Fin p, ∑ j : Fin p, b j a * b j c = if a = c then 1 else 0 := fun a c => by
    simpa [Matrix.sum_apply, rankOneMat_apply, Matrix.one_apply] using congrFun (congrFun hsum a) c
  simp_rw [hdelta]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro s _ hsv; simp [Ne.symm hsv]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  · intro r _ hru; simp [Ne.symm hru]
  · intro hu; exact absurd (Finset.mem_univ u) hu

private theorem dotProduct_kroneckerVec (u u' : Fin n → ℝ) (v v' : Fin p → ℝ) :
    kroneckerVec u v ⬝ᵥ kroneckerVec u' v' = (u ⬝ᵥ u') * (v ⬝ᵥ v') := by
  simp only [dotProduct, kroneckerVec_apply, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

private theorem isOrthonormalFamily_kroneckerVec
    {a : Fin n → Fin n → ℝ} {b : Fin p → Fin p → ℝ}
    (ha : IsOrthonormalFamily a) (hb : IsOrthonormalFamily b) :
    ∀ ij ij' : Fin n × Fin p,
      kroneckerVec (a ij.1) (b ij.2) ⬝ᵥ kroneckerVec (a ij'.1) (b ij'.2) =
        if ij = ij' then 1 else 0 := by
  intro ⟨i, j⟩ ⟨i', j'⟩
  rw [dotProduct_kroneckerVec, ha i i', hb j j']
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

private theorem sum_kronecker_rankOneMat_eq_one
    {a : Fin n → Fin n → ℝ} {b : Fin p → Fin p → ℝ}
    (ha : IsOrthonormalFamily a) (hb : IsOrthonormalFamily b) :
    ∑ i : Fin n, ∑ j : Fin p, rankOneMat (a i) ⊗ₖ rankOneMat (b j) = 1 := by
  have hr := fun r s => congrFun (congrFun (sum_rankOneMat_eq_one ha) r) s
  have hu := fun u v => congrFun (congrFun (sum_rankOneMat_eq_one hb) u) v
  simp only [Matrix.sum_apply, rankOneMat_apply, Matrix.one_apply] at hr hu
  ext ⟨r, u⟩ ⟨s, v⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, rankOneMat_apply, Matrix.one_apply,
    Prod.mk.injEq]
  have hfact :
      (∑ i : Fin n, ∑ j : Fin p, a i r * a i s * (b j u * b j v)) =
        (∑ i : Fin n, a i r * a i s) * (∑ j : Fin p, b j u * b j v) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [hfact, hr r s, hu u v]
  by_cases hrs : r = s <;> by_cases huv : u = v <;> simp [hrs, huv]

private theorem mul_kronecker_rankOneMat_eq
    (M : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ)
    (u : Fin n → ℝ) (v : Fin p → ℝ) (c : ℝ)
    (hmul : M.mulVec (kroneckerVec u v) = c • kroneckerVec u v) :
    M * (rankOneMat u ⊗ₖ rankOneMat v) = c • (rankOneMat u ⊗ₖ rankOneMat v) := by
  ext ⟨r, s⟩ ⟨a, b⟩
  have hcol := congrFun hmul (r, s)
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, rankOneMat_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, kroneckerVec_apply, Pi.smul_apply] at hcol ⊢
  have h1 : (∑ x : Fin n × Fin p, M (r, s) x * (u x.1 * u a * (v x.2 * v b))) =
      (∑ x : Fin n × Fin p, M (r, s) x * kroneckerVec u v x) * (u a * v b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [kroneckerVec_apply u v x.1 x.2]
    ring
  rw [h1, hcol]
  ring

private theorem eq_sum_smul_rankOneMat_of_mulVec {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) {v : Fin m → Fin m → ℝ} {lam : Fin m → ℝ}
    (hv : IsOrthonormalFamily v) (hmul : ∀ j : Fin m, M.mulVec (v j) = lam j • v j) :
    M = ∑ j : Fin m, lam j • rankOneMat (v j) := by
  calc
    M = M * (1 : Matrix (Fin m) (Fin m) ℝ) := (Matrix.mul_one M).symm
    _ = M * ∑ j : Fin m, rankOneMat (v j) := by rw [sum_rankOneMat_eq_one hv]
    _ = ∑ j : Fin m, M * rankOneMat (v j) := Matrix.mul_sum _ _ _
    _ = ∑ j : Fin m, lam j • rankOneMat (v j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_rankOneMat_eq, hmul j]
          ext r s
          simp [outerMat_apply, rankOneMat_apply, mul_assoc]

private theorem posDef_eigen_decomp {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    ∃ (v : Fin m → Fin m → ℝ) (lam : Fin m → ℝ),
      IsOrthonormalFamily v ∧ (∀ j, 0 < lam j) ∧ M = ∑ j : Fin m, lam j • rankOneMat (v j) := by
  let hH := hM.isHermitian
  have hv : IsOrthonormalFamily (fun j => (hH.eigenvectorBasis j).ofLp) := by
    intro i j
    have horth := (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at horth
    simpa [star_trivial] using horth
  exact ⟨fun j => (hH.eigenvectorBasis j).ofLp, hH.eigenvalues, hv,
    fun j => hM.eigenvalues_pos j,
    eq_sum_smul_rankOneMat_of_mulVec M hv (fun j => hH.mulVec_eigenvectorBasis j)⟩

private theorem posDef_of_sum_smul_rankOneMat {m : ℕ}
    {v : Fin m → Fin m → ℝ} {lam : Fin m → ℝ}
    (hv : IsOrthonormalFamily v) (hlam : ∀ j, 0 < lam j) :
    (∑ j : Fin m, lam j • rankOneMat (v j)).PosDef := by
  let M : Matrix (Fin m) (Fin m) ℝ := ∑ j : Fin m, lam j • rankOneMat (v j)
  refine posDef_of_dotProduct_mulVec_pos
    (by ext r s; simp [Matrix.sum_apply, rankOneMat_apply, mul_comm]) fun x hx => ?_
  have hquad : x ⬝ᵥ M.mulVec x = ∑ j : Fin m, lam j * (v j ⬝ᵥ x) ^ 2 := by
    simp only [M, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hvj : x ⬝ᵥ (rankOneMat (v j)).mulVec x = (v j ⬝ᵥ x) ^ 2 := by
      rw [← outerMat_self, dotProduct_outerMat_mulVec, dotProduct_comm x (v j), sq]
    rw [hvj]
  rw [hquad]
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ lam j * (v j ⬝ᵥ x) ^ 2 :=
    fun j _ => mul_nonneg (hlam j).le (sq_nonneg _)
  by_contra hle
  push Not at hle
  have hzero := le_antisymm hle (Finset.sum_nonneg hnonneg)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hzero
  have hvx : ∀ j : Fin m, v j ⬝ᵥ x = 0 := fun j => by
    rcases mul_eq_zero.mp (hzero j (Finset.mem_univ j)) with h0 | h0
    · exact absurd h0 (hlam j).ne'
    · exact sq_eq_zero_iff.mp h0
  apply hx
  calc
    x = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec x := (Matrix.one_mulVec x).symm
    _ = (∑ j : Fin m, rankOneMat (v j)).mulVec x := by rw [sum_rankOneMat_eq_one hv]
    _ = ∑ j : Fin m, (rankOneMat (v j)).mulVec x := Matrix.sum_mulVec Finset.univ _ _
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [rankOneMat_mulVec, hvx j, zero_smul]

private theorem inv_sum_smul_rankOneMat {m : ℕ}
    {v : Fin m → Fin m → ℝ} {lam : Fin m → ℝ}
    (hv : IsOrthonormalFamily v) (hlam : ∀ j, 0 < lam j) :
    (∑ j : Fin m, lam j • rankOneMat (v j))⁻¹ =
      ∑ j : Fin m, (lam j)⁻¹ • rankOneMat (v j) := by
  have hmul :
      (∑ j : Fin m, lam j • rankOneMat (v j)) *
        (∑ j : Fin m, (lam j)⁻¹ • rankOneMat (v j)) = 1 := by
    rw [Matrix.sum_mul]
    have hdiag : ∀ j : Fin m,
        (lam j • rankOneMat (v j)) * (∑ j' : Fin m, (lam j')⁻¹ • rankOneMat (v j')) =
          rankOneMat (v j) := by
      intro j
      rw [Matrix.mul_sum, Finset.sum_eq_single j]
      · rw [Matrix.smul_mul, Matrix.mul_smul, rankOneMat_mul_rankOneMat, hv j j]
        simp [smul_smul, mul_inv_cancel₀ (hlam j).ne']
      · intro j' _ hne
        rw [Matrix.smul_mul, Matrix.mul_smul, rankOneMat_mul_rankOneMat, hv j j']
        simp [Ne.symm hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hdiag]
    exact sum_rankOneMat_eq_one hv
  exact Matrix.inv_eq_right_inv hmul

private theorem mulVec_eq_smul_of_orthonormal_orth {m : ℕ}
    {e : Fin m → Fin m → ℝ} (he : IsOrthonormalFamily e)
    (M : Matrix (Fin m) (Fin m) ℝ) (k' : Fin m) :
    (∃ c : ℝ, M.mulVec (e k') = c • e k') ↔
      ∀ k : Fin m, k ≠ k' → e k ⬝ᵥ M.mulVec (e k') = 0 := by
  constructor
  · rintro ⟨c, hc⟩ k hne
    rw [hc, dotProduct_smul, he k k', ite_eq_right hne, smul_eq_mul, mul_zero]
  · intro horth
    refine ⟨e k' ⬝ᵥ M.mulVec (e k'), ?_⟩
    calc
      M.mulVec (e k') = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec (M.mulVec (e k')) :=
        (Matrix.one_mulVec _).symm
      _ = (∑ k : Fin m, rankOneMat (e k)).mulVec (M.mulVec (e k')) := by
            rw [sum_rankOneMat_eq_one he]
      _ = ∑ k : Fin m, (rankOneMat (e k)).mulVec (M.mulVec (e k')) :=
            Matrix.sum_mulVec Finset.univ _ _
      _ = ∑ k : Fin m, (e k ⬝ᵥ M.mulVec (e k')) • e k := Finset.sum_congr rfl fun k _ =>
            rankOneMat_mulVec (e k) (M.mulVec (e k'))
      _ = (e k' ⬝ᵥ M.mulVec (e k')) • e k' := by
            rw [Finset.sum_eq_single k']
            · intro k _ hne; rw [horth k hne, zero_smul]
            · intro hk; exact absurd (Finset.mem_univ k') hk

private theorem kronecker_mulVec_kroneckerVec
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin p) (Fin p) ℝ)
    (u : Fin n → ℝ) (v : Fin p → ℝ) :
    (A ⊗ₖ B).mulVec (kroneckerVec u v) = kroneckerVec (A.mulVec u) (B.mulVec v) := by
  ext ⟨k, l⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, kroneckerVec_apply,
    Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

private theorem mulVec_kroneckerVec_eq_smul_of_orth
    {a : Fin n → Fin n → ℝ} {b : Fin p → Fin p → ℝ}
    (ha : IsOrthonormalFamily a) (hb : IsOrthonormalFamily b)
    (M : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) (i' : Fin n) (j' : Fin p)
    (horth : ∀ (i : Fin n) (j : Fin p), (i, j) ≠ (i', j') →
      kroneckerVec (a i) (b j) ⬝ᵥ M.mulVec (kroneckerVec (a i') (b j')) = 0) :
    M.mulVec (kroneckerVec (a i') (b j')) =
      (kroneckerVec (a i') (b j') ⬝ᵥ M.mulVec (kroneckerVec (a i') (b j'))) •
        kroneckerVec (a i') (b j') := by
  let w := M.mulVec (kroneckerVec (a i') (b j'))
  have hterm : ∀ i j,
      (rankOneMat (a i) ⊗ₖ rankOneMat (b j)).mulVec w =
        (kroneckerVec (a i) (b j) ⬝ᵥ w) • kroneckerVec (a i) (b j) := by
    intro i j
    ext ⟨r, u⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, rankOneMat_apply,
      kroneckerVec_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  calc
    w = (1 : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ).mulVec w := (Matrix.one_mulVec w).symm
    _ = (∑ i : Fin n, ∑ j : Fin p, rankOneMat (a i) ⊗ₖ rankOneMat (b j)).mulVec w := by
          rw [sum_kronecker_rankOneMat_eq_one ha hb]
    _ = ∑ i : Fin n, ∑ j : Fin p,
          (kroneckerVec (a i) (b j) ⬝ᵥ w) • kroneckerVec (a i) (b j) := by
          simp_rw [Matrix.sum_mulVec, hterm]
    _ = (kroneckerVec (a i') (b j') ⬝ᵥ w) • kroneckerVec (a i') (b j') := by
          rw [Finset.sum_eq_single i']
          · rw [Finset.sum_eq_single j']
            · intro j _ hj; rw [horth i' j (by simp [hj]), zero_smul]
            · intro hj; exact absurd (Finset.mem_univ j') hj
          · intro i _ hi
            exact Finset.sum_eq_zero fun j _ => by rw [horth i j (by simp [hi]), zero_smul]
          · intro hi; exact absurd (Finset.mem_univ i') hi

end OrthonormalLinearAlgebra

section TableOneEquivalences

variable {n p : ℕ}

/-- **Table 1 row 1**: $\varTheta$ is of type $T_1$ iff $\varTheta$ is positive definite and there
exists an orthonormal basis $\{b_j\}_{j=1}^p$ of $\mathbb{R}^p$ consisting of common eigenvectors
of every diagonal block $\varTheta_{kk}$. -/
theorem isTypeT1_iff_blockPrecision_diag_mulVec
    (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) :
    IsTypeT1 Θ ↔
      Θ.PosDef ∧
        ∃ (b : Fin p → Fin p → ℝ) (d : Fin p → Fin n → ℝ),
          IsOrthonormalFamily b ∧
          ∀ (k : Fin n) (j : Fin p),
            (blockPrecision Θ k k).mulVec (b j) = d j k • b j := by
  constructor
  · intro hΘ
    obtain ⟨b, A, hb, _, _, hmul⟩ := hΘ.blockPrecision_diag_mulVec
    exact ⟨hΘ.1, b, fun j k => A j j k k, hb, hmul⟩
  · rintro ⟨hΘ, b, d, hb, hmul⟩
    refine ⟨hΘ, b, fun j j' => Matrix.of fun k l => b j ⬝ᵥ (blockPrecision Θ k l).mulVec (b j'),
      hb, fun _ _ _ _ => rfl, ?_, eq_sum_outerMat_of_isOrthonormalFamily Θ hb⟩
    intro j j' k hne
    simp only [Matrix.of_apply, hmul k j', dotProduct_smul, hb j j', ite_eq_right hne,
      smul_eq_mul, mul_zero]

/-- **Table 1 row 2**: $\varTheta$ is of type $T_{1\frac{1}{2}}$ iff $\varTheta$ is positive
definite and there exists an orthonormal basis $\{b_j\}_{j=1}^p$ of $\mathbb{R}^p$ consisting of
common eigenvectors of every block $\varTheta_{kl}$. -/
theorem isTypeT1Half_iff_blockPrecision_mulVec
    (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) :
    IsTypeT1Half Θ ↔
      Θ.PosDef ∧
        ∃ (b : Fin p → Fin p → ℝ) (A : Fin p → Matrix (Fin n) (Fin n) ℝ),
          IsOrthonormalFamily b ∧
          ∀ (k l : Fin n) (j : Fin p),
            (blockPrecision Θ k l).mulVec (b j) = A j k l • b j := by
  constructor
  · intro hΘ
    obtain ⟨b, A, hb, _, hmul⟩ := hΘ.blockPrecision_mulVec
    exact ⟨hΘ.1, b, A, hb, hmul⟩
  · rintro ⟨hΘ, b, A, hb, hmul⟩
    have hA : ∀ j k l, A j k l = b j ⬝ᵥ (blockPrecision Θ k l).mulVec (b j) := by
      intro j k l
      rw [hmul k l j, dotProduct_smul, hb j j]; simp
    refine ⟨hΘ, b, A, hb, hA, ?_⟩
    rw [eq_sum_outerMat_of_isOrthonormalFamily Θ hb]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · have hAj : (Matrix.of fun k l => b j ⬝ᵥ (blockPrecision Θ k l).mulVec (b j)) = A j := by
        ext k l; exact (hA j k l).symm
      rw [hAj, outerMat_self]
    · intro j' _ hne
      have h0 : (Matrix.of fun k l => b j ⬝ᵥ (blockPrecision Θ k l).mulVec (b j')) = 0 := by
        ext k l
        simp only [Matrix.of_apply, Matrix.zero_apply, hmul k l j', dotProduct_smul, hb j j',
          ite_eq_right (Ne.symm hne), smul_eq_mul, mul_zero]
      rw [h0, Matrix.zero_kronecker]
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Table 1 row 3**: $\varTheta$ is of type $T_2$ iff $\varTheta$ is positive definite and
admits a Kronecker orthonormal eigenbasis $\{a_i \otimes b_j\}$. -/
theorem isTypeT2_iff_mulVec_kroneckerVec
    (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) :
    IsTypeT2 Θ ↔
      Θ.PosDef ∧
        ∃ (a : Fin n → Fin n → ℝ) (b : Fin p → Fin p → ℝ) (γ : Fin n → Fin p → ℝ),
          IsOrthonormalFamily a ∧ IsOrthonormalFamily b ∧
          ∀ (i : Fin n) (j : Fin p),
            Θ.mulVec (kroneckerVec (a i) (b j)) = γ i j • kroneckerVec (a i) (b j) := by
  constructor
  · intro hΘ
    obtain ⟨a, b, γ, ha, hb, hmul⟩ := hΘ.mulVec_kroneckerVec
    exact ⟨hΘ.1, a, b, γ, ha, hb, hmul⟩
  · rintro ⟨hΘ, a, b, γ, ha, hb, hmul⟩
    refine ⟨hΘ, a, b, γ, ha, hb, ?_⟩
    calc
      Θ = Θ * (1 : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) := (Matrix.mul_one Θ).symm
      _ = Θ * ∑ i : Fin n, ∑ j : Fin p, rankOneMat (a i) ⊗ₖ rankOneMat (b j) := by
            rw [sum_kronecker_rankOneMat_eq_one ha hb]
      _ = ∑ i : Fin n, ∑ j : Fin p, Θ * (rankOneMat (a i) ⊗ₖ rankOneMat (b j)) := by
            simp_rw [Matrix.mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin p, γ i j • (rankOneMat (a i) ⊗ₖ rankOneMat (b j)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              mul_kronecker_rankOneMat_eq Θ (a i) (b j) (γ i j) (hmul i j)

/-- **Table 1 row 4**: $\varTheta$ is of type $T_3$ iff $\varTheta$ is positive definite and there
exist orthonormal bases $\{a_i\}_{i=1}^n$ and $\{b_j\}_{j=1}^p$ and positive scalars
$\{\alpha_i\}, \{\beta_j\}$ such that $a_i \otimes b_j$ is an eigenvector of $\varTheta$ with
eigenvalue $\alpha_i \beta_j$. -/
theorem isTypeT3_iff_mulVec_kroneckerVec
    (Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) :
    IsTypeT3 Θ ↔
      Θ.PosDef ∧
        ∃ (a : Fin n → Fin n → ℝ) (b : Fin p → Fin p → ℝ)
          (α : Fin n → ℝ) (β : Fin p → ℝ),
          IsOrthonormalFamily a ∧ IsOrthonormalFamily b ∧
          (∀ i, 0 < α i) ∧ (∀ j, 0 < β j) ∧
          ∀ (i : Fin n) (j : Fin p),
            Θ.mulVec (kroneckerVec (a i) (b j)) = (α i * β j) • kroneckerVec (a i) (b j) := by
  constructor
  · rintro ⟨Φ, Ψ, hΦ, hΨ, rfl⟩
    obtain ⟨a, α, ha, hα, hΦinv⟩ := posDef_eigen_decomp hΦ.inv
    obtain ⟨b, β, hb, hβ, hΨinv⟩ := posDef_eigen_decomp hΨ.inv
    refine ⟨hΦ.inv.kronecker hΨ.inv, a, b, α, β, ha, hb, hα, hβ, fun i j => ?_⟩
    have hΦa : Φ⁻¹.mulVec (a i) = α i • a i := by
      simp only [hΦinv, Matrix.sum_mulVec, Matrix.smul_mulVec, rankOneMat_mulVec]
      rw [Finset.sum_eq_single i]
      · rw [ha i i]; simp
      · intro r _ hri; rw [ha r i, ite_eq_right hri]; simp
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hΨb : Ψ⁻¹.mulVec (b j) = β j • b j := by
      simp only [hΨinv, Matrix.sum_mulVec, Matrix.smul_mulVec, rankOneMat_mulVec]
      rw [Finset.sum_eq_single j]
      · rw [hb j j]; simp
      · intro r _ hrj; rw [hb r j, ite_eq_right hrj]; simp
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [kronecker_mulVec_kroneckerVec, hΦa, hΨb]
    ext ⟨r, u⟩; simp [kroneckerVec_apply, mul_assoc, mul_left_comm]
  · rintro ⟨_, a, b, α, β, ha, hb, hα, hβ, hmul⟩
    let Φ : Matrix (Fin n) (Fin n) ℝ := ∑ i : Fin n, (α i)⁻¹ • rankOneMat (a i)
    let Ψ : Matrix (Fin p) (Fin p) ℝ := ∑ j : Fin p, (β j)⁻¹ • rankOneMat (b j)
    have hΦ : Φ.PosDef := posDef_of_sum_smul_rankOneMat ha fun i => inv_pos.mpr (hα i)
    have hΨ : Ψ.PosDef := posDef_of_sum_smul_rankOneMat hb fun j => inv_pos.mpr (hβ j)
    refine ⟨Φ, Ψ, hΦ, hΨ, ?_⟩
    have hΦinv : Φ⁻¹ = ∑ i : Fin n, α i • rankOneMat (a i) := by
      simpa [Φ, inv_inv] using inv_sum_smul_rankOneMat ha fun i => inv_pos.mpr (hα i)
    have hΨinv : Ψ⁻¹ = ∑ j : Fin p, β j • rankOneMat (b j) := by
      simpa [Ψ, inv_inv] using inv_sum_smul_rankOneMat hb fun j => inv_pos.mpr (hβ j)
    calc
      Θ = Θ * (1 : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) := (Matrix.mul_one Θ).symm
      _ = Θ * ∑ i : Fin n, ∑ j : Fin p, rankOneMat (a i) ⊗ₖ rankOneMat (b j) := by
            rw [sum_kronecker_rankOneMat_eq_one ha hb]
      _ = ∑ i : Fin n, ∑ j : Fin p, Θ * (rankOneMat (a i) ⊗ₖ rankOneMat (b j)) := by
            simp_rw [Matrix.mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin p, (α i * β j) • (rankOneMat (a i) ⊗ₖ rankOneMat (b j)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              mul_kronecker_rankOneMat_eq Θ (a i) (b j) (α i * β j) (hmul i j)
      _ = Φ⁻¹ ⊗ₖ Ψ⁻¹ := by
            ext ⟨r, u⟩ ⟨s, v⟩
            simp only [hΦinv, hΨinv, Matrix.sum_apply, Matrix.smul_apply, Matrix.kronecker_apply,
              smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end TableOneEquivalences

section PropositionCovarianceEquivalences

variable {n p : ℕ}

/-- Exact covariance of projected entries $(Z b)_i$ and $(Z b')_{i'}$ under
`rowVecMatrixNormalMeasure Θ`:
$\mathrm{Cov}((Z b)_i, (Z b')_{i'}) = b^\top (\varTheta^{-1})_{ii'} b'$. -/
theorem cov_rowVecMatrixNormalMeasure_proj
    {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ} (hΘ : Θ.PosDef)
    (i i' : Fin n) (b b' : Fin p → ℝ) :
    cov[fun Z : Matrix (Fin n) (Fin p) ℝ => (Z.mulVec b) i,
        fun Z : Matrix (Fin n) (Fin p) ℝ => (Z.mulVec b') i';
        rowVecMatrixNormalMeasure Θ] =
      b ⬝ᵥ (blockPrecision Θ⁻¹ i i').mulVec b' := by
  have heq1 : (fun Z : Matrix (Fin n) (Fin p) ℝ => (Z.mulVec b) i) =
      fun Z => Pi.single i (1 : ℝ) ⬝ᵥ Z.mulVec b := by
    funext Z; simp [dotProduct, Pi.single_apply]
  have heq2 : (fun Z : Matrix (Fin n) (Fin p) ℝ => (Z.mulVec b') i') =
      fun Z => Pi.single i' (1 : ℝ) ⬝ᵥ Z.mulVec b' := by
    funext Z; simp [dotProduct, Pi.single_apply]
  rw [heq1, heq2, cov_rowVecMatrixNormalMeasure_biProj hΘ]
  simp only [dotProduct, Matrix.mulVec, kroneckerVec_apply, blockPrecision_apply,
    Fintype.sum_prod_type, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun u _ => ?_
    simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single i']
    · congr 1; exact Finset.sum_congr rfl fun v _ => by simp
    · intro l _ hl; simp [hl]
    · intro hi'; exact absurd (Finset.mem_univ i') hi'
  · intro k _ hk; simp [hk]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem isTypeT1Half_inv_of_isTypeT1Half
    {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ} (hΘ : IsTypeT1Half Θ) :
    IsTypeT1Half Θ⁻¹ := by
  obtain ⟨hPos, b, A, hb, hA, hdecomp⟩ := hΘ
  have hA_pos : ∀ j : Fin p, (A j).PosDef := by
    intro j
    have hSymm : (A j).IsSymm := by
      ext k l
      simp only [Matrix.transpose_apply, hA j l k, hA j k l, dotProduct, Matrix.mulVec,
        blockPrecision_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hΘsym : Θ (l, v) (k, u) = Θ (k, u) (l, v) := by
        simpa [Matrix.IsSymm] using congrFun (congrFun hPos.isHermitian.isSymm (k, u)) (l, v)
      rw [hΘsym]; ring
    refine posDef_of_dotProduct_mulVec_pos hSymm fun u hu => ?_
    let v : Fin n × Fin p → ℝ := kroneckerVec u (b j)
    have hv_ne : v ≠ 0 := by
      intro hv0; apply hu; ext k
      have h1 : u k = ∑ s : Fin p, v (k, s) * b j s := by
        have hbjj : b j ⬝ᵥ b j = 1 := by simpa using hb j j
        calc
          u k = u k * (b j ⬝ᵥ b j) := by rw [hbjj, mul_one]
          _ = ∑ s : Fin p, v (k, s) * b j s := by
                simp only [v, kroneckerVec_apply, dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun s _ => by ring
      rw [h1, hv0]; simp
    have hmulv : Θ.mulVec v = kroneckerVec ((A j).mulVec u) (b j) := by
      simp only [v, hdecomp, Matrix.sum_mulVec, kronecker_mulVec_kroneckerVec, rankOneMat_mulVec]
      rw [Finset.sum_eq_single j]
      · rw [hb j j]; simp
      · intro r _ hrj
        rw [hb r j, ite_eq_right hrj]
        ext ⟨k, s⟩
        simp [kroneckerVec_apply]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hquad : v ⬝ᵥ Θ.mulVec v = u ⬝ᵥ (A j).mulVec u := by
      rw [hmulv, dotProduct_kroneckerVec, hb j j]; simp
    rw [← hquad]
    exact posDef_dotProduct_mulVec_pos hPos hv_ne
  let S : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ := ∑ j : Fin p, (A j)⁻¹ ⊗ₖ rankOneMat (b j)
  have hmul : Θ * S = 1 := by
    rw [hdecomp, Matrix.sum_mul]
    have hterm : ∀ j j' : Fin p,
        (A j ⊗ₖ rankOneMat (b j)) * ((A j')⁻¹ ⊗ₖ rankOneMat (b j')) =
          if j = j' then (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ rankOneMat (b j) else 0 := by
      intro j j'
      rw [← Matrix.mul_kronecker_mul, rankOneMat_mul_rankOneMat, hb j j']
      by_cases hjj' : j = j'
      · subst hjj'; simp [Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ (hA_pos j).det_pos.ne')]
      · simp [hjj']
    have hrow : ∀ j : Fin p,
        (A j ⊗ₖ rankOneMat (b j)) * S = (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ rankOneMat (b j) := by
      intro j
      simp only [S, Matrix.mul_sum, hterm]
      simp
    simp_rw [hrow]
    ext ⟨r, u⟩ ⟨s, v⟩
    have hsum1 := congrFun (congrFun (sum_rankOneMat_eq_one hb) u) v
    simp only [Matrix.sum_apply, rankOneMat_apply, Matrix.one_apply] at hsum1
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, rankOneMat_apply, Matrix.one_apply,
      Prod.mk.injEq]
    by_cases hrs : r = s
    · subst hrs; simpa using hsum1
    · simp [hrs]
  have hΘinv : Θ⁻¹ = S := Matrix.inv_eq_right_inv hmul
  rw [isTypeT1Half_iff_blockPrecision_mulVec]
  refine ⟨hPos.inv, b, fun j => (A j)⁻¹, hb, fun k l j => ?_⟩
  rw [hΘinv]
  have hblk : blockPrecision S k l = ∑ r : Fin p, (A r)⁻¹ k l • rankOneMat (b r) := by
    ext u v; simp [S, blockPrecision_apply, Matrix.sum_apply]
  rw [hblk, Matrix.sum_mulVec, Finset.sum_eq_single j]
  · rw [Matrix.smul_mulVec, rankOneMat_mulVec, hb j j]; simp
  · intro r _ hrj; rw [Matrix.smul_mulVec, rankOneMat_mulVec, hb r j, ite_eq_right hrj]; simp
  · intro hj; exact absurd (Finset.mem_univ j) hj

private theorem isTypeT2_inv_of_isTypeT2
    {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ} (hΘ : IsTypeT2 Θ) :
    IsTypeT2 Θ⁻¹ := by
  obtain ⟨hPos, a, b, γ, ha, hb, hdecomp⟩ := hΘ
  have heig : ∀ i j, Θ.mulVec (kroneckerVec (a i) (b j)) = γ i j • kroneckerVec (a i) (b j) := by
    intro i j
    rw [hdecomp]
    simp_rw [Matrix.sum_mulVec, Matrix.smul_mulVec, kronecker_mulVec_kroneckerVec,
      rankOneMat_mulVec]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [ha i i, hb j j]; simp
      · intro r _ hrj
        rw [hb r j, ite_eq_right hrj]
        ext ⟨k, s⟩
        simp [kroneckerVec_apply]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro q _ hqi
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [ha q i, ite_eq_right hqi]
      ext ⟨k, s⟩
      simp [kroneckerVec_apply]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hγ_pos : ∀ i j, 0 < γ i j := by
    intro i j
    let v := kroneckerVec (a i) (b j)
    have hv_norm : v ⬝ᵥ v = 1 := by
      simpa [v] using isOrthonormalFamily_kroneckerVec ha hb (i, j) (i, j)
    have hv_ne : v ≠ 0 := fun h0 => zero_ne_one (by rwa [h0, dotProduct_zero] at hv_norm)
    have hquad : v ⬝ᵥ Θ.mulVec v = γ i j := by
      rw [heig i j, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
    rw [← hquad]
    exact posDef_dotProduct_mulVec_pos hPos hv_ne
  let S : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ :=
    ∑ i : Fin n, ∑ j : Fin p, (γ i j)⁻¹ • (rankOneMat (a i) ⊗ₖ rankOneMat (b j))
  have hmul : Θ * S = 1 := by
    rw [← sum_kronecker_rankOneMat_eq_one ha hb, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, mul_kronecker_rankOneMat_eq Θ (a i) (b j) (γ i j) (heig i j), smul_smul,
      inv_mul_cancel₀ (hγ_pos i j).ne', one_smul]
  exact ⟨hPos.inv, a, b, fun i j => (γ i j)⁻¹, ha, hb, Matrix.inv_eq_right_inv hmul⟩

/-- **Proposition 3.2 item 2**: for positive definite $\varTheta$, $\varTheta$ is of type
$T_{1\frac{1}{2}}$ iff there exists an orthonormal basis $\{b_j\}_{j=1}^p$ of $\mathbb{R}^p$
such that the projected columns $Z b_j$ have zero covariance across $j \neq j'$. -/
theorem isTypeT1Half_iff_cov_proj_eq_zero
    {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ} (hΘ : Θ.PosDef) :
    IsTypeT1Half Θ ↔
      ∃ (b : Fin p → Fin p → ℝ),
        IsOrthonormalFamily b ∧
        ∀ (i i' : Fin n) (j j' : Fin p), j ≠ j' →
          cov[fun Z : Matrix (Fin n) (Fin p) ℝ => (Z.mulVec (b j)) i,
              fun Z : Matrix (Fin n) (Fin p) ℝ => (Z.mulVec (b j')) i';
              rowVecMatrixNormalMeasure Θ] = 0 := by
  constructor
  · intro hT1H
    obtain ⟨_, b, A, hb, hmul⟩ :=
      (isTypeT1Half_iff_blockPrecision_mulVec Θ⁻¹).mp (isTypeT1Half_inv_of_isTypeT1Half hT1H)
    refine ⟨b, hb, fun i i' j j' hne => ?_⟩
    rw [cov_rowVecMatrixNormalMeasure_proj hΘ, hmul i i' j', dotProduct_smul, hb j j',
      ite_eq_right hne, smul_eq_mul, mul_zero]
  · rintro ⟨b, hb, hcov⟩
    have hT1H_inv : IsTypeT1Half Θ⁻¹ := by
      rw [isTypeT1Half_iff_blockPrecision_mulVec]
      refine ⟨hΘ.inv, b, fun j i i' => b j ⬝ᵥ (blockPrecision Θ⁻¹ i i').mulVec (b j), hb, ?_⟩
      intro i i' j'
      have horth : ∀ j : Fin p, j ≠ j' → b j ⬝ᵥ (blockPrecision Θ⁻¹ i i').mulVec (b j') = 0 :=
        fun j hne => by simpa [cov_rowVecMatrixNormalMeasure_proj hΘ] using hcov i i' j j' hne
      obtain ⟨c, hc⟩ :=
        (mulVec_eq_smul_of_orthonormal_orth hb (blockPrecision Θ⁻¹ i i') j').mpr horth
      have hc_eq : c = b j' ⬝ᵥ (blockPrecision Θ⁻¹ i i').mulVec (b j') := by
        rw [hc, dotProduct_smul, hb j' j']; simp
      dsimp only; rwa [← hc_eq]
    have hinv2 := isTypeT1Half_inv_of_isTypeT1Half hT1H_inv
    rwa [Matrix.nonsing_inv_nonsing_inv Θ (IsUnit.mk0 _ hΘ.det_pos.ne')] at hinv2

/-- **Proposition 3.2 item 3**: for positive definite $\varTheta$, $\varTheta$ is of type $T_2$
iff there exist orthonormal bases $\{a_i\}_{i=1}^n$ and $\{b_j\}_{j=1}^p$ such that the
bi-projected coordinates $a_i^\top Z b_j$ are pairwise uncorrelated for $(i, j) \neq (i', j')$. -/
theorem isTypeT2_iff_cov_biProj_eq_zero
    {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ} (hΘ : Θ.PosDef) :
    IsTypeT2 Θ ↔
      ∃ (a : Fin n → Fin n → ℝ) (b : Fin p → Fin p → ℝ),
        IsOrthonormalFamily a ∧ IsOrthonormalFamily b ∧
        ∀ (i i' : Fin n) (j j' : Fin p), (i, j) ≠ (i', j') →
          cov[fun Z : Matrix (Fin n) (Fin p) ℝ => a i ⬝ᵥ Z.mulVec (b j),
              fun Z : Matrix (Fin n) (Fin p) ℝ => a i' ⬝ᵥ Z.mulVec (b j');
              rowVecMatrixNormalMeasure Θ] = 0 := by
  constructor
  · intro hT2
    obtain ⟨_, a, b, γ, ha, hb, hmul⟩ :=
      (isTypeT2_iff_mulVec_kroneckerVec Θ⁻¹).mp (isTypeT2_inv_of_isTypeT2 hT2)
    refine ⟨a, b, ha, hb, fun i i' j j' hne => ?_⟩
    rw [cov_rowVecMatrixNormalMeasure_biProj hΘ, hmul i' j', dotProduct_smul,
      isOrthonormalFamily_kroneckerVec ha hb (i, j) (i', j'), ite_eq_right hne,
      smul_eq_mul, mul_zero]
  · rintro ⟨a, b, ha, hb, hcov⟩
    have hT2_inv : IsTypeT2 Θ⁻¹ := by
      rw [isTypeT2_iff_mulVec_kroneckerVec]
      refine ⟨hΘ.inv, a, b,
        fun i j => kroneckerVec (a i) (b j) ⬝ᵥ Θ⁻¹.mulVec (kroneckerVec (a i) (b j)),
        ha, hb, fun i' j' => mulVec_kroneckerVec_eq_smul_of_orth ha hb Θ⁻¹ i' j' fun i j hne => ?_⟩
      simpa [cov_rowVecMatrixNormalMeasure_biProj hΘ] using hcov i i' j j' hne
    have hinv2 := isTypeT2_inv_of_isTypeT2 hT2_inv
    rwa [Matrix.nonsing_inv_nonsing_inv Θ (IsUnit.mk0 _ hΘ.det_pos.ne')] at hinv2

/-- **Proposition 3.2 item 4**: for positive definite $\varTheta$, $\varTheta$ is of type $T_3$
iff there exist orthonormal bases $\{a_i\}_{i=1}^n$ and $\{b_j\}_{j=1}^p$ and positive scalars
$\{\sigma_i^2\}, \{\tau_j^2\}$ such that
$\mathrm{cov}(a_i^\top Z b_j, a_{i'}^\top Z b_{j'}) =
  \sigma_i^2 \tau_j^2 \delta_{ii'} \delta_{jj'}$. -/
theorem isTypeT3_iff_cov_biProj_separable
    {Θ : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ} (hΘ : Θ.PosDef) :
    IsTypeT3 Θ ↔
      ∃ (a : Fin n → Fin n → ℝ) (b : Fin p → Fin p → ℝ)
        (σSq : Fin n → ℝ) (τSq : Fin p → ℝ),
        IsOrthonormalFamily a ∧ IsOrthonormalFamily b ∧
        (∀ i, 0 < σSq i) ∧ (∀ j, 0 < τSq j) ∧
        ∀ (i i' : Fin n) (j j' : Fin p),
          cov[fun Z : Matrix (Fin n) (Fin p) ℝ => a i ⬝ᵥ Z.mulVec (b j),
              fun Z : Matrix (Fin n) (Fin p) ℝ => a i' ⬝ᵥ Z.mulVec (b j');
              rowVecMatrixNormalMeasure Θ] =
            if i = i' ∧ j = j' then σSq i * τSq j else 0 := by
  constructor
  · rintro ⟨Φ, Ψ, hΦ, hΨ, rfl⟩
    obtain ⟨a, σSq, ha, hσ, hΦ_spec⟩ := posDef_eigen_decomp hΦ
    obtain ⟨b, τSq, hb, hτ, hΨ_spec⟩ := posDef_eigen_decomp hΨ
    exact ⟨a, b, σSq, τSq, ha, hb, hσ, hτ,
      cov_rowVecMatrixNormalMeasure_biProj_of_isTypeT3 hΦ hΨ a b σSq τSq ha hb hΦ_spec hΨ_spec⟩
  · rintro ⟨a, b, σSq, τSq, ha, hb, hσ, hτ, hcov⟩
    let Φ : Matrix (Fin n) (Fin n) ℝ := ∑ i : Fin n, σSq i • rankOneMat (a i)
    let Ψ : Matrix (Fin p) (Fin p) ℝ := ∑ j : Fin p, τSq j • rankOneMat (b j)
    have hΦ : Φ.PosDef := posDef_of_sum_smul_rankOneMat ha hσ
    have hΨ : Ψ.PosDef := posDef_of_sum_smul_rankOneMat hb hτ
    refine ⟨Φ, Ψ, hΦ, hΨ, ?_⟩
    have hΘinv_mul : ∀ i' j',
        Θ⁻¹.mulVec (kroneckerVec (a i') (b j')) =
          (σSq i' * τSq j') • kroneckerVec (a i') (b j') := by
      intro i' j'
      have horth : ∀ i j, (i, j) ≠ (i', j') →
          kroneckerVec (a i) (b j) ⬝ᵥ Θ⁻¹.mulVec (kroneckerVec (a i') (b j')) = 0 := by
        intro i j hne
        have h0 := hcov i i' j j'
        rw [cov_rowVecMatrixNormalMeasure_biProj hΘ] at h0
        have hnot : ¬ (i = i' ∧ j = j') := fun ⟨hi, hj⟩ => hne (Prod.ext hi hj)
        simpa [hnot] using h0
      have hdiag := hcov i' i' j' j'
      rw [cov_rowVecMatrixNormalMeasure_biProj hΘ] at hdiag
      simp only [and_self, ↓reduceIte] at hdiag
      rw [mulVec_kroneckerVec_eq_smul_of_orth ha hb Θ⁻¹ i' j' horth, hdiag]
    have hΨΦ_mul : ∀ i' j',
        (Φ ⊗ₖ Ψ).mulVec (kroneckerVec (a i') (b j')) =
          (σSq i' * τSq j') • kroneckerVec (a i') (b j') := by
      intro i' j'
      have hΦa : Φ.mulVec (a i') = σSq i' • a i' := by
        simp only [Φ, Matrix.sum_mulVec, Matrix.smul_mulVec, rankOneMat_mulVec]
        rw [Finset.sum_eq_single i']
        · rw [ha i' i']; simp
        · intro i _ hi; rw [ha i i', ite_eq_right hi]; simp
        · intro hi; exact absurd (Finset.mem_univ i') hi
      have hΨb : Ψ.mulVec (b j') = τSq j' • b j' := by
        simp only [Ψ, Matrix.sum_mulVec, Matrix.smul_mulVec, rankOneMat_mulVec]
        rw [Finset.sum_eq_single j']
        · rw [hb j' j']; simp
        · intro j _ hj; rw [hb j j', ite_eq_right hj]; simp
        · intro hj; exact absurd (Finset.mem_univ j') hj
      rw [kronecker_mulVec_kroneckerVec, hΦa, hΨb]
      ext ⟨r, u⟩; simp [kroneckerVec_apply, mul_assoc, mul_left_comm]
    have hΘinv : Θ⁻¹ = Φ ⊗ₖ Ψ := by
      calc
        Θ⁻¹ = Θ⁻¹ * (1 : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ) := (Matrix.mul_one _).symm
        _ = Θ⁻¹ * ∑ i' : Fin n, ∑ j' : Fin p, rankOneMat (a i') ⊗ₖ rankOneMat (b j') := by
              rw [sum_kronecker_rankOneMat_eq_one ha hb]
        _ = (Φ ⊗ₖ Ψ) * ∑ i' : Fin n, ∑ j' : Fin p, rankOneMat (a i') ⊗ₖ rankOneMat (b j') := by
              simp_rw [Matrix.mul_sum]
              refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
              rw [mul_kronecker_rankOneMat_eq Θ⁻¹ (a i') (b j') _ (hΘinv_mul i' j'),
                mul_kronecker_rankOneMat_eq (Φ ⊗ₖ Ψ) (a i') (b j') _ (hΨΦ_mul i' j')]
        _ = Φ ⊗ₖ Ψ := by rw [sum_kronecker_rankOneMat_eq_one ha hb, Matrix.mul_one]
    calc
      Θ = (Θ⁻¹)⁻¹ := (Matrix.nonsing_inv_nonsing_inv Θ (IsUnit.mk0 _ hΘ.det_pos.ne')).symm
      _ = (Φ ⊗ₖ Ψ)⁻¹ := by rw [hΘinv]
      _ = Φ⁻¹ ⊗ₖ Ψ⁻¹ := Matrix.inv_kronecker Φ Ψ

end PropositionCovarianceEquivalences

end Papers.arxiv_2505_00470
