module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Zhuorui Li, "Solving exact
   and noisy rank-one tensor completion with semidefinite programming", arXiv:2511.06062,
   https://arxiv.org/abs/2511.06062v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2511_06062.SDPDefs
public import PaperLib.Optimization.Conic.SymmFrobenius

/-!
# Sum-of-Squares Gram Bridges, Propagation Certificates, and Penalty Approximations
Gram-matrix SOS characterization, Riesz trace duality, corank-one PSD kernel uniqueness, bilinear
observation certificates, SR-propagation SOS induction, and noisy penalty approximations.

## Main declarations
`unitSumEquivBoundedDegreeIndexOne`, `isBoundedDegreeSOS_one_iff_exists_posSemidef_quadGramPoly`,
`rieszLiftMap`, `eq_completedLiftMatrix_of_posSemidef_rank_gridSize`,
`hPoly_memSOSMod_obsSubspaceI2`, `neg_hPoly_memSOSMod_obsSubspaceI2`,
`isTightWeightedSDPEAt_of_dual_gram_rank_gridSize`, `isTightSDPEAt_of_dual_gram_rank_gridSize`,
`srPropagationSeq_induction_sos`, `srPropagationSeq_end_sos`,
`exists_srPropagationSeq_end_sos_lt`, `exists_sos_on_srPropSet`,
`exists_sos_gram_rank_gridSize_of_satisfiesSRProp`, `exists_sos_noisy_penalty_approx`.

## Source correspondence
Observation bilinear SOS, dual rank sufficiency, SR-propagation, and uniform quadratic-penalty
SOS approximation (`arXiv:2511.06062v1`).

## Formalization notes
None.
-/
public section
namespace Papers.arxiv_2511_06062
open MvPolynomial Matrix Optimization.SumOfSquares
open scoped BigOperators

/-! ### 1. Gram-matrix bridge, lifted matrices, Riesz pairing, and corank-one uniqueness -/
private noncomputable def toBDI1 {σ : Type*} : Unit ⊕ σ → BoundedDegreeIndex σ 1
  | .inl _ => ⟨0, by simp⟩
  | .inr i => ⟨Finsupp.single i 1, by simp⟩
private lemma toBDI1_bij {σ : Type*} : Function.Bijective (toBDI1 (σ := σ)) := by
  classical
  refine ⟨fun u v h ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · rcases u with _ | i <;> rcases v with _ | j; exacts [rfl,
      absurd (Finsupp.ext_iff.mp (Subtype.ext_iff.mp h) j) (by simp [toBDI1]),
      absurd (Finsupp.ext_iff.mp (Subtype.ext_iff.mp h) i) (by simp [toBDI1]),
      congrArg Sum.inr ((Finsupp.single_left_inj (by norm_num)).mp (Subtype.ext_iff.mp h))]
  · by_cases hs0 : s = 0; · exact ⟨.inl (), Subtype.ext hs0.symm⟩
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hs0; change ∑ x ∈ s.support, s x ≤ 1 at hs
    rw [← Finset.add_sum_erase s.support (fun x ↦ s x) hi] at hs
    have := Finsupp.mem_support_iff.mp hi
    have hz := Finset.sum_eq_zero_iff.mp (show ∑ x ∈ s.support.erase i, s x = 0 by omega)
    refine ⟨.inr i, Subtype.ext (Finsupp.ext fun j ↦ ?_)⟩
    by_cases hji : j = i; · subst j; simp [toBDI1, show s i = 1 by omega]
    simp [toBDI1, Ne.symm hji, show s j = 0 from by_contra fun hn ↦
      hn (hz j (Finset.mem_erase.mpr ⟨hji, Finsupp.mem_support_iff.mpr hn⟩))]
/-- Bijection between `Unit ⊕ σ` and exponent multi-indices of degree at most `1`. -/
noncomputable def unitSumEquivBoundedDegreeIndexOne {σ : Type*} :
    Unit ⊕ σ ≃ BoundedDegreeIndex σ 1 := Equiv.ofBijective toBDI1 toBDI1_bij
/-- Image of `.inl u` under `unitSumEquivBoundedDegreeIndexOne`. -/
@[simp] theorem unitSumEquivBoundedDegreeIndexOne_inl_val {σ : Type*} (u : Unit) :
    (unitSumEquivBoundedDegreeIndexOne (σ := σ) (.inl u)).1 = 0 := by rfl
/-- Image of `.inr i` under `unitSumEquivBoundedDegreeIndexOne`. -/
@[simp] theorem unitSumEquivBoundedDegreeIndexOne_inr_val {σ : Type*} (i : σ) :
    (unitSumEquivBoundedDegreeIndexOne (.inr i)).1 = Finsupp.single i 1 := by rfl
private lemma gramPoly_sub_equiv {σ : Type*} [Fintype σ] (Q : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ) :
    gramPoly (Q.submatrix unitSumEquivBoundedDegreeIndexOne.symm
      unitSumEquivBoundedDegreeIndexOne.symm) = quadGramPoly Q := by
  let e := unitSumEquivBoundedDegreeIndexOne (σ := σ)
  rw [gramPoly_def, ← e.sum_comp]; simp_rw [← e.sum_comp]; simp only [e, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit,
    unitSumEquivBoundedDegreeIndexOne_inl_val, unitSumEquivBoundedDegreeIndexOne_inr_val, zero_add,
    add_zero, monomial_zero', C_1, mul_one, show ∀ α : σ, monomial (Finsupp.single α 1) (1 : ℝ) =
      X α from fun _ ↦ rfl, show ∀ α β : σ, monomial (Finsupp.single α 1 + Finsupp.single β 1)
      (1 : ℝ) = X α * X β from fun α β ↦ by simp [X, monomial_mul_monomial],
    quadGramPoly_def, map_add, add_mul, Finset.sum_add_distrib]; abel
/-- `quadGramPoly` is additive in the matrix argument. -/
@[simp] theorem quadGramPoly_add {σ : Type*} [Fintype σ]
    (Q₁ Q₂ : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ) :
    quadGramPoly (Q₁ + Q₂) = quadGramPoly Q₁ + quadGramPoly Q₂ := by
  simp only [quadGramPoly_def, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]; abel
/-- `quadGramPoly` commutes with real scalar multiplication. -/
@[simp] theorem quadGramPoly_smul {σ : Type*} [Fintype σ] (c : ℝ)
    (Q : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ) : quadGramPoly (c • Q) = c • quadGramPoly Q := by
  simp only [quadGramPoly_def, Matrix.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum,
    smul_eq_C_mul, map_add, map_mul, add_mul, mul_assoc]
/-- Quadratic Gram polynomial of a rank-one outer product `vecMulVec v v`. -/
theorem quadGramPoly_vecMulVec {σ : Type*} [Fintype σ] (v : Unit ⊕ σ → ℝ) :
    quadGramPoly (Matrix.vecMulVec v v) =
      (C (v (.inl ())) + ∑ α : σ, C (v (.inr α)) * X α) ^ 2 := by
  let e := unitSumEquivBoundedDegreeIndexOne (σ := σ)
  rw [← gramPoly_sub_equiv, show (Matrix.vecMulVec v v).submatrix e.symm e.symm =
    Matrix.vecMulVec (v ∘ e.symm) (v ∘ e.symm) from rfl, gramPoly_vecMulVec]
  congr 1; rw [← e.sum_comp]; simp only [e, Function.comp_apply, Equiv.symm_apply_apply,
    Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit, C_1, mul_one, monomial_zero',
    unitSumEquivBoundedDegreeIndexOne_inl_val, unitSumEquivBoundedDegreeIndexOne_inr_val]; rfl
/-- Characterization of `IsBoundedDegreeSOS 1` via positive semidefinite Gram matrices. -/
theorem isBoundedDegreeSOS_one_iff_exists_posSemidef_quadGramPoly {σ : Type*} [Fintype σ]
    {p : MvPolynomial σ ℝ} : IsBoundedDegreeSOS 1 p ↔
      ∃ Q : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ, Q.PosSemidef ∧ quadGramPoly Q = p := by
  let e := unitSumEquivBoundedDegreeIndexOne (σ := σ); rw [isBoundedDegreeSOS_iff_exists_posSemidef]
  exact ⟨fun ⟨Q', hQ', hp⟩ ↦ ⟨Q'.submatrix e e, hQ'.submatrix _, by
    rw [← gramPoly_sub_equiv, ← hp]; congr 1; ext; simp [e]⟩, fun ⟨Q, hQ, hp⟩ ↦
    ⟨Q.submatrix e.symm e.symm, hQ.submatrix _, gramPoly_sub_equiv Q ▸ hp⟩⟩
/-- Truncated degree-two Riesz linear functional associated to a lifted matrix `M`. -/
noncomputable def rieszLiftMap {σ : Type*} [Fintype σ] (M : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ) :
    MvPolynomial σ ℝ →ₗ[ℝ] ℝ := by
  classical
  let ev : (σ → ℝ) → (MvPolynomial σ ℝ →ₗ[ℝ] ℝ) := fun x ↦ (aeval x).toLinearMap
  let e : σ → σ → ℝ := fun α γ ↦ if γ = α then 1 else 0
  exact M (.inl ()) (.inl ()) • ev 0 + (∑ α : σ, M (.inr α) (.inl ()) • ((1 / 2 : ℝ) •
    (ev (e α) - ev (-e α)))) + (1 / 2 : ℝ) • ∑ α : σ, ∑ β : σ, M (.inr α) (.inr β) •
    (ev (e α + e β) - ev (e α) - ev (e β) + ev 0)
/-- `rieszLiftMap M` evaluates constant polynomials against the top-left entry of `M`. -/
@[simp] theorem rieszLiftMap_C {σ : Type*} [Fintype σ] (M : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ)
    (r : ℝ) : rieszLiftMap M (C r) = r * M (.inl ()) (.inl ()) := by
  classical simp [rieszLiftMap]; ring
private lemma riesz_C_mul {σ : Type*} [Fintype σ] (M : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ) (r : ℝ)
    (p : MvPolynomial σ ℝ) : rieszLiftMap M (C r * p) = r * rieszLiftMap M p :=
  (smul_eq_C_mul p r).symm ▸ (map_smul _ r p).trans (smul_eq_mul r _)
/-- `rieszLiftMap M` sends `X γ` to `M (.inr γ) (.inl ())`. -/
theorem rieszLiftMap_X {σ : Type*} [Fintype σ] (M : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ) (γ : σ) :
    rieszLiftMap M (X γ) = M (.inr γ) (.inl ()) := by classical simp [rieszLiftMap, ← two_mul]
/-- For symmetric `M`, `rieszLiftMap M` sends `X γ * X δ` to `M (.inr γ) (.inr δ)`. -/
theorem rieszLiftMap_X_mul_X {σ : Type*} [Fintype σ] {M : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ}
    (hM : M.IsSymm) (γ δ : σ) : rieszLiftMap M (X γ * X δ) = M (.inr γ) (.inr δ) := by
  classical
  simp only [rieszLiftMap, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, AlgHom.toLinearMap_apply, map_mul, aeval_X, Pi.zero_apply, Pi.neg_apply,
    Pi.add_apply, smul_eq_mul, mul_zero, neg_mul_neg, sub_self, Finset.sum_const_zero, zero_add,
    add_zero]
  simp_rw [show ∀ a b c d : ℝ, (a + b) * (c + d) - a * c - b * d = a * d + b * c by
    intros; ring, mul_add, Finset.sum_add_distrib]
  simp [hM.apply (.inr δ) (.inr γ)]; ring
/-- For symmetric `M`, `rieszLiftMap M (quadGramPoly Q)` equals `(Q * M).trace`. -/
theorem rieszLiftMap_quadGramPoly {σ : Type*} [Fintype σ] {M : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ}
    (hM : M.IsSymm) (Q : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ) :
    rieszLiftMap M (quadGramPoly Q) = (Q * M).trace := by
  have hs (f : Unit ⊕ σ → ℝ) : (∑ i, f i) = f (.inl ()) + ∑ α : σ, f (.inr α) := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit]
  simp only [quadGramPoly_def, map_add, add_mul, map_sum, riesz_C_mul, rieszLiftMap_C,
    rieszLiftMap_X, rieszLiftMap_X_mul_X hM]
  rw [show (Q * M).trace = ∑ i, ∑ j, Q i j * M j i by simp [Matrix.trace, Matrix.mul_apply], hs,
    hs]; simp_rw [hs, hM.apply (.inl ()) _, fun α β ↦ hM.apply (.inr β) (.inr α),
    Finset.sum_add_distrib]; abel
/-- For positive semidefinite `Q`, `Q.mulVec u = 0` iff `u ⬝ᵥ (Q *ᵥ u) = 0`. -/
theorem posSemidef_mulVec_eq_zero_iff_dotProduct_eq_zero {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (u : ι → ℝ) :
    Q.mulVec u = 0 ↔ dotProduct u (Q.mulVec u) = 0 := by
  refine ⟨fun h ↦ by rw [h, dotProduct_zero], fun h0 ↦ ?_⟩
  have hS : (Matrix.vecMulVec u u).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u
  have hp := (hQ.trace_mul_eq_zero_iff hS).mp <| by
    rw [← h0]; simp [Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum, mul_left_comm, mul_comm]
  by_cases hu0 : u = 0; · subst hu0; simp
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu0; ext i
  exact (mul_eq_zero.mp (by simpa [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, mul_assoc] using congrFun (congrFun hp i) j)).resolve_right hj
section TensorGridCerts
variable {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} {T_hat : Ω → ℝ}
variable {T : TensorGrid n → ℝ}
private abbrev Poly (n : Fin d → ℕ) := MvPolynomial (TensorGrid n) ℝ
private abbrev LiftMat (n : Fin d → ℕ) := Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ
/-- The rank-one lifted matrix `completedLiftMatrix T` is positive semidefinite. -/
theorem posSemidef_completedLiftMatrix (T : TensorGrid n → ℝ) :
    (completedLiftMatrix T).PosSemidef := completedLiftMatrix_def T ▸ by
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (liftedVec T)
/-- The rank-one lifted matrix `completedLiftMatrix T` is symmetric. -/
theorem isSymm_completedLiftMatrix (T : TensorGrid n → ℝ) : (completedLiftMatrix T).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posSemidef_completedLiftMatrix T).isHermitian
/-- The rank-one lifted matrix `completedLiftMatrix T` has matrix rank `1`. -/
theorem rank_completedLiftMatrix (T : TensorGrid n → ℝ) : (completedLiftMatrix T).rank = 1 := by
  have hrg : LinearMap.range (completedLiftMatrix T).mulVecLin =
      Submodule.span ℝ {liftedVec T} := by
    ext y; rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨dotProduct (liftedVec T) x, funext fun i ↦ ?_⟩, fun ⟨r, hr⟩ ↦
      ⟨Sum.elim (fun _ ↦ r) (fun _ ↦ 0), funext fun i ↦ ?_⟩⟩
    · rw [← hx]; simp only [Pi.smul_apply, smul_eq_mul, mulVecLin_apply, mulVec, dotProduct,
        completedLiftMatrix_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [← hr]; simp [mulVec, dotProduct, completedLiftMatrix_apply, mul_comm]
  change Module.finrank ℝ (LinearMap.range (completedLiftMatrix T).mulVecLin) = 1
  rw [hrg, finrank_span_singleton fun h ↦ by simpa using congrFun h (.inl ())]
/-- Every tensor of rank at most one satisfies `T α₁ * T α₂ = T α₃ * T α₄` on squares. -/
theorem isRankAtMostOneTensor_mul_eq_of_isSquare (hT : IsRankAtMostOneTensor T)
    {α₁ α₂ α₃ α₄ : TensorGrid n} (hsq : IsSquare α₁ α₂ α₃ α₄) : T α₁ * T α₂ = T α₃ * T α₄ := by
  obtain ⟨u, rfl⟩ := isRankAtMostOneTensor_iff.mp hT; obtain ⟨_, hmx, hmn⟩ := isSquare_iff.mp hsq
  simp only [Matrix.outerProd_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rcases le_total (α₁ k) (α₂ k) with h1 | h1 <;> rcases le_total (α₃ k) (α₄ k) with h2 | h2
  all_goals have := hmn k; have := hmx k; simp_all [mul_comm]
/-- For every rank-at-most-one tensor `T`, `completedLiftMatrix T` is feasible for `(SDP-N)`. -/
theorem isFeasibleSDPN_completedLiftMatrix (hT : IsRankAtMostOneTensor T) :
    IsFeasibleSDPN (completedLiftMatrix T) := isFeasibleSDPN_iff.mpr
  ⟨posSemidef_completedLiftMatrix T, by simp, fun _ _ _ _ hsq ↦ by
    simp [isRankAtMostOneTensor_mul_eq_of_isSquare hT hsq]⟩
/-- For every exact completion `T`, `completedLiftMatrix T` is feasible for `(SDP-E)`. -/
theorem isFeasibleSDPE_completedLiftMatrix (hT : IsExactCompletion Ω T_hat T) :
    IsFeasibleSDPE Ω T_hat (completedLiftMatrix T) :=
  let ⟨hT1, hobs⟩ := isExactCompletion_iff.mp hT
  isFeasibleSDPE_iff.mpr ⟨posSemidef_completedLiftMatrix T, by simp, fun α ↦ by simp [hobs α],
    fun α ↦ by simp [hobs α, sq], fun _ _ _ _ hsq ↦ by
      simp [isRankAtMostOneTensor_mul_eq_of_isSquare (isRankOneTensor_def T ▸ hT1).2 hsq]⟩
private lemma riesz_span_zero {M : LiftMat n} {S : Set (Poly n)}
    (hS : ∀ p ∈ S, rieszLiftMap M p = 0) {p : Poly n} (hp : p ∈ Submodule.span ℝ S) :
    rieszLiftMap M p = 0 := Submodule.span_induction hS (by simp)
  (fun _ _ _ _ x y ↦ by rw [map_add, x, y, add_zero]) (fun _ _ _ x ↦ by
  rw [map_smul, x, smul_zero]) hp
/-- `rieszLiftMap M` vanishes on `obsSubspaceI2 Ω T_hat` when `M` matches `T_hat` on `Ω`. -/
theorem rieszLiftMap_eq_zero_of_mem_obsSubspaceI2
    {M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ} (hM : M.IsSymm)
    (hM0 : M (.inl ()) (.inl ()) = 1) (hM1 : ∀ α : Ω, M (.inr α.1) (.inl ()) = T_hat α)
    (hM2 : ∀ α : Ω, M (.inr α.1) (.inr α.1) = T_hat α ^ 2) {p : MvPolynomial (TensorGrid n) ℝ}
    (hp : p ∈ obsSubspaceI2 Ω T_hat) : rieszLiftMap M p = 0 := by
  refine riesz_span_zero ?_ (obsSubspaceI2_def Ω T_hat ▸ hp); rintro _ (⟨α, rfl⟩ | ⟨α, rfl⟩)
  · rw [map_sub, rieszLiftMap_X M, rieszLiftMap_C, hM1 α, hM0, mul_one, sub_self]
  · rw [map_sub, sq, rieszLiftMap_X_mul_X hM, rieszLiftMap_C, hM2 α, hM0, mul_one, sub_self]
/-- `rieszLiftMap M` vanishes on `squareSubspaceJ2 n` for symmetric square-invariant `M`. -/
theorem rieszLiftMap_eq_zero_of_mem_squareSubspaceJ2
    {M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ} (hM : M.IsSymm)
    (hsqM : ∀ α₁ α₂ α₃ α₄ : TensorGrid n, IsSquare α₁ α₂ α₃ α₄ →
      M (.inr α₁) (.inr α₂) = M (.inr α₃) (.inr α₄))
    {p : MvPolynomial (TensorGrid n) ℝ} (hp : p ∈ squareSubspaceJ2 n) : rieszLiftMap M p = 0 := by
  refine riesz_span_zero ?_ (squareSubspaceJ2_def n ▸ hp); rintro _ ⟨α₁, α₂, α₃, α₄, hsq, rfl⟩
  rw [map_sub, rieszLiftMap_X_mul_X hM, rieszLiftMap_X_mul_X hM, hsqM α₁ α₂ α₃ α₄ hsq, sub_self]
/-- Evaluating `rieszLiftMap M` on `∑ β, C (w β) * gPoly T β` gives the weighted objective gap. -/
theorem rieszLiftMap_sum_gPoly (w T : TensorGrid n → ℝ)
    {M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ} (hM : M.IsSymm)
    (hM0 : M (.inl ()) (.inl ()) = 1) : rieszLiftMap M (∑ β : TensorGrid n, C (w β) * gPoly T β) =
      weightedDiagObj w M - weightedDiagObj w (completedLiftMatrix T) := by
  rw [map_sum, weightedDiagObj_apply, weightedDiagObj_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [riesz_C_mul, gPoly_def, map_sub, sq (X β), rieszLiftMap_X_mul_X hM, rieszLiftMap_C, hM0,
    mul_one, completedLiftMatrix_apply, liftedVec_inr, ← sq, mul_sub]
/-- Pairing any matrix `Q` against `completedLiftMatrix T` equals `eval T (quadGramPoly Q)`. -/
theorem trace_mul_completedLiftMatrix (Q : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ)
    (T : TensorGrid n → ℝ) : (Q * completedLiftMatrix T).trace = eval T (quadGramPoly Q) := by
  rw [completedLiftMatrix_def, eval_quadGramPoly]; simp only [Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Weak-duality trace identity pairing dual-feasible `(Q, ρ)` against primal-feasible `M`. -/
theorem trace_mul_eq_sdpNoisyObj_sub {T_eps : Ω → ℝ} {C_pen ρ : ℝ}
    {Q M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ}
    (hdual : IsDualFeasibleSDPN T_eps C_pen Q ρ) (hfeas : IsFeasibleSDPN M) :
    (Q * M).trace = sdpNoisyObj T_eps C_pen M - ρ := by
  obtain ⟨hpm, hM0, hsqM⟩ := isFeasibleSDPN_iff.mp hfeas
  have hms := Matrix.isHermitian_iff_isSymm.mp hpm.isHermitian
  have hz := rieszLiftMap_eq_zero_of_mem_squareSubspaceJ2 hms hsqM
    (modEqSubspace_iff_sub_mem.mp (isDualFeasibleSDPN_iff.mp hdual).2)
  rw [map_sub, rieszLiftMap_quadGramPoly hms] at hz
  simp only [map_add, map_sub, map_sum, riesz_C_mul, rieszLiftMap_C, hM0, mul_one,
    fun α : Ω ↦ show (X α.1 - C (T_eps α)) ^ 2 = X α.1 * X α.1 - C (2 * T_eps α) * X α.1 +
      C (T_eps α ^ 2) by simp only [map_mul, map_pow, map_ofNat]; ring,
    rieszLiftMap_X_mul_X hms, rieszLiftMap_X, sq (X _)] at hz
  rw [sdpNoisyObj_apply, show (lowerRightBlock M).trace = ∑ x, M (.inr x) (.inr x) by
    simp [Matrix.trace, lowerRightBlock_apply]]; linarith
private lemma rank_of_ker {Q : LiftMat n} {S : Finset (TensorGrid n)} (hker : ∀ u,
    Q.mulVec u = 0 ↔ ∀ γ ∈ S, u (.inr γ) = T γ * u (.inl ())) : Q.rank = S.card := by
  classical
  let π : (Unit ⊕ TensorGrid n → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun u a ↦ u (.inr a.1) - T a.1 * u (.inl ())
      map_add' := fun _ _ ↦ by ext; simp; ring, map_smul' := fun _ _ ↦ by ext; simp; ring }
  have hr := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
  have hr2 := LinearMap.finrank_range_add_finrank_ker π
  rw [show LinearMap.ker π = LinearMap.ker Q.mulVecLin from by
      ext u; simp [hker, funext_iff, π, sub_eq_zero],
    LinearMap.range_eq_top.mpr fun y ↦ ⟨Sum.elim (fun _ ↦ 0) (fun γ ↦ if h : γ ∈ S then y ⟨γ, h⟩
      else 0), by ext a; simp [π, a.2]⟩,
    finrank_top, Module.finrank_pi, Fintype.card_coe] at hr2
  change Module.finrank ℝ (LinearMap.range Q.mulVecLin) = S.card; omega
/-- Matrix rank `gridSize n` criterion when the PSD kernel is spanned by `liftedVec T`. -/
theorem rank_eq_gridSize_of_ker_eq_span_liftedVec
    {Q : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ}
    (hkerT : Q.mulVec (liftedVec T) = 0)
    (honly : ∀ u : Unit ⊕ TensorGrid n → ℝ,
      dotProduct u (Q.mulVec u) = 0 → ∀ β : TensorGrid n, u (.inr β) = T β * u (.inl ())) :
    Q.rank = gridSize n := by
  rw [← card_tensorGrid, ← Finset.card_univ]
  refine rank_of_ker (T := T) fun u ↦ ⟨fun hu γ _ ↦ honly u (by simp [hu]) γ, fun hu ↦ ?_⟩
  rw [show u = u (.inl ()) • liftedVec T by ext (⟨⟩ | γ) <;> simp [hu, mul_comm],
    mulVec_smul, hkerT, smul_zero]
/-- Corank-one positive semidefinite kernel uniqueness for `completedLiftMatrix T`. -/
theorem eq_completedLiftMatrix_of_posSemidef_rank_gridSize
    {Q M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ} (hQ : Q.PosSemidef)
    (hrank : Q.rank = gridSize n) (hker : Q.mulVec (liftedVec T) = 0) (hM : M.PosSemidef)
    (hM0 : M (.inl ()) (.inl ()) = 1) (htr : (Q * M).trace = 0) : M = completedLiftMatrix T := by
  have hQM : Q * M = 0 := (hQ.trace_mul_eq_zero_iff hM).mp htr
  have hrn := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
  change Q.rank + Module.finrank ℝ (LinearMap.ker Q.mulVecLin) = _ at hrn
  rw [hrank, Module.finrank_pi, Fintype.card_sum, Fintype.card_unique, card_tensorGrid] at hrn
  have hke := Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (LinearMap.mem_ker.mpr hker) : Submodule.span ℝ {liftedVec T} ≤ LinearMap.ker Q.mulVecLin)
    (by rw [finrank_span_singleton fun h ↦ by simpa using congrFun h (.inl ())]; omega)
  have hcol : ∀ i j, M i j = M (.inl ()) j * liftedVec T i := fun i j ↦ by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hke ▸ (LinearMap.mem_ker.mpr <| by
      ext k; simpa [mulVecLin_apply, mulVec, dotProduct, Matrix.mul_apply] using
        congrFun (congrFun hQM k) j : (fun k ↦ M k j) ∈ LinearMap.ker Q.mulVecLin))
    simpa [show r = M (.inl ()) j by simpa using congrFun hr (.inl ())] using (congrFun hr i).symm
  ext i j; rw [hcol i j, (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).apply j (.inl ()),
    hcol j (.inl ()), hM0, one_mul, completedLiftMatrix_apply, mul_comm]

/-! ### 2. Bilinear observation SOS membership and dual full-rank tightness criteria -/
private lemma deg_fPoly (T : TensorGrid n → ℝ) (α : TensorGrid n) : (fPoly T α).totalDegree ≤ 1 :=
  fPoly_def T α ▸ sub_eq_add_neg (X α) (C (T α)) ▸ (totalDegree_add _ _).trans
    (max_le (by simp) (by rw [← map_neg C, totalDegree_C]; omega))
private lemma sos_C_mul_sq {c : ℝ} (hc : 0 ≤ c) {p : Poly n} (hp : p.totalDegree ≤ 1) :
    IsBoundedDegreeSOS 1 (C c * p ^ 2) :=
  (smul_eq_C_mul (p ^ 2) c).symm ▸ (isBoundedDegreeSOS_sq hp).smul hc
private lemma sr_base (Ω : Finset (TensorGrid n)) {α : TensorGrid n} (hα : α ∈ Ω) :
    α ∈ srPropSet Ω := mem_srPropSet_iff.mpr (.base hα)
private lemma hPoly_sos_ev (hT : ∀ α : Ω, T α.1 = T_hat α) (c : ℝ) {α₁ α₂ : TensorGrid n}
    (hα₁ : α₁ ∈ Ω) (hα₂ : α₂ ∈ Ω) :
    ∃ g ∈ obsSubspaceI2 Ω T_hat, IsBoundedDegreeSOS 1 (C c * hPoly T α₁ α₂ + g) ∧
      ∀ x : TensorGrid n → ℝ, (∀ γ ∈ srPropSet Ω, x γ = T γ) →
        eval x (C c * hPoly T α₁ α₂ + g) = 0 := by
  let s : ℝ := if 0 ≤ c then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  have hcs : |c| * s = c := by
    dsimp [s]; split_ifs with hc <;> simp [abs_of_nonneg, abs_of_neg, lt_of_not_ge, *]
  let q₀ := gPoly T α₁ + gPoly T α₂ - (2 * (T α₁ + s * T α₂)) • fPoly T α₁ -
    (2 * s * (T α₁ + s * T α₂)) • fPoly T α₂
  have hid : C c * hPoly T α₁ α₂ + (|c| / 2) • q₀ =
      (|c| / 2) • (fPoly T α₁ + s • fPoly T α₂) ^ 2 := by
    have h2 : (2 * s) • hPoly T α₁ α₂ + q₀ = (fPoly T α₁ + s • fPoly T α₂) ^ 2 := by
      rcases hs with h | h <;> · simp only [q₀, h, hPoly_def, gPoly_def, fPoly_def, smul_eq_C_mul,
        map_add, map_mul, map_neg, map_one, map_pow, map_ofNat]; ring
    rw [← h2, smul_add, smul_smul, ← smul_eq_C_mul]; congr 2; linarith [hcs]
  refine ⟨(|c| / 2) • q₀, Submodule.smul_mem _ _ (sub_mem (sub_mem (add_mem
    (gPoly_mem_obsSubspaceI2 hα₁ (hT ⟨α₁, hα₁⟩)) (gPoly_mem_obsSubspaceI2 hα₂ (hT ⟨α₂, hα₂⟩)))
    (Submodule.smul_mem _ _ (fPoly_mem_obsSubspaceI2 hα₁ (hT ⟨α₁, hα₁⟩))))
    (Submodule.smul_mem _ _ (fPoly_mem_obsSubspaceI2 hα₂ (hT ⟨α₂, hα₂⟩)))), hid ▸
    IsBoundedDegreeSOS.smul (by positivity) (isBoundedDegreeSOS_sq ((totalDegree_add _ _).trans
    (max_le (deg_fPoly T α₁) ((totalDegree_smul_le _ _).trans (deg_fPoly T α₂))))), fun x hx ↦ by
    rw [hid, smul_eq_C_mul]; simp [hx α₁ (sr_base Ω hα₁), hx α₂ (sr_base Ω hα₂)]⟩
/-- For `α₁, α₂ ∈ Ω` and `T` matching `T_hat` on `Ω`, `hPoly T α₁ α₂` is SOS modulo `I_2`. -/
theorem hPoly_memSOSMod_obsSubspaceI2 (hT : ∀ α : Ω, T α.1 = T_hat α)
    {α₁ α₂ : TensorGrid n} (hα₁ : α₁ ∈ Ω) (hα₂ : α₂ ∈ Ω) :
    MemSOSMod (obsSubspaceI2 Ω T_hat) (hPoly T α₁ α₂) :=
  let ⟨g, hg, hsos, _⟩ := hPoly_sos_ev hT 1 hα₁ hα₂
  memSOSMod_iff.mpr ⟨g, hg, by simpa only [C_1, one_mul] using hsos⟩
/-- For `α₁, α₂ ∈ Ω` and `T` matching `T_hat` on `Ω`, `-hPoly T α₁ α₂` is SOS modulo `I_2`. -/
theorem neg_hPoly_memSOSMod_obsSubspaceI2 (hT : ∀ α : Ω, T α.1 = T_hat α)
    {α₁ α₂ : TensorGrid n} (hα₁ : α₁ ∈ Ω) (hα₂ : α₂ ∈ Ω) :
    MemSOSMod (obsSubspaceI2 Ω T_hat) (-hPoly T α₁ α₂) :=
  let ⟨g, hg, hsos, _⟩ := hPoly_sos_ev hT (-1) hα₁ hα₂
  memSOSMod_iff.mpr ⟨g, hg, by simpa only [map_neg, C_1, neg_one_mul] using hsos⟩
/-- Dual feasibility for the `w`-weighted exact SDP relaxation from an SOS congruence. -/
theorem isDualFeasibleWeightedSDPE_of_modEqSubspace {w : TensorGrid n → ℝ}
    {Q : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ} (hQ : Q.PosSemidef)
    (hmod : ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
      (∑ β : TensorGrid n, C (w β) * gPoly T β) (quadGramPoly Q)) :
    IsDualFeasibleWeightedSDPE Ω T_hat w Q (∑ β : TensorGrid n, w β * T β ^ 2) := by
  rw [isDualFeasibleWeightedSDPE_def, modEqSubspace_iff_sub_mem, show (∑ β, C (w β) * X β ^ 2) -
    C (∑ β, w β * T β ^ 2) = ∑ β, C (w β) * gPoly T β by simp only [gPoly_def, mul_sub,
    Finset.sum_sub_distrib, map_sum, map_mul], ← neg_sub]
  exact ⟨hQ, neg_mem (modEqSubspace_iff_sub_mem.mp hmod)⟩
/-- Sufficient dual Gram-rank `gridSize n` condition for tightness of `(SDP-E^w)` at `T`. -/
theorem isTightWeightedSDPEAt_of_dual_gram_rank_gridSize {w : TensorGrid n → ℝ}
    {Q : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ}
    (hT : IsExactCompletion Ω T_hat T) (hQ : Q.PosSemidef) (hrank : Q.rank = gridSize n)
    (hmod : ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
      (∑ β : TensorGrid n, C (w β) * gPoly T β) (quadGramPoly Q)) :
    IsTightWeightedSDPEAt Ω T_hat w T := by
  have htr : ∀ M, IsFeasibleSDPE Ω T_hat M → (Q * M).trace =
      weightedDiagObj w M - weightedDiagObj w (completedLiftMatrix T) := fun M hfm ↦ by
    obtain ⟨hpm, hM0, hM1, hM2, hsqM⟩ := isFeasibleSDPE_iff.mp hfm
    have hms := Matrix.isHermitian_iff_isSymm.mp hpm.isHermitian
    obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Submodule.mem_sup.mp (modEqSubspace_iff_sub_mem.mp hmod)
    have hz : rieszLiftMap M (quadGramPoly Q - ∑ β, C (w β) * gPoly T β) = 0 := by
      rw [← hp12, map_add, rieszLiftMap_eq_zero_of_mem_obsSubspaceI2 hms hM0 hM1 hM2 hp₁,
        rieszLiftMap_eq_zero_of_mem_squareSubspaceJ2 hms hsqM hp₂, add_zero]
    rw [map_sub, rieszLiftMap_quadGramPoly hms, rieszLiftMap_sum_gPoly w T hms hM0, sub_eq_zero]
      at hz; exact hz
  have hft := isFeasibleSDPE_completedLiftMatrix hT
  have hkerT : Q.mulVec (liftedVec T) = 0 := by
    rw [posSemidef_mulVec_eq_zero_iff_dotProduct_eq_zero hQ, ← eval_quadGramPoly,
      ← trace_mul_completedLiftMatrix, htr _ hft, sub_self]
  have hot : IsOptimalWeightedSDPE Ω T_hat w (completedLiftMatrix T) :=
    isOptimalWeightedSDPE_iff.mpr ⟨hft, fun M' hM' ↦ by
      linarith [hQ.trace_mul_nonneg (isFeasibleSDPE_iff.mp hM').1, htr M' hM']⟩
  refine isTightWeightedSDPEAt_iff.mpr ⟨fun M ↦ ⟨fun hom ↦ ?_, fun hEq ↦ hEq ▸ hot⟩,
    rank_completedLiftMatrix T⟩
  obtain ⟨hfm, hleM⟩ := isOptimalWeightedSDPE_iff.mp hom
  exact eq_completedLiftMatrix_of_posSemidef_rank_gridSize hQ hrank hkerT
    (isFeasibleSDPE_iff.mp hfm).1 (isFeasibleSDPE_iff.mp hfm).2.1
    (by linarith [hleM _ hft, (isOptimalWeightedSDPE_iff.mp hot).2 M hfm, htr M hfm])
/-- Existential tightness corollary for the `w`-weighted exact SDP relaxation. -/
theorem isTightWeightedSDPE_of_dual_gram_rank_gridSize {w : TensorGrid n → ℝ}
    {Q : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ}
    (hT : IsExactCompletion Ω T_hat T) (hQ : Q.PosSemidef) (hrank : Q.rank = gridSize n)
    (hmod : ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
      (∑ β : TensorGrid n, C (w β) * gPoly T β) (quadGramPoly Q)) :
    IsTightWeightedSDPE Ω T_hat w := isTightWeightedSDPE_iff.mpr
  ⟨T, hT, isTightWeightedSDPEAt_of_dual_gram_rank_gridSize hT hQ hrank hmod⟩
/-- Dual feasibility for the unweighted exact SDP relaxation from an SOS congruence. -/
theorem isDualFeasibleSDPE_of_modEqSubspace
    {Q : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ} (hQ : Q.PosSemidef)
    (hmod : ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
      (∑ β : TensorGrid n, gPoly T β) (quadGramPoly Q)) :
    IsDualFeasibleSDPE Ω T_hat Q (∑ β : TensorGrid n, T β ^ 2) := by
  have hd := isDualFeasibleWeightedSDPE_of_modEqSubspace hQ (w := fun _ ↦ 1) (by simpa using hmod)
  rw [isDualFeasibleWeightedSDPE_def] at hd; rw [isDualFeasibleSDPE_def]; simpa using hd
/-- Sufficient dual Gram-rank `gridSize n` condition for tightness of `(SDP-E)` at `T`. -/
theorem isTightSDPEAt_of_dual_gram_rank_gridSize
    {Q : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ}
    (hT : IsExactCompletion Ω T_hat T) (hQ : Q.PosSemidef) (hrank : Q.rank = gridSize n)
    (hmod : ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
      (∑ β : TensorGrid n, gPoly T β) (quadGramPoly Q)) : IsTightSDPEAt Ω T_hat T := by
  have ht := isTightWeightedSDPEAt_of_dual_gram_rank_gridSize hT hQ hrank (w := fun _ ↦ 1)
    (by simpa using hmod)
  rw [isTightWeightedSDPEAt_iff] at ht; rw [isTightSDPEAt_iff]; refine ⟨fun M ↦ ?_, ht.2⟩
  have hobj (M' : LiftMat n) : weightedDiagObj (fun _ ↦ 1) M' = (lowerRightBlock M').trace := by
    simp [weightedDiagObj_apply, Matrix.trace, Matrix.diag_apply, lowerRightBlock_apply]
  rw [← ht.1 M, isOptimalSDPE_iff, isOptimalWeightedSDPE_iff]; simp_rw [hobj]
/-- Sufficient dual Gram-rank `gridSize n` condition for tightness of `(SDP-E)`. -/
theorem isTightSDPE_of_dual_gram_rank_gridSize
    {Q : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ}
    (hT : IsExactCompletion Ω T_hat T) (hQ : Q.PosSemidef) (hrank : Q.rank = gridSize n)
    (hmod : ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
      (∑ β : TensorGrid n, gPoly T β) (quadGramPoly Q)) : IsTightSDPE Ω T_hat :=
  isTightSDPE_iff.mpr ⟨T, hT, isTightSDPEAt_of_dual_gram_rank_gridSize hT hQ hrank hmod⟩

/-! ### 3. Square-restricted propagation sequences and full-rank SOS certificates -/
private lemma isSquare_swap {α₁ α₂ α₃ α₄ : TensorGrid n} (h : IsSquare α₁ α₂ α₃ α₄) :
    IsSquare α₃ α₄ α₁ α₂ := by
  obtain ⟨hn, hx, hm⟩ := isSquare_iff.mp h; rw [isSquare_iff]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢
  exact ⟨by tauto, fun k ↦ (hx k).symm, fun k ↦ (hm k).symm⟩
/-- Every entry in `srPropSet Ω` of `T` with nonzero observations is nonzero. -/
theorem ne_zero_of_inSRProp (hT : IsExactCompletion Ω T_hat T) (hT_ne : ∀ α : Ω, T_hat α ≠ 0)
    {β : TensorGrid n} (hβ : InSRProp Ω β) : T β ≠ 0 := by
  obtain ⟨hT1, hobs⟩ := isExactCompletion_iff.mp hT; induction hβ with
  | base hα => exact hobs ⟨_, hα⟩ ▸ hT_ne ⟨_, hα⟩
  | @step α₁ _ _ _ hsq hα₁ _ _ ih =>
    intro h0
    have hm := isRankAtMostOneTensor_mul_eq_of_isSquare (isRankOneTensor_def T ▸ hT1).2 hsq
    rw [h0, mul_zero] at hm; exact mul_ne_zero (hobs ⟨_, hα₁⟩ ▸ hT_ne ⟨_, hα₁⟩) ih hm
/-- Under SR-propagation and nowhere-zero `T_hat`, every entry of `T` is nonzero. -/
theorem ne_zero_of_satisfiesSRProp (hSR : SatisfiesSRProp Ω) (hT : IsExactCompletion Ω T_hat T)
    (hT_ne : ∀ α : Ω, T_hat α ≠ 0) (β : TensorGrid n) : T β ≠ 0 :=
  ne_zero_of_inSRProp hT hT_ne (satisfiesSRProp_iff.mp hSR β)
/-- Every unobserved index `β ∈ srPropSet Ω \ Ω` admits an SR-propagation sequence into `Ω`. -/
theorem exists_srPropagationSeq_of_inSRProp {β : TensorGrid n} (hβ : InSRProp Ω β)
    (hnot : β ∉ Ω) :
    ∃ (m : ℕ) (seq : Fin (m + 1) → TensorGrid n), 0 < m ∧ IsSRPropagationSeq Ω β seq := by
  induction hβ with
  | base hα => exact absurd hα hnot
  | @step α₁ b α₂ γ hsq hα₁ hα₂ _ ih =>
    have hsq' := isSquare_swap hsq; by_cases hbΩ : b ∈ Ω
    · exact ⟨1, Fin.cons γ (Fin.cons b Fin.elim0), Nat.one_pos, isSRPropagationSeq_iff.mpr
        ⟨rfl, hbΩ, fun i ↦ by fin_cases i; exact ⟨α₂, α₁, hα₂, hα₁, hsq'⟩⟩⟩
    · obtain ⟨m, seq, _, hseq⟩ := ih hbΩ; obtain ⟨hs0, _, hstep⟩ := isSRPropagationSeq_iff.mp hseq
      exact ⟨m + 1, Fin.cons γ seq, Nat.succ_pos m, isSRPropagationSeq_iff.mpr ⟨rfl, by rwa
        [← Fin.succ_last m, Fin.cons_succ], Fin.cases ⟨α₂, α₁, hα₂, hα₁, by simpa only
          [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hs0] using hsq'⟩ fun j ↦ by
            simpa only [Fin.castSucc_succ, Fin.cons_succ] using hstep j⟩⟩
private lemma mem_sr_of_seq {m : ℕ} {β : TensorGrid n} {seq : Fin (m + 1) → TensorGrid n}
    (hseq : IsSRPropagationSeq Ω β seq) (i : Fin (m + 1)) : seq i ∈ srPropSet Ω := by
  obtain ⟨_, hslast, hstep⟩ := isSRPropagationSeq_iff.mp hseq
  suffices ∀ k : ℕ, k ≤ m → InSRProp Ω (seq ⟨m - k, by omega⟩) from mem_srPropSet_iff.mpr
    (by simpa only [Nat.sub_sub_self (Fin.is_le i)] using this (m - i.1) (Nat.sub_le m i.1))
  intro k; induction k with
  | zero => exact fun _ ↦ .base hslast
  | succ k ih =>
    intro hk; obtain ⟨α, αt, hα, hαt, hsq⟩ := hstep ⟨m - (k + 1), by omega⟩
    exact .step (isSquare_swap hsq) hαt hα ((show (⟨m - (k + 1), by omega⟩ : Fin m).succ =
      ⟨m - k, by omega⟩ by ext; simp; omega) ▸ ih (by omega))
private lemma deg_smul_fPoly_add {a b : ℝ} {x y : TensorGrid n} :
    (a • fPoly T x + b • fPoly T y).totalDegree ≤ 1 := (totalDegree_add _ _).trans (max_le
  ((totalDegree_smul_le _ _).trans (deg_fPoly T x))
  ((totalDegree_smul_le _ _).trans (deg_fPoly T y)))
private lemma srSeq_ind_aux {m : ℕ} {β : TensorGrid n} {seq : Fin (m + 1) → TensorGrid n}
    (hm : 0 < m) (hseq : IsSRPropagationSeq Ω β seq) (hT : IsExactCompletion Ω T_hat T)
    (hT_ne : ∀ α : Ω, T_hat α ≠ 0) (δ : Fin m → ℝ) (hδ : ∀ i : Fin m, δ i ≠ 0)
    (α_s α_t : Fin m → TensorGrid n) (hstep : ∀ i : Fin m, α_s i ∈ Ω ∧ α_t i ∈ Ω ∧
      IsSquare (α_s i) (seq i.castSucc) (α_t i) (seq i.succ)) :
    ∀ k : ℕ, (hk : k < m) → ∃ (c : ℝ) (p : Poly n), IsBoundedDegreeSOS 1 p ∧
      (∀ x : TensorGrid n → ℝ, (∀ γ ∈ srPropSet Ω, x γ = T γ) → eval x p = 0) ∧
      ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
        ((∑ i : Fin m with i.1 < k + 1, C (δ i ^ 2) * gPoly T (seq i.castSucc)) -
          C (2 * c) * hPoly T (seq ⟨k + 1, Nat.succ_lt_succ hk⟩) (α_t ⟨k, hk⟩))
        (C (δ ⟨0, hm⟩ ^ 2) * (fPoly T (seq 0) -
          C (T (seq 0) / T (α_s ⟨0, hm⟩)) * fPoly T (α_s ⟨0, hm⟩)) ^ 2 + p) := by
  obtain ⟨hT1, hobs⟩ := isExactCompletion_iff.mp hT
  have hle1 : IsRankAtMostOneTensor T := (isRankOneTensor_def T ▸ hT1).2
  have hcomm (x y : TensorGrid n) : hPoly T x y = hPoly T y x := by simp [hPoly_def, mul_comm]
  intro k; induction k with
  | zero =>
    intro hk; let i₀ : Fin m := ⟨0, hm⟩; obtain ⟨hα₀, _, hsq₀⟩ := hstep i₀
    let t₀ := T (seq 0) / T (α_s i₀)
    have ht₀ : T (seq 0) = t₀ * T (α_s i₀) := (div_mul_cancel₀ _ (hobs ⟨_, hα₀⟩ ▸ hT_ne _)).symm
    refine ⟨δ i₀ ^ 2 * t₀, 0, isBoundedDegreeSOS_zero 1, fun _ _ ↦ by simp,
      modEqSubspace_iff_sub_mem.mpr ?_⟩
    rw [show (Finset.univ.filter fun i : Fin m ↦ i.1 < 1) = {i₀} from Finset.ext fun i ↦ by
      simp [i₀, Fin.ext_iff], Finset.sum_singleton, add_zero]
    convert sub_mem (Submodule.mem_sup_left (Submodule.smul_mem _ (δ i₀ ^ 2 * t₀ ^ 2)
      (gPoly_mem_obsSubspaceI2 hα₀ (hobs ⟨_, hα₀⟩)))) (Submodule.mem_sup_right (Submodule.smul_mem _
      (2 * (δ i₀ ^ 2 * t₀)) (hPoly_sub_hPoly_mem_squareSubspaceJ2 hsq₀
      (isRankAtMostOneTensor_mul_eq_of_isSquare hle1 hsq₀)))) using 1
    rw [show (⟨0, hm⟩ : Fin m) = i₀ from rfl, show i₀.castSucc = 0 from rfl, show
      (⟨0 + 1, Nat.succ_lt_succ hk⟩ : Fin (m + 1)) = i₀.succ from rfl, show T (seq 0) / T (α_s i₀)
      = t₀ from rfl]; simp only [fPoly_def, gPoly_def, hPoly_def, ht₀, smul_eq_C_mul, map_mul,
      map_pow, map_ofNat]; ring
  | succ k ih =>
    intro hk1; have hk : k < m := Nat.lt_of_succ_lt hk1; obtain ⟨cp, pp, hpp, hevp, hmp⟩ := ih hk
    let ik : Fin m := ⟨k + 1, hk1⟩; obtain ⟨hαk, _, hsqk⟩ := hstep ik
    have hαtp : α_t ⟨k, hk⟩ ∈ Ω := (hstep ⟨k, hk⟩).2.1
    have hTαk : T (α_s ik) ≠ 0 := hobs ⟨_, hαk⟩ ▸ hT_ne ⟨_, hαk⟩
    let dk := δ ik; let t₁ := T (seq ik.castSucc) / T (α_s ik)
    let t₂ := T (α_t ⟨k, hk⟩) / T (α_s ik); let r := cp / dk; let s := dk * t₁ + r * t₂
    have ht₁ : T (seq ik.castSucc) = t₁ * T (α_s ik) := (div_mul_cancel₀ _ hTαk).symm
    have ht₂ : T (α_t ⟨k, hk⟩) = t₂ * T (α_s ik) := (div_mul_cancel₀ _ hTαk).symm
    have hr : cp = dk * r := (mul_div_cancel₀ cp (hδ ik)).symm
    let qb := (dk • fPoly T (seq ik.castSucc) + r • fPoly T (α_t ⟨k, hk⟩) +
      (-s) • fPoly T (α_s ik)) ^ 2
    obtain ⟨go, hgo, hsh, heh⟩ := hPoly_sos_ev hobs (2 * r * s) hαtp hαk
    refine ⟨dk * s, pp + qb + (C (2 * r * s) * hPoly T (α_t ⟨k, hk⟩) (α_s ik) + go),
      (hpp.add (isBoundedDegreeSOS_sq ((totalDegree_add _ _).trans (max_le deg_smul_fPoly_add
      ((totalDegree_smul_le _ _).trans (deg_fPoly _ _)))))).add hsh, fun x hx ↦ by
      rw [map_add, map_add, hevp x hx, heh x hx, zero_add, add_zero]; simp [qb, smul_eq_C_mul,
        hx _ (mem_sr_of_seq hseq ik.castSucc), hx _ (sr_base Ω hαtp), hx _ (sr_base Ω hαk)],
      modEqSubspace_iff_sub_mem.mpr ?_⟩
    rw [show (Finset.univ.filter fun i : Fin m ↦ i.1 < k + 1 + 1) = insert ik (Finset.univ.filter
      fun i : Fin m ↦ i.1 < k + 1) from Finset.ext fun i ↦ by simp [ik, Fin.ext_iff]; omega,
      Finset.sum_insert (by simp [ik]), add_comm]
    convert sub_mem (add_mem (modEqSubspace_iff_sub_mem.mp hmp) (Submodule.mem_sup_left (add_mem
      (add_mem (Submodule.smul_mem _ (r ^ 2) (gPoly_mem_obsSubspaceI2 hαtp (hobs ⟨_, hαtp⟩)))
      (Submodule.smul_mem _ (s ^ 2) (gPoly_mem_obsSubspaceI2 hαk (hobs ⟨_, hαk⟩)))) hgo)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ (2 * (dk * s))
      (hPoly_sub_hPoly_mem_squareSubspaceJ2 hsqk (isRankAtMostOneTensor_mul_eq_of_isSquare hle1
      hsqk)))) using 1
    rw [show qb = C (dk ^ 2) * gPoly T (seq ik.castSucc) + C (r ^ 2) * gPoly T (α_t ⟨k, hk⟩) +
      C (s ^ 2) * gPoly T (α_s ik) + C (2 * cp) * hPoly T (seq ik.castSucc) (α_t ⟨k, hk⟩) -
      C (2 * (dk * s)) * hPoly T (seq ik.castSucc) (α_s ik) - C (2 * r * s) * hPoly T
      (α_t ⟨k, hk⟩) (α_s ik) by simp only [qb, s, fPoly_def, gPoly_def, hPoly_def, ht₁, ht₂, hr,
        smul_eq_C_mul, map_add, map_mul, map_neg, map_pow, map_ofNat]; ring,
      show seq ⟨k + 1, Nat.succ_lt_succ hk⟩ = seq ik.castSucc from rfl,
      show seq ⟨k + 1 + 1, Nat.succ_lt_succ hk1⟩ = seq ik.succ from rfl,
      show α_t ⟨k + 1, hk1⟩ = α_t ik from rfl, hcomm (seq ik.castSucc) (α_s ik),
      hcomm (seq ik.succ) (α_t ik)]; simp only [smul_eq_C_mul, mul_sub]; abel
/-- Inductive sum-of-squares congruence along an SR-propagation sequence up to step `ℓ ≤ m`. -/
theorem srPropagationSeq_induction_sos {m : ℕ} {β : TensorGrid n}
    {seq : Fin (m + 1) → TensorGrid n} (hm : 0 < m) (hseq : IsSRPropagationSeq Ω β seq)
    (hT : IsExactCompletion Ω T_hat T) (hT_ne : ∀ α : Ω, T_hat α ≠ 0) {ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (δ : Fin m → ℝ) (hδ : ∀ i : Fin m, δ i ≠ 0) :
    ∃ (α₀ α_tilde : TensorGrid n) (c : ℝ) (p : MvPolynomial (TensorGrid n) ℝ),
      α₀ ∈ Ω ∧ α_tilde ∈ Ω ∧ IsBoundedDegreeSOS 1 p ∧
      ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
        ((∑ i : Fin m with i.1 < ℓ, C (δ i ^ 2) * gPoly T (seq i.castSucc)) -
          C (2 * c) * hPoly T (seq ⟨ℓ, Nat.lt_succ_of_le hℓm⟩) α_tilde)
        (C (δ ⟨0, hm⟩ ^ 2) * (fPoly T (seq 0) - C (T (seq 0) / T α₀) * fPoly T α₀) ^ 2 + p) := by
  choose α_s α_t hst using (isSRPropagationSeq_iff.mp hseq).2.2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  obtain ⟨c, p, hp, _, hmod⟩ := srSeq_ind_aux hm hseq hT hT_ne δ hδ α_s α_t hst k (by omega)
  exact ⟨α_s ⟨0, hm⟩, α_t ⟨k, by omega⟩, c, p, (hst ⟨0, hm⟩).1, (hst ⟨k, by omega⟩).2.1, hp, hmod⟩
/-- Full-sequence sum-of-squares congruence along an SR-propagation sequence into `Ω`. -/
theorem srPropagationSeq_end_sos {m : ℕ} {β : TensorGrid n} {seq : Fin (m + 1) → TensorGrid n}
    (hm : 0 < m) (hseq : IsSRPropagationSeq Ω β seq) (hT : IsExactCompletion Ω T_hat T)
    (hT_ne : ∀ α : Ω, T_hat α ≠ 0) (δ : Fin (m + 1) → ℝ) (hδ : ∀ i : Fin m, δ i.castSucc ≠ 0) :
    ∃ (α₀ : TensorGrid n) (p : MvPolynomial (TensorGrid n) ℝ),
      α₀ ∈ Ω ∧ IsBoundedDegreeSOS 1 p ∧
      (∀ x : TensorGrid n → ℝ, (∀ γ ∈ srPropSet Ω, x γ = T γ) → eval x p = 0) ∧
      ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
        (∑ i : Fin (m + 1), C (δ i ^ 2) * gPoly T (seq i))
        (C (δ 0 ^ 2) * (fPoly T β - C (T β / T α₀) * fPoly T α₀) ^ 2 + p) := by
  obtain ⟨hs0, hslast, hstep⟩ := isSRPropagationSeq_iff.mp hseq
  obtain ⟨_, hobs⟩ := isExactCompletion_iff.mp hT; choose α_s α_t hst using hstep
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hk : k < k + 1 := Nat.lt_succ_self k
  obtain ⟨c, pm, hpm, hevm, hmod⟩ := srSeq_ind_aux hm hseq hT hT_ne (fun i ↦ δ i.castSucc) hδ
    α_s α_t hst k hk
  obtain ⟨ge, hge, hse, heve⟩ := hPoly_sos_ev hobs (2 * c) hslast (hst ⟨k, hk⟩).2.1
  refine ⟨α_s ⟨0, hm⟩, pm + (C (2 * c) * hPoly T (seq (Fin.last (k + 1))) (α_t ⟨k, hk⟩) + ge),
    (hst ⟨0, hm⟩).1, hpm.add hse, fun x hx ↦ by rw [map_add, hevm x hx, heve x hx, add_zero],
    modEqSubspace_iff_sub_mem.mpr ?_⟩
  rw [Finset.filter_true_of_mem fun i _ ↦ i.2, modEqSubspace_iff_sub_mem, show δ (⟨0, hm⟩ :
    Fin (k + 1)).castSucc = δ 0 from rfl, hs0, show (⟨k + 1, Nat.succ_lt_succ hk⟩ : Fin (k + 2)) =
    Fin.last (k + 1) from rfl] at hmod
  rw [Fin.sum_univ_castSucc]; convert add_mem hmod (Submodule.mem_sup_left (sub_mem hge
    (Submodule.smul_mem _ (δ (Fin.last (k + 1)) ^ 2) (gPoly_mem_obsSubspaceI2 hslast
    (hobs ⟨_, hslast⟩))))) using 1; rw [smul_eq_C_mul]; abel
/-- Full-sequence SR-propagation SOS certificate with prescribed `δ₀ ≠ 0` and tail `< ε`. -/
theorem exists_srPropagationSeq_end_sos_lt {m : ℕ} {β : TensorGrid n}
    {seq : Fin (m + 1) → TensorGrid n} (hm : 0 < m) (hseq : IsSRPropagationSeq Ω β seq)
    (hT : IsExactCompletion Ω T_hat T) (hT_ne : ∀ α : Ω, T_hat α ≠ 0)
    {δ₀ ε : ℝ} (hδ₀ : δ₀ ≠ 0) (hε : 0 < ε) :
    ∃ (δ : Fin (m + 1) → ℝ) (α₀ : TensorGrid n) (p : MvPolynomial (TensorGrid n) ℝ),
      δ 0 = δ₀ ∧ (∀ j : Fin m, 0 < δ j.succ) ∧ (∑ j : Fin m, δ j.succ ^ 2) < ε ∧
      α₀ ∈ Ω ∧ IsBoundedDegreeSOS 1 p ∧
      ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
        (∑ i : Fin (m + 1), C (δ i ^ 2) * gPoly T (seq i))
        (C (δ₀ ^ 2) * (fPoly T β - C (T β / T α₀) * fPoly T α₀) ^ 2 + p) := by
  let r := Real.sqrt (ε / (2 * m)); have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let δ : Fin (m + 1) → ℝ := fun i ↦ if i = 0 then δ₀ else r
  obtain ⟨α₀, p, hα₀, hp, _, hmod⟩ := srPropagationSeq_end_sos hm hseq hT hT_ne δ
    (fun i ↦ by by_cases h0 : i.castSucc = 0 <;> simp [δ, h0, hδ₀, hr_pos.ne'])
  refine ⟨δ, α₀, p, by simp [δ], fun j ↦ by simp [δ, Fin.succ_ne_zero, hr_pos], ?_, hα₀, hp,
    by simpa [δ] using hmod⟩
  simp only [δ, Fin.succ_ne_zero, ite_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, r, Real.sq_sqrt (by positivity : 0 ≤ ε / (2 * m))]
  rw [show (m : ℝ) * (ε / (2 * m)) = ε / 2 by field_simp [(Nat.cast_pos.mpr hm).ne']]; linarith
private lemma mulVec_zero_iff_ev (Ω : Finset (TensorGrid n)) {Q : LiftMat n} (hQ : Q.PosSemidef)
    (hev : ∀ x : TensorGrid n → ℝ, eval x (quadGramPoly Q) = 0 ↔ ∀ γ ∈ srPropSet Ω, x γ = T γ)
    (u : Unit ⊕ TensorGrid n → ℝ) :
    Q.mulVec u = 0 ↔ ∀ γ ∈ srPropSet Ω, u (.inr γ) = T γ * u (.inl ()) := by
  have hT0 : Q.mulVec (liftedVec T) = 0 :=
    (posSemidef_mulVec_eq_zero_iff_dotProduct_eq_zero hQ _).mpr
      (by rw [← eval_quadGramPoly]; exact (hev T).mpr fun _ _ ↦ rfl)
  let x : TensorGrid n → ℝ := fun β ↦ u (.inr β) + (1 - u (.inl ())) * T β
  rw [← show Q.mulVec (liftedVec x) = Q.mulVec u by
      rw [show liftedVec x = u + (1 - u (.inl ())) • liftedVec T by ext (⟨⟩ | β) <;> simp [x],
        mulVec_add, mulVec_smul, hT0, smul_zero, add_zero],
    posSemidef_mulVec_eq_zero_iff_dotProduct_eq_zero hQ, ← eval_quadGramPoly, hev]
  exact forall₂_congr fun γ _ ↦ by dsimp [x]; constructor <;> intro h <;> linarith
private lemma eq_zero_of_sum_mul_sq {ι : Type*} [Fintype ι] {w f : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h0 : ∑ i, w i * f i ^ 2 = 0) {i : ι} (hi : 0 < w i) : f i = 0 :=
  sq_eq_zero_iff.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (hw j) (sq_nonneg _)).mp h0 i (Finset.mem_univ i))).resolve_left hi.ne')
private lemma deg_linear_combo (a b : ℝ) (α β : TensorGrid n) :
    (C a * X α - C b * X β).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg, ← smul_eq_C_mul, ← smul_eq_C_mul, ← neg_smul]
  exact (totalDegree_add _ _).trans (max_le ((totalDegree_smul_le _ _).trans (by simp))
    ((totalDegree_smul_le _ _).trans (by simp)))
/-- Sum-of-squares certificate and exact Gram rank on `srPropSet Ω`. -/
theorem exists_sos_on_srPropSet {ξ : TensorGrid n → ℝ} (hT : IsExactCompletion Ω T_hat T)
    (hT_ne : ∀ α : Ω, T_hat α ≠ 0) (hξ_pos : ∀ β ∈ srPropSet Ω, 0 < ξ β)
    (hξ_zero : ∀ β, β ∉ srPropSet Ω → ξ β = 0) {η_tol : ℝ} (hη_tol : 0 < η_tol) :
    ∃ (η : TensorGrid n → ℝ) (α_map : TensorGrid n → TensorGrid n)
      (p_tilde : MvPolynomial (TensorGrid n) ℝ)
      (Q_bar : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ),
      (∀ β ∈ srPropSet Ω, 0 < η β ∧ η β ∈ Set.Icc (ξ β - η_tol) (ξ β) ∧ α_map β ∈ Ω) ∧
      IsBoundedDegreeSOS 1 p_tilde ∧ Q_bar.PosSemidef ∧
      (∀ u : Unit ⊕ TensorGrid n → ℝ,
        Q_bar.mulVec u = 0 ↔ ∀ γ ∈ srPropSet Ω, u (.inr γ) = T γ * u (.inl ())) ∧
      (∀ S : Finset (TensorGrid n), (∀ γ, γ ∈ S ↔ γ ∈ srPropSet Ω) → Q_bar.rank = S.card) ∧
      quadGramPoly Q_bar =
        (∑ β : TensorGrid n,
          C (η β) * (X β - C (T β / T (α_map β)) * X (α_map β)) ^ 2) + p_tilde ∧
      ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
        (∑ β : TensorGrid n, C (ξ β) * gPoly T β) (quadGramPoly Q_bar) := by
  classical
  obtain ⟨_, hobs⟩ := isExactCompletion_iff.mp hT
  let U := Finset.univ.filter fun β : TensorGrid n ↦ β ∈ srPropSet Ω ∧ β ∉ Ω
  have hmemU (β : TensorGrid n) : β ∈ U ↔ β ∈ srPropSet Ω ∧ β ∉ Ω := by simp [U]
  choose mU seqU hmU hseqU using fun b : U ↦ exists_srPropagationSeq_of_inSRProp
    (mem_srPropSet_iff.mp ((hmemU b.1).mp b.2).1) ((hmemU b.1).mp b.2).2
  obtain ⟨B, hB_pos, hB_tol, hB_ξ⟩ : ∃ B : ℝ, 0 < B ∧ B ≤ η_tol / 2 ∧ ∀ b : U, B ≤ ξ b.1 / 2 :=
    if hne : U.Nonempty then let ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_inf' hne ξ
      ⟨min (U.inf' hne ξ / 2) (η_tol / 2), lt_min (half_pos (hxe ▸ hξ_pos x ((hmemU x).mp hx).1))
        (half_pos hη_tol), min_le_right _ _, fun b ↦ (min_le_left _ _).trans
        (div_le_div_of_nonneg_right (Finset.inf'_le ξ b.2) two_pos.le)⟩
    else ⟨η_tol / 2, half_pos hη_tol, le_rfl, fun b ↦ absurd ⟨b.1, b.2⟩ hne⟩
  let ε_s := B / (U.card + 1 : ℝ); let cU (b : U) : ℝ := ε_s / (2 * mU b)
  let wU (b : U) (γ : TensorGrid n) : ℝ := ∑ j : Fin (mU b), if seqU b j.succ = γ then cU b else 0
  let ϱ (γ : TensorGrid n) : ℝ := ∑ b : U, wU b γ
  have hcU (b : U) : 0 < cU b :=
    div_pos (div_pos hB_pos (by positivity)) (mul_pos two_pos (Nat.cast_pos.mpr (hmU b)))
  have hϱ_nn (γ : TensorGrid n) : 0 ≤ ϱ γ :=
    Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> linarith [hcU b]
  have hϱ_lt (γ : TensorGrid n) : ϱ γ < B := by
    have h1 : ϱ γ ≤ ∑ _b : U, ε_s / 2 := Finset.sum_le_sum fun b _ ↦ (Finset.sum_le_sum fun _ _ ↦
      by split_ifs; exacts [le_rfl, (hcU b).le]).trans_eq <| by
        simp [cU]; field_simp [(Nat.cast_pos.mpr (hmU b)).ne']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at h1
    nlinarith [mul_div_cancel₀ B (by positivity : (U.card + 1 : ℝ) ≠ 0),
      div_pos hB_pos (by positivity)]
  let η (β : TensorGrid n) : ℝ := if β ∈ U then ξ β - ϱ β else ξ β
  have hη_U (b : U) : 0 < η b.1 := by simp [η, b.2]; linarith [hB_ξ b, hϱ_lt b.1]
  have hη_pos (β : TensorGrid n) (hβ : β ∈ srPropSet Ω) : 0 < η β :=
    if hU : β ∈ U then hη_U ⟨β, hU⟩ else by simp [η, hU, hξ_pos β hβ]
  have hη_zero (β : TensorGrid n) (hP : β ∉ srPropSet Ω) : η β = 0 := by
    simp [η, show β ∉ U from fun h ↦ hP ((hmemU β).mp h).1, hξ_zero β hP]
  have hη_nn (β : TensorGrid n) : 0 ≤ η β :=
    if h : β ∈ srPropSet Ω then (hη_pos β h).le else (hη_zero β h).ge
  let δU (b : U) (i : Fin (mU b + 1)) : ℝ := if i = 0 then √(η b.1) else √(cU b)
  choose αU pU hαU hpU hevU hmodU0 using fun b : U ↦ srPropagationSeq_end_sos (hmU b) (hseqU b)
    hT hT_ne (δU b) (fun i ↦ by by_cases h0 : i.castSucc = 0 <;> simp [δU, h0,
      (Real.sqrt_pos.mpr (hη_U b)).ne', (Real.sqrt_pos.mpr (hcU b)).ne'])
  let αm (β : TensorGrid n) : TensorGrid n := if h : β ∈ U then αU ⟨β, h⟩ else β
  have hα_mem (β : TensorGrid n) (hβ : β ∈ srPropSet Ω) : αm β ∈ Ω :=
    if hU : β ∈ U then by simp only [αm, hU, dite_true]; exact hαU ⟨β, hU⟩
    else by simp only [αm, hU, dite_false]; by_contra hn; exact hU ((hmemU β).mpr ⟨hβ, hn⟩)
  let po : Poly n := ∑ α : Ω, C (ξ α.1) * (fPoly T α.1) ^ 2; let pr : Poly n := ∑ b : U, pU b
  let ps : Poly n := ∑ β, C (η β) * (X β - C (T β / T (αm β)) * X (αm β)) ^ 2
  have hpo : IsBoundedDegreeSOS 1 po := IsBoundedDegreeSOS.sum fun α _ ↦
    sos_C_mul_sq (hξ_pos α.1 (sr_base Ω α.2)).le (deg_fPoly T α.1)
  have hpr : IsBoundedDegreeSOS 1 pr := IsBoundedDegreeSOS.sum fun b _ ↦ hpU b
  have hps : IsBoundedDegreeSOS 1 ps := IsBoundedDegreeSOS.sum fun β _ ↦
    sos_C_mul_sq (hη_nn β) (by simpa only [C_1, one_mul] using deg_linear_combo 1 _ β (αm β))
  obtain ⟨Qb, hQ, hQp⟩ :=
    isBoundedDegreeSOS_one_iff_exists_posSemidef_quadGramPoly.mp (hps.add (hpo.add hpr))
  have hQ_ker := mulVec_zero_iff_ev Ω hQ (T := T) fun x ↦ by
    rw [hQp]; refine ⟨fun h0 ↦ ?_, fun hx ↦ ?_⟩
    · simp only [map_add] at h0
      have hobs0 : eval x po = 0 := by
        linarith [hps.eval_nonneg x, hpo.eval_nonneg x, hpr.eval_nonneg x]
      have hsr0 : eval x ps = 0 := by
        linarith [hps.eval_nonneg x, hpo.eval_nonneg x, hpr.eval_nonneg x]
      simp only [po, map_sum, map_mul, map_pow, eval_C, eval_fPoly] at hobs0
      have hx_obs (α : Ω) : x α.1 = T α.1 := by
        have := eq_zero_of_sum_mul_sq (fun a : Ω ↦ (hξ_pos a.1 (sr_base Ω a.2)).le) hobs0
          (hξ_pos α.1 (sr_base Ω α.2)); linarith
      intro γ hγ; by_cases hγΩ : γ ∈ Ω; · exact hx_obs ⟨γ, hγΩ⟩
      simp only [ps, map_sum, map_mul, map_pow, map_sub, eval_C, eval_X] at hsr0
      have hsq0 := eq_zero_of_sum_mul_sq hη_nn hsr0 (hη_U ⟨γ, (hmemU γ).mpr ⟨hγ, hγΩ⟩⟩)
      rw [hx_obs ⟨αm γ, hα_mem γ hγ⟩, div_mul_cancel₀ _ (hobs ⟨_, hα_mem γ hγ⟩ ▸ hT_ne _)]
        at hsq0; linarith
    · simp only [ps, po, pr, map_add, map_sum]
      rw [Finset.sum_eq_zero fun β _ ↦ by
        by_cases hP : β ∈ srPropSet Ω
        · simp [hx β hP, hx _ (sr_base Ω (hα_mem β hP)),
            div_mul_cancel₀ _ (hobs ⟨_, hα_mem β hP⟩ ▸ hT_ne _)]
        · simp [hη_zero β hP], Finset.sum_eq_zero fun α _ ↦ by simp [hx α.1 (sr_base Ω α.2)],
        Finset.sum_eq_zero fun b _ ↦ hevU b x hx, add_zero, add_zero]
  refine ⟨η, αm, po + pr, Qb, fun β hβ ↦ ⟨hη_pos β hβ, ?_, hα_mem β hβ⟩, hpo.add hpr, hQ, hQ_ker,
    fun S hS ↦ rank_of_ker (T := T) fun u ↦ (hQ_ker u).trans ⟨fun h γ hγ ↦ h γ ((hS γ).mp hγ),
      fun h γ hγ ↦ h γ ((hS γ).mpr hγ)⟩, hQp, ?_⟩
  · dsimp only [η]; rw [Set.mem_Icc]; by_cases hU : β ∈ U
    · simp only [hU, ite_true]; exact ⟨by linarith [hϱ_lt β, hB_tol], by linarith [hϱ_nn β]⟩
    · simp only [hU, ite_false]; exact ⟨by linarith, le_rfl⟩
  · rw [modEqSubspace_iff_sub_mem]
    have hU_sum (f : TensorGrid n → Poly n) : (∑ b : U, f b.1) = ∑ β, if β ∈ U then f β else 0 :=
      (Finset.sum_coe_sort U f).trans (by rw [← Finset.sum_filter]; congr 1; ext; simp)
    let rhsU (b : U) : Poly n := C (η b.1) * (X b.1 - C (T b.1 / T (αU b)) * X (αU b)) ^ 2 + pU b
    let lhsU (b : U) : Poly n := C (η b.1) * gPoly T b.1 + ∑ γ, C (wU b γ) * gPoly T γ
    have hsm : (∑ b : U, rhsU b) - ∑ b : U, lhsU b ∈ obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n :=
      Finset.sum_sub_distrib (f := rhsU) (g := lhsU) ▸ sum_mem fun b _ ↦ by
        have hδ0 : δU b 0 ^ 2 = η b.1 := by simp [δU, Real.sq_sqrt (hη_U b).le]
        have hl : (∑ i : Fin (mU b + 1), C (δU b i ^ 2) * gPoly T (seqU b i)) = lhsU b := by
          rw [Fin.sum_univ_succ, (isSRPropagationSeq_iff.mp (hseqU b)).1, hδ0]; dsimp only [lhsU]
          rw [Finset.sum_congr rfl fun j _ ↦ show C (δU b j.succ ^ 2) * gPoly T (seqU b j.succ) =
            ∑ γ, C (if seqU b j.succ = γ then cU b else 0) * gPoly T γ from ((Finset.sum_eq_single
            (seqU b j.succ) (fun γ _ hγ ↦ by simp [Ne.symm hγ]) (by simp)).trans (by simp [δU,
            j.succ_ne_zero, Real.sq_sqrt (hcU b).le])).symm, Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun γ _ ↦ by rw [← Finset.sum_mul, ← map_sum]
        have hm0 := hmodU0 b; rw [hδ0, hl, show fPoly T b.1 - C (T b.1 / T (αU b)) *
          fPoly T (αU b) = X b.1 - C (T b.1 / T (αU b)) * X (αU b) by rw [fPoly_def, fPoly_def,
          mul_sub, ← map_mul, div_mul_cancel₀ _ (hobs ⟨_, hαU b⟩ ▸ hT_ne _)]; ring] at hm0
        exact modEqSubspace_iff_sub_mem.mp hm0
    have hlhs : (∑ b : U, lhsU b) = ∑ β, C ((if β ∈ U then η β else 0) + ϱ β) * gPoly T β := by
      dsimp only [lhsU]; rw [Finset.sum_add_distrib, hU_sum (fun x ↦ C (η x) * gPoly T x),
        Finset.sum_comm, show (∑ γ, ∑ b : U, C (wU b γ) * gPoly T γ) =
          ∑ β, C (ϱ β) * gPoly T β from Finset.sum_congr rfl fun γ _ ↦ by
            rw [← Finset.sum_mul, ← map_sum], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> simp [add_mul]
    have hrhs : quadGramPoly Qb = po + ∑ b : U, rhsU b := by
      dsimp only [rhsU]; rw [hQp, Finset.sum_add_distrib]
      simp_rw [show ∀ b : U, αU b = αm b.1 from fun b ↦ by simp [αm, b.2],
        hU_sum (fun x ↦ C (η x) * (X x - C (T x / T (αm x)) * X (αm x)) ^ 2)]
      rw [show ps = ∑ β, if β ∈ U then C (η β) * (X β - C (T β / T (αm β)) * X (αm β)) ^ 2
        else 0 from Finset.sum_congr rfl fun β _ ↦ by
        split_ifs with hU; · rfl
        by_cases hP : β ∈ srPropSet Ω
        · simp [αm, hU, div_self (hobs ⟨_, Classical.not_not.mp fun hn ↦ hU ((hmemU β).mpr
            ⟨hP, hn⟩)⟩ ▸ hT_ne _)]
        · simp [hη_zero β hP]]; dsimp only [pr]; abel
    have hpoI : po ∈ obsSubspaceI2 Ω T_hat := sum_mem fun α _ ↦ by
      rw [show C (ξ α.1) * (fPoly T α.1) ^ 2 = ξ α.1 • (gPoly T α.1 - (2 * T α.1) • fPoly T α.1)
        by simp only [fPoly_def, gPoly_def, smul_eq_C_mul, map_mul, map_pow, map_ofNat]; ring]
      exact Submodule.smul_mem _ _ (sub_mem (gPoly_mem_obsSubspaceI2 α.2 (hobs α))
        (Submodule.smul_mem _ _ (fPoly_mem_obsSubspaceI2 α.2 (hobs α))))
    have hdo : (∑ β, C ((if β ∈ U then η β else 0) + ϱ β) * gPoly T β) -
        (∑ β, C (ξ β) * gPoly T β) ∈ obsSubspaceI2 Ω T_hat := by
      rw [← Finset.sum_sub_distrib]; refine sum_mem fun β _ ↦ ?_
      by_cases hU : β ∈ U; · simp [hU, η]
      by_cases hΩ : β ∈ Ω
      · rw [show C ((if β ∈ U then η β else 0) + ϱ β) * gPoly T β - C (ξ β) * gPoly T β =
          (ϱ β - ξ β) • gPoly T β by simp [hU, smul_eq_C_mul, sub_mul]]
        exact Submodule.smul_mem _ _ (gPoly_mem_obsSubspaceI2 hΩ (hobs ⟨_, hΩ⟩))
      · have hnotP : β ∉ srPropSet Ω := fun hP ↦ hU ((hmemU β).mpr ⟨hP, hΩ⟩)
        have hϱ0 : ϱ β = 0 := Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          simp [show seqU b j.succ ≠ β from fun he ↦ hnotP (he ▸ mem_sr_of_seq (hseqU b) j.succ)]
        simp [hU, hϱ0, hξ_zero β hnotP]
    rw [hrhs]; rw [hlhs] at hsm
    convert add_mem hsm (Submodule.mem_sup_left (add_mem hpoI hdo)) using 1; abel
/-- Full-rank SOS certificate under SR-propagation on `TensorGrid n`. -/
theorem exists_sos_gram_rank_gridSize_of_satisfiesSRProp {ξ : TensorGrid n → ℝ}
    (hSR : SatisfiesSRProp Ω) (hT : IsExactCompletion Ω T_hat T) (hT_ne : ∀ α : Ω, T_hat α ≠ 0)
    (hξ : ∀ β : TensorGrid n, 0 < ξ β) {η_tol : ℝ} (hη_tol : 0 < η_tol) :
    ∃ (η : TensorGrid n → ℝ) (α_map : TensorGrid n → TensorGrid n)
      (p_tilde : MvPolynomial (TensorGrid n) ℝ)
      (Q_bar : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ),
      (∀ β : TensorGrid n, 0 < η β ∧ η β ∈ Set.Icc (ξ β - η_tol) (ξ β) ∧ α_map β ∈ Ω) ∧
      IsBoundedDegreeSOS 1 p_tilde ∧ Q_bar.PosSemidef ∧ Q_bar.rank = gridSize n ∧
      Q_bar.mulVec (liftedVec T) = 0 ∧
      quadGramPoly Q_bar =
        (∑ β : TensorGrid n,
          C (η β) * (X β - C (T β / T (α_map β)) * X (α_map β)) ^ 2) + p_tilde ∧
      ModEqSubspace (obsSubspaceI2 Ω T_hat ⊔ squareSubspaceJ2 n)
        (∑ β : TensorGrid n, C (ξ β) * gPoly T β) (quadGramPoly Q_bar) := by
  have hm : ∀ β, β ∈ srPropSet Ω := fun β ↦ mem_srPropSet_iff.mpr (satisfiesSRProp_iff.mp hSR β)
  obtain ⟨η, αm, pt, Qb, hη, hp, hQ, hker, hrank, hpoly, hmod⟩ :=
    exists_sos_on_srPropSet hT hT_ne (fun β _ ↦ hξ β) (fun β hn ↦ absurd (hm β) hn) hη_tol
  exact ⟨η, αm, pt, Qb, fun β ↦ hη β (hm β), hp, hQ, by rw [hrank Finset.univ fun γ ↦ ⟨fun _ ↦
    hm γ, fun _ ↦ Finset.mem_univ γ⟩, Finset.card_univ, card_tensorGrid],
    (hker (liftedVec T)).mpr fun _ _ ↦ by simp, hpoly, hmod⟩

/-! ### 4. Noisy quadratic-penalty sum-of-squares approximation -/
private lemma coeffs_mem_I2 {p : Poly n} (hp : p ∈ obsSubspaceI2 Ω T_hat) : ∃ ν μ : Ω → ℝ, p =
    ∑ α : Ω, (C (ν α) * (X α.1 - C (T_hat α)) + C (μ α) * (X α.1 ^ 2 - C (T_hat α ^ 2))) := by
  classical
  refine Submodule.span_induction (p := fun p _ ↦ ∃ ν μ : Ω → ℝ, p = ∑ α : Ω, (C (ν α) *
      (X α.1 - C (T_hat α)) + C (μ α) * (X α.1 ^ 2 - C (T_hat α ^ 2)))) ?_ ⟨0, 0, by simp⟩
    (fun _ _ _ _ ⟨ν₁, μ₁, x⟩ ⟨ν₂, μ₂, y⟩ ↦ ⟨ν₁ + ν₂, μ₁ + μ₂, by
      rw [x, y, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply, map_add, add_mul]; abel⟩)
    (fun r _ _ ⟨ν, μ, x⟩ ↦ ⟨r • ν, r • μ, by
      rw [x, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, smul_add, smul_eq_C_mul, map_mul]; ring⟩)
    (obsSubspaceI2_def Ω T_hat ▸ hp)
  rintro _ (⟨α₀, rfl⟩ | ⟨α₀, rfl⟩)
  · exact ⟨fun α ↦ if α = α₀ then 1 else 0, 0, by simp⟩
  · exact ⟨0, fun α ↦ if α = α₀ then 1 else 0, by simp⟩
private lemma noisy_term_bound {M C_pen ν μ t e_val E : ℝ} (hM1 : 1 ≤ M) (hC : 2 * M ≤ C_pen)
    (hν : |ν| ≤ M) (hμ : |μ| ≤ M) (ht : |t| ≤ M) (he : |e_val| ≤ E) :
    |(ν * e_val + μ * (2 * t * e_val + e_val ^ 2)) -
        (ν + 2 * μ * (t + e_val)) ^ 2 / (4 * (C_pen + μ))| ≤
      (2 * (3 * M ^ 2) + 2 * (3 * M ^ 2) ^ 2) * (E + E ^ 2 + 1 / C_pen) := by
  let L := 3 * M ^ 2; let u := ν + 2 * μ * t; let a := C_pen + μ; let b := u + 2 * μ * e_val
  have hCp : 0 < C_pen := by linarith
  have ha : 0 < 4 * a := by linarith [(abs_le.mp hμ).1]
  have hu : |u| ≤ L := (abs_add_le _ _).trans <| by
    rw [abs_mul, abs_mul, abs_two]; nlinarith [abs_nonneg μ, abs_nonneg t, sq_nonneg (M - 1)]
  have hdl : b ^ 2 / (4 * a) ≤ L ^ 2 * (1 / C_pen) + L ^ 2 * E ^ 2 := (div_le_iff₀ ha).mpr <| by
    have h2 : |2 * μ * e_val| ≤ L * E := by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul (by nlinarith [sq_nonneg (M - 1)]) he (abs_nonneg _) (by positivity)
    have : b ^ 2 ≤ 2 * L ^ 2 + 2 * L ^ 2 * E ^ 2 := by
      dsimp [b]; nlinarith [abs_le.mp hu, abs_le.mp h2, sq_nonneg (u - 2 * μ * e_val)]
    have : 2 * C_pen * (1 / C_pen) = 2 := by field_simp [hCp.ne']
    have : 2 ≤ 4 * a * (1 / C_pen) := by nlinarith [(abs_le.mp hμ).1, one_div_nonneg.mpr hCp.le]
    have : 2 ≤ 4 * a := by linarith [(abs_le.mp hμ).1]
    nlinarith [sq_nonneg L, sq_nonneg E, mul_nonneg (sq_nonneg L) (sq_nonneg E)]
  have hcl : |u * e_val + μ * e_val ^ 2| ≤ L * E + L * E ^ 2 := (abs_add_le _ _).trans <| by
    rw [abs_mul, abs_mul, abs_pow]; exact add_le_add (mul_le_mul hu he (abs_nonneg _)
      (by positivity)) (mul_le_mul (by nlinarith [abs_nonneg μ, sq_nonneg (M - 1)])
      (pow_le_pow_left₀ (abs_nonneg _) he 2) (sq_nonneg _) (by positivity))
  rw [show ν * e_val + μ * (2 * t * e_val + e_val ^ 2) = u * e_val + μ * e_val ^ 2 by
    dsimp [u]; ring, show ν + 2 * μ * (t + e_val) = b by dsimp [b, u]; ring]
  refine ((abs_sub _ _).trans (by rw [abs_of_nonneg (div_nonneg (sq_nonneg _) ha.le)])).trans <|
    (add_le_add hcl hdl).trans ?_
  change L * E + L * E ^ 2 + (L ^ 2 * (1 / C_pen) + L ^ 2 * E ^ 2) ≤ (2 * L + 2 * L ^ 2) *
    (E + E ^ 2 + 1 / C_pen); nlinarith [(by positivity : 0 ≤ L), sq_nonneg L, sq_nonneg E,
    one_div_nonneg.mpr hCp.le, (abs_nonneg e_val).trans he]
/-- Uniform SOS approximation of `p + C C_pen * ∑ α : Ω, (X α.1 - C (noisyObs T_hat ε α)) ^ 2`
for `p ∈ obsSubspaceI2 Ω T_hat`, `C_pen ≥ C₀`, and perturbation `ε : Ω → ℝ`. -/
theorem exists_sos_noisy_penalty_approx
    {p : MvPolynomial (TensorGrid n) ℝ} (hp : p ∈ obsSubspaceI2 Ω T_hat) :
    ∃ (C₀ K : ℝ), 0 < C₀ ∧ 0 < K ∧ ∀ ⦃C_pen : ℝ⦄, C₀ ≤ C_pen → ∀ (ε : Ω → ℝ),
      ∃ (p_tilde : MvPolynomial (TensorGrid n) ℝ) (rem : ℝ),
        IsBoundedDegreeSOS 1 p_tilde ∧
        p + C C_pen * ∑ α : Ω, (X α.1 - C (noisyObs T_hat ε α)) ^ 2 = p_tilde + C rem ∧
        |rem| ≤ K * (‖ε‖ + ‖ε‖ ^ 2 + 1 / C_pen) ∧
        (‖ε‖ ≤ 1 → |rem| ≤ K * (‖ε‖ + 1 / C_pen)) ∧
        ∀ x : TensorGrid n → ℝ, (∀ α : Ω, x α.1 = T_hat α) →
          |eval x p_tilde| ≤ K * (‖ε‖ + ‖ε‖ ^ 2 * C_pen + 1 / C_pen) := by
  obtain ⟨ν, μ, rfl⟩ := coeffs_mem_I2 hp; let M : ℝ := 1 + ∑ a : Ω, (|ν a| + |μ a| + |T_hat a|)
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hMb (α : Ω) : |ν α| ≤ M ∧ |μ α| ≤ M ∧ |T_hat α| ≤ M := by
    have := Finset.single_le_sum (f := fun a : Ω ↦ |ν a| + |μ a| + |T_hat a|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ α)
    exact ⟨by linarith [abs_nonneg (μ α), abs_nonneg (T_hat α)],
      by linarith [abs_nonneg (ν α), abs_nonneg (T_hat α)],
      by linarith [abs_nonneg (ν α), abs_nonneg (μ α)]⟩
  let K₀ := (Ω.card : ℝ) * (2 * (3 * M ^ 2) + 2 * (3 * M ^ 2) ^ 2) + 1
  have hK0 : 0 < K₀ := by positivity
  refine ⟨2 * M, 2 * K₀ + Ω.card + 1, by linarith, by positivity, fun C_pen hC ε ↦ ?_⟩
  have hC1 : 1 ≤ C_pen := by linarith
  have hCp : 0 < C_pen := zero_lt_one.trans_le hC1
  let a (α : Ω) := C_pen + μ α; let b (α : Ω) := ν α + 2 * μ α * noisyObs T_hat ε α
  let c (α : Ω) := ν α * ε α + μ α * (2 * T_hat α * ε α + ε α ^ 2)
  let r (α : Ω) := b α / (2 * a α)
  let pt : Poly n := ∑ α : Ω, a α • (X α.1 - C (noisyObs T_hat ε α - r α)) ^ 2
  let rem := ∑ α : Ω, (c α - b α ^ 2 / (4 * a α))
  have hap (α : Ω) : 0 < a α := by linarith [(abs_le.mp (hMb α).2.1).1]
  have heq : (∑ α : Ω, (C (ν α) * (X α.1 - C (T_hat α)) + C (μ α) * (X α.1 ^ 2 -
      C (T_hat α ^ 2)))) + C C_pen * ∑ α : Ω, (X α.1 - C (noisyObs T_hat ε α)) ^ 2 = pt + C rem :=
    by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; have ha0 : a α ≠ 0 := (hap α).ne'
    have hν_eq : ν α = 2 * a α * r α - 2 * μ α * (T_hat α + ε α) := by
      have : 2 * a α * r α = ν α + 2 * μ α * (T_hat α + ε α) := by
        dsimp [r, b]; rw [noisyObs_apply]; field_simp [ha0]
      linarith
    rw [← show a α * r α ^ 2 = b α ^ 2 / (4 * a α) by dsimp [r]; field_simp [ha0]; ring,
      show c α = ν α * ε α + μ α * (2 * T_hat α * ε α + ε α ^ 2) from rfl, noisyObs_apply,
      smul_eq_C_mul, hν_eq, show a α = C_pen + μ α from rfl]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
  have hrb : |rem| ≤ K₀ * (‖ε‖ + ‖ε‖ ^ 2 + 1 / C_pen) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun α _ ↦ by
      simpa only [c, b, a, noisyObs_apply] using noisy_term_bound hM1 hC (hMb α).1
        (hMb α).2.1 (hMb α).2.2 (norm_le_pi_norm ε α)).trans <| by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, K₀]
      nlinarith [norm_nonneg ε, one_div_nonneg.mpr hCp.le]
  refine ⟨pt, rem, IsBoundedDegreeSOS.sum fun α _ ↦ IsBoundedDegreeSOS.smul (hap α).le
      (isBoundedDegreeSOS_sq (by rw [← fPoly_def (fun _ ↦ noisyObs T_hat ε α - r α)]
                                 exact deg_fPoly _ _)),
    heq, hrb.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), fun hε1 ↦ ?_,
    fun x hx ↦ ?_⟩
  · have : K₀ * (‖ε‖ + ‖ε‖ ^ 2 + 1 / C_pen) ≤ K₀ * (2 * (‖ε‖ + 1 / C_pen)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg ε, one_div_nonneg.mpr hCp.le]) hK0.le
    nlinarith [norm_nonneg ε, one_div_nonneg.mpr hCp.le]
  · have hev := congrArg (eval x) heq
    rw [map_add, (map_sum ..).trans (Finset.sum_eq_zero fun α _ ↦ by simp [hx α]), zero_add,
      map_add, eval_C] at hev
    simp only [map_mul, map_sum, map_pow, map_sub, eval_C, eval_X, noisyObs_apply] at hev
    have hs : (∑ α : Ω, (x α.1 - (T_hat α + ε α)) ^ 2) ≤ (Ω.card : ℝ) * ‖ε‖ ^ 2 :=
      (Finset.sum_le_sum (g := fun _ : Ω ↦ ‖ε‖ ^ 2) fun α _ ↦ by
        have := abs_le.mp (norm_le_pi_norm ε α)
        rw [show x α.1 - (T_hat α + ε α) = -ε α by rw [hx α]; ring]
        nlinarith [norm_nonneg ε]).trans_eq (by simp)
    have hap0 : |eval x pt| ≤ (Ω.card : ℝ) * (‖ε‖ ^ 2 * C_pen) + |rem| := by
      rw [show eval x pt = C_pen * (∑ α : Ω, (x α.1 - (T_hat α + ε α)) ^ 2) - rem by linarith]
      exact (abs_sub _ _).trans <| by
        rw [abs_of_nonneg (mul_nonneg hCp.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        nlinarith [mul_le_mul_of_nonneg_left hs hCp.le]
    have hrC : |rem| ≤ K₀ * (‖ε‖ + ‖ε‖ ^ 2 * C_pen + 1 / C_pen) := hrb.trans
      (mul_le_mul_of_nonneg_left (by linarith [le_mul_of_one_le_right (sq_nonneg ‖ε‖) hC1])
        hK0.le)
    have hcC : (Ω.card : ℝ) * (‖ε‖ ^ 2 * C_pen) ≤ (Ω.card : ℝ) * (‖ε‖ + ‖ε‖ ^ 2 * C_pen +
        1 / C_pen) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_nonneg ε, one_div_nonneg.mpr hCp.le])
        (Nat.cast_nonneg _)
    exact (by linarith : |eval x pt| ≤ (K₀ + Ω.card) * (‖ε‖ + ‖ε‖ ^ 2 * C_pen + 1 / C_pen)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
end TensorGridCerts
end Papers.arxiv_2511_06062
