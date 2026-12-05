module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming Hsuan Kang, Yu Hsuan Hsieh, "De Bruijn
   Tori Without Zeros: A Field-Theoretic Perspective", arXiv:2506.19605 (v1),
   https://arxiv.org/abs/2506.19605v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19605.SamplingPattern
public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Recursive Structure and Efficient Local Updates for Algebraic De Bruijn Tori

Formalizes Section 4 of Ming Hsuan Kang and Yu Hsuan Hsieh, *De Bruijn Tori Without Zeros:
A Field-Theoretic Perspective* (`arXiv:2506.19605v1`): local translation rules via
`localUpdateMatrix` and `patternUpdateMatrix` (Section 4.1), identification with the Frobenius
companion matrix in the 1D power-basis case (Section 4.2), and efficient partial updates for
rectangular Kronecker patterns along all four cardinal directions (Section 4.3).

## Main declarations

* **Section 4.1 (Local Translation Rules)**: `localUpdateMatrix`,
  `mul_basis_eq_sum_localUpdateMatrix`, `linearMap_mul_eq_sum_localUpdateMatrix`,
  `linearMap_mul_eq_transpose_mulVec`, `localUpdateMatrix_mul`, `localUpdateMatrix_one`,
  `localUpdateMatrix_pow`, `patternUpdateMatrix`, `valuePattern_torusShift_eq_mulVec`,
  `valuePattern_torusShift_apply`.
* **Section 4.2 (1D Recurrence & Companion Matrix)**: `localUpdateMatrix_powerBasis_lt`,
  `localUpdateMatrix_powerBasis_last`, `localUpdateMatrix_powerBasis_eq_companion`,
  `charpoly_localUpdateMatrix_powerBasis`, `transpose_localUpdateMatrix_powerBasis_mulVec_window`,
  `transpose_companion_mulVec_deBruijnWindow`, `deBruijnSeq_add_finrank_of_localUpdateMatrix`.
* **Section 4.3 (Efficient Rectangular Updates)**: `valuePattern_kroneckerPattern_right_shift`,
  `valuePattern_kroneckerPattern_left_shift`, `valuePattern_kroneckerPattern_down_shift`,
  `valuePattern_kroneckerPattern_up_shift`, boundary/overlap cardinality theorems
  `card_kroneckerPattern_right_boundary`, `card_kroneckerPattern_right_overlap`,
  `card_kroneckerPattern_left_boundary`, `card_kroneckerPattern_left_overlap`,
  `card_kroneckerPattern_down_boundary`, `card_kroneckerPattern_down_overlap`,
  `card_kroneckerPattern_up_boundary`, `card_kroneckerPattern_up_overlap`,
  cardinal `patternUpdateMatrix` specializations (`valuePattern_torusShift_right`,
  `valuePattern_torusShift_left`, `valuePattern_torusShift_down`, `valuePattern_torusShift_up`),
  and piecewise update rules (`valuePattern_kroneckerPattern_right_update`,
  `valuePattern_kroneckerPattern_left_update`, `valuePattern_kroneckerPattern_down_update`,
  `valuePattern_kroneckerPattern_up_update`, `card_kroneckerPattern_down_boundary_eq_div`).

## Source correspondence

* `DeBruijn_Torus.tex` (`arXiv:2506.19605v1`):
  * Section 4.1 (lines 416--430): `localUpdateMatrix`, `patternUpdateMatrix`, and
    `valuePattern_torusShift_eq_mulVec`.
  * Section 4.2 (lines 431--436): `localUpdateMatrix_powerBasis_eq_companion` and
    `transpose_companion_mulVec_deBruijnWindow`.
  * Section 4.3 (`\label{eff-update}`, lines 437--451): cardinal overlap, boundary counts, and
    `patternUpdateMatrix` partial-update rules on `kroneckerPattern`.

## Formalization Notes

* **Section 4.3 (lines 443--444)**: In the torus indexing $A_{i,j} = \beta^i \gamma^j$ (row $i$,
  column $j$, established in Section 3.1 and used in Section 5), horizontal left/right column
  shifts `torusShift (0, ±1)` multiply by $\gamma^{\pm 1}$ (updating $m$ entries), whereas
  vertical up/down row shifts `torusShift (±1, 0)` multiply by $\beta^{\pm 1}$ (updating
  $n / m$ entries). Lines 443--444 of the TeX prose inadvertently swapped $\beta$ and $\gamma$.
-/

public section

namespace Papers.arxiv_2506_19605

open Polynomial Matrix PaperLib

/-! ### 1. Local Translation Rules (Section 4.1) -/

section GeneralLocalUpdate
variable {F E ι : Type*} [CommSemiring F] [Semiring E] [Algebra F E]
  [Fintype ι] [DecidableEq ι]

/-- The local update matrix $C_y = (c_{i,j})$ expressing $y b_j = \sum_i c_{i,j} b_i$ in an
`F`-basis `b` of `E`, i.e., the matrix of left multiplication by `y` in the basis `b`. -/
noncomputable def localUpdateMatrix (b : Module.Basis ι F E) (y : E) : Matrix ι ι F :=
  LinearMap.toMatrix b b (LinearMap.mulLeft F y)

/-- Definitional unfolding of `localUpdateMatrix`. -/
theorem localUpdateMatrix_def (b : Module.Basis ι F E) (y : E) :
    localUpdateMatrix b y = LinearMap.toMatrix b b (LinearMap.mulLeft F y) := by rfl

/-- Entry `(i, j)` of `localUpdateMatrix b y` is the `i`-th `b`-coordinate of `y * b j`. -/
@[simp, grind =] theorem localUpdateMatrix_apply (b : Module.Basis ι F E) (y : E) (i j : ι) :
    localUpdateMatrix b y i j = b.repr (y * b j) i := by
  rw [localUpdateMatrix_def, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]

/-- Multiplicative translation expressed in the basis `b`: `y * b j = ∑ i, C_y(i, j) • b i`. -/
theorem mul_basis_eq_sum_localUpdateMatrix (b : Module.Basis ι F E) (y : E) (j : ι) :
    y * b j = ∑ i : ι, localUpdateMatrix b y i j • b i := by
  conv_lhs => rw [← b.sum_repr (y * b j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [localUpdateMatrix_apply]

/-- Global local-update rule at an arbitrary position `x : E` and `F`-linear map `ψ : E →ₗ[F] F`:
`ψ (x * y * b j) = ∑ i, localUpdateMatrix b y i j * ψ (x * b i)`. -/
theorem linearMap_mul_eq_sum_localUpdateMatrix (b : Module.Basis ι F E) (ψ : E →ₗ[F] F)
    (x y : E) (j : ι) :
    ψ (x * y * b j) = ∑ i : ι, localUpdateMatrix b y i j * ψ (x * b i) := by
  rw [mul_assoc, mul_basis_eq_sum_localUpdateMatrix b y j, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul]

/-- Vector/transpose form of the local update rule: shifting by `y` applies
`(localUpdateMatrix b y)ᵀ` to the vector `i ↦ ψ (x * b i)`. -/
theorem linearMap_mul_eq_transpose_mulVec (b : Module.Basis ι F E) (ψ : E →ₗ[F] F) (x y : E) :
    (fun j ↦ ψ (x * y * b j)) = (localUpdateMatrix b y)ᵀ *ᵥ (fun i ↦ ψ (x * b i)) := by
  ext j
  rw [linearMap_mul_eq_sum_localUpdateMatrix b ψ x y j, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply]

/-- Multiplicative consistency of local update matrices: `C_{y₁ * y₂} = C_{y₁} * C_{y₂}`. -/
theorem localUpdateMatrix_mul (b : Module.Basis ι F E) (y₁ y₂ : E) :
    localUpdateMatrix b (y₁ * y₂) = localUpdateMatrix b y₁ * localUpdateMatrix b y₂ := by
  have hmul : LinearMap.mulLeft F (y₁ * y₂) =
      LinearMap.mulLeft F y₁ * LinearMap.mulLeft F y₂ := by
    ext z; simp
  rw [localUpdateMatrix_def, localUpdateMatrix_def, localUpdateMatrix_def, hmul,
    LinearMap.toMatrix_mul]

/-- The local update matrix of the identity shift `1` is the identity matrix `1`. -/
@[simp] theorem localUpdateMatrix_one (b : Module.Basis ι F E) :
    localUpdateMatrix b 1 = 1 := by
  have hone : LinearMap.mulLeft F (1 : E) = 1 := by ext z; simp
  rw [localUpdateMatrix_def, hone, LinearMap.toMatrix_one]

/-- Iterated local update matrices satisfy `C_{y ^ k} = C_y ^ k`. -/
theorem localUpdateMatrix_pow (b : Module.Basis ι F E) (y : E) (k : ℕ) :
    localUpdateMatrix b (y ^ k) = localUpdateMatrix b y ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, localUpdateMatrix_one]
  | succ k ih => rw [pow_succ, localUpdateMatrix_mul, ih, pow_succ]

end GeneralLocalUpdate

section PatternLocalUpdate
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Local update matrix associated to an `F`-basis pattern `hS : IsBasisPattern F β γ S`. -/
noncomputable def patternUpdateMatrix {s t : ℕ} {β γ : E} {S : Finset (ZMod s × ZMod t)}
    (hS : IsBasisPattern F β γ S) (y : E) : Matrix ↑S ↑S F :=
  localUpdateMatrix hS.basis y

/-- Definitional unfolding of `patternUpdateMatrix`. -/
theorem patternUpdateMatrix_def {s t : ℕ} {β γ : E} {S : Finset (ZMod s × ZMod t)}
    (hS : IsBasisPattern F β γ S) (y : E) :
    patternUpdateMatrix hS y = localUpdateMatrix hS.basis y := by rfl

/-- Entry `(p, q)` of `patternUpdateMatrix hS y`. -/
@[simp, grind =] theorem patternUpdateMatrix_apply {s t : ℕ} {β γ : E}
    {S : Finset (ZMod s × ZMod t)} (hS : IsBasisPattern F β γ S) (y : E) (p q : ↑S) :
    patternUpdateMatrix hS y p q = hS.basis.repr (y * (β ^ q.1.1.val * γ ^ q.1.2.val)) p := by
  rw [patternUpdateMatrix_def, localUpdateMatrix_apply, hS.coe_basis, torusPatternElem_apply,
    deBruijnTorusElem_apply]

/-- Entry `(p, q)` of `patternUpdateMatrix hS y` expressed via `deBruijnTorusElem`. -/
theorem patternUpdateMatrix_apply_eq {s t : ℕ} {β γ : E} {S : Finset (ZMod s × ZMod t)}
    (hS : IsBasisPattern F β γ S) (y : E) (p q : ↑S) :
    patternUpdateMatrix hS y p q = hS.basis.repr (y * deBruijnTorusElem β γ q.1) p := by
  rw [patternUpdateMatrix_apply, deBruijnTorusElem_apply]

/-- Multiplicative consistency of `patternUpdateMatrix`. -/
theorem patternUpdateMatrix_mul {s t : ℕ} {β γ : E} {S : Finset (ZMod s × ZMod t)}
    (hS : IsBasisPattern F β γ S) (y₁ y₂ : E) :
    patternUpdateMatrix hS (y₁ * y₂) = patternUpdateMatrix hS y₁ * patternUpdateMatrix hS y₂ :=
  localUpdateMatrix_mul hS.basis y₁ y₂

/-- The pattern update matrix for `1` is the identity matrix `1`. -/
@[simp] theorem patternUpdateMatrix_one {s t : ℕ} {β γ : E} {S : Finset (ZMod s × ZMod t)}
    (hS : IsBasisPattern F β γ S) : patternUpdateMatrix hS 1 = 1 :=
  localUpdateMatrix_one hS.basis

/-- Global consistency of local updates on a De Bruijn torus: for any `F`-basis pattern `S`,
base shift `ab`, and relative shift `cd`, `valuePattern (deBruijnTorus ψ β γ) S (ab + cd)` equals
`(patternUpdateMatrix hS (deBruijnTorusElem β γ cd))ᵀ *ᵥ valuePattern (deBruijnTorus ψ β γ) S ab`.
The update matrix depends only on `cd`, not on `ab`. -/
theorem valuePattern_torusShift_eq_mulVec {s t : ℕ} [NeZero s] [NeZero t] {β γ : E}
    (hβ : β ^ s = 1) (hγ : γ ^ t = 1) (ψ : E →ₗ[F] F) {S : Finset (ZMod s × ZMod t)}
    (hS : IsBasisPattern F β γ S) (ab cd : ZMod s × ZMod t) :
    valuePattern (deBruijnTorus ψ β γ) S (ab + cd) =
      (patternUpdateMatrix hS (deBruijnTorusElem β γ cd))ᵀ *ᵥ
        valuePattern (deBruijnTorus ψ β γ) S ab := by
  have h1 : valuePattern (deBruijnTorus ψ β γ) S (ab + cd) =
      fun q : ↑S ↦ ψ (deBruijnTorusElem β γ ab * deBruijnTorusElem β γ cd * hS.basis q) := by
    ext q
    rw [valuePattern_apply, deBruijnTorus_apply, deBruijnTorusElem_torusShift hβ hγ,
      add_comm ab cd, ← torusShift_apply, deBruijnTorusElem_torusShift hβ hγ, hS.coe_basis,
      torusPatternElem_apply]
    ring_nf
  have h2 : valuePattern (deBruijnTorus ψ β γ) S ab =
      fun p : ↑S ↦ ψ (deBruijnTorusElem β γ ab * hS.basis p) := by
    ext p
    rw [valuePattern_apply, deBruijnTorus_apply, deBruijnTorusElem_torusShift hβ hγ,
      hS.coe_basis, torusPatternElem_apply, mul_comm]
  rw [h1, h2, patternUpdateMatrix_def]
  exact linearMap_mul_eq_transpose_mulVec hS.basis ψ (deBruijnTorusElem β γ ab)
    (deBruijnTorusElem β γ cd)

/-- Entrywise form of `valuePattern_torusShift_eq_mulVec`. -/
theorem valuePattern_torusShift_apply {s t : ℕ} [NeZero s] [NeZero t] {β γ : E}
    (hβ : β ^ s = 1) (hγ : γ ^ t = 1) (ψ : E →ₗ[F] F) {S : Finset (ZMod s × ZMod t)}
    (hS : IsBasisPattern F β γ S) (ab cd : ZMod s × ZMod t) (q : ↑S) :
    valuePattern (deBruijnTorus ψ β γ) S (ab + cd) q =
      ∑ p : ↑S, patternUpdateMatrix hS (deBruijnTorusElem β γ cd) p q *
        valuePattern (deBruijnTorus ψ β γ) S ab p := by
  rw [valuePattern_torusShift_eq_mulVec hβ hγ ψ hS ab cd, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.transpose_apply]

end PatternLocalUpdate

/-! ### 2. Comparison to One-Dimensional Recurrences (Section 4.2) -/

section CompanionComparison
variable {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]

/-- Non-final columns (`j.1 + 1 < finrank F E`) of `localUpdateMatrix (hα.powerBasis F).basis α`
are standard subdiagonal shifts. -/
theorem localUpdateMatrix_powerBasis_lt {α : E} (hα : IsPrimitiveElement E α)
    (i : Fin (Module.finrank F E)) {j : Fin (Module.finrank F E)}
    (hj : j.1 + 1 < Module.finrank F E) :
    localUpdateMatrix (hα.powerBasis F).basis α i j = if i.1 = j.1 + 1 then 1 else 0 := by
  let j' : Fin (Module.finrank F E) := ⟨j.1 + 1, hj⟩
  let j'' : Fin (hα.powerBasis F).dim := ⟨j.1 + 1, hj⟩
  let i'' : Fin (hα.powerBasis F).dim := ⟨i.1, i.2⟩
  have hloc : localUpdateMatrix (hα.powerBasis F).basis α i j =
      (hα.powerBasis F).basis.repr (α * (hα.powerBasis F).basis j) i :=
    localUpdateMatrix_apply (hα.powerBasis F).basis α i j
  have hmul : α * (hα.powerBasis F).basis j = (hα.powerBasis F).basis j'' := by
    rw [hα.powerBasis_basis_apply, ← pow_succ', ← hα.powerBasis_basis_apply j']; rfl
  rw [hloc, hmul, (hα.powerBasis F).basis.repr_self]
  change (Finsupp.single j'' (1 : F)) i'' = if i.1 = j.1 + 1 then 1 else 0
  rw [Finsupp.single_apply]
  have hiff : j'' = i'' ↔ i.1 = j.1 + 1 := by simp [j'', i'', Fin.ext_iff, eq_comm]
  exact if_congr hiff rfl rfl

/-- The final column (`j.1 + 1 = finrank F E`) of `localUpdateMatrix (hα.powerBasis F).basis α`
equals the 1D feedback vector `deBruijnFeedbackVec F α`. -/
theorem localUpdateMatrix_powerBasis_last {α : E} (hα : IsPrimitiveElement E α)
    (i : Fin (Module.finrank F E)) {j : Fin (Module.finrank F E)}
    (hj : j.1 + 1 = Module.finrank F E) :
    localUpdateMatrix (hα.powerBasis F).basis α i j = deBruijnFeedbackVec F α i := by
  have hloc : localUpdateMatrix (hα.powerBasis F).basis α i j =
      (hα.powerBasis F).basis.repr (α * (hα.powerBasis F).basis j) i :=
    localUpdateMatrix_apply (hα.powerBasis F).basis α i j
  rw [hloc, hα.powerBasis_basis_apply, ← pow_succ', hj]
  have haeval : Polynomial.aeval α (minpoly F α) = 0 := minpoly.aeval F α
  rw [Polynomial.aeval_eq_sum_range, hα.natDegree_minpoly, Finset.sum_range_succ] at haeval
  have hlead : (minpoly F α).coeff (Module.finrank F E) = 1 := by
    rw [← hα.natDegree_minpoly]
    exact (minpoly.monic (hα.isIntegral (F := F))).leadingCoeff
  rw [hlead, one_smul, add_eq_zero_iff_eq_neg, ← Fin.sum_univ_eq_sum_range] at haeval
  have hpow : α ^ Module.finrank F E =
      ∑ k : Fin (hα.powerBasis F).dim,
        deBruijnFeedbackVec F α ⟨k.1, k.2⟩ • (hα.powerBasis F).basis k := by
    have hsum : ∑ k : Fin (Module.finrank F E),
        deBruijnFeedbackVec F α k • (hα.powerBasis F).basis k =
        ∑ k : Fin (hα.powerBasis F).dim,
          deBruijnFeedbackVec F α ⟨k.1, k.2⟩ • (hα.powerBasis F).basis k := rfl
    rw [← hsum, neg_eq_iff_eq_neg.mp haeval.symm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [deBruijnFeedbackVec_apply, neg_smul, hα.powerBasis_basis_apply]
  rw [hpow]
  exact congrFun ((hα.powerBasis F).basis.repr_sum_self
    (fun k : Fin (hα.powerBasis F).dim ↦ deBruijnFeedbackVec F α ⟨k.1, k.2⟩)) ⟨i.1, i.2⟩

/-- In the 1D power basis `{1, α, ..., α^{n-1}}`, the local update matrix for multiplication by
`α` equals `Matrix.companion (Module.finrank F E) (minpoly F α)`. -/
theorem localUpdateMatrix_powerBasis_eq_companion {α : E} (hα : IsPrimitiveElement E α) :
    localUpdateMatrix (hα.powerBasis F).basis α =
      Matrix.companion (Module.finrank F E) (minpoly F α) := by
  refine Matrix.ext fun i j ↦ ?_
  let i' : Fin (Module.finrank F E) := ⟨i.1, i.2⟩
  let j' : Fin (Module.finrank F E) := ⟨j.1, j.2⟩
  change localUpdateMatrix (hα.powerBasis F).basis α i' j' =
    Matrix.companion (Module.finrank F E) (minpoly F α) i' j'
  rw [Matrix.companion_apply]
  by_cases hj : j'.1 + 1 < Module.finrank F E
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]
    exact localUpdateMatrix_powerBasis_lt hα i' hj
  · have hj_eq : j'.1 + 1 = Module.finrank F E := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim),
      localUpdateMatrix_powerBasis_last hα i' hj_eq, deBruijnFeedbackVec_apply]

/-- The characteristic polynomial of the 1D power-basis local update matrix equals
`minpoly F α`. -/
theorem charpoly_localUpdateMatrix_powerBasis {α : E} (hα : IsPrimitiveElement E α) :
    (localUpdateMatrix (hα.powerBasis F).basis α).charpoly = minpoly F α := by
  rw [localUpdateMatrix_powerBasis_eq_companion hα]
  refine Matrix.charpoly_companion (minpoly.monic (hα.isIntegral (F := F))) ?_
  rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero (hα.isIntegral (F := F))),
    hα.natDegree_minpoly]

/-- Multiplying a 1D `deBruijnWindow` on the left by
`(localUpdateMatrix (hα.powerBasis F).basis α)ᵀ` advances the window by one step. -/
theorem transpose_localUpdateMatrix_powerBasis_mulVec_window {α : E}
    (hα : IsPrimitiveElement E α) (ψ : E →ₗ[F] F) (i : ℕ) :
    (localUpdateMatrix (hα.powerBasis F).basis α)ᵀ *ᵥ deBruijnWindow ψ α i =
      deBruijnWindow ψ α (i + 1) := by
  have h1 : deBruijnWindow ψ α i = fun k ↦ ψ (α ^ i * (hα.powerBasis F).basis k) := by
    ext k; rw [deBruijnWindow_apply, deBruijnSeq_apply, hα.powerBasis_basis_apply, pow_add]
  have h2 : deBruijnWindow ψ α (i + 1) =
      fun k ↦ ψ (α ^ i * α * (hα.powerBasis F).basis k) := by
    ext k
    rw [deBruijnWindow_apply, deBruijnSeq_apply, hα.powerBasis_basis_apply, pow_add, pow_add,
      pow_one]
  rw [h1, h2]
  exact (linearMap_mul_eq_transpose_mulVec (hα.powerBasis F).basis ψ (α ^ i) α).symm

/-- Companion-matrix formulation of the 1D sliding-window shift. -/
theorem transpose_companion_mulVec_deBruijnWindow {α : E} (hα : IsPrimitiveElement E α)
    (ψ : E →ₗ[F] F) (i : ℕ) :
    (Matrix.companion (Module.finrank F E) (minpoly F α))ᵀ *ᵥ deBruijnWindow ψ α i =
      deBruijnWindow ψ α (i + 1) := by
  rw [← localUpdateMatrix_powerBasis_eq_companion hα]
  exact transpose_localUpdateMatrix_powerBasis_mulVec_window hα ψ i

/-- Evaluating the final entry of `(localUpdateMatrix (hα.powerBasis F).basis α)ᵀ *ᵥ
deBruijnWindow ψ α i` recovers the 1D recurrence relation `deBruijnSeq_add_finrank`. -/
theorem deBruijnSeq_add_finrank_of_localUpdateMatrix {α : E} (hα : IsPrimitiveElement E α)
    (ψ : E →ₗ[F] F) (i : ℕ) :
    deBruijnSeq ψ α (i + Module.finrank F E) =
      ((localUpdateMatrix (hα.powerBasis F).basis α)ᵀ *ᵥ deBruijnWindow ψ α i)
        ⟨Module.finrank F E - 1, Nat.sub_lt Module.finrank_pos Nat.one_pos⟩ := by
  have hn : 0 < Module.finrank F E := Module.finrank_pos
  have hdw := deBruijnWindow_apply ψ α (i + 1)
    ⟨Module.finrank F E - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hwin : ((localUpdateMatrix (hα.powerBasis F).basis α)ᵀ *ᵥ deBruijnWindow ψ α i)
      ⟨Module.finrank F E - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      deBruijnWindow ψ α (i + 1) ⟨Module.finrank F E - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
    congrFun (transpose_localUpdateMatrix_powerBasis_mulVec_window hα ψ i)
      ⟨Module.finrank F E - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [hwin, hdw, show i + 1 + (Module.finrank F E - 1) = i + Module.finrank F E by omega]

end CompanionComparison

/-! ### 3. Efficient Local Updates for Rectangular Kronecker Patterns (Section 4.3) -/

section RectangularLocalUpdate

private lemma zmod_add_one_val {n : ℕ} {x : ZMod n} {k : ℕ} (hk : k ≤ n) (hx : x.val + 1 < k) :
    (x + 1).val = x.val + 1 := by
  have hn1 : 1 < n := by omega
  have : NeZero n := ⟨by omega⟩
  rw [ZMod.val_add, ← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hn1,
    Nat.mod_eq_of_lt (by omega)]

private lemma zmod_sub_one_val {n : ℕ} {x : ZMod n} {k : ℕ} (hk : k ≤ n) (hx0 : 0 < x.val)
    (hxk : x.val < k) : (x - 1).val = x.val - 1 := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨hn.ne'⟩
  have hcast : ((x.val - 1 : ℕ) : ZMod n) + (1 : ZMod n) = x := by
    rw [← Nat.cast_one (R := ZMod n), ← Nat.cast_add, Nat.sub_add_cancel hx0,
      ZMod.natCast_zmod_val]
  have hsub : x - 1 = ((x.val - 1 : ℕ) : ZMod n) := (eq_sub_of_add_eq hcast).symm
  rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- Rightward interior positions `(i, j)` with `j.val + 1 < k` remain inside
`kroneckerPattern s t m k` when translated to `(i, j + 1)`. -/
theorem kroneckerPattern_right_shift_mem {s t m k : ℕ} (hm : m ≤ s) (hk : k ≤ t)
    {ij : ZMod s × ZMod t} (hij : ij ∈ kroneckerPattern s t m k) (hj : ij.2.val + 1 < k) :
    (ij.1, ij.2 + 1) ∈ kroneckerPattern s t m k := by
  obtain ⟨hi, _⟩ := (mem_kroneckerPattern_iff hm hk).mp hij
  refine (mem_kroneckerPattern_iff hm hk).mpr ⟨hi, ?_⟩
  rw [zmod_add_one_val hk hj]; exact hj

/-- Leftward interior positions `(i, j)` with `0 < j.val` remain inside
`kroneckerPattern s t m k` when translated to `(i, j - 1)`. -/
theorem kroneckerPattern_left_shift_mem {s t m k : ℕ} (hm : m ≤ s) (hk : k ≤ t)
    {ij : ZMod s × ZMod t} (hij : ij ∈ kroneckerPattern s t m k) (hj : 0 < ij.2.val) :
    (ij.1, ij.2 - 1) ∈ kroneckerPattern s t m k := by
  obtain ⟨hi, hjk⟩ := (mem_kroneckerPattern_iff hm hk).mp hij
  refine (mem_kroneckerPattern_iff hm hk).mpr ⟨hi, ?_⟩
  rw [zmod_sub_one_val hk hj hjk]; omega

/-- Downward interior positions `(i, j)` with `i.val + 1 < m` remain inside
`kroneckerPattern s t m k` when translated to `(i + 1, j)`. -/
theorem kroneckerPattern_down_shift_mem {s t m k : ℕ} (hm : m ≤ s) (hk : k ≤ t)
    {ij : ZMod s × ZMod t} (hij : ij ∈ kroneckerPattern s t m k) (hi : ij.1.val + 1 < m) :
    (ij.1 + 1, ij.2) ∈ kroneckerPattern s t m k := by
  obtain ⟨_, hj⟩ := (mem_kroneckerPattern_iff hm hk).mp hij
  refine (mem_kroneckerPattern_iff hm hk).mpr ⟨?_, hj⟩
  rw [zmod_add_one_val hm hi]; exact hi

/-- Upward interior positions `(i, j)` with `0 < i.val` remain inside
`kroneckerPattern s t m k` when translated to `(i - 1, j)`. -/
theorem kroneckerPattern_up_shift_mem {s t m k : ℕ} (hm : m ≤ s) (hk : k ≤ t)
    {ij : ZMod s × ZMod t} (hij : ij ∈ kroneckerPattern s t m k) (hi : 0 < ij.1.val) :
    (ij.1 - 1, ij.2) ∈ kroneckerPattern s t m k := by
  obtain ⟨him, hj⟩ := (mem_kroneckerPattern_iff hm hk).mp hij
  refine (mem_kroneckerPattern_iff hm hk).mpr ⟨?_, hj⟩
  rw [zmod_sub_one_val hm hi him]; omega

/-- Right-shift `(0, 1)` overlap on a rectangular pattern: every entry with `j.val + 1 < k`
reuses the entry `(i, j + 1)` from the unshifted value pattern. -/
theorem valuePattern_kroneckerPattern_right_shift {α : Type*} {s t m k : ℕ} (hm : m ≤ s)
    (hk : k ≤ t) (B : ZMod s × ZMod t → α) (a : ZMod s) (b : ZMod t) (i : ZMod s)
    (j : ZMod t) (hij : (i, j) ∈ kroneckerPattern s t m k) (hj : j.val + 1 < k) :
    valuePattern B (kroneckerPattern s t m k) (a, b + 1) ⟨(i, j), hij⟩ =
      valuePattern B (kroneckerPattern s t m k) (a, b)
        ⟨(i, j + 1), kroneckerPattern_right_shift_mem hm hk hij hj⟩ := by
  simp only [valuePattern_apply, torusShift_apply, Prod.mk_add_mk]
  congr 2; ring

/-- Left-shift `(0, -1)` overlap on a rectangular pattern: every entry with `0 < j.val`
reuses the entry `(i, j - 1)` from the unshifted value pattern. -/
theorem valuePattern_kroneckerPattern_left_shift {α : Type*} {s t m k : ℕ} (hm : m ≤ s)
    (hk : k ≤ t) (B : ZMod s × ZMod t → α) (a : ZMod s) (b : ZMod t) (i : ZMod s)
    (j : ZMod t) (hij : (i, j) ∈ kroneckerPattern s t m k) (hj : 0 < j.val) :
    valuePattern B (kroneckerPattern s t m k) (a, b - 1) ⟨(i, j), hij⟩ =
      valuePattern B (kroneckerPattern s t m k) (a, b)
        ⟨(i, j - 1), kroneckerPattern_left_shift_mem hm hk hij hj⟩ := by
  simp only [valuePattern_apply, torusShift_apply, Prod.mk_add_mk]
  congr 2; ring

/-- Down-shift `(1, 0)` overlap on a rectangular pattern: every entry with `i.val + 1 < m`
reuses the entry `(i + 1, j)` from the unshifted value pattern. -/
theorem valuePattern_kroneckerPattern_down_shift {α : Type*} {s t m k : ℕ} (hm : m ≤ s)
    (hk : k ≤ t) (B : ZMod s × ZMod t → α) (a : ZMod s) (b : ZMod t) (i : ZMod s)
    (j : ZMod t) (hij : (i, j) ∈ kroneckerPattern s t m k) (hi : i.val + 1 < m) :
    valuePattern B (kroneckerPattern s t m k) (a + 1, b) ⟨(i, j), hij⟩ =
      valuePattern B (kroneckerPattern s t m k) (a, b)
        ⟨(i + 1, j), kroneckerPattern_down_shift_mem hm hk hij hi⟩ := by
  simp only [valuePattern_apply, torusShift_apply, Prod.mk_add_mk]
  congr 2; ring

/-- Up-shift `(-1, 0)` overlap on a rectangular pattern: every entry with `0 < i.val`
reuses the entry `(i - 1, j)` from the unshifted value pattern. -/
theorem valuePattern_kroneckerPattern_up_shift {α : Type*} {s t m k : ℕ} (hm : m ≤ s)
    (hk : k ≤ t) (B : ZMod s × ZMod t → α) (a : ZMod s) (b : ZMod t) (i : ZMod s)
    (j : ZMod t) (hij : (i, j) ∈ kroneckerPattern s t m k) (hi : 0 < i.val) :
    valuePattern B (kroneckerPattern s t m k) (a - 1, b) ⟨(i, j), hij⟩ =
      valuePattern B (kroneckerPattern s t m k) (a, b)
        ⟨(i - 1, j), kroneckerPattern_up_shift_mem hm hk hij hi⟩ := by
  simp only [valuePattern_apply, torusShift_apply, Prod.mk_add_mk]
  congr 2; ring

private lemma card_filter_snd_eq {s t m k : ℕ} (hm : m ≤ s) (hk : k ≤ t) {c : ℕ} (hc : c < k) :
    ((kroneckerPattern s t m k).filter fun ij ↦ ij.2.val = c).card = m := by
  by_cases hm0 : m = 0
  · subst hm0; simp [kroneckerPattern_def]
  have hs : 0 < s := by omega
  have ht : 0 < t := by omega
  have : NeZero s := ⟨hs.ne'⟩; have : NeZero t := ⟨ht.ne'⟩
  have heq : (kroneckerPattern s t m k).filter (fun ij ↦ ij.2.val = c) =
      (Finset.univ : Finset (Fin m)).image fun i ↦ ((i.1 : ZMod s), (c : ZMod t)) := by
    ext ⟨a, b⟩
    rw [Finset.mem_filter, mem_kroneckerPattern_iff hm hk, Finset.mem_image]
    refine ⟨fun ⟨⟨ha, _⟩, hb⟩ ↦ ⟨⟨a.val, ha⟩, Finset.mem_univ _, Prod.ext
        (ZMod.natCast_zmod_val a) (by dsimp only at hb ⊢; rw [← hb, ZMod.natCast_zmod_val])⟩,
      ?_⟩
    rintro ⟨i, _, h⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (i.2.trans_le hm),
      Nat.mod_eq_of_lt (hc.trans_le hk), hc]
  rw [heq, Finset.card_image_of_injective _ fun i₁ i₂ h ↦ Fin.ext <| by
    have h1 := congrArg (fun p : ZMod s × ZMod t ↦ p.1.val) h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (i₁.2.trans_le hm),
      Nat.mod_eq_of_lt (i₂.2.trans_le hm)] using h1]
  simp

private lemma card_filter_fst_eq {s t m k : ℕ} (hm : m ≤ s) (hk : k ≤ t) {r : ℕ} (hr : r < m) :
    ((kroneckerPattern s t m k).filter fun ij ↦ ij.1.val = r).card = k := by
  by_cases hk0 : k = 0
  · subst hk0; simp [kroneckerPattern_def]
  have hs : 0 < s := by omega
  have ht : 0 < t := by omega
  have : NeZero s := ⟨hs.ne'⟩; have : NeZero t := ⟨ht.ne'⟩
  have heq : (kroneckerPattern s t m k).filter (fun ij ↦ ij.1.val = r) =
      (Finset.univ : Finset (Fin k)).image fun j ↦ ((r : ZMod s), (j.1 : ZMod t)) := by
    ext ⟨a, b⟩
    rw [Finset.mem_filter, mem_kroneckerPattern_iff hm hk, Finset.mem_image]
    refine ⟨fun ⟨⟨_, hb⟩, ha⟩ ↦ ⟨⟨b.val, hb⟩, Finset.mem_univ _, Prod.ext
        (by dsimp only at ha ⊢; rw [← ha, ZMod.natCast_zmod_val]) (ZMod.natCast_zmod_val b)⟩,
      ?_⟩
    rintro ⟨j, _, h⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (hr.trans_le hm),
      Nat.mod_eq_of_lt (j.2.trans_le hk), hr]
  rw [heq, Finset.card_image_of_injective _ fun j₁ j₂ h ↦ Fin.ext <| by
    have h2 := congrArg (fun p : ZMod s × ZMod t ↦ p.2.val) h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (j₁.2.trans_le hk),
      Nat.mod_eq_of_lt (j₂.2.trans_le hk)] using h2]
  simp

private lemma card_complement_filter {α : Type*} (S : Finset α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hpart : ∀ x ∈ S, P x ↔ ¬ Q x) : (S.filter P).card + (S.filter Q).card = S.card := by
  classical
  have hdisj : Disjoint (S.filter P) (S.filter Q) := Finset.disjoint_filter.mpr fun x hx hP hQ ↦
    (hpart x hx).mp hP hQ
  have hunion : S.filter P ∪ S.filter Q = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ by
      by_cases hQ : Q x; · exact Or.inr ⟨hx, hQ⟩
      · exact Or.inl ⟨hx, (hpart x hx).mpr hQ⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- The non-overlapping boundary column (`j.val = k - 1`) under right shift `(0, 1)` has
cardinality `m`. -/
theorem card_kroneckerPattern_right_boundary {s t m k : ℕ} (hm : m ≤ s) (hk : k ≤ t)
    (hk_pos : 0 < k) :
    ((kroneckerPattern s t m k).filter fun ij ↦ ij.2.val = k - 1).card = m :=
  card_filter_snd_eq hm hk (Nat.sub_lt hk_pos Nat.one_pos)

/-- The overlapping interior (`j.val + 1 < k`) under right shift `(0, 1)` has cardinality
`m * (k - 1)`. -/
theorem card_kroneckerPattern_right_overlap {s t m k : ℕ} (hm : m ≤ s) (hk : k ≤ t)
    (hk_pos : 0 < k) :
    ((kroneckerPattern s t m k).filter fun ij ↦ ij.2.val + 1 < k).card = m * (k - 1) := by
  have hsum := card_complement_filter (kroneckerPattern s t m k)
    (fun ij ↦ ij.2.val + 1 < k) (fun ij ↦ ij.2.val = k - 1) fun ij hij ↦ by
      have hj := ((mem_kroneckerPattern_iff hm hk).mp hij).2; omega
  rw [card_kroneckerPattern_right_boundary hm hk hk_pos, card_kroneckerPattern hm hk] at hsum
  rw [Nat.mul_sub_left_distrib, mul_one]; omega

/-- The non-overlapping boundary column (`j.val = 0`) under left shift `(0, -1)` has
cardinality `m`. -/
theorem card_kroneckerPattern_left_boundary {s t m k : ℕ} (hm : m ≤ s) (hk : k ≤ t)
    (hk_pos : 0 < k) :
    ((kroneckerPattern s t m k).filter fun ij ↦ ij.2.val = 0).card = m :=
  card_filter_snd_eq hm hk hk_pos

/-- The overlapping interior (`0 < j.val`) under left shift `(0, -1)` has cardinality
`m * (k - 1)`. -/
theorem card_kroneckerPattern_left_overlap {s t m k : ℕ} (hm : m ≤ s) (hk : k ≤ t)
    (hk_pos : 0 < k) :
    ((kroneckerPattern s t m k).filter fun ij ↦ 0 < ij.2.val).card = m * (k - 1) := by
  have hsum := card_complement_filter (kroneckerPattern s t m k)
    (fun ij ↦ 0 < ij.2.val) (fun ij ↦ ij.2.val = 0) fun _ _ ↦ by omega
  rw [card_kroneckerPattern_left_boundary hm hk hk_pos, card_kroneckerPattern hm hk] at hsum
  rw [Nat.mul_sub_left_distrib, mul_one]; omega

/-- The non-overlapping boundary row (`i.val = m - 1`) under down shift `(1, 0)` has
cardinality `k`. -/
theorem card_kroneckerPattern_down_boundary {s t m k : ℕ} (hm : m ≤ s) (hk : k ≤ t)
    (hm_pos : 0 < m) :
    ((kroneckerPattern s t m k).filter fun ij ↦ ij.1.val = m - 1).card = k :=
  card_filter_fst_eq hm hk (Nat.sub_lt hm_pos Nat.one_pos)

/-- The overlapping interior (`i.val + 1 < m`) under down shift `(1, 0)` has cardinality
`(m - 1) * k`. -/
theorem card_kroneckerPattern_down_overlap {s t m k : ℕ} (hm : m ≤ s) (hk : k ≤ t)
    (hm_pos : 0 < m) :
    ((kroneckerPattern s t m k).filter fun ij ↦ ij.1.val + 1 < m).card = (m - 1) * k := by
  have hsum := card_complement_filter (kroneckerPattern s t m k)
    (fun ij ↦ ij.1.val + 1 < m) (fun ij ↦ ij.1.val = m - 1) fun ij hij ↦ by
      have hi := ((mem_kroneckerPattern_iff hm hk).mp hij).1; omega
  rw [card_kroneckerPattern_down_boundary hm hk hm_pos, card_kroneckerPattern hm hk] at hsum
  rw [Nat.mul_sub_right_distrib, one_mul]; omega

/-- The non-overlapping boundary row (`i.val = 0`) under up shift `(-1, 0)` has
cardinality `k`. -/
theorem card_kroneckerPattern_up_boundary {s t m k : ℕ} (hm : m ≤ s) (hk : k ≤ t)
    (hm_pos : 0 < m) :
    ((kroneckerPattern s t m k).filter fun ij ↦ ij.1.val = 0).card = k :=
  card_filter_fst_eq hm hk hm_pos

/-- The overlapping interior (`0 < i.val`) under up shift `(-1, 0)` has cardinality
`(m - 1) * k`. -/
theorem card_kroneckerPattern_up_overlap {s t m k : ℕ} (hm : m ≤ s) (hk : k ≤ t)
    (hm_pos : 0 < m) :
    ((kroneckerPattern s t m k).filter fun ij ↦ 0 < ij.1.val).card = (m - 1) * k := by
  have hsum := card_complement_filter (kroneckerPattern s t m k)
    (fun ij ↦ 0 < ij.1.val) (fun ij ↦ ij.1.val = 0) fun _ _ ↦ by omega
  rw [card_kroneckerPattern_up_boundary hm hk hm_pos, card_kroneckerPattern hm hk] at hsum
  rw [Nat.mul_sub_right_distrib, one_mul]; omega

/-- When `k < t`, the set-difference characterization of non-overlapping positions under right
shift `(0, 1)` matches `j.val = k - 1`. -/
theorem sdiff_torusShiftFinset_left_eq_filter {s t m k : ℕ} (hm : m ≤ s) (hkt : k < t)
    (hk_pos : 0 < k) :
    kroneckerPattern s t m k \ torusShiftFinset (0, -1) (kroneckerPattern s t m k) =
      (kroneckerPattern s t m k).filter fun ij ↦ ij.2.val = k - 1 := by
  ext ⟨i, j⟩
  simp only [Finset.mem_sdiff, mem_torusShiftFinset, Finset.mem_filter,
    mem_kroneckerPattern_iff hm hkt.le, Prod.sub_def, sub_zero, sub_neg_eq_add]
  refine ⟨fun ⟨⟨hi, hjk⟩, hnot⟩ ↦ ?_, fun ⟨⟨hi, hjk⟩, hj⟩ ↦ ⟨⟨hi, hjk⟩, fun ⟨_, h⟩ ↦ ?_⟩⟩
  · have hadd : (j + 1).val = j.val + 1 := zmod_add_one_val (Nat.le_refl t) (by omega)
    by_contra hne; apply hnot; exact ⟨hi, by rw [hadd]; omega⟩
  · have hadd : (j + 1).val = k := by rw [zmod_add_one_val (Nat.le_refl t) (by omega), hj]; omega
    omega

/-- When `m < s`, the set-difference characterization of non-overlapping positions under down
shift `(1, 0)` matches `i.val = m - 1`. -/
theorem sdiff_torusShiftFinset_up_eq_filter {s t m k : ℕ} (hms : m < s) (hk : k ≤ t)
    (hm_pos : 0 < m) :
    kroneckerPattern s t m k \ torusShiftFinset (-1, 0) (kroneckerPattern s t m k) =
      (kroneckerPattern s t m k).filter fun ij ↦ ij.1.val = m - 1 := by
  ext ⟨i, j⟩
  simp only [Finset.mem_sdiff, mem_torusShiftFinset, Finset.mem_filter,
    mem_kroneckerPattern_iff hms.le hk, Prod.sub_def, sub_zero, sub_neg_eq_add]
  refine ⟨fun ⟨⟨him, hj⟩, hnot⟩ ↦ ?_, fun ⟨⟨him, hj⟩, hi⟩ ↦ ⟨⟨him, hj⟩, fun ⟨h, _⟩ ↦ ?_⟩⟩
  · have hadd : (i + 1).val = i.val + 1 := zmod_add_one_val (Nat.le_refl s) (by omega)
    by_contra hne; apply hnot; exact ⟨by rw [hadd]; omega, hj⟩
  · have hadd : (i + 1).val = m := by rw [zmod_add_one_val (Nat.le_refl s) (by omega), hi]; omega
    omega

section CardinalPatternUpdate
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma deBruijnTorusElem_unit_axis {s t : ℕ} [NeZero s] [NeZero t]
    {β γ : E} (hβ : β ^ s = 1) (hγ : γ ^ t = 1) :
    deBruijnTorusElem β γ ((0 : ZMod s), (1 : ZMod t)) = γ ∧
      deBruijnTorusElem β γ ((0 : ZMod s), (-1 : ZMod t)) = γ⁻¹ ∧
      deBruijnTorusElem β γ ((1 : ZMod s), (0 : ZMod t)) = β ∧
      deBruijnTorusElem β γ ((-1 : ZMod s), (0 : ZMod t)) = β⁻¹ := by
  have h01 : deBruijnTorusElem β γ ((0 : ZMod s), (1 : ZMod t)) = γ := by
    rw [deBruijnTorusElem_apply, ZMod.val_zero, pow_zero, one_mul]
    by_cases ht : t = 1
    · subst ht; simp only [pow_one] at hγ; simp [hγ]
    · have ht1 : 1 < t := lt_of_le_of_ne (NeZero.pos t) (Ne.symm ht)
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt ht1, pow_one]
  have h10 : deBruijnTorusElem β γ ((1 : ZMod s), (0 : ZMod t)) = β := by
    rw [deBruijnTorusElem_apply, ZMod.val_zero, pow_zero, mul_one]
    by_cases hs : s = 1
    · subst hs; simp only [pow_one] at hβ; simp [hβ]
    · have hs1 : 1 < s := lt_of_le_of_ne (NeZero.pos s) (Ne.symm hs)
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hs1, pow_one]
  have hγ0 : γ ≠ 0 := fun h ↦ by simp [h, NeZero.ne t] at hγ
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h, NeZero.ne s] at hβ
  have h0n1 : deBruijnTorusElem β γ ((0 : ZMod s), (-1 : ZMod t)) = γ⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    nth_rw 2 [← h01]
    rw [← deBruijnTorusElem_torusShift hβ hγ, torusShift_apply]
    simp
  have hn10 : deBruijnTorusElem β γ ((-1 : ZMod s), (0 : ZMod t)) = β⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    nth_rw 2 [← h10]
    rw [← deBruijnTorusElem_torusShift hβ hγ, torusShift_apply]
    simp
  exact ⟨h01, h0n1, h10, hn10⟩

/-- Right shift `ab + (0, 1)` multiplies the pattern basis by `γ` and applies
`(patternUpdateMatrix hS γ)ᵀ`. -/
theorem valuePattern_torusShift_right {s t : ℕ} [NeZero s] [NeZero t] {β γ : E}
    (hβ : β ^ s = 1) (hγ : γ ^ t = 1) (ψ : E →ₗ[F] F) {S : Finset (ZMod s × ZMod t)}
    (hS : IsBasisPattern F β γ S) (ab : ZMod s × ZMod t) :
    valuePattern (deBruijnTorus ψ β γ) S (ab + (0, 1)) =
      (patternUpdateMatrix hS γ)ᵀ *ᵥ valuePattern (deBruijnTorus ψ β γ) S ab := by
  rw [valuePattern_torusShift_eq_mulVec hβ hγ ψ hS ab (0, 1),
    (deBruijnTorusElem_unit_axis hβ hγ).1]

/-- Left shift `ab + (0, -1)` multiplies the pattern basis by `γ⁻¹` and applies
`(patternUpdateMatrix hS γ⁻¹)ᵀ`. -/
theorem valuePattern_torusShift_left {s t : ℕ} [NeZero s] [NeZero t] {β γ : E}
    (hβ : β ^ s = 1) (hγ : γ ^ t = 1) (ψ : E →ₗ[F] F) {S : Finset (ZMod s × ZMod t)}
    (hS : IsBasisPattern F β γ S) (ab : ZMod s × ZMod t) :
    valuePattern (deBruijnTorus ψ β γ) S (ab + (0, -1)) =
      (patternUpdateMatrix hS γ⁻¹)ᵀ *ᵥ valuePattern (deBruijnTorus ψ β γ) S ab := by
  rw [valuePattern_torusShift_eq_mulVec hβ hγ ψ hS ab (0, -1),
    (deBruijnTorusElem_unit_axis hβ hγ).2.1]

/-- Down shift `ab + (1, 0)` multiplies the pattern basis by `β` and applies
`(patternUpdateMatrix hS β)ᵀ`. -/
theorem valuePattern_torusShift_down {s t : ℕ} [NeZero s] [NeZero t] {β γ : E}
    (hβ : β ^ s = 1) (hγ : γ ^ t = 1) (ψ : E →ₗ[F] F) {S : Finset (ZMod s × ZMod t)}
    (hS : IsBasisPattern F β γ S) (ab : ZMod s × ZMod t) :
    valuePattern (deBruijnTorus ψ β γ) S (ab + (1, 0)) =
      (patternUpdateMatrix hS β)ᵀ *ᵥ valuePattern (deBruijnTorus ψ β γ) S ab := by
  rw [valuePattern_torusShift_eq_mulVec hβ hγ ψ hS ab (1, 0),
    (deBruijnTorusElem_unit_axis hβ hγ).2.2.1]

/-- Up shift `ab + (-1, 0)` multiplies the pattern basis by `β⁻¹` and applies
`(patternUpdateMatrix hS β⁻¹)ᵀ`. -/
theorem valuePattern_torusShift_up {s t : ℕ} [NeZero s] [NeZero t] {β γ : E}
    (hβ : β ^ s = 1) (hγ : γ ^ t = 1) (ψ : E →ₗ[F] F) {S : Finset (ZMod s × ZMod t)}
    (hS : IsBasisPattern F β γ S) (ab : ZMod s × ZMod t) :
    valuePattern (deBruijnTorus ψ β γ) S (ab + (-1, 0)) =
      (patternUpdateMatrix hS β⁻¹)ᵀ *ᵥ valuePattern (deBruijnTorus ψ β γ) S ab := by
  rw [valuePattern_torusShift_eq_mulVec hβ hγ ψ hS ab (-1, 0),
    (deBruijnTorusElem_unit_axis hβ hγ).2.2.2]

/-- Entrywise right-shift update on a rectangular Kronecker pattern: interior positions
(`p.1.2.val + 1 < k`) copy from `(p.1.1, p.1.2 + 1)`, while only the `m` boundary positions
(`p.1.2.val = k - 1`) use row `p` of `(patternUpdateMatrix hS γ)ᵀ`. -/
theorem valuePattern_kroneckerPattern_right_update {s t m k : ℕ} [NeZero s] [NeZero t]
    (hm : m ≤ s) (hk : k ≤ t) {β γ : E} (hβ : β ^ s = 1) (hγ : γ ^ t = 1) (ψ : E →ₗ[F] F)
    (hS : IsBasisPattern F β γ (kroneckerPattern s t m k)) (a : ZMod s) (b : ZMod t)
    (p : ↑(kroneckerPattern s t m k)) :
    valuePattern (deBruijnTorus ψ β γ) (kroneckerPattern s t m k) (a, b + 1) p =
      if hj : p.1.2.val + 1 < k then
        valuePattern (deBruijnTorus ψ β γ) (kroneckerPattern s t m k) (a, b)
          ⟨(p.1.1, p.1.2 + 1), kroneckerPattern_right_shift_mem hm hk p.2 hj⟩
      else
        ∑ q : ↑(kroneckerPattern s t m k), patternUpdateMatrix hS γ q p *
          valuePattern (deBruijnTorus ψ β γ) (kroneckerPattern s t m k) (a, b) q := by
  split_ifs with hj
  · exact valuePattern_kroneckerPattern_right_shift hm hk _ a b p.1.1 p.1.2 p.2 hj
  · have hab : (a, b + 1) = (a, b) + (0, 1) := by ext <;> simp
    rw [hab, valuePattern_torusShift_right hβ hγ ψ hS (a, b), Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.transpose_apply]

/-- Entrywise left-shift update on a rectangular Kronecker pattern: interior positions
(`0 < p.1.2.val`) copy from `(p.1.1, p.1.2 - 1)`, while only the `m` boundary positions
(`p.1.2.val = 0`) use row `p` of `(patternUpdateMatrix hS γ⁻¹)ᵀ`. -/
theorem valuePattern_kroneckerPattern_left_update {s t m k : ℕ} [NeZero s] [NeZero t]
    (hm : m ≤ s) (hk : k ≤ t) {β γ : E} (hβ : β ^ s = 1) (hγ : γ ^ t = 1) (ψ : E →ₗ[F] F)
    (hS : IsBasisPattern F β γ (kroneckerPattern s t m k)) (a : ZMod s) (b : ZMod t)
    (p : ↑(kroneckerPattern s t m k)) :
    valuePattern (deBruijnTorus ψ β γ) (kroneckerPattern s t m k) (a, b - 1) p =
      if hj : 0 < p.1.2.val then
        valuePattern (deBruijnTorus ψ β γ) (kroneckerPattern s t m k) (a, b)
          ⟨(p.1.1, p.1.2 - 1), kroneckerPattern_left_shift_mem hm hk p.2 hj⟩
      else
        ∑ q : ↑(kroneckerPattern s t m k), patternUpdateMatrix hS γ⁻¹ q p *
          valuePattern (deBruijnTorus ψ β γ) (kroneckerPattern s t m k) (a, b) q := by
  split_ifs with hj
  · exact valuePattern_kroneckerPattern_left_shift hm hk _ a b p.1.1 p.1.2 p.2 hj
  · have hab : (a, b - 1) = (a, b) + (0, -1) := by ext <;> simp [sub_eq_add_neg]
    rw [hab, valuePattern_torusShift_left hβ hγ ψ hS (a, b), Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.transpose_apply]

/-- Entrywise down-shift update on a rectangular Kronecker pattern: interior positions
(`p.1.1.val + 1 < m`) copy from `(p.1.1 + 1, p.1.2)`, while only the `k` boundary positions
(`p.1.1.val = m - 1`) use row `p` of `(patternUpdateMatrix hS β)ᵀ`. -/
theorem valuePattern_kroneckerPattern_down_update {s t m k : ℕ} [NeZero s] [NeZero t]
    (hm : m ≤ s) (hk : k ≤ t) {β γ : E} (hβ : β ^ s = 1) (hγ : γ ^ t = 1) (ψ : E →ₗ[F] F)
    (hS : IsBasisPattern F β γ (kroneckerPattern s t m k)) (a : ZMod s) (b : ZMod t)
    (p : ↑(kroneckerPattern s t m k)) :
    valuePattern (deBruijnTorus ψ β γ) (kroneckerPattern s t m k) (a + 1, b) p =
      if hi : p.1.1.val + 1 < m then
        valuePattern (deBruijnTorus ψ β γ) (kroneckerPattern s t m k) (a, b)
          ⟨(p.1.1 + 1, p.1.2), kroneckerPattern_down_shift_mem hm hk p.2 hi⟩
      else
        ∑ q : ↑(kroneckerPattern s t m k), patternUpdateMatrix hS β q p *
          valuePattern (deBruijnTorus ψ β γ) (kroneckerPattern s t m k) (a, b) q := by
  split_ifs with hi
  · exact valuePattern_kroneckerPattern_down_shift hm hk _ a b p.1.1 p.1.2 p.2 hi
  · have hab : (a + 1, b) = (a, b) + (1, 0) := by ext <;> simp
    rw [hab, valuePattern_torusShift_down hβ hγ ψ hS (a, b), Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.transpose_apply]

/-- Entrywise up-shift update on a rectangular Kronecker pattern: interior positions
(`0 < p.1.1.val`) copy from `(p.1.1 - 1, p.1.2)`, while only the `k` boundary positions
(`p.1.1.val = 0`) use row `p` of `(patternUpdateMatrix hS β⁻¹)ᵀ`. -/
theorem valuePattern_kroneckerPattern_up_update {s t m k : ℕ} [NeZero s] [NeZero t]
    (hm : m ≤ s) (hk : k ≤ t) {β γ : E} (hβ : β ^ s = 1) (hγ : γ ^ t = 1) (ψ : E →ₗ[F] F)
    (hS : IsBasisPattern F β γ (kroneckerPattern s t m k)) (a : ZMod s) (b : ZMod t)
    (p : ↑(kroneckerPattern s t m k)) :
    valuePattern (deBruijnTorus ψ β γ) (kroneckerPattern s t m k) (a - 1, b) p =
      if hi : 0 < p.1.1.val then
        valuePattern (deBruijnTorus ψ β γ) (kroneckerPattern s t m k) (a, b)
          ⟨(p.1.1 - 1, p.1.2), kroneckerPattern_up_shift_mem hm hk p.2 hi⟩
      else
        ∑ q : ↑(kroneckerPattern s t m k), patternUpdateMatrix hS β⁻¹ q p *
          valuePattern (deBruijnTorus ψ β γ) (kroneckerPattern s t m k) (a, b) q := by
  split_ifs with hi
  · exact valuePattern_kroneckerPattern_up_shift hm hk _ a b p.1.1 p.1.2 p.2 hi
  · have hab : (a - 1, b) = (a, b) + (-1, 0) := by ext <;> simp [sub_eq_add_neg]
    rw [hab, valuePattern_torusShift_up hβ hγ ψ hS (a, b), Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.transpose_apply]

/-- Specialization of the rectangular Kronecker boundary count for down shifts to the canonical
Kronecker parameters `s = |F|^m - 1`, `t = (|E| - 1) / s`, showing the new row has cardinality
`Module.finrank F E / m`. -/
theorem card_kroneckerPattern_down_boundary_eq_div [Finite E] {m s t : ℕ} (hm_pos : 0 < m)
    (hm : m ∣ Module.finrank F E) (hs : s = Nat.card F ^ m - 1)
    (ht : t = (Nat.card E - 1) / s) :
    ((kroneckerPattern s t m (Module.finrank F E / m)).filter
      fun ij ↦ ij.1.val = m - 1).card = Module.finrank F E / m := by
  have hfinF : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have : Module.Finite F E := Module.Finite.of_finite
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hqm : 1 < Nat.card F ^ m := Nat.one_lt_pow hm_pos.ne' hq
  let k := Module.finrank F E / m
  have hcardE : Nat.card E = (Nat.card F ^ m) ^ k := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := E), ← Nat.mul_div_cancel' hm, pow_mul]
  have hgeom : (∑ j ∈ Finset.range k, (Nat.card F ^ m) ^ j) * s = Nat.card E - 1 := by
    rw [hs, hcardE]; exact geom_sum_mul_of_one_le hqm.le k
  have ht_eq : t = ∑ j ∈ Finset.range k, (Nat.card F ^ m) ^ j := by
    rw [ht, ← hgeom, Nat.mul_div_cancel _ (by rw [hs]; omega)]
  have hm_le : m ≤ s := by
    have := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hq m); omega
  have hk_le : k ≤ t := by
    rw [ht_eq]; calc k = ∑ _j ∈ Finset.range k, 1 := by simp
      _ ≤ ∑ j ∈ Finset.range k, (Nat.card F ^ m) ^ j :=
        Finset.sum_le_sum fun j _ ↦ Nat.one_le_pow j _ hqm.le
  exact card_kroneckerPattern_down_boundary hm_le hk_le hm_pos

end CardinalPatternUpdate

end RectangularLocalUpdate

end Papers.arxiv_2506_19605
