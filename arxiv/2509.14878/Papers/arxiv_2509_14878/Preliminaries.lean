module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghao Liang, Qunying Liao, "Four classes
   of LCD codes from (*)-(L,P)-twisted generalized Reed-Solomon codes", arXiv:2509.14878 (v1),
   https://arxiv.org/abs/2509.14878. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14878.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Section 2 Preliminaries for $(*)$-$(\mathcal{L},\mathcal{P})$-Twisted GRS Codes

Preliminary algebraic, coding-theoretic, symmetric-polynomial, and Vandermonde-system results
for $(*)$-$(\mathcal{L},\mathcal{P})$-twisted generalized Reed--Solomon codes over a field `F`
(`arXiv:2509.14878`, Section 2 and Section 3 parity-check entry equations):

1. **Twisted polynomials and $(*)$-$(\mathcal{L},\mathcal{P})$-TGRS codes**:
   evaluation, coefficient extraction, degree bound, injectivity of `starTwistedPoly`, dimension
   `Module.finrank F (starTwistedPolySubmodule η k) = k`, generator-matrix action
   `vecMul_starLPTGRSGenMatrix_apply`, row linear independence, rank, and code dimension
   `finrank_starLPTGRSCode`.
2. **LCD equivalence**:
   `LinearCode.isLCD_tfae_of_finrank_eq`, establishing the four-way `List.TFAE` equivalence
   between `C.IsLCD`, full row-stacked rank `(Matrix.fromRows G H).rank = n`, `IsUnit (G * Gᵀ)`,
   and `(G * Gᵀ).det ≠ 0`.
3. **Complete symmetric polynomials and nodal-weight power sums**:
   nonnegative evaluation, antidiagonal monomial expansion
   `completeSymmPoly_natCast_eq_sum_antidiagonal`, and the Euler--Jacobi barycentric nodal-weight
   power-sum formulas `sum_nodalWeight_mul_pow`, `sum_nodalWeight_mul_pow_eq_zero`,
   `sum_nodalWeight_mul_pow_of_le`, and `sum_nodalWeight_mul_pow_eq_ite`.
4. **Punctured products, transposed Vandermonde unit-vector system,
   and parity-check matrix entry formulas**:
   `vandermondeFirstUnitSol` and `existsUnique_ne_zero_transpose_vandermonde_mulVec_eq_single_zero`,
   together with `mul_puncturedProd_starLPTGRSOmega`, `starLPTGRSParityMatrix_apply_of_lt`, and
   `starLPTGRSParityMatrix_apply_of_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14878

open Polynomial Module TauCeti
open scoped BigOperators Matrix

/-! ### 1. Twisted Polynomials and $(*)$-$(\mathcal{L},\mathcal{P})$-TGRS Codes -/

section StarLPTGRS

variable {F : Type*} [Field F]

@[simp]
theorem starTwistedPoly_zero_right {ℓ : ℕ} (η : Fin (ℓ + 1) → F) (f : Fin 0 → F) :
    starTwistedPoly η 0 f = 0 := by
  simp [starTwistedPoly_def]

@[simp]
theorem starTwistedPoly_zero {ℓ : ℕ} (η : Fin (ℓ + 1) → F) (k : ℕ) :
    starTwistedPoly η k 0 = 0 := by
  simp [starTwistedPoly_def]

@[simp, grind =]
theorem eval_starTwistedPoly {ℓ : ℕ} (η : Fin (ℓ + 1) → F) (k : ℕ) (f : Fin k → F) (a : F) :
    (starTwistedPoly η k f).eval a =
      ∑ i : Fin k,
        if (i : ℕ) = 0 then
          f i * (1 + ∑ j : Fin (ℓ + 1), η j * a ^ (k + (j : ℕ)))
        else
          f i * a ^ (i : ℕ) := by
  rw [starTwistedPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coe_evalRingHom]
  split_ifs
  · rw [eval_mul, eval_C, eval_add, eval_one, ← Polynomial.coe_evalRingHom, map_sum]
    simp
  · simp

/-- For `1 ≤ k`, `starTwistedPoly η k f` decomposes into its untwisted part `∑ i, f i * X ^ i` plus
the constant-term twist `f 0 * ∑ j, η j * X ^ (k + j)`. -/
theorem starTwistedPoly_eq_add_twist {ℓ k : ℕ} (η : Fin (ℓ + 1) → F) (f : Fin k → F)
    (hk : 1 ≤ k) :
    starTwistedPoly η k f =
      (∑ i : Fin k, C (f i) * X ^ (i : ℕ)) +
        C (f ⟨0, hk⟩) * ∑ j : Fin (ℓ + 1), C (η j) * X ^ (k + (j : ℕ)) := by
  let i₀ : Fin k := ⟨0, hk⟩
  rw [starTwistedPoly_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ (fun i : Fin k ↦ C (f i) * X ^ (i : ℕ))
      (Finset.mem_univ i₀)]
  have hi₀ : (i₀ : ℕ) = 0 := rfl
  have herase :
      ∑ i ∈ Finset.univ.erase i₀,
          (if (i : ℕ) = 0 then
            C (f i) * (1 + ∑ j : Fin (ℓ + 1), C (η j) * X ^ (k + (j : ℕ)))
          else
            C (f i) * X ^ (i : ℕ)) =
        ∑ i ∈ Finset.univ.erase i₀, C (f i) * X ^ (i : ℕ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
    simp [hne]
  rw [herase]
  simp only [hi₀, ↓reduceIte, pow_zero, mul_one, mul_add]
  ring

/-- Pointwise evaluation of `starTwistedPoly η k f` when `1 ≤ k`. -/
theorem eval_starTwistedPoly_of_one_le {ℓ k : ℕ} (η : Fin (ℓ + 1) → F) (f : Fin k → F)
    (hk : 1 ≤ k) (a : F) :
    (starTwistedPoly η k f).eval a =
      (∑ i : Fin k, f i * a ^ (i : ℕ)) +
        f ⟨0, hk⟩ * ∑ j : Fin (ℓ + 1), η j * a ^ (k + (j : ℕ)) := by
  rw [starTwistedPoly_eq_add_twist η f hk, eval_add, eval_mul, eval_C,
    ← Polynomial.coe_evalRingHom, map_sum, map_sum]
  simp

/-- For every `i : Fin k`, the degree-`i` coefficient of `starTwistedPoly η k f` is `f i`. -/
@[simp]
theorem coeff_starTwistedPoly_of_lt {ℓ k : ℕ} (η : Fin (ℓ + 1) → F) (f : Fin k → F)
    (i : Fin k) :
    (starTwistedPoly η k f).coeff (i : ℕ) = f i := by
  have hk : 1 ≤ k := Nat.one_le_of_lt i.2
  rw [starTwistedPoly_eq_add_twist η f hk, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  have hmain :
      ∑ m : Fin k, (C (f m) * X ^ (m : ℕ)).coeff (i : ℕ) = f i := by
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hmi
      have hne : (i : ℕ) ≠ (m : ℕ) := fun h ↦ hmi (Fin.ext h.symm)
      simp [hne]
    · intro hi_abs
      exact (hi_abs (Finset.mem_univ i)).elim
  have htwist :
      ∑ j : Fin (ℓ + 1), (C (η j) * X ^ (k + (j : ℕ))).coeff (i : ℕ) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : (i : ℕ) ≠ k + (j : ℕ) := by omega
    simp [hne]
  rw [hmain, htwist, mul_zero, add_zero]

/-- When `k + ℓ < n`, every polynomial `starTwistedPoly η k f` has degree strictly below `n`. -/
theorem degree_starTwistedPoly_lt {ℓ k n : ℕ} (η : Fin (ℓ + 1) → F) (f : Fin k → F)
    (hkℓ : k + ℓ < n) :
    (starTwistedPoly η k f).degree < (n : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [starTwistedPoly_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with hi0
  · rw [mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    have hm0 : m ≠ 0 := by omega
    have hsum : ∑ j : Fin (ℓ + 1), (C (η j) * X ^ (k + (j : ℕ))).coeff m = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : m ≠ k + (j : ℕ) := by omega
      simp [hne]
    rw [hsum, mul_zero, add_zero]
    simp [hm0]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : m ≠ (i : ℕ) := by omega
    simp [hne]

/-- The twisted polynomial map `starTwistedPoly η k : (Fin k → F) → F[X]` is injective. -/
theorem injective_starTwistedPoly {ℓ : ℕ} (η : Fin (ℓ + 1) → F) (k : ℕ) :
    Function.Injective (starTwistedPoly η k) := by
  intro f g hfg
  ext i
  rw [← coeff_starTwistedPoly_of_lt η f i, ← coeff_starTwistedPoly_of_lt η g i, hfg]

/-- The submodule `starTwistedPolySubmodule η k` has dimension `k` over `F`. -/
theorem finrank_starTwistedPolySubmodule {ℓ : ℕ} (η : Fin (ℓ + 1) → F) (k : ℕ) :
    Module.finrank F (starTwistedPolySubmodule η k) = k := by
  have hinj : Function.Injective (starTwistedPolyLinearMap η k) := by
    intro f g hfg
    apply injective_starTwistedPoly η k
    simpa only [starTwistedPolyLinearMap_apply] using hfg
  rw [starTwistedPolySubmodule_def, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- For `1 ≤ k`, membership in `starTwistedPolySubmodule η k` is equivalent to having the explicit
form `(∑ i, f i * X ^ i) + f 0 * ∑ j, η j * X ^ (k + j)`. -/
theorem mem_starTwistedPolySubmodule_iff_of_one_le {ℓ k : ℕ} {η : Fin (ℓ + 1) → F}
    (hk : 1 ≤ k) {p : F[X]} :
    p ∈ starTwistedPolySubmodule η k ↔
      ∃ f : Fin k → F,
        (∑ i : Fin k, C (f i) * X ^ (i : ℕ)) +
          C (f ⟨0, hk⟩) * (∑ j : Fin (ℓ + 1), C (η j) * X ^ (k + (j : ℕ))) = p := by
  rw [mem_starTwistedPolySubmodule]
  refine exists_congr fun f ↦ ?_
  rw [starTwistedPoly_eq_add_twist η f hk]

/-- Coefficient-vector membership characterization for `starLPTGRSCode α v η k`. -/
theorem mem_starLPTGRSCode_iff_exists_coeff {n ℓ : ℕ} {α v : Fin n → F} {η : Fin (ℓ + 1) → F}
    {k : ℕ} {x : Fin n → F} :
    x ∈ starLPTGRSCode α v η k ↔
      ∃ f : Fin k → F, ∀ s : Fin n, v s * (starTwistedPoly η k f).eval (α s) = x s := by
  rw [mem_starLPTGRSCode]
  constructor
  · rintro ⟨p, hp, hpx⟩
    obtain ⟨f, rfl⟩ := mem_starTwistedPolySubmodule.mp hp
    exact ⟨f, hpx⟩
  · rintro ⟨f, hfx⟩
    exact ⟨starTwistedPoly η k f, mem_starTwistedPolySubmodule.mpr ⟨f, rfl⟩, hfx⟩

/-- Entry formula for the initial twisted row (`(i : ℕ) = 0`) of `starLPTGRSGenMatrix`. -/
theorem starLPTGRSGenMatrix_apply_zero {n ℓ k : ℕ} (α v : Fin n → F) (η : Fin (ℓ + 1) → F)
    {i : Fin k} (hi : (i : ℕ) = 0) (s : Fin n) :
    starLPTGRSGenMatrix α v η k i s =
      v s * (1 + ∑ t : Fin (ℓ + 1), η t * α s ^ (k + (t : ℕ))) := by
  simp [hi]

/-- Entry formula for the untwisted rows (`(i : ℕ) ≠ 0`) of `starLPTGRSGenMatrix`. -/
theorem starLPTGRSGenMatrix_apply_ne_zero {n ℓ k : ℕ} (α v : Fin n → F) (η : Fin (ℓ + 1) → F)
    {i : Fin k} (hi : (i : ℕ) ≠ 0) (s : Fin n) :
    starLPTGRSGenMatrix α v η k i s = v s * α s ^ (i : ℕ) := by
  simp [hi]

/-- Encoding a message `c : Fin k → F` via `c ᵥ* starLPTGRSGenMatrix α v η k` coincides pointwise
with weighted evaluation of `starTwistedPoly η k c`. -/
theorem vecMul_starLPTGRSGenMatrix_apply {n ℓ : ℕ} (α v : Fin n → F) (η : Fin (ℓ + 1) → F)
    (k : ℕ) (c : Fin k → F) (s : Fin n) :
    (c ᵥ* starLPTGRSGenMatrix α v η k) s = v s * (starTwistedPoly η k c).eval (α s) := by
  rw [Matrix.vecMul_apply, dotProduct, eval_starTwistedPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.col_apply, starLPTGRSGenMatrix_apply]
  split_ifs <;> ring

/-- The row space generated by `starLPTGRSGenMatrix α v η k` equals `starLPTGRSCode α v η k`. -/
@[simp]
theorem generatedBy_starLPTGRSGenMatrix {n ℓ : ℕ} (α v : Fin n → F) (η : Fin (ℓ + 1) → F)
    (k : ℕ) :
    (starLPTGRSGenMatrix α v η k).generatedBy = starLPTGRSCode α v η k := by
  ext x
  rw [Matrix.mem_generatedBy_iff, mem_starLPTGRSCode_iff_exists_coeff]
  refine exists_congr fun c ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun s ↦ ?_
  rw [vecMul_starLPTGRSGenMatrix_apply]

/-- `starLPTGRSGenMatrix α v η k` is a generator matrix for `starLPTGRSCode α v η k`. -/
theorem isGeneratorMatrix_starLPTGRSGenMatrix {n ℓ : ℕ} (α v : Fin n → F) (η : Fin (ℓ + 1) → F)
    (k : ℕ) :
    (starLPTGRSCode α v η k).IsGeneratorMatrix (starLPTGRSGenMatrix α v η k) := by
  rw [LinearCode.isGeneratorMatrix_def, generatedBy_starLPTGRSGenMatrix]

/-- When `α` is injective, `v` has all nonzero entries, and `k + ℓ < n`, the rows of
`starLPTGRSGenMatrix α v η k` are linearly independent over `F`. -/
theorem linearIndependent_row_starLPTGRSGenMatrix {n ℓ k : ℕ} {α v : Fin n → F}
    (hα : Function.Injective α) (hv : ∀ s, v s ≠ 0) (η : Fin (ℓ + 1) → F) (hkℓ : k + ℓ < n) :
    LinearIndependent F (starLPTGRSGenMatrix α v η k).row := by
  rw [← Matrix.vecMul_injective_iff, ← Matrix.coe_vecMulLinear, injective_iff_map_eq_zero]
  intro c hc
  rw [Matrix.vecMulLinear_apply] at hc
  have hdeg : (starTwistedPoly η k c).degree < ↑(Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin]
    exact degree_starTwistedPoly_lt η c hkℓ
  have hp0 : starTwistedPoly η k c = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hα.injOn hdeg ?_
    intro s _
    have hs : v s * (starTwistedPoly η k c).eval (α s) = 0 := by
      rw [← vecMul_starLPTGRSGenMatrix_apply]
      exact congr_fun hc s
    exact (mul_eq_zero.mp hs).resolve_left (hv s)
  ext i
  rw [← coeff_starTwistedPoly_of_lt η c i, hp0, Polynomial.coeff_zero, Pi.zero_apply]

/-- Under `hα`, `hv`, and `k + ℓ < n`, `starLPTGRSGenMatrix α v η k` has full row rank `k`. -/
theorem rank_starLPTGRSGenMatrix {n ℓ k : ℕ} {α v : Fin n → F}
    (hα : Function.Injective α) (hv : ∀ s, v s ≠ 0) (η : Fin (ℓ + 1) → F) (hkℓ : k + ℓ < n) :
    (starLPTGRSGenMatrix α v η k).rank = k := by
  have hli := linearIndependent_row_starLPTGRSGenMatrix hα hv η hkℓ
  rw [Matrix.rank_eq_finrank_span_row, ← Set.finrank,
    ← linearIndependent_iff_card_eq_finrank_span.mp hli, Fintype.card_fin]

/-- Under `hα`, `hv`, and `k + ℓ < n`, `starLPTGRSCode α v η k` has dimension `k` over `F`. -/
theorem finrank_starLPTGRSCode {n ℓ k : ℕ} {α v : Fin n → F}
    (hα : Function.Injective α) (hv : ∀ s, v s ≠ 0) (η : Fin (ℓ + 1) → F) (hkℓ : k + ℓ < n) :
    finrank F (starLPTGRSCode α v η k) = k := by
  rw [← generatedBy_starLPTGRSGenMatrix, Matrix.finrank_generatedBy,
    rank_starLPTGRSGenMatrix hα hv η hkℓ]

end StarLPTGRS

/-! ### 2. Equivalent LCD Characterizations for `[n, k]` Codes -/

section LCDEquivalent

variable {F : Type*} [Field F]

/-- For a linear code `C ≤ (Fin n → F)` of dimension `k` with `k × n` generator matrix `G` and
`(n - k) × n` parity-check matrix `H`, `C.IsLCD`, `(Matrix.fromRows G H).rank = n`,
`IsUnit (G * Gᵀ)`, and `(G * Gᵀ).det ≠ 0` are all equivalent. -/
theorem LinearCode.isLCD_tfae_of_finrank_eq {n k : ℕ} {C : LinearCode F (Fin n)}
    {G : Matrix (Fin k) (Fin n) F} {H : Matrix (Fin (n - k)) (Fin n) F}
    (hdim : finrank F C = k) (hG : C.IsGeneratorMatrix G) (hH : C.IsParityCheckMatrix H) :
    List.TFAE [C.IsLCD, (Matrix.fromRows G H).rank = n, IsUnit (G * Gᵀ), (G * Gᵀ).det ≠ 0] := by
  have hli : LinearIndependent F G.row := by
    have hrk : G.rank = k := by
      rw [← Matrix.finrank_generatedBy, (LinearCode.isGeneratorMatrix_def C G).mp hG, hdim]
    rw [Matrix.rank_eq_finrank_span_row] at hrk
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
    exact hrk.symm
  tfae_have 1 ↔ 2 := by
    simpa [Fintype.card_fin] using LinearCode.isLCD_iff_rank_fromRows_eq hG hH
  tfae_have 1 ↔ 3 := LinearCode.isLCD_iff_isUnit_mul_transpose hG hli
  tfae_have 1 ↔ 4 := LinearCode.isLCD_iff_det_mul_transpose_ne_zero hG hli
  tfae_finish

end LCDEquivalent

/-! ### 3. Complete Symmetric Polynomials and Nodal-Weight Power Sums -/

section CompleteSymmPoly

/-- Nonnegative-degree evaluation of `completeSymmPoly` as `Finset.completeHomog`. -/
theorem completeSymmPoly_of_nonneg {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (x : ι → R) {t : ℤ} (ht : 0 ≤ t) :
    completeSymmPoly x t = Finset.completeHomog Finset.univ x t.natAbs := by
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le ht
  rw [completeSymmPoly_natCast, Int.natAbs_natCast]

@[simp]
theorem completeSymmPoly_zero {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (x : ι → R) :
    completeSymmPoly x 0 = 1 := by
  simpa using completeSymmPoly_natCast x 0

@[simp]
theorem completeSymmPoly_one {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (x : ι → R) :
    completeSymmPoly x 1 = ∑ i : ι, x i := by
  simpa using completeSymmPoly_natCast x 1

/-- Monomial-sum expansion of `completeSymmPoly x (d : ℤ)` over `n`-tuples of natural exponents
summing to `d`. -/
theorem completeSymmPoly_natCast_eq_sum_antidiagonal {R : Type*} [CommSemiring R] {n : ℕ}
    (x : Fin n → R) (d : ℕ) :
    completeSymmPoly x (d : ℤ) =
      ∑ e ∈ Finset.Nat.antidiagonalTuple n d, ∏ i : Fin n, x i ^ e i := by
  have hsym : (Finset.univ : Finset (Fin n)).sym d = Finset.univ := by ext; simp
  rw [completeSymmPoly_natCast, Finset.completeHomog_def, hsym]
  refine Finset.sum_bij (fun m _ ↦ fun i : Fin n ↦ m.1.count i) ?_ ?_ ?_ ?_
  · intro m _
    rw [Finset.Nat.mem_antidiagonalTuple]
    have hcard : (m.1.map fun _ : Fin n ↦ (1 : ℕ)).sum = d := by
      rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one, m.2]
    rw [Finset.sum_multiset_map_count] at hcard
    simp only [smul_eq_mul, mul_one] at hcard
    refine Eq.trans ?_ hcard
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    rw [Multiset.mem_toFinset] at hi
    exact Multiset.count_eq_zero_of_notMem hi
  · intro m₁ _ m₂ _ h
    exact Sym.ext (Multiset.ext.mpr (congr_fun h))
  · intro e he
    rw [Finset.Nat.mem_antidiagonalTuple] at he
    let M : Multiset (Fin n) := ∑ i : Fin n, Multiset.replicate (e i) i
    have hM_card : M.card = d := by
      have hcs :
          (∑ i : Fin n, Multiset.replicate (e i) i).card =
            ∑ i : Fin n, (Multiset.replicate (e i) i).card := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.sum_insert ha]
      rw [hcs]
      simpa using he
    let m₀ : Sym (Fin n) d := ⟨M, hM_card⟩
    refine ⟨m₀, Finset.mem_univ m₀, ?_⟩
    ext j
    change M.count j = e j
    have hcnt :
        M.count j = ∑ i : Fin n, (Multiset.replicate (e i) i).count j := by
      dsimp only [M]
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, Multiset.count_add, ih, Finset.sum_insert ha]
    rw [hcnt, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Multiset.count_replicate, hij]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  · intro m _
    rw [Finset.prod_multiset_map_count]
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    rw [Multiset.mem_toFinset] at hi
    rw [Multiset.count_eq_zero_of_notMem hi, pow_zero]

section NodalPowerSums

variable {F : Type*} [Field F]

/-- **Barycentric nodal-weight power-sum formula**: for `n ≥ 1`, pairwise distinct nodes
`α : Fin n → F`, and any `h : ℕ`, the weighted power sum
`∑ i, (∏ j ≠ i, (α i - α j)⁻¹) * α i ^ h` equals `completeSymmPoly α (h - n + 1)`. -/
theorem sum_nodalWeight_mul_pow {n : ℕ} [NeZero n] {α : Fin n → F}
    (hα : Function.Injective α) (h : ℕ) :
    ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹) * α i ^ h =
      completeSymmPoly α ((h : ℤ) - (n : ℤ) + 1) := by
  have hs : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, NeZero.pos n⟩⟩
  have hdiv := Finset.dividedDiffEval_pow hs hα.injOn h
  rw [Finset.dividedDiffEval_def, Finset.card_fin] at hdiv
  have hlhs :
      ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹) * α i ^ h =
        ∑ k : Fin n, α k ^ h / ∏ l ∈ Finset.univ.erase k, (α k - α l) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_inv_mul, Finset.prod_inv_distrib]
  rw [hlhs, hdiv]
  by_cases ht : ((h : ℤ) - (n : ℤ) + 1) < 0
  · rw [Finset.extCompleteHomog_of_neg_card_lt_of_lt_zero (by simp; omega) ht,
      completeSymmPoly_of_neg α ht]
  · have hge : 0 ≤ (h : ℤ) - (n : ℤ) + 1 := not_lt.mp ht
    rw [Finset.extCompleteHomog_of_nonneg hge, completeSymmPoly_of_nonneg α hge]
    congr 1
    omega

/-- When `h + 2 ≤ n` (`0 ≤ h ≤ n - 2`), the nodal-weight power sum vanishes. -/
theorem sum_nodalWeight_mul_pow_eq_zero {n h : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (hh : h + 2 ≤ n) :
    ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹) * α i ^ h = 0 := by
  have : NeZero n := ⟨by omega⟩
  rw [sum_nodalWeight_mul_pow hα h]
  exact completeSymmPoly_of_neg α (by omega)

/-- When `n ≤ h + 1` (`h ≥ n - 1`) and `n ≥ 1`, the nodal-weight power sum equals
`completeSymmPoly α ((h : ℤ) - (n : ℤ) + 1)` (with nonnegative degree `h - n + 1 ≥ 0`). -/
theorem sum_nodalWeight_mul_pow_of_le {n h : ℕ} [NeZero n] {α : Fin n → F}
    (hα : Function.Injective α) (hh : n ≤ h + 1) :
    ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹) * α i ^ h =
      completeSymmPoly α ((h : ℤ) - (n : ℤ) + 1) := by
  have hs : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, NeZero.pos n⟩⟩
  have hdiv := Finset.dividedDiffEval_pow hs hα.injOn h
  rw [Finset.dividedDiffEval_def, Finset.card_fin] at hdiv
  have hge : 0 ≤ (h : ℤ) - (n : ℤ) + 1 := by omega
  rw [Finset.extCompleteHomog_of_nonneg hge] at hdiv
  refine Eq.trans ?_ (hdiv.trans ?_)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_inv_mul, Finset.prod_inv_distrib]
  · rw [completeSymmPoly_of_nonneg α hge]
    congr 1
    omega

/-- Piecewise form of the nodal-weight power-sum identity across `h + 2 ≤ n` and `n ≤ h + 1`. -/
theorem sum_nodalWeight_mul_pow_eq_ite {n : ℕ} [NeZero n] {α : Fin n → F}
    (hα : Function.Injective α) (h : ℕ) :
    ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹) * α i ^ h =
      if h + 2 ≤ n then 0 else completeSymmPoly α ((h : ℤ) - (n : ℤ) + 1) := by
  rw [sum_nodalWeight_mul_pow hα h]
  split_ifs with hh
  · exact completeSymmPoly_of_neg α (by omega)
  · rfl

end NodalPowerSums

end CompleteSymmPoly

/-! ### 4. Punctured Products, Transposed Vandermonde System, and Parity Matrix Helpers -/

section VandermondeSystem

@[simp]
theorem mul_puncturedProd {R : Type*} [CommMonoid R] {n : ℕ} (α : Fin n → R) (i : Fin n) :
    α i * puncturedProd α i = ∏ j : Fin n, α j := by
  rw [puncturedProd_def]
  exact Finset.mul_prod_erase Finset.univ α (Finset.mem_univ i)

@[simp]
theorem puncturedProd_mul {R : Type*} [CommMonoid R] {n : ℕ} (α : Fin n → R) (i : Fin n) :
    puncturedProd α i * α i = ∏ j : Fin n, α j := by
  rw [mul_comm, mul_puncturedProd]

variable {F : Type*} [Field F]

private lemma eval_zero_lagrange_basis_eq_vandermondeFirstUnitSol {n : ℕ} (α : Fin n → F)
    (i : Fin n) :
    (Lagrange.basis Finset.univ α i).eval 0 = vandermondeFirstUnitSol α i := by
  rw [Lagrange.basis, Polynomial.eval_prod]
  have hfac :
      ∏ j ∈ Finset.univ.erase i, (Lagrange.basisDivisor (α i) (α j)).eval 0 =
        ∏ j ∈ Finset.univ.erase i, ((-1 : F) * ((α i - α j)⁻¹ * α j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    ring
  rw [hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, vandermondeFirstUnitSol_apply,
    puncturedProd_def]
  ring

/-- For `n ≥ 1` and injective nodes `α : Fin n → F`, `vandermondeFirstUnitSol α` solves the linear
system `(Matrix.vandermonde α)ᵀ *ᵥ w = Pi.single 0 1`. -/
theorem transpose_vandermonde_mulVec_vandermondeFirstUnitSol {n : ℕ} [NeZero n]
    {α : Fin n → F} (hα : Function.Injective α) :
    (Matrix.vandermonde α)ᵀ *ᵥ vandermondeFirstUnitSol α = Pi.single 0 1 := by
  ext r
  have hinterp : Lagrange.interpolate Finset.univ α (fun i ↦ α i ^ (r : ℕ)) = X ^ (r : ℕ) := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hα.injOn
      (Lagrange.degree_interpolate_lt _ hα.injOn) ?_ ?_
    · rw [Finset.card_fin, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr r.2
    · intro i _
      rw [Lagrange.eval_interpolate_at_node _ hα.injOn (Finset.mem_univ i), Polynomial.eval_X_pow]
  have heval := congr_arg (Polynomial.evalRingHom (0 : F)) hinterp
  rw [Lagrange.interpolate_apply, map_sum] at heval
  rw [Matrix.mulVec, dotProduct]
  refine Eq.trans ?_ (heval.trans ?_)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Polynomial.eval_mul, Polynomial.eval_C, eval_zero_lagrange_basis_eq_vandermondeFirstUnitSol]
  · rw [Polynomial.coe_evalRingHom, Polynomial.eval_X_pow]
    by_cases hr0 : r = 0
    · subst hr0
      simp
    · have hr_ne : (r : ℕ) ≠ 0 := fun h ↦ hr0 (Fin.ext h)
      rw [zero_pow hr_ne, Pi.single_eq_of_ne hr0]

/-- For `n ≥ 1` and injective nodes `α : Fin n → F`, the coordinates of
`vandermondeFirstUnitSol α` sum to `1`. -/
theorem sum_vandermondeFirstUnitSol {n : ℕ} [NeZero n] {α : Fin n → F}
    (hα : Function.Injective α) :
    ∑ i : Fin n, vandermondeFirstUnitSol α i = 1 := by
  have h0 := congr_fun (transpose_vandermonde_mulVec_vandermondeFirstUnitSol hα) 0
  simpa [Matrix.mulVec, dotProduct] using h0

/-- For `n ≥ 1` and injective nodes `α : Fin n → F`, `vandermondeFirstUnitSol α` is nonzero. -/
theorem vandermondeFirstUnitSol_ne_zero {n : ℕ} [NeZero n] {α : Fin n → F}
    (hα : Function.Injective α) :
    vandermondeFirstUnitSol α ≠ 0 := by
  intro h0
  have hsum := sum_vandermondeFirstUnitSol hα
  rw [h0] at hsum
  simp at hsum

/-- Uniqueness and explicit formula for the transposed Vandermonde system
`(Matrix.vandermonde α)ᵀ *ᵥ x = Pi.single 0 1`. -/
theorem transpose_vandermonde_mulVec_eq_single_zero_iff {n : ℕ} [NeZero n]
    {α : Fin n → F} (hα : Function.Injective α) (x : Fin n → F) :
    (Matrix.vandermonde α)ᵀ *ᵥ x = Pi.single 0 1 ↔ x = vandermondeFirstUnitSol α := by
  constructor
  · intro hx
    have hdet : ((Matrix.vandermonde α)ᵀ).det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact Matrix.det_vandermonde_ne_zero_iff.mpr hα
    have hu : IsUnit (Matrix.vandermonde α)ᵀ :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    exact (Matrix.mulVec_injective_iff_isUnit.mpr hu)
      (hx.trans (transpose_vandermonde_mulVec_vandermondeFirstUnitSol hα).symm)
  · rintro rfl
    exact transpose_vandermonde_mulVec_vandermondeFirstUnitSol hα

/-- For `n ≥ 1` and injective nodes `α : Fin n → F`, there is a unique nonzero vector `w`
satisfying `(Matrix.vandermonde α)ᵀ *ᵥ w = Pi.single 0 1`. -/
theorem existsUnique_ne_zero_transpose_vandermonde_mulVec_eq_single_zero {n : ℕ} [NeZero n]
    {α : Fin n → F} (hα : Function.Injective α) :
    ∃! w : Fin n → F, w ≠ 0 ∧ (Matrix.vandermonde α)ᵀ *ᵥ w = Pi.single 0 1 := by
  refine ⟨vandermondeFirstUnitSol α,
    ⟨vandermondeFirstUnitSol_ne_zero hα, transpose_vandermonde_mulVec_vandermondeFirstUnitSol hα⟩,
    ?_⟩
  rintro w ⟨_, hw⟩
  exact (transpose_vandermonde_mulVec_eq_single_zero_iff hα w).mp hw

/-- Multiplying `(-1) ^ (n - 1) * puncturedProd α s * starLPTGRSOmega α η r` by `α s` recovers
`starLPTGRSPhi α η r`. -/
theorem mul_puncturedProd_starLPTGRSOmega {n ℓ : ℕ} (α : Fin n → F) (η : Fin (ℓ + 1) → F)
    (s : Fin n) (r : ℕ) :
    α s * ((-1 : F) ^ (n - 1) * puncturedProd α s * starLPTGRSOmega α η r) =
      starLPTGRSPhi α η r := by
  calc
    α s * ((-1 : F) ^ (n - 1) * puncturedProd α s * starLPTGRSOmega α η r)
        = (-1 : F) ^ (n - 1) * (α s * puncturedProd α s) * starLPTGRSOmega α η r := by ring
    _ = (-1 : F) ^ (n - 1) * (∏ j : Fin n, α j) * starLPTGRSOmega α η r := by
          rw [mul_puncturedProd]
    _ = starLPTGRSPhi α η r := by rw [starLPTGRSPhi_apply]

/-- Entry formula for the initial untwisted rows (`j + (ℓ + 1) < n - k`) of
`starLPTGRSParityMatrix`. -/
theorem starLPTGRSParityMatrix_apply_of_lt {n ℓ k : ℕ} (α v : Fin n → F) (η : Fin (ℓ + 1) → F)
    {j : Fin (n - k)} (hj : (j : ℕ) + (ℓ + 1) < n - k) (s : Fin n) :
    starLPTGRSParityMatrix α v η k j s =
      ((∏ m ∈ Finset.univ.erase s, (α s - α m)⁻¹) / v s) * α s ^ (j : ℕ) := by
  simp [hj]

/-- Entry formula for the final `ℓ + 1` twist-corrected rows (`n - k ≤ j + (ℓ + 1)`) of
`starLPTGRSParityMatrix`. -/
theorem starLPTGRSParityMatrix_apply_of_le {n ℓ k : ℕ} (α v : Fin n → F) (η : Fin (ℓ + 1) → F)
    {j : Fin (n - k)} (hj : n - k ≤ (j : ℕ) + (ℓ + 1)) (s : Fin n) :
    starLPTGRSParityMatrix α v η k j s =
      ((∏ m ∈ Finset.univ.erase s, (α s - α m)⁻¹) / v s) *
        (α s ^ (j : ℕ) -
          (-1 : F) ^ (n - 1) * puncturedProd α s *
            starLPTGRSOmega α η (n - k - (j : ℕ))) := by
  simp [not_lt.mpr hj]

end VandermondeSystem

end Papers.arxiv_2509_14878
