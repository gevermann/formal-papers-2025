module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, Deguang Han, R. N.
   Mohapatra, "Designing optimal dual frames for $\ell^p-$average error optimization",
   arXiv:2508.07158, https://arxiv.org/abs/2508.07158. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2508_07158.DualFramesAndError
public import Papers.arxiv_2508_07158.PowerMeanInequalities

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Dual Frames under the Frobenius Norm

Formalization of Section 3 of Shankhadeep Mondal, Deguang Han, and R. N. Mohapatra,
*Designing optimal dual frames for $\ell^p$-average error optimization*, `arXiv:2508.07158`
(`Arxiv_lp_average.tex`), under standard Lean axioms:

* **Hilbert--Schmidt / Frobenius operator norm**: `hilbertSchmidtNorm`, rank-one norm identity
  `hilbertSchmidtNorm_rankOne`, and the multi-erasure trace expansion
  `hilbertSchmidtNorm_erasureErrorOp_sq` (`\eqref{eqn4point8}`).
* **Average Frobenius-norm erasure error and optimal dual sets**: `erasurePatterns`,
  `avgFrobeniusError`, `optAvgFrobeniusErrorOne`, `frobOptimalDualsOne`,
  `inductiveFrobOptimalDuals`, and `optAvgFrobeniusError`.
* **Single-erasure closed form and fundamental lower bound (`\eqref{eqn2point5}`,
  `\eqref{eqn4.6}`)**: `avgFrobeniusError_one_eq`, `finrank_div_card_le_avgFrobeniusError_one`,
  and the equality rigidity `eq_finrank_div_card_imp_norm_prod_and_inner`.
* **Equal-norm Parseval optimality (Proposition 3.1)**:
  `isEqualNormParseval_canonicalDual_unique_frobOptimalDualsOne`.
* **Span-disjointness optimality criterion (`\label{thm3point2}`, Theorem 3.2)**:
  `maxCanonNormProd`, `frobMaxSet`, `frobSubMaxSet`, and
  `canonicalDual_unique_frobOptimalDualsOne_of_disjoint_span`.
* **Equiangular tight frames (`\label{thm3point4}`, Theorem 3.4, Corollary 3.5, and witnesses)**:
  `sum_offDiag_norm_inner_sq_of_isTight_isEqualNorm`,
  `avgFrobeniusError_canonicalDual_of_equiangular_tight`, inductive and global optimality of the
  canonical dual, `frobOptimalDualsOne_subset_isOneUniformDual`, full-erasure invariance
  `avgFrobeniusError_card_eq_sqrt_finrank`, and the `p = 1 / 2` counterexample
  `not_avgFrobeniusError_canonicalDual_le_at_half` on `mercedesBenzParsevalFrameFinTwo`.
-/

@[expose] public section
noncomputable section

open FiniteFrame
open Module (finrank)
open scoped InnerProductSpace InnerProduct

namespace Papers.arxiv_2508_07158

/-! ### Hilbert--Schmidt (Frobenius) Operator Norm -/

section HilbertSchmidt

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E]

variable (𝕜) in
/-- The Hilbert--Schmidt (Frobenius) norm `‖T‖_HS = √(Re tr(T^* T))` of a continuous `𝕜`-linear
endomorphism `T : E →L[𝕜] E` on a finite-dimensional inner product space `E`. -/
def hilbertSchmidtNorm (T : E →L[𝕜] E) : ℝ :=
  Real.sqrt (RCLike.re (LinearMap.trace 𝕜 E (T.adjoint ∘L T).toLinearMap))

omit [FiniteDimensional 𝕜 E] in
variable (𝕜) in
/-- Definitional equation for `hilbertSchmidtNorm`. -/
theorem hilbertSchmidtNorm_def (T : E →L[𝕜] E) :
    hilbertSchmidtNorm 𝕜 T =
      Real.sqrt (RCLike.re (LinearMap.trace 𝕜 E (T.adjoint ∘L T).toLinearMap)) := rfl

omit [FiniteDimensional 𝕜 E] in
/-- Nonnegativity of `hilbertSchmidtNorm`. -/
theorem hilbertSchmidtNorm_nonneg (T : E →L[𝕜] E) : 0 ≤ hilbertSchmidtNorm 𝕜 T :=
  Real.sqrt_nonneg _

private lemma trace_adjoint_comp_nonneg (T : E →L[𝕜] E) :
    0 ≤ RCLike.re (LinearMap.trace 𝕜 E (T.adjoint ∘L T).toLinearMap) := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis 𝕜 E), map_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Squared Hilbert--Schmidt norm expressed via the trace of `T^* ∘ T`. -/
theorem hilbertSchmidtNorm_sq_eq_trace (T : E →L[𝕜] E) :
    (hilbertSchmidtNorm 𝕜 T) ^ 2 =
      RCLike.re (LinearMap.trace 𝕜 E (T.adjoint ∘L T).toLinearMap) := by
  rw [hilbertSchmidtNorm_def, Real.sq_sqrt (trace_adjoint_comp_nonneg T)]

/-- Squared Hilbert--Schmidt norm expressed as the sum of squared norms on
`stdOrthonormalBasis 𝕜 E`. -/
theorem hilbertSchmidtNorm_sq_eq_sum_norm_sq (T : E →L[𝕜] E) :
    (hilbertSchmidtNorm 𝕜 T) ^ 2 =
      ∑ j : Fin (finrank 𝕜 E), ‖T (stdOrthonormalBasis 𝕜 E j)‖ ^ 2 := by
  rw [hilbertSchmidtNorm_sq_eq_trace,
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis 𝕜 E), map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]

/-- The Hilbert--Schmidt norm of the rank-one operator `x ↦ ⟪y, x⟫_𝕜 • u` equals `‖u‖ * ‖y‖`. -/
theorem hilbertSchmidtNorm_rankOne (u y : E) :
    hilbertSchmidtNorm 𝕜 (InnerProductSpace.rankOne 𝕜 u y) = ‖u‖ * ‖y‖ := by
  refine (pow_left_inj₀ (hilbertSchmidtNorm_nonneg _)
    (mul_nonneg (norm_nonneg u) (norm_nonneg y)) two_ne_zero).mp ?_
  let b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E := stdOrthonormalBasis 𝕜 E
  rw [hilbertSchmidtNorm_sq_eq_sum_norm_sq]
  calc ∑ j : Fin (finrank 𝕜 E), ‖InnerProductSpace.rankOne 𝕜 u y (b j)‖ ^ 2
      = ∑ j : Fin (finrank 𝕜 E), ‖u‖ ^ 2 * ‖⟪y, b j⟫_𝕜‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [InnerProductSpace.rankOne_apply, norm_smul, mul_pow, mul_comm]
    _ = ‖u‖ ^ 2 * ∑ j : Fin (finrank 𝕜 E), ‖⟪y, b j⟫_𝕜‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = ‖u‖ ^ 2 * ‖y‖ ^ 2 := by rw [b.sum_sq_norm_inner_left y]
    _ = (‖u‖ * ‖y‖) ^ 2 := by ring

/-- **Equation (`\eqref{eqn4point8}`)**: squared Hilbert--Schmidt norm of the multi-erasure
error operator `erasureErrorOp 𝕜 F G Λ`. -/
theorem hilbertSchmidtNorm_erasureErrorOp_sq [Fintype ι] (F G : ι → E) (Λ : Finset ι) :
    (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ 2 =
      ∑ i ∈ Λ, ∑ j ∈ Λ, RCLike.re (⟪G j, G i⟫_𝕜 * ⟪F i, F j⟫_𝕜) := by
  let b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E := stdOrthonormalBasis 𝕜 E
  rw [hilbertSchmidtNorm_sq_eq_sum_norm_sq]
  have hterm : ∀ k : Fin (finrank 𝕜 E),
      ‖erasureErrorOp 𝕜 F G Λ (b k)‖ ^ 2 =
        RCLike.re (∑ i ∈ Λ, ∑ j ∈ Λ, (⟪b k, F i⟫_𝕜 * ⟪F j, b k⟫_𝕜) * ⟪G i, G j⟫_𝕜) := fun k ↦ by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), erasureErrorOp_apply, sum_inner]
    refine congrArg RCLike.re (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, inner_conj_symm]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← map_sum]
  have hswap : (∑ k : Fin (finrank 𝕜 E), ∑ i ∈ Λ, ∑ j ∈ Λ,
      (⟪b k, F i⟫_𝕜 * ⟪F j, b k⟫_𝕜) * ⟪G i, G j⟫_𝕜) =
      ∑ i ∈ Λ, ∑ j ∈ Λ, ⟪G j, G i⟫_𝕜 * ⟪F i, F j⟫_𝕜 := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    have hrepr : ∑ k : Fin (finrank 𝕜 E), ⟪b k, F i⟫_𝕜 • b k = F i := by
      simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr (F i)
    calc ∑ k : Fin (finrank 𝕜 E), ⟪b k, F i⟫_𝕜 * ⟪F j, b k⟫_𝕜
        = ∑ k : Fin (finrank 𝕜 E), ⟪F j, ⟪b k, F i⟫_𝕜 • b k⟫_𝕜 :=
            Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right, mul_comm]
      _ = ⟪F j, ∑ k : Fin (finrank 𝕜 E), ⟪b k, F i⟫_𝕜 • b k⟫_𝕜 := (inner_sum _ _ _).symm
      _ = ⟪F j, F i⟫_𝕜 := by rw [hrepr]
  rw [hswap, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_sum RCLike.re (fun j ↦ ⟪G j, G i⟫_𝕜 * ⟪F i, F j⟫_𝕜) Λ

/-- Diagonal and off-diagonal decomposition of `(hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ 2`
(`\eqref{eqn4point8}`). -/
theorem hilbertSchmidtNorm_erasureErrorOp_sq_split [Fintype ι] [DecidableEq ι]
    (F G : ι → E) (Λ : Finset ι) :
    (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ 2 =
      ∑ i ∈ Λ, ‖G i‖ ^ 2 * ‖F i‖ ^ 2 +
        ∑ i ∈ Λ, ∑ j ∈ Λ.erase i, RCLike.re (⟪G j, G i⟫_𝕜 * ⟪F i, F j⟫_𝕜) := by
  rw [hilbertSchmidtNorm_erasureErrorOp_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.add_sum_erase Λ (fun j ↦ RCLike.re (⟪G j, G i⟫_𝕜 * ⟪F i, F j⟫_𝕜)) hi]
  congr 1
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]

end HilbertSchmidt

/-! ### Average Frobenius-Norm Erasure Error and Optimal Dual Sets -/

section AverageFrobeniusError

/-- The collection `erasurePatterns ι k` of all `k`-element erasure subsets of `ι`. -/
def erasurePatterns (ι : Type*) [Fintype ι] (k : ℕ) : Finset (Finset ι) :=
  Finset.univ.powersetCard k

/-- Definitional equation for `erasurePatterns`. -/
theorem erasurePatterns_def (ι : Type*) [Fintype ι] (k : ℕ) :
    erasurePatterns ι k = Finset.univ.powersetCard k := rfl

/-- Membership characterization for `erasurePatterns`. -/
@[simp, grind =]
theorem mem_erasurePatterns_iff {ι : Type*} [Fintype ι] {Λ : Finset ι} {k : ℕ} :
    Λ ∈ erasurePatterns ι k ↔ Λ.card = k := by
  simp [erasurePatterns_def, Finset.mem_powersetCard]

/-- Cardinality of `erasurePatterns ι k`. -/
@[simp]
theorem card_erasurePatterns (ι : Type*) [Fintype ι] (k : ℕ) :
    (erasurePatterns ι k).card = Nat.choose (Fintype.card ι) k := by
  simp [erasurePatterns_def]

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Fintype ι]

/-- `erasurePatterns ι k` is nonempty whenever `k ≤ Fintype.card ι`. -/
theorem erasurePatterns_nonempty {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (erasurePatterns ι k).Nonempty := by
  rw [← Finset.card_pos, card_erasurePatterns]; exact Nat.choose_pos hk

variable (𝕜) in
/-- The `ℓ^p`-average Frobenius-norm erasure error
`((1 / choose N k) * ∑_{|Λ| = k} ‖E_{Λ,F,G}‖_HS^p)^(1/p)`. -/
def avgFrobeniusError (k : ℕ) (p : ℝ) (F G : ι → E) : ℝ :=
  ((1 / (Nat.choose (Fintype.card ι) k : ℝ)) *
    ∑ Λ ∈ erasurePatterns ι k, (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ p) ^ (1 / p)

variable (𝕜) in
/-- Definitional equation for `avgFrobeniusError`. -/
theorem avgFrobeniusError_def (k : ℕ) (p : ℝ) (F G : ι → E) :
    avgFrobeniusError 𝕜 k p F G =
      ((1 / (Nat.choose (Fintype.card ι) k : ℝ)) *
        ∑ Λ ∈ erasurePatterns ι k,
          (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ p) ^ (1 / p) := rfl

private lemma avgFrobeniusError_base_nonneg (k : ℕ) (p : ℝ) (F G : ι → E) :
    0 ≤ (1 / (Nat.choose (Fintype.card ι) k : ℝ)) *
      ∑ Λ ∈ erasurePatterns ι k, (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ p :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hilbertSchmidtNorm_nonneg _) _)

/-- Nonnegativity of `avgFrobeniusError`. -/
theorem avgFrobeniusError_nonneg (k : ℕ) (p : ℝ) (F G : ι → E) :
    0 ≤ avgFrobeniusError 𝕜 k p F G :=
  Real.rpow_nonneg (avgFrobeniusError_base_nonneg k p F G) _

variable (𝕜) in
/-- The infimal `1`-erasure `ℓ^p`-average Frobenius-norm error over all dual frames of `F`. -/
def optAvgFrobeniusErrorOne (p : ℝ) (F : ι → E) : ℝ :=
  sInf { r : ℝ | ∃ G : ι → E, IsDualFrame 𝕜 F G ∧ r = avgFrobeniusError 𝕜 1 p F G }

variable (𝕜) in
/-- Definitional equation for `optAvgFrobeniusErrorOne`. -/
theorem optAvgFrobeniusErrorOne_def (p : ℝ) (F : ι → E) :
    optAvgFrobeniusErrorOne 𝕜 p F =
      sInf { r : ℝ | ∃ G : ι → E, IsDualFrame 𝕜 F G ∧ r = avgFrobeniusError 𝕜 1 p F G } := rfl

variable (𝕜) in
/-- The set of `1`-erasure Frobenius-optimal dual frames of `F`. -/
def frobOptimalDualsOne (p : ℝ) (F : ι → E) : Set (ι → E) :=
  { G : ι → E | IsDualFrame 𝕜 F G ∧ avgFrobeniusError 𝕜 1 p F G = optAvgFrobeniusErrorOne 𝕜 p F }

variable (𝕜) in
/-- Definitional equation for `frobOptimalDualsOne`. -/
theorem frobOptimalDualsOne_def (p : ℝ) (F : ι → E) :
    frobOptimalDualsOne 𝕜 p F =
      { G : ι → E | IsDualFrame 𝕜 F G ∧
        avgFrobeniusError 𝕜 1 p F G = optAvgFrobeniusErrorOne 𝕜 p F } := rfl

/-- Membership characterization for `frobOptimalDualsOne`. -/
@[simp, grind =]
theorem mem_frobOptimalDualsOne_iff {p : ℝ} {F G : ι → E} :
    G ∈ frobOptimalDualsOne 𝕜 p F ↔
      IsDualFrame 𝕜 F G ∧ avgFrobeniusError 𝕜 1 p F G = optAvgFrobeniusErrorOne 𝕜 p F := Iff.rfl

variable (𝕜) in
/-- The nested family of inductive `k`-erasure Frobenius-optimal dual frames of `F`: level `0`
consists of all dual frames of `F`, and level `k + 1` consists of those `G` in level `k` minimizing
`avgFrobeniusError 𝕜 (k + 1) p F` over level `k`. -/
def inductiveFrobOptimalDuals (p : ℝ) (F : ι → E) : ℕ → Set (ι → E)
  | 0 => { G : ι → E | IsDualFrame 𝕜 F G }
  | k + 1 =>
      { G : ι → E | G ∈ inductiveFrobOptimalDuals p F k ∧
        ∀ G' ∈ inductiveFrobOptimalDuals p F k,
          avgFrobeniusError 𝕜 (k + 1) p F G ≤ avgFrobeniusError 𝕜 (k + 1) p F G' }

variable (𝕜) in
/-- The inductive `k`-erasure optimal average Frobenius-norm error minimized over
`(k - 1)`-erasure optimal dual frames of `F`. -/
def optAvgFrobeniusError (k : ℕ) (p : ℝ) (F : ι → E) : ℝ :=
  sInf { r : ℝ | ∃ G ∈ inductiveFrobOptimalDuals 𝕜 p F (k - 1),
    r = avgFrobeniusError 𝕜 k p F G }

variable (𝕜) in
/-- Definitional equation for `optAvgFrobeniusError`. -/
theorem optAvgFrobeniusError_def (k : ℕ) (p : ℝ) (F : ι → E) :
    optAvgFrobeniusError 𝕜 k p F =
      sInf { r : ℝ | ∃ G ∈ inductiveFrobOptimalDuals 𝕜 p F (k - 1),
        r = avgFrobeniusError 𝕜 k p F G } := rfl

/-- At `k = 1`, `optAvgFrobeniusError 𝕜 1 p F` agrees with `optAvgFrobeniusErrorOne 𝕜 p F`. -/
theorem optAvgFrobeniusError_one_eq_optAvgFrobeniusErrorOne (p : ℝ) (F : ι → E) :
    optAvgFrobeniusError 𝕜 1 p F = optAvgFrobeniusErrorOne 𝕜 p F := rfl

/-- Every element of `inductiveFrobOptimalDuals 𝕜 p F k` is a dual frame of `F`. -/
theorem inductiveFrobOptimalDuals_subset_isDualFrame {p : ℝ} {F : ι → E} :
    ∀ k : ℕ, inductiveFrobOptimalDuals 𝕜 p F k ⊆ { G : ι → E | IsDualFrame 𝕜 F G }
  | 0 => Set.Subset.rfl
  | k + 1 => fun _ hG ↦ inductiveFrobOptimalDuals_subset_isDualFrame k hG.1

/-- If `F` admits at least one dual frame (e.g. `IsFrame 𝕜 F`), then
`inductiveFrobOptimalDuals 𝕜 p F 1` coincides with `frobOptimalDualsOne 𝕜 p F`. -/
theorem inductiveFrobOptimalDuals_one_eq_frobOptimalDualsOne {p : ℝ} {F : ι → E}
    (hne : ∃ G : ι → E, IsDualFrame 𝕜 F G) :
    inductiveFrobOptimalDuals 𝕜 p F 1 = frobOptimalDualsOne 𝕜 p F := by
  let S : Set ℝ := { r : ℝ | ∃ G : ι → E, IsDualFrame 𝕜 F G ∧ r = avgFrobeniusError 𝕜 1 p F G }
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨G, _, rfl⟩; exact avgFrobeniusError_nonneg 1 p F G⟩
  obtain ⟨G₀, hG₀⟩ := hne; ext G
  simp only [inductiveFrobOptimalDuals, Set.mem_ofPred_eq, mem_frobOptimalDualsOne_iff,
    optAvgFrobeniusErrorOne_def]
  refine ⟨fun ⟨hG, hmin⟩ ↦ ⟨hG, le_antisymm ?_ ?_⟩, fun ⟨hG, heq⟩ ↦ ⟨hG, fun G' hG' ↦ ?_⟩⟩
  · refine le_csInf ⟨_, G₀, hG₀, rfl⟩ ?_; rintro _ ⟨G', hG', rfl⟩; exact hmin G' hG'
  · exact csInf_le hS_bdd ⟨G, hG, rfl⟩
  · rw [heq]; exact csInf_le hS_bdd ⟨G', hG', rfl⟩

/-- Any `G ∈ inductiveFrobOptimalDuals 𝕜 p F (k + 1)` achieves `optAvgFrobeniusError 𝕜 (k + 1) p F`.
-/
theorem eq_optAvgFrobeniusError_of_mem_inductive {k : ℕ} {p : ℝ} {F G : ι → E}
    (hG : G ∈ inductiveFrobOptimalDuals 𝕜 p F (k + 1)) :
    avgFrobeniusError 𝕜 (k + 1) p F G = optAvgFrobeniusError 𝕜 (k + 1) p F := by
  let S : Set ℝ :=
    { r : ℝ | ∃ G' ∈ inductiveFrobOptimalDuals 𝕜 p F k, r = avgFrobeniusError 𝕜 (k + 1) p F G' }
  have hS_bdd : BddBelow S :=
    ⟨0, by rintro _ ⟨G', _, rfl⟩; exact avgFrobeniusError_nonneg (k + 1) p F G'⟩
  rw [optAvgFrobeniusError_def, Nat.add_sub_cancel]
  refine le_antisymm (le_csInf ⟨_, G, hG.1, rfl⟩ ?_) (csInf_le hS_bdd ⟨G, hG.1, rfl⟩)
  rintro _ ⟨G', hG', rfl⟩; exact hG.2 G' hG'

/-- If `inductiveFrobOptimalDuals 𝕜 p F 1 = {G₀}`, then for every `k ≥ 1`,
`inductiveFrobOptimalDuals 𝕜 p F k = {G₀}` and
`optAvgFrobeniusError 𝕜 k p F = avgFrobeniusError 𝕜 k p F G₀`. -/
theorem inductiveFrobOptimalDuals_singleton_of_unique_one {p : ℝ} {F G₀ : ι → E}
    (h1 : inductiveFrobOptimalDuals 𝕜 p F 1 = {G₀}) {k : ℕ} (hk : 1 ≤ k) :
    inductiveFrobOptimalDuals 𝕜 p F k = {G₀} ∧
      optAvgFrobeniusError 𝕜 k p F = avgFrobeniusError 𝕜 k p F G₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  induction m with
  | zero =>
      have hG₀ : G₀ ∈ inductiveFrobOptimalDuals 𝕜 p F 1 := by simp [h1]
      exact ⟨h1, (eq_optAvgFrobeniusError_of_mem_inductive hG₀).symm⟩
  | succ m ih =>
      obtain ⟨hprev, _⟩ := ih (Nat.succ_pos m)
      have hnext : inductiveFrobOptimalDuals 𝕜 p F (m + 2) = {G₀} := by
        ext G; change (G ∈ inductiveFrobOptimalDuals 𝕜 p F (m + 1) ∧
          ∀ G' ∈ inductiveFrobOptimalDuals 𝕜 p F (m + 1),
            avgFrobeniusError 𝕜 (m + 2) p F G ≤ avgFrobeniusError 𝕜 (m + 2) p F G') ↔ G = G₀
        rw [hprev]; simp only [Set.mem_singleton_iff]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun G' h' ↦ by rw [h, h']⟩⟩
      have hG₀ : G₀ ∈ inductiveFrobOptimalDuals 𝕜 p F (m + 2) := by simp [hnext]
      exact ⟨hnext, (eq_optAvgFrobeniusError_of_mem_inductive hG₀).symm⟩

end AverageFrobeniusError

/-! ### Single-Erasure Closed Form (`\eqref{eqn2point5}`) and Lower Bound (`\eqref{eqn4.6}`) -/

section SingleErasureBounds

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] [Fintype ι]

/-- **Equation (`\eqref{eqn2point5}`)**: closed-form expression for the `1`-erasure average
Frobenius-norm error `avgFrobeniusError 𝕜 1 p F G`. -/
theorem avgFrobeniusError_one_eq (p : ℝ) (F G : ι → E) :
    avgFrobeniusError 𝕜 1 p F G =
      ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (‖F i‖ * ‖G i‖) ^ p) ^ (1 / p) := by
  rw [avgFrobeniusError_def, Nat.choose_one_right]; congr 2
  refine (Finset.sum_nbij (fun i : ι ↦ ({i} : Finset ι)) (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ Finset.singleton_injective h) (fun Λ hΛ ↦ ?_)
    (fun i _ ↦ by
      rw [erasureErrorOp_singleton_eq_rankOne, hilbertSchmidtNorm_rankOne, mul_comm])).symm
  rw [Finset.coe_univ, Set.image_univ]
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (mem_erasurePatterns_iff.mp hΛ); exact ⟨i, rfl⟩

omit [CompleteSpace E] in
private lemma finrank_div_card_le_mean_norm_prod
    {F G : ι → E} (hFG : IsDualFrame 𝕜 F G) :
    (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) ≤
      (∑ i : ι, ‖F i‖ * ‖G i‖) / (Fintype.card ι : ℝ) := by
  have htr_re : (finrank 𝕜 E : ℝ) = ∑ i : ι, RCLike.re ⟪G i, F i⟫_𝕜 := by
    simpa [map_sum] using (congrArg RCLike.re hFG.sum_inner_eq_finrank).symm
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [htr_re]; refine Finset.sum_le_sum fun i _ ↦ ?_
  calc RCLike.re ⟪G i, F i⟫_𝕜 ≤ ‖⟪G i, F i⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ ‖G i‖ * ‖F i‖ := norm_inner_le_norm _ _
    _ = ‖F i‖ * ‖G i‖ := mul_comm _ _

/-- **Inequality (`\eqref{eqn4.6}`)**: for any dual pair `(F, G)` and `1 ≤ p`,
`(finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) ≤ avgFrobeniusError 𝕜 1 p F G`. -/
theorem finrank_div_card_le_avgFrobeniusError_one [Nonempty ι] {p : ℝ} (hp : 1 ≤ p)
    {F G : ι → E} (hFG : IsDualFrame 𝕜 F G) :
    (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) ≤ avgFrobeniusError 𝕜 1 p F G := by
  have hp0 : 0 < p := by linarith
  have hcomb : ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ p ≤
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (‖F i‖ * ‖G i‖) ^ p := by
    rw [one_div, inv_mul_eq_div]
    exact (Real.rpow_le_rpow (by positivity) (finrank_div_card_le_mean_norm_prod hFG) hp0.le).trans
      (rpow_mean_ge (fun i ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hp)
  have houter := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) p) hcomb
    (one_div_nonneg.mpr hp0.le)
  rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one,
    ← avgFrobeniusError_one_eq (𝕜 := 𝕜)] at houter

/-- Equality characterization in (`\eqref{eqn4.6}`) for `1 < p`: if
`avgFrobeniusError 𝕜 1 p F G = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)`, then for every `i`,
`‖F i‖ * ‖G i‖ = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)` and
`⟪G i, F i⟫_𝕜 = ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) : 𝕜)`. -/
theorem eq_finrank_div_card_imp_norm_prod_and_inner [Nonempty ι] {p : ℝ} (hp : 1 < p)
    {F G : ι → E} (hFG : IsDualFrame 𝕜 F G)
    (heq : avgFrobeniusError 𝕜 1 p F G = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) :
    ∀ i : ι,
      ‖F i‖ * ‖G i‖ = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) ∧
        ⟪G i, F i⟫_𝕜 = (((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) : ℝ) : 𝕜) := by
  have hp0 : 0 < p := by linarith
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set L : ℝ := (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)
  have hL_nonneg : 0 ≤ L := by positivity
  have hmean_le := finrank_div_card_le_mean_norm_prod hFG
  have hrpow1 := Real.rpow_le_rpow hL_nonneg hmean_le hp0.le
  have hrpow2 : ((∑ i : ι, ‖F i‖ * ‖G i‖) / (Fintype.card ι : ℝ)) ^ p ≤
      (∑ i : ι, (‖F i‖ * ‖G i‖) ^ p) / (Fintype.card ι : ℝ) :=
    rpow_mean_ge (fun i ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hp.le
  have hrhs_eq : (∑ i : ι, (‖F i‖ * ‖G i‖) ^ p) / (Fintype.card ι : ℝ) = L ^ p := by
    have heq_p := congrArg (fun t : ℝ ↦ t ^ p) heq
    rwa [avgFrobeniusError_one_eq, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne',
      Real.rpow_one, one_div, inv_mul_eq_div] at heq_p
  have hall_prod_eq : ∀ i j : ι, ‖F i‖ * ‖G i‖ = ‖F j‖ * ‖G j‖ :=
    (rpow_mean_eq_iff (fun i ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hp).mp
      (hrhs_eq.trans (le_antisymm hrpow1 (hrpow2.trans hrhs_eq.le)))
  have hmean_eq : (∑ i : ι, ‖F i‖ * ‖G i‖) / (Fintype.card ι : ℝ) = L := by
    by_contra hne; have := Real.rpow_lt_rpow hL_nonneg (lt_of_le_of_ne hmean_le (Ne.symm hne)) hp0
    linarith
  have hprod_eq : ∀ i : ι, ‖F i‖ * ‖G i‖ = L := fun i ↦ by
    have hsum_const : (∑ j : ι, ‖F j‖ * ‖G j‖) = (Fintype.card ι : ℝ) * (‖F i‖ * ‖G i‖) := by
      rw [Finset.sum_congr rfl fun j _ ↦ hall_prod_eq j i, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    rwa [hsum_const, mul_div_cancel_left₀ _ hcard.ne'] at hmean_eq
  have htr_re : (finrank 𝕜 E : ℝ) = ∑ i : ι, RCLike.re ⟪G i, F i⟫_𝕜 := by
    simpa [map_sum] using (congrArg RCLike.re hFG.sum_inner_eq_finrank).symm
  have hinner_norm : ∀ i : ι, ‖⟪G i, F i⟫_𝕜‖ = L := by
    have hdiff_sum : ∑ i : ι, (L - RCLike.re ⟪G i, F i⟫_𝕜) = 0 := by
      rw [Finset.sum_sub_distrib, ← htr_re, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [L]; rw [mul_div_cancel₀ _ hcard.ne', sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
      have h1 : RCLike.re ⟪G i, F i⟫_𝕜 ≤ ‖⟪G i, F i⟫_𝕜‖ := RCLike.re_le_norm _
      have h2 : ‖⟪G i, F i⟫_𝕜‖ ≤ ‖F i‖ * ‖G i‖ := by rw [mul_comm]; exact norm_inner_le_norm _ _
      linarith [hprod_eq i]).mp hdiff_sum
    intro i; have hre_eq : RCLike.re ⟪G i, F i⟫_𝕜 = L :=
      (sub_eq_zero.mp (hzero i (Finset.mem_univ i))).symm
    have h1 : RCLike.re ⟪G i, F i⟫_𝕜 ≤ ‖⟪G i, F i⟫_𝕜‖ := RCLike.re_le_norm _
    have h2 : ‖⟪G i, F i⟫_𝕜‖ ≤ L := by rw [← hprod_eq i, mul_comm]; exact norm_inner_le_norm _ _
    linarith
  have hsum_K : ∑ i : ι, ⟪G i, F i⟫_𝕜 = (Fintype.card ι : 𝕜) * (L : 𝕜) := by
    rw [hFG.sum_inner_eq_finrank]; dsimp [L]
    rw [RCLike.ofReal_div, RCLike.ofReal_natCast, RCLike.ofReal_natCast,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  exact fun i ↦ ⟨hprod_eq i, sum_norm_eq_const_and_sum_eq_imp_const hsum_K hinner_norm i⟩

end SingleErasureBounds

/-! ### Equal-Norm Parseval Optimality (Proposition 3.1) -/

section Proposition31

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)]
  [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] [Fintype ι]

/-- **Proposition 3.1**: For an equal-norm Parseval frame `F` in a nontrivial finite-dimensional
inner product space and any `1 < p`, the optimal `1`-erasure average Frobenius-norm error equals
`(finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)`, `canonicalDual 𝕜 F` is the unique `1`-erasure
Frobenius-optimal dual frame, and `inductiveFrobOptimalDuals 𝕜 p F k = {canonicalDual 𝕜 F}` for
every `k ≥ 1`. -/
theorem isEqualNormParseval_canonicalDual_unique_frobOptimalDualsOne
    {F : ι → E} (hF : IsEqualNormParseval 𝕜 F) {p : ℝ} (hp : 1 < p) (hd : 0 < finrank 𝕜 E) :
    optAvgFrobeniusErrorOne 𝕜 p F = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) ∧
      frobOptimalDualsOne 𝕜 p F = {canonicalDual 𝕜 F} ∧
      ∀ k : ℕ, 1 ≤ k → inductiveFrobOptimalDuals 𝕜 p F k = {canonicalDual 𝕜 F} := by
  have hp0 : 0 < p := by linarith
  have hne : Nonempty ι := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have hsum0 := hF.isParseval.sum_norm_sq_eq_finrank
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum0
    have : finrank 𝕜 E = 0 := Nat.cast_eq_zero.mp hsum0.symm; omega
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcanon_eq : canonicalDual 𝕜 F = F := canonicalDual_eq_self hF.isParseval
  have hcanon_dual : IsDualFrame 𝕜 F (canonicalDual 𝕜 F) := isDualFrame_canonicalDual hF.isFrame
  have herr_canon : avgFrobeniusError 𝕜 1 p F (canonicalDual 𝕜 F) =
      (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) := by
    rw [avgFrobeniusError_one_eq, hcanon_eq]
    simp_rw [← sq, hF.norm_sq_eq_finrank_div_card, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [one_div, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hopt : optAvgFrobeniusErrorOne 𝕜 p F = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) := by
    rw [optAvgFrobeniusErrorOne_def]; refine le_antisymm ?_ ?_
    · rw [← herr_canon]
      exact csInf_le ⟨0, by rintro _ ⟨G, _, rfl⟩; exact avgFrobeniusError_nonneg 1 p F G⟩
        ⟨canonicalDual 𝕜 F, hcanon_dual, rfl⟩
    · refine le_csInf ⟨_, canonicalDual 𝕜 F, hcanon_dual, rfl⟩ ?_
      rintro _ ⟨G, hG, rfl⟩; exact finrank_div_card_le_avgFrobeniusError_one hp.le hG
  have huniq : frobOptimalDualsOne 𝕜 p F = {canonicalDual 𝕜 F} := by
    ext G; simp only [mem_frobOptimalDualsOne_iff, hopt, Set.mem_singleton_iff]
    refine ⟨fun ⟨hG, heqG⟩ ↦ ?_, fun hG ↦ hG ▸ ⟨hcanon_dual, herr_canon⟩⟩
    have hrig := eq_finrank_div_card_imp_norm_prod_and_inner hp hG heqG
    funext i; rw [hcanon_eq]; obtain ⟨hprod, hinner⟩ := hrig i
    have hFi_pos : 0 < ‖F i‖ := norm_pos_iff.mpr (hF.ne_zero_of_finrank_pos hd i)
    have hFi_sq := hF.norm_sq_eq_finrank_div_card i
    have hGi_norm : ‖G i‖ = ‖F i‖ := mul_left_cancel₀ hFi_pos.ne' (by rw [hprod, ← sq, hFi_sq])
    have hsub_sq : ‖G i - F i‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := 𝕜), hGi_norm, hinner, RCLike.ofReal_re, hFi_sq]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq))
  refine ⟨hopt, huniq, fun k hk ↦ ?_⟩
  have h1 : inductiveFrobOptimalDuals 𝕜 p F 1 = {canonicalDual 𝕜 F} := by
    rw [inductiveFrobOptimalDuals_one_eq_frobOptimalDualsOne ⟨canonicalDual 𝕜 F, hcanon_dual⟩,
      huniq]
  exact (inductiveFrobOptimalDuals_singleton_of_unique_one h1 hk).1

end Proposition31

/-! ### Span-Disjointness Optimality Criterion (Theorem 3.2) -/

section Theorem32

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)]
  [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] [Fintype ι] [Nonempty ι]

variable (𝕜) in
/-- Maximum norm product `L = max_i ‖F i‖ * ‖canonicalDual 𝕜 F i‖` over a nonempty finite index
set. -/
def maxCanonNormProd (F : ι → E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖F i‖ * ‖canonicalDual 𝕜 F i‖

variable (𝕜) in
/-- The index subset `η₁ = { i | ‖F i‖ * ‖canonicalDual 𝕜 F i‖ = maxCanonNormProd 𝕜 F }` where
the canonical norm product attains its maximum. -/
def frobMaxSet (F : ι → E) : Set ι :=
  { i : ι | ‖F i‖ * ‖canonicalDual 𝕜 F i‖ = maxCanonNormProd 𝕜 F }

variable (𝕜) in
/-- The complementary index subset `η₂ = { i | i ∉ frobMaxSet 𝕜 F }`. -/
def frobSubMaxSet (F : ι → E) : Set ι :=
  { i : ι | i ∉ frobMaxSet 𝕜 F }

omit [FiniteDimensional 𝕜 E] in
variable (𝕜) in
/-- Definitional equation for `maxCanonNormProd`. -/
theorem maxCanonNormProd_def (F : ι → E) :
    maxCanonNormProd 𝕜 F =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖F i‖ * ‖canonicalDual 𝕜 F i‖ := rfl

omit [FiniteDimensional 𝕜 E] in
variable (𝕜) in
/-- Definitional equation for `frobMaxSet`. -/
theorem frobMaxSet_def (F : ι → E) :
    frobMaxSet 𝕜 F = { i : ι | ‖F i‖ * ‖canonicalDual 𝕜 F i‖ = maxCanonNormProd 𝕜 F } := rfl

omit [FiniteDimensional 𝕜 E] in
variable (𝕜) in
/-- Definitional equation for `frobSubMaxSet`. -/
theorem frobSubMaxSet_def (F : ι → E) :
    frobSubMaxSet 𝕜 F = { i : ι | i ∉ frobMaxSet 𝕜 F } := rfl

omit [FiniteDimensional 𝕜 E] in
/-- Every index `i` satisfies `‖F i‖ * ‖canonicalDual 𝕜 F i‖ ≤ maxCanonNormProd 𝕜 F`. -/
theorem le_maxCanonNormProd (F : ι → E) (i : ι) :
    ‖F i‖ * ‖canonicalDual 𝕜 F i‖ ≤ maxCanonNormProd 𝕜 F :=
  Finset.le_sup' (fun j ↦ ‖F j‖ * ‖canonicalDual 𝕜 F j‖) (Finset.mem_univ i)

omit [FiniteDimensional 𝕜 E] in
/-- `frobMaxSet 𝕜 F` is nonempty whenever `ι` is nonempty. -/
theorem frobMaxSet_nonempty (F : ι → E) : (frobMaxSet 𝕜 F).Nonempty := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ‖F i‖ * ‖canonicalDual 𝕜 F i‖)
  exact ⟨i₀, hi₀.symm⟩

/-- For any frame `F` in a positive-dimensional inner product space, `0 < maxCanonNormProd 𝕜 F`. -/
theorem maxCanonNormProd_pos {F : ι → E} (hF : IsFrame 𝕜 F) (hd : 0 < finrank 𝕜 E) :
    0 < maxCanonNormProd 𝕜 F := by
  have hne_sum : (∑ i : ι, ⟪canonicalDual 𝕜 F i, F i⟫_𝕜) ≠ 0 := by
    rw [(isDualFrame_canonicalDual hF).sum_inner_eq_finrank]; exact Nat.cast_ne_zero.mpr hd.ne'
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_sum
  calc 0 < ‖⟪canonicalDual 𝕜 F i₀, F i₀⟫_𝕜‖ := norm_pos_iff.mpr hi₀
    _ ≤ ‖canonicalDual 𝕜 F i₀‖ * ‖F i₀‖ := norm_inner_le_norm _ _
    _ = ‖F i₀‖ * ‖canonicalDual 𝕜 F i₀‖ := mul_comm _ _
    _ ≤ maxCanonNormProd 𝕜 F := le_maxCanonNormProd F i₀

/-- **Theorem 3.2**: If `F` is a frame in a nontrivial finite-dimensional
inner product space, `2 < p`, the spans of `F '' frobMaxSet 𝕜 F` and `F '' frobSubMaxSet 𝕜 F`
intersect trivially, `‖F i‖ = c > 0` is constant on `frobMaxSet 𝕜 F`, and
`{F i : i ∈ frobSubMaxSet 𝕜 F}` is linearly independent, then `canonicalDual 𝕜 F` is the unique
`1`-erasure Frobenius-optimal dual frame of `F`. -/
theorem canonicalDual_unique_frobOptimalDualsOne_of_disjoint_span
    {F : ι → E} (hF : IsFrame 𝕜 F) (hd : 0 < finrank 𝕜 E) {p : ℝ} (hp : 2 < p)
    (hdisj : (Submodule.span 𝕜 (F '' frobMaxSet 𝕜 F)) ⊓
      (Submodule.span 𝕜 (F '' frobSubMaxSet 𝕜 F)) = ⊥)
    (hconst : ∃ c : ℝ, 0 < c ∧ ∀ i ∈ frobMaxSet 𝕜 F, ‖F i‖ = c)
    (hli : LinearIndependent 𝕜 (fun i : frobSubMaxSet 𝕜 F ↦ F i.1)) :
    canonicalDual 𝕜 F ∈ frobOptimalDualsOne 𝕜 p F ∧
      ∀ G ∈ frobOptimalDualsOne 𝕜 p F, G = canonicalDual 𝕜 F := by
  classical
  have hp0 : 0 < p := by linarith
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set Ftilde : ι → E := canonicalDual 𝕜 F
  set L : ℝ := maxCanonNormProd 𝕜 F
  have hL_pos : 0 < L := maxCanonNormProd_pos hF hd
  obtain ⟨c, hc_pos, hc_eq⟩ := hconst
  let η₁ : Finset ι := Finset.univ.filter (fun i ↦ i ∈ frobMaxSet 𝕜 F)
  let η₂ : Finset ι := Finset.univ.filter (fun i ↦ i ∉ frobMaxSet 𝕜 F)
  have hη₁_ne : η₁.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := frobMaxSet_nonempty (𝕜 := 𝕜) F
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hsum_η₁_E : ∀ g : ι → E, ∑ j : η₁, g j.1 = ∑ i ∈ η₁, g i := fun g ↦
    Finset.sum_nbij (f := fun j : η₁ ↦ g j.1) (g := g) (fun j : η₁ ↦ j.1) (fun j _ ↦ j.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsum_η₁_K : ∀ g : ι → 𝕜, ∑ j : η₁, g j.1 = ∑ i ∈ η₁, g i := fun g ↦
    Finset.sum_nbij (f := fun j : η₁ ↦ g j.1) (g := g) (fun j : η₁ ↦ j.1) (fun j _ ↦ j.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsum_η₁_R : ∀ g : ι → ℝ, ∑ j : η₁, g j.1 = ∑ i ∈ η₁, g i := fun g ↦
    Finset.sum_nbij (f := fun j : η₁ ↦ g j.1) (g := g) (fun j : η₁ ↦ j.1) (fun j _ ↦ j.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hrig : ∀ G : ι → E, IsDualFrame 𝕜 F G →
      avgFrobeniusError 𝕜 1 p F G ≤ avgFrobeniusError 𝕜 1 p F Ftilde → G = Ftilde := by
    intro G hG hle
    obtain ⟨U, hGU, hU⟩ := (isDualFrame_iff_exists_perturbation hF).mp hG
    have hU_swap : ∀ x : E, ∑ i : ι, ⟪U i, x⟫_𝕜 • F i = 0 := fun x ↦ by
      refine ext_inner_left 𝕜 fun y ↦ ?_
      have h1 : ⟪y, ∑ i : ι, ⟪U i, x⟫_𝕜 • F i⟫_𝕜 = ⟪∑ i : ι, ⟪F i, y⟫_𝕜 • U i, x⟫_𝕜 := by
        rw [inner_sum, sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [inner_smul_right, inner_smul_left, inner_conj_symm, mul_comm]
      rw [h1, hU y, inner_zero_left, inner_zero_right]
    have hsplit_F : ∀ x : E,
        (∑ i ∈ η₁, ⟪U i, x⟫_𝕜 • F i) + (∑ i ∈ η₂, ⟪U i, x⟫_𝕜 • F i) = 0 := fun x ↦ by
      rw [Finset.sum_filter_add_sum_filter_not]; exact hU_swap x
    have hη₁_F : ∀ x : E, ∑ i ∈ η₁, ⟪U i, x⟫_𝕜 • F i = 0 := fun x ↦ by
      have hm1 : (∑ i ∈ η₁, ⟪U i, x⟫_𝕜 • F i) ∈ Submodule.span 𝕜 (F '' frobMaxSet 𝕜 F) :=
        Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_image_of_mem F (Finset.mem_filter.mp hi).2))
      have hm2 : (∑ i ∈ η₂, ⟪U i, x⟫_𝕜 • F i) ∈ Submodule.span 𝕜 (F '' frobSubMaxSet 𝕜 F) :=
        Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_image_of_mem F (Finset.mem_filter.mp hi).2))
      have hmem_inf : (∑ i ∈ η₁, ⟪U i, x⟫_𝕜 • F i) ∈
          (Submodule.span 𝕜 (F '' frobMaxSet 𝕜 F)) ⊓
            (Submodule.span 𝕜 (F '' frobSubMaxSet 𝕜 F)) :=
        ⟨hm1, eq_neg_of_add_eq_zero_left (hsplit_F x) ▸ Submodule.neg_mem _ hm2⟩
      rwa [hdisj, Submodule.mem_bot] at hmem_inf
    have hη₂_F : ∀ x : E, ∑ i ∈ η₂, ⟪U i, x⟫_𝕜 • F i = 0 := fun x ↦ by
      have h := hsplit_F x; rwa [hη₁_F x, zero_add] at h
    have hU_η₂ : ∀ i ∈ η₂, U i = 0 := by
      have hsub_sum : ∀ x : E, ∑ j : frobSubMaxSet 𝕜 F, ⟪U j.1, x⟫_𝕜 • F j.1 = 0 := fun x ↦ by
        rw [Finset.sum_nbij (f := fun j : frobSubMaxSet 𝕜 F ↦ ⟪U j.1, x⟫_𝕜 • F j.1)
          (g := fun i : ι ↦ ⟪U i, x⟫_𝕜 • F i) (fun j : frobSubMaxSet 𝕜 F ↦ j.1)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, j.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)]
        convert hη₂_F x using 2; ext i
        exact ⟨fun hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩,
          fun hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩⟩
      intro i hi; exact inner_self_eq_zero.mp (Fintype.linearIndependent_iff.mp hli
        (fun j ↦ ⟪U j.1, U i⟫_𝕜) (hsub_sum (U i)) ⟨i, (Finset.mem_filter.mp hi).2⟩)
    have hη₁_U : ∀ y : E, ∑ i ∈ η₁, ⟪F i, y⟫_𝕜 • U i = 0 := fun y ↦ by
      refine ext_inner_right 𝕜 fun x ↦ ?_
      have h1 : ⟪∑ i ∈ η₁, ⟪F i, y⟫_𝕜 • U i, x⟫_𝕜 = ⟪y, ∑ i ∈ η₁, ⟪U i, x⟫_𝕜 • F i⟫_𝕜 := by
        rw [sum_inner, inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
      rw [h1, hη₁_F x, inner_zero_right, inner_zero_left]
    have htr_η₁ : ∑ i ∈ η₁, ⟪Ftilde i, U i⟫_𝕜 = 0 := by
      let Sinv : E →L[𝕜] E := (frameOp 𝕜 F).invSqrt ∘L (frameOp 𝕜 F).invSqrt
      have hSinv_adj : Sinv.adjoint = Sinv := by
        simp [Sinv, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_invSqrt]
      have horth_sub : ∀ x : E, ∑ j : η₁, ⟪Ftilde j.1, x⟫_𝕜 • U j.1 = 0 := fun x ↦ by
        have hrew : ∑ j : η₁, ⟪Ftilde j.1, x⟫_𝕜 • U j.1 = ∑ j : η₁, ⟪F j.1, Sinv x⟫_𝕜 • U j.1 :=
          Finset.sum_congr rfl fun j _ ↦ by
            congr 1; calc ⟪Ftilde j.1, x⟫_𝕜 = ⟪Sinv (F j.1), x⟫_𝕜 := rfl
              _ = ⟪F j.1, Sinv.adjoint x⟫_𝕜 :=
                    (ContinuousLinearMap.adjoint_inner_right Sinv (F j.1) x).symm
              _ = ⟪F j.1, Sinv x⟫_𝕜 := by rw [hSinv_adj]
        rw [hrew, hsum_η₁_E (fun i ↦ ⟪F i, Sinv x⟫_𝕜 • U i), hη₁_U (Sinv x)]
      rw [← hsum_η₁_K (fun i ↦ ⟪Ftilde i, U i⟫_𝕜), (sum_inner_perturbation_eq_zero horth_sub).2]
    have hsum_le : ∑ i : ι, (‖F i‖ * ‖G i‖) ^ p ≤ ∑ i : ι, (‖F i‖ * ‖Ftilde i‖) ^ p := by
      have hle_p := Real.rpow_le_rpow (avgFrobeniusError_nonneg 1 p F G) hle hp0.le
      rw [avgFrobeniusError_one_eq, avgFrobeniusError_one_eq,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hle_p
      exact (mul_le_mul_iff_of_pos_left (one_div_pos.mpr hcard)).mp hle_p
    have hη₁_le : ∑ i ∈ η₁, (‖F i‖ * ‖G i‖) ^ p ≤ (η₁.card : ℝ) * L ^ p := by
      have hsplitG := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i ↦ i ∈ frobMaxSet 𝕜 F) (fun i ↦ (‖F i‖ * ‖G i‖) ^ p)).symm
      have hsplitF := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i ↦ i ∈ frobMaxSet 𝕜 F) (fun i ↦ (‖F i‖ * ‖Ftilde i‖) ^ p)).symm
      have hη₂_eq : ∑ i ∈ η₂, (‖F i‖ * ‖G i‖) ^ p = ∑ i ∈ η₂, (‖F i‖ * ‖Ftilde i‖) ^ p :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hGU i, hU_η₂ i hi, add_zero]
      have hη₁_rhs : ∑ i ∈ η₁, (‖F i‖ * ‖Ftilde i‖) ^ p = (η₁.card : ℝ) * L ^ p := by
        rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
          Finset.sum_const, nsmul_eq_mul]
      dsimp [η₁, η₂] at hη₂_eq hη₁_rhs; linarith
    have : Nonempty η₁ := hη₁_ne.coe_sort
    let L' : η₁ → ℝ := fun j ↦ Real.sqrt (L ^ 2 + c ^ 2 * ‖U j.1‖ ^ 2)
    let α : η₁ → ℝ := fun j ↦ 2 * c ^ 2 * RCLike.re ⟪Ftilde j.1, U j.1⟫_𝕜
    have hL'_ge : ∀ j : η₁, L ≤ L' j := fun j ↦ by
      calc L = Real.sqrt (L ^ 2) := (Real.sqrt_sq hL_pos.le).symm
        _ ≤ Real.sqrt (L ^ 2 + c ^ 2 * ‖U j.1‖ ^ 2) :=
              Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have hsq_id : ∀ j : η₁, (L' j) ^ 2 + α j = (‖F j.1‖ * ‖G j.1‖) ^ 2 := fun j ↦ by
      have hmem : j.1 ∈ frobMaxSet 𝕜 F := (Finset.mem_filter.mp j.2).2
      dsimp [L', α]; rw [Real.sq_sqrt (by positivity), hGU j.1, mul_pow, norm_add_sq (𝕜 := 𝕜)]
      calc L ^ 2 + c ^ 2 * ‖U j.1‖ ^ 2 + 2 * c ^ 2 * RCLike.re ⟪Ftilde j.1, U j.1⟫_𝕜
          = (‖F j.1‖ * ‖Ftilde j.1‖) ^ 2 + ‖F j.1‖ ^ 2 * ‖U j.1‖ ^ 2 +
              2 * ‖F j.1‖ ^ 2 * RCLike.re ⟪Ftilde j.1, U j.1⟫_𝕜 := by
            rw [(hmem : ‖F j.1‖ * ‖Ftilde j.1‖ = L), hc_eq j.1 hmem]
        _ = ‖F j.1‖ ^ 2 * (‖Ftilde j.1‖ ^ 2 +
              2 * RCLike.re ⟪Ftilde j.1, U j.1⟫_𝕜 + ‖U j.1‖ ^ 2) := by ring
    have hsum_α : ∑ j : η₁, α j = 0 := by
      have h1 := hsum_η₁_R (fun i ↦ 2 * c ^ 2 * RCLike.re ⟪Ftilde i, U i⟫_𝕜)
      change ∑ j : η₁, α j = _ at h1
      rw [h1, ← Finset.mul_sum, ← map_sum, htr_η₁, map_zero, mul_zero]
    have hrig_η₁ := sum_sq_add_rpow_half_rigidity hL_pos hp hL'_ge
      (fun j ↦ by rw [hsq_id j]; exact sq_nonneg _) hsum_α (by
        have hbij : ∑ j : η₁, ((L' j) ^ 2 + α j) ^ (p / 2) = ∑ i ∈ η₁, (‖F i‖ * ‖G i‖) ^ p := by
          rw [← hsum_η₁_R (fun i ↦ (‖F i‖ * ‖G i‖) ^ p)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hsq_id j, ← Real.rpow_natCast (‖F j.1‖ * ‖G j.1‖) 2,
            ← Real.rpow_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          congr 1; push_cast; ring
        rw [hbij]; simpa [Fintype.card_coe] using hη₁_le)
    funext i; by_cases hi : i ∈ frobMaxSet 𝕜 F
    · have hLeq := (hrig_η₁ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).2
      have hsq_eq : L ^ 2 + c ^ 2 * ‖U i‖ ^ 2 = L ^ 2 := by
        have h := congrArg (fun t : ℝ ↦ t ^ 2) hLeq
        dsimp [L'] at h; rwa [Real.sq_sqrt (by positivity)] at h
      have hu0 : ‖U i‖ ^ 2 = 0 :=
        (mul_eq_zero.mp (by linarith : c ^ 2 * ‖U i‖ ^ 2 = 0)).resolve_left
          (pow_ne_zero 2 hc_pos.ne')
      rw [hGU i, norm_eq_zero.mp (sq_eq_zero_iff.mp hu0), add_zero]
    · rw [hGU i, hU_η₂ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩), add_zero]
  have hcanon_dual : IsDualFrame 𝕜 F Ftilde := isDualFrame_canonicalDual hF
  have hcanon_le : ∀ G : ι → E, IsDualFrame 𝕜 F G →
      avgFrobeniusError 𝕜 1 p F Ftilde ≤ avgFrobeniusError 𝕜 1 p F G := fun G hG ↦ by
    by_contra hlt; push Not at hlt
    have heqG := hrig G hG hlt.le; rw [heqG] at hlt; exact lt_irrefl _ hlt
  have hopt_eq : optAvgFrobeniusErrorOne 𝕜 p F = avgFrobeniusError 𝕜 1 p F Ftilde := by
    rw [optAvgFrobeniusErrorOne_def]; refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, by rintro _ ⟨G, _, rfl⟩; exact avgFrobeniusError_nonneg 1 p F G⟩
        ⟨Ftilde, hcanon_dual, rfl⟩
    · refine le_csInf ⟨_, Ftilde, hcanon_dual, rfl⟩ ?_
      rintro _ ⟨G, hG, rfl⟩; exact hcanon_le G hG
  refine ⟨⟨hcanon_dual, hopt_eq.symm⟩, fun G hG ↦ ?_⟩
  rw [mem_frobOptimalDualsOne_iff, hopt_eq] at hG; exact hrig G hG.1 hG.2.le

end Theorem32

/-! ### Equiangular Tight Frames (Theorem 3.4, Corollary 3.5, and Witnesses) -/

section Theorem34AndCorollary35

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)]
  [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] [Fintype ι]

private lemma sum_norm_sq_of_isTight {A : ℝ} {F : ι → E} (hF : IsTight 𝕜 A F) :
    ∑ i : ι, ‖F i‖ ^ 2 = A * (finrank 𝕜 E : ℝ) := by
  have htr := (isDualFrame_canonicalDual hF.isFrame).sum_inner_eq_finrank
  have hre : ∑ i : ι, RCLike.re ⟪canonicalDual 𝕜 F i, F i⟫_𝕜 = (finrank 𝕜 E : ℝ) := by
    simpa [map_sum] using congrArg RCLike.re htr
  have hterm : ∀ i : ι, RCLike.re ⟪canonicalDual 𝕜 F i, F i⟫_𝕜 = A⁻¹ * ‖F i‖ ^ 2 := fun i ↦ by
    rw [canonicalDual_eq_inv_smul hF i, inner_smul_left, RCLike.conj_ofReal,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  simp_rw [hterm, ← Finset.mul_sum] at hre
  calc ∑ i : ι, ‖F i‖ ^ 2 = A * (A⁻¹ * ∑ i : ι, ‖F i‖ ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hF.pos.ne', one_mul]
    _ = A * (finrank 𝕜 E : ℝ) := by rw [hre]

private lemma norm_sq_of_isTight_isEqualNorm [Nonempty ι] {A : ℝ} {F : ι → E}
    (hF : IsTight 𝕜 A F) (heq : IsEqualNorm F) (i : ι) :
    ‖F i‖ ^ 2 = A * (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (Fintype.card ι : ℝ) * ‖F i‖ ^ 2 = A * (finrank 𝕜 E : ℝ) := by
    calc (Fintype.card ι : ℝ) * ‖F i‖ ^ 2 = ∑ _ : ι, ‖F i‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ j : ι, ‖F j‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by rw [heq.norm_eq j i]
      _ = A * (finrank 𝕜 E : ℝ) := sum_norm_sq_of_isTight hF
  exact eq_div_of_mul_eq hcard.ne' (by rw [mul_comm, hsum])

/-- Off-diagonal Gram energy identity for an equal-norm `A`-tight frame `F`:
`∑ i, ∑ j ∈ Finset.univ.erase i, ‖⟪F j, F i⟫_𝕜‖ ^ 2 =`
`A ^ 2 * ((finrank 𝕜 E : ℝ) - (finrank 𝕜 E : ℝ) ^ 2 / (Fintype.card ι : ℝ))`. -/
theorem sum_offDiag_norm_inner_sq_of_isTight_isEqualNorm [Nonempty ι] [DecidableEq ι]
    {A : ℝ} {F : ι → E} (hF : IsTight 𝕜 A F) (heq : IsEqualNorm F) :
    ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖⟪F j, F i⟫_𝕜‖ ^ 2 =
      A ^ 2 * ((finrank 𝕜 E : ℝ) - (finrank 𝕜 E : ℝ) ^ 2 / (Fintype.card ι : ℝ)) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htot : ∑ i : ι, ∑ j : ι, ‖⟪F j, F i⟫_𝕜‖ ^ 2 = A ^ 2 * (finrank 𝕜 E : ℝ) := by
    simp_rw [hF.sum_norm_inner_sq, ← Finset.mul_sum, sum_norm_sq_of_isTight hF]; ring
  have hdiag : ∑ i : ι, ‖⟪F i, F i⟫_𝕜‖ ^ 2 =
      A ^ 2 * ((finrank 𝕜 E : ℝ) ^ 2 / (Fintype.card ι : ℝ)) := by
    have hterm : ∀ i : ι, ‖⟪F i, F i⟫_𝕜‖ ^ 2 =
        (A * (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ 2 := fun i ↦ by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
        abs_of_nonneg (sq_nonneg _), norm_sq_of_isTight_isEqualNorm hF heq i]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard.ne']
  have hsplit : ∑ i : ι, ∑ j : ι, ‖⟪F j, F i⟫_𝕜‖ ^ 2 =
      (∑ i : ι, ‖⟪F i, F i⟫_𝕜‖ ^ 2) + ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖⟪F j, F i⟫_𝕜‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦
      (Finset.add_sum_erase Finset.univ (fun j ↦ ‖⟪F j, F i⟫_𝕜‖ ^ 2) (Finset.mem_univ i)).symm
  linarith

omit [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
private lemma card_sub_one_pos_of_two_le (hcard : 2 ≤ Fintype.card ι) :
    (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  linarith

private lemma offDiag_norm_inner_sq_of_equiangular_tight [Nonempty ι]
    {A c_off : ℝ} {F : ι → E} (hF : IsTight 𝕜 A F) (heq : IsEqualNorm F)
    (hcard : 2 ≤ Fintype.card ι) (hoff : ∀ i j : ι, i ≠ j → ‖⟪F j, F i⟫_𝕜‖ = c_off) :
    c_off ^ 2 =
      A ^ 2 * ((finrank 𝕜 E : ℝ) * (Fintype.card ι : ℝ) - (finrank 𝕜 E : ℝ) ^ 2) /
        ((Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) - 1)) := by
  classical
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hN1_pos := card_sub_one_pos_of_two_le (ι := ι) hcard
  have hoff_sum := sum_offDiag_norm_inner_sq_of_isTight_isEqualNorm hF heq
  have hconst_sum : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖⟪F j, F i⟫_𝕜‖ ^ 2 =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * c_off ^ 2 := by
    have hinner : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, ‖⟪F j, F i⟫_𝕜‖ ^ 2 =
        ((Fintype.card ι : ℝ) - 1) * c_off ^ 2 := fun i ↦ by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hoff i j (Finset.ne_of_mem_erase hj).symm],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  rw [hconst_sum] at hoff_sum
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hN_pos.ne') hN1_pos.ne')]
  have h1 : c_off ^ 2 * ((Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) - 1)) =
      (Fintype.card ι : ℝ) *
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * c_off ^ 2) := by ring
  rw [h1, hoff_sum]; field_simp [hN_pos.ne']

/-- **Theorem 3.4 (`\label{thm3point4}`, closed-form error of canonical dual)**: For an
equal-norm `A`-tight frame `F` with constant off-diagonal inner-product modulus, `1 ≤ m ≤ card ι`,
and `0 < p`, the `m`-erasure average Frobenius-norm error of `canonicalDual 𝕜 F` equals
`Real.sqrt (m * (finrank 𝕜 E / card ι) ^ 2 + (m * (m - 1) * (finrank 𝕜 E * card ι -
finrank 𝕜 E ^ 2)) / (card ι ^ 2 * (card ι - 1)))`. -/
theorem avgFrobeniusError_canonicalDual_of_equiangular_tight
    {A : ℝ} {F : ι → E} (hF : IsTight 𝕜 A F) (heq : IsEqualNorm F)
    (hcard : 2 ≤ Fintype.card ι) (hoff : ∃ c_off : ℝ, ∀ i j : ι, i ≠ j → ‖⟪F j, F i⟫_𝕜‖ = c_off)
    {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card ι) {p : ℝ} (hp : 0 < p) :
    avgFrobeniusError 𝕜 m p F (canonicalDual 𝕜 F) =
      Real.sqrt ((m : ℝ) * ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ 2 +
        ((m : ℝ) * ((m : ℝ) - 1) *
          ((finrank 𝕜 E : ℝ) * (Fintype.card ι : ℝ) - (finrank 𝕜 E : ℝ) ^ 2)) /
          ((Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) - 1))) := by
  classical
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c_off, hc_off⟩ := hoff
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hN1_pos := card_sub_one_pos_of_two_le (ι := ι) hcard
  set C : ℝ := (m : ℝ) * ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ 2 +
    ((m : ℝ) * ((m : ℝ) - 1) *
      ((finrank 𝕜 E : ℝ) * (Fintype.card ι : ℝ) - (finrank 𝕜 E : ℝ) ^ 2)) /
      ((Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) - 1))
  have hpattern_sq : ∀ Λ ∈ erasurePatterns ι m,
      (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F (canonicalDual 𝕜 F) Λ)) ^ 2 = C := by
    intro Λ hΛ; have hΛ_card : Λ.card = m := mem_erasurePatterns_iff.mp hΛ
    rw [hilbertSchmidtNorm_erasureErrorOp_sq_split]
    have hdiag_Λ : ∑ i ∈ Λ, ‖canonicalDual 𝕜 F i‖ ^ 2 * ‖F i‖ ^ 2 =
        (m : ℝ) * ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ 2 := by
      have hterm : ∀ i ∈ Λ, ‖canonicalDual 𝕜 F i‖ ^ 2 * ‖F i‖ ^ 2 =
          ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ 2 := fun i _ ↦ by
        rw [canonicalDual_eq_inv_smul hF i, norm_smul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hF.pos), mul_pow, mul_assoc, ← sq (‖F i‖ ^ 2),
          norm_sq_of_isTight_isEqualNorm hF heq i]; field_simp [hF.pos.ne', hN_pos.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hΛ_card, nsmul_eq_mul]
    have hoff_Λ : ∑ i ∈ Λ, ∑ j ∈ Λ.erase i,
        RCLike.re (⟪canonicalDual 𝕜 F j, canonicalDual 𝕜 F i⟫_𝕜 * ⟪F i, F j⟫_𝕜) =
        ((m : ℝ) * ((m : ℝ) - 1) *
          ((finrank 𝕜 E : ℝ) * (Fintype.card ι : ℝ) - (finrank 𝕜 E : ℝ) ^ 2)) /
          ((Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) - 1)) := by
      have hterm : ∀ i ∈ Λ, ∀ j ∈ Λ.erase i,
          RCLike.re (⟪canonicalDual 𝕜 F j, canonicalDual 𝕜 F i⟫_𝕜 * ⟪F i, F j⟫_𝕜) =
            (A⁻¹) ^ 2 * c_off ^ 2 := fun i _ j hj ↦ by
        rw [canonicalDual_eq_inv_smul hF j, canonicalDual_eq_inv_smul hF i,
          inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
        have hconj : ⟪F j, F i⟫_𝕜 * ⟪F i, F j⟫_𝕜 = ((‖⟪F j, F i⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
          rw [← inner_conj_symm (F i) (F j), mul_comm, RCLike.conj_mul]; push_cast; rfl
        have hre : RCLike.re ((((A⁻¹ : ℝ) : 𝕜) * (((A⁻¹ : ℝ) : 𝕜) * ⟪F j, F i⟫_𝕜)) *
            ⟪F i, F j⟫_𝕜) = RCLike.re ((((A⁻¹ : ℝ) : 𝕜) * ((A⁻¹ : ℝ) : 𝕜)) *
            (⟪F j, F i⟫_𝕜 * ⟪F i, F j⟫_𝕜)) := by ring_nf
        rw [hre, hconj, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← sq, RCLike.ofReal_re,
          hc_off i j (Finset.ne_of_mem_erase hj).symm]
      have hinner : ∀ i ∈ Λ, ∑ j ∈ Λ.erase i,
          RCLike.re (⟪canonicalDual 𝕜 F j, canonicalDual 𝕜 F i⟫_𝕜 * ⟪F i, F j⟫_𝕜) =
            ((m : ℝ) - 1) * ((A⁻¹) ^ 2 * c_off ^ 2) := fun i hi ↦ by
        rw [Finset.sum_congr rfl (hterm i hi), Finset.sum_const, Finset.card_erase_of_mem hi,
          hΛ_card, nsmul_eq_mul, Nat.cast_sub hm1, Nat.cast_one]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, hΛ_card, nsmul_eq_mul,
        offDiag_norm_inner_sq_of_equiangular_tight hF heq hcard hc_off]
      have hden : (Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) - 1) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hN_pos.ne') hN1_pos.ne'
      field_simp [hF.pos.ne', hden]
    rw [hdiag_Λ, hoff_Λ]
  have hC_nonneg : 0 ≤ C := by
    obtain ⟨Λ₀, hΛ₀⟩ := erasurePatterns_nonempty hmN; rw [← hpattern_sq Λ₀ hΛ₀]; exact sq_nonneg _
  have hpattern_norm : ∀ Λ ∈ erasurePatterns ι m,
      hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F (canonicalDual 𝕜 F) Λ) = Real.sqrt C :=
    fun Λ hΛ ↦ (pow_left_inj₀ (hilbertSchmidtNorm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).mp
      (by rw [hpattern_sq Λ hΛ, Real.sq_sqrt hC_nonneg])
  have hchoose_pos : (0 : ℝ) < (Nat.choose (Fintype.card ι) m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hmN)
  rw [avgFrobeniusError_def, Finset.sum_congr rfl fun Λ hΛ ↦ by rw [hpattern_norm Λ hΛ],
    Finset.sum_const, card_erasurePatterns, nsmul_eq_mul, one_div, ← mul_assoc,
    inv_mul_cancel₀ hchoose_pos.ne', one_mul, ← Real.rpow_mul (Real.sqrt_nonneg C),
    mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma tight_equalNorm_frobOptimalDualsOne_eq_singleton
    {A : ℝ} {F : ι → E} (hF : IsTight 𝕜 A F) (heq : IsEqualNorm F) (hd : 0 < finrank 𝕜 E)
    {p : ℝ} (hp : 1 < p) :
    frobOptimalDualsOne 𝕜 p F = {canonicalDual 𝕜 F} := by
  have hp0 : 0 < p := by linarith
  have hne : Nonempty ι := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have hsum0 := sum_norm_sq_of_isTight hF
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_eq_mul, Nat.cast_eq_zero] at hsum0
    rcases hsum0 with hA0 | hfin0
    · linarith [hF.pos]
    · omega
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcanon_dual : IsDualFrame 𝕜 F (canonicalDual 𝕜 F) := isDualFrame_canonicalDual hF.isFrame
  have herr1 : avgFrobeniusError 𝕜 1 p F (canonicalDual 𝕜 F) =
      (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) := by
    rw [avgFrobeniusError_one_eq]
    have hterm : ∀ i : ι, (‖F i‖ * ‖canonicalDual 𝕜 F i‖) ^ p =
        ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ p := fun i ↦ by
      rw [canonicalDual_eq_inv_smul hF i, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr hF.pos), ← mul_assoc, mul_comm ‖F i‖, mul_assoc, ← sq,
        norm_sq_of_isTight_isEqualNorm hF heq i]; congr 1; field_simp [hF.pos.ne', hN_pos.ne']
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [one_div, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hopt1 : optAvgFrobeniusErrorOne 𝕜 p F = (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) := by
    rw [optAvgFrobeniusErrorOne_def]; refine le_antisymm ?_ ?_
    · rw [← herr1]
      exact csInf_le ⟨0, by rintro _ ⟨G, _, rfl⟩; exact avgFrobeniusError_nonneg 1 p F G⟩
        ⟨canonicalDual 𝕜 F, hcanon_dual, rfl⟩
    · refine le_csInf ⟨_, canonicalDual 𝕜 F, hcanon_dual, rfl⟩ ?_
      rintro _ ⟨G, hG, rfl⟩; exact finrank_div_card_le_avgFrobeniusError_one hp.le hG
  ext G; simp only [frobOptimalDualsOne_def, hopt1, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨hG, heqG⟩ ↦ ?_, fun hG ↦ hG ▸ ⟨hcanon_dual, herr1⟩⟩
  have hrig := eq_finrank_div_card_imp_norm_prod_and_inner hp hG heqG
  funext i; obtain ⟨hprod, hinner⟩ := hrig i
  have hFi_sq := norm_sq_of_isTight_isEqualNorm hF heq i
  have hFi_pos : 0 < ‖F i‖ := by
    by_contra hle; push Not at hle
    have hpos : 0 < ‖F i‖ ^ 2 := by
      rw [hFi_sq]; exact div_pos (mul_pos hF.pos (Nat.cast_pos.mpr hd)) hN_pos
    rw [le_antisymm hle (norm_nonneg _), sq, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hGi_norm : ‖G i‖ = ‖canonicalDual 𝕜 F i‖ := by
    refine mul_left_cancel₀ hFi_pos.ne' ?_
    rw [hprod, canonicalDual_eq_inv_smul hF i, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.mpr hF.pos), show ‖F i‖ * (A⁻¹ * ‖F i‖) = A⁻¹ * ‖F i‖ ^ 2 by ring,
      hFi_sq]; field_simp [hF.pos.ne', hN_pos.ne']
  have hre_inner : RCLike.re ⟪G i, canonicalDual 𝕜 F i⟫_𝕜 = ‖canonicalDual 𝕜 F i‖ ^ 2 := by
    rw [canonicalDual_eq_inv_smul hF i, inner_smul_right, RCLike.re_ofReal_mul, hinner,
      RCLike.ofReal_re, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hF.pos),
      mul_pow, hFi_sq]; field_simp [hF.pos.ne', hN_pos.ne']
  have hsub_sq : ‖G i - canonicalDual 𝕜 F i‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := 𝕜), hGi_norm, hre_inner]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq))

/-- **Theorem 3.4 (`\label{thm3point4}`, inductive `1 < p` optimality)**: For an equal-norm
`A`-tight frame `F` with constant off-diagonal inner-product modulus in a nontrivial
finite-dimensional space and `1 < p`, `canonicalDual 𝕜 F` is the unique inductive `m`-erasure
Frobenius-optimal dual frame for every `1 ≤ m ≤ Fintype.card ι`, achieving
`optAvgFrobeniusError`. -/
theorem equiangular_tight_canonicalDual_unique_inductiveFrobOptimalDuals
    {A : ℝ} {F : ι → E} (hF : IsTight 𝕜 A F) (heq : IsEqualNorm F) (hd : 0 < finrank 𝕜 E)
    (hcard : 2 ≤ Fintype.card ι) (hoff : ∃ c_off : ℝ, ∀ i j : ι, i ≠ j → ‖⟪F j, F i⟫_𝕜‖ = c_off)
    {p : ℝ} (hp : 1 < p) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card ι) :
    inductiveFrobOptimalDuals 𝕜 p F m = {canonicalDual 𝕜 F} ∧
      optAvgFrobeniusError 𝕜 m p F =
        Real.sqrt ((m : ℝ) * ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ 2 +
          ((m : ℝ) * ((m : ℝ) - 1) *
            ((finrank 𝕜 E : ℝ) * (Fintype.card ι : ℝ) - (finrank 𝕜 E : ℝ) ^ 2)) /
            ((Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) - 1))) := by
  have hind1 : inductiveFrobOptimalDuals 𝕜 p F 1 = {canonicalDual 𝕜 F} := by
    rw [inductiveFrobOptimalDuals_one_eq_frobOptimalDualsOne
      ⟨canonicalDual 𝕜 F, isDualFrame_canonicalDual hF.isFrame⟩,
      tight_equalNorm_frobOptimalDualsOne_eq_singleton hF heq hd hp]
  obtain ⟨hind_m, hopt_m⟩ := inductiveFrobOptimalDuals_singleton_of_unique_one hind1 hm1
  rw [avgFrobeniusError_canonicalDual_of_equiangular_tight hF heq hcard hoff hm1 hmN (by linarith)]
    at hopt_m
  exact ⟨hind_m, hopt_m⟩

private lemma succ_mul_choose_eq' (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero => cases k <;> simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
      cases k with
      | zero => simp
      | succ k =>
          have h1 := ih k; have h2 := ih (k + 1)
          simp only [Nat.choose_succ_succ] at h1 h2 ⊢; linarith

private lemma card_patterns_mem_single [DecidableEq ι] (i : ι) {m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card ι) :
    ((erasurePatterns ι m).filter (fun Λ ↦ i ∈ Λ)).card * Fintype.card ι =
      m * Nat.choose (Fintype.card ι) m := by
  have hbij : ((erasurePatterns ι m).filter (fun Λ ↦ i ∈ Λ)).card =
      ((Finset.univ.erase i).powersetCard (m - 1)).card := by
    refine Finset.card_bij (fun Λ _ ↦ Λ.erase i) ?_ ?_ ?_
    · intro Λ hΛ; obtain ⟨hΛm, hiΛ⟩ := Finset.mem_filter.mp hΛ
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i (Finset.subset_univ Λ),
        by rw [Finset.card_erase_of_mem hiΛ, mem_erasurePatterns_iff.mp hΛm]⟩
    · intro Λ₁ hΛ₁ Λ₂ hΛ₂ herase
      rw [← Finset.insert_erase (Finset.mem_filter.mp hΛ₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hΛ₂).2, herase]
    · intro S hS; rw [Finset.mem_powersetCard] at hS
      have hni : i ∉ S := fun hiS ↦ (Finset.notMem_erase i Finset.univ) (hS.1 hiS)
      refine ⟨insert i S, Finset.mem_filter.mpr ⟨mem_erasurePatterns_iff.mpr ?_,
        Finset.mem_insert_self i S⟩, Finset.erase_insert hni⟩
      rw [Finset.card_insert_of_notMem hni, hS.2]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ]
  have hc := succ_mul_choose_eq' (Fintype.card ι - 1) (m - 1)
  rw [show (Fintype.card ι - 1) + 1 = Fintype.card ι by omega,
    show (m - 1) + 1 = m by omega] at hc; linarith

private lemma card_patterns_mem_pair [DecidableEq ι] {i j : ι} (hij : i ≠ j) {m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card ι) :
    ((erasurePatterns ι m).filter (fun Λ ↦ i ∈ Λ ∧ j ∈ Λ)).card *
        (Fintype.card ι * (Fintype.card ι - 1)) =
      m * (m - 1) * Nat.choose (Fintype.card ι) m := by
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have hemp : (erasurePatterns ι 1).filter (fun Λ ↦ i ∈ Λ ∧ j ∈ Λ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; rintro Λ hΛ ⟨hiΛ, hjΛ⟩
      have h2 := Finset.card_le_card
        (Finset.insert_subset hiΛ (Finset.singleton_subset_iff.mpr hjΛ))
      rw [Finset.card_pair hij, mem_erasurePatterns_iff.mp hΛ] at h2; omega
    simp [hemp]
  · have hbij : ((erasurePatterns ι m).filter (fun Λ ↦ i ∈ Λ ∧ j ∈ Λ)).card =
        (((Finset.univ.erase i).erase j).powersetCard (m - 2)).card := by
      refine Finset.card_bij (fun Λ _ ↦ (Λ.erase i).erase j) ?_ ?_ ?_
      · intro Λ hΛ; obtain ⟨hΛm, hiΛ, hjΛ⟩ := Finset.mem_filter.mp hΛ
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset_erase j (Finset.erase_subset_erase i (Finset.subset_univ Λ)),
            by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hjΛ⟩),
              Finset.card_erase_of_mem hiΛ, mem_erasurePatterns_iff.mp hΛm]; omega⟩
      · intro Λ₁ hΛ₁ Λ₂ hΛ₂ herase
        obtain ⟨_, hi₁, hj₁⟩ := Finset.mem_filter.mp hΛ₁
        obtain ⟨_, hi₂, hj₂⟩ := Finset.mem_filter.mp hΛ₂
        rw [← Finset.insert_erase hi₁, ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hij.symm, hj₁⟩),
          ← Finset.insert_erase hi₂, ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hij.symm, hj₂⟩),
          herase]
      · intro S hS; rw [Finset.mem_powersetCard] at hS
        have hnj : j ∉ S := fun hjS ↦ (Finset.notMem_erase j (Finset.univ.erase i)) (hS.1 hjS)
        have hni : i ∉ insert j S := by
          rw [Finset.mem_insert]; rintro (rfl | hiS)
          · exact hij rfl
          · exact (Finset.notMem_erase i Finset.univ)
              ((Finset.erase_subset j (Finset.univ.erase i)) (hS.1 hiS))
        refine ⟨insert i (insert j S), Finset.mem_filter.mpr ⟨mem_erasurePatterns_iff.mpr ?_,
          Finset.mem_insert_self i _, Finset.mem_insert_of_mem (Finset.mem_insert_self j S)⟩,
          by rw [Finset.erase_insert hni, Finset.erase_insert hnj]⟩
        rw [Finset.card_insert_of_notMem hni, Finset.card_insert_of_notMem hnj, hS.2]; omega
    rw [hbij, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.sub_sub]
    have hc1 := succ_mul_choose_eq' (Fintype.card ι - 2) (m - 2)
    have hc2 := succ_mul_choose_eq' (Fintype.card ι - 1) (m - 1)
    rw [show (Fintype.card ι - 2) + 1 = Fintype.card ι - 1 by omega,
      show (m - 2) + 1 = m - 1 by omega] at hc1
    rw [show (Fintype.card ι - 1) + 1 = Fintype.card ι by omega,
      show (m - 1) + 1 = m by omega] at hc2
    have hstep1 :
        Nat.choose (Fintype.card ι - 2) (m - 2) * (Fintype.card ι * (Fintype.card ι - 1)) =
          (m - 1) * (Fintype.card ι * Nat.choose (Fintype.card ι - 1) (m - 1)) := by
      calc _ = Fintype.card ι * ((Fintype.card ι - 1) * Nat.choose (Fintype.card ι - 2) (m - 2)) :=
                by ring
        _ = _ := by rw [hc1]; ring
    rw [hstep1, hc2]; ring

omit [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
private lemma sum_finset_eq_sum_ite [DecidableEq ι] (S : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ S, f i = ∑ i : ι, if i ∈ S then f i else 0 := by
  rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i; simp

omit [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
private lemma mean_erasureErrorOp_sq_eq {F G : ι → E} (hG : IsDualFrame 𝕜 F G)
    (hcard : 2 ≤ Fintype.card ι) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card ι) :
    (∑ Λ ∈ erasurePatterns ι m, (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ 2) /
      (Nat.choose (Fintype.card ι) m : ℝ) =
      ((m : ℝ) * ((m : ℝ) - 1) / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) *
        (finrank 𝕜 E : ℝ) +
      ((m : ℝ) * ((Fintype.card ι : ℝ) - (m : ℝ)) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) *
        (∑ i : ι, ‖G i‖ ^ 2 * ‖F i‖ ^ 2) := by
  classical
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos := card_sub_one_pos_of_two_le (ι := ι) hcard
  have hchoose_pos : (0 : ℝ) < (Nat.choose (Fintype.card ι) m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hmN)
  set D : ℝ := ∑ i : ι, ‖G i‖ ^ 2 * ‖F i‖ ^ 2
  set O : ℝ := ∑ i : ι, ∑ j ∈ Finset.univ.erase i, RCLike.re (⟪G j, G i⟫_𝕜 * ⟪F i, F j⟫_𝕜)
  have hDO : D + O = (finrank 𝕜 E : ℝ) := by
    have hfull : ∑ i : ι, ∑ j : ι, ⟪G j, G i⟫_𝕜 * ⟪F i, F j⟫_𝕜 = (finrank 𝕜 E : 𝕜) := by
      have hterm : ∀ i : ι, ∑ j : ι, ⟪G j, G i⟫_𝕜 * ⟪F i, F j⟫_𝕜 = ⟪F i, G i⟫_𝕜 := fun i ↦ by
        calc ∑ j : ι, ⟪G j, G i⟫_𝕜 * ⟪F i, F j⟫_𝕜
            = ∑ j : ι, ⟪⟪F j, F i⟫_𝕜 • G j, G i⟫_𝕜 := Finset.sum_congr rfl fun j _ ↦ by
                rw [inner_smul_left, inner_conj_symm, mul_comm]
          _ = ⟪∑ j : ι, ⟪F j, F i⟫_𝕜 • G j, G i⟫_𝕜 := (sum_inner _ _ _).symm
          _ = ⟪F i, G i⟫_𝕜 := by rw [hG (F i)]
      simp_rw [hterm]; exact hG.sum_inner_eq_finrank'
    have hre := congrArg RCLike.re hfull; simp only [map_sum, RCLike.natCast_re] at hre
    have hsplit : ∑ i : ι, ∑ j : ι, RCLike.re (⟪G j, G i⟫_𝕜 * ⟪F i, F j⟫_𝕜) = D + O := by
      dsimp [D, O]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ RCLike.re (⟪G j, G i⟫_𝕜 * ⟪F i, F j⟫_𝕜))
        (Finset.mem_univ i)]
      congr 1; rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
        ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    linarith
  have hsum_pat : ∑ Λ ∈ erasurePatterns ι m,
      (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ 2 =
      (((m : ℝ) * (Nat.choose (Fintype.card ι) m : ℝ)) / (Fintype.card ι : ℝ)) * D +
      (((m : ℝ) * ((m : ℝ) - 1) * (Nat.choose (Fintype.card ι) m : ℝ)) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) * O := by
    simp_rw [hilbertSchmidtNorm_erasureErrorOp_sq_split, Finset.sum_add_distrib]; congr 1
    · simp_rw [sum_finset_eq_sum_ite _ (fun i ↦ ‖G i‖ ^ 2 * ‖F i‖ ^ 2)]; rw [Finset.sum_comm]
      have hrow : ∀ i : ι, (∑ Λ ∈ erasurePatterns ι m, if i ∈ Λ then ‖G i‖ ^ 2 * ‖F i‖ ^ 2 else 0) =
          (((m : ℝ) * (Nat.choose (Fintype.card ι) m : ℝ)) / (Fintype.card ι : ℝ)) *
            (‖G i‖ ^ 2 * ‖F i‖ ^ 2) := fun i ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
        exact eq_div_of_mul_eq hN_pos.ne'
          (by exact_mod_cast card_patterns_mem_single i hm1 hmN)
      rw [Finset.sum_congr rfl fun i _ ↦ hrow i, ← Finset.mul_sum]
    · have h2 : ∀ Λ : Finset ι,
          (∑ i ∈ Λ, ∑ j ∈ Λ.erase i, RCLike.re (⟪G j, G i⟫_𝕜 * ⟪F i, F j⟫_𝕜)) =
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
            if i ∈ Λ ∧ j ∈ Λ then RCLike.re (⟪G j, G i⟫_𝕜 * ⟪F i, F j⟫_𝕜) else 0 := fun Λ ↦ by
        have hrow : ∀ i : ι, (∑ j ∈ Λ.erase i, RCLike.re (⟪G j, G i⟫_𝕜 * ⟪F i, F j⟫_𝕜)) =
            ∑ j ∈ Finset.univ.erase i,
              if j ∈ Λ then RCLike.re (⟪G j, G i⟫_𝕜 * ⟪F i, F j⟫_𝕜) else 0 := fun i ↦ by
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter]
        simp_rw [hrow]; rw [sum_finset_eq_sum_ite Λ]
        refine Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ Λ <;> simp [hi]
      simp_rw [h2]; rw [Finset.sum_comm]; dsimp [O]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
      have hcast : (((erasurePatterns ι m).filter (fun Λ ↦ i ∈ Λ ∧ j ∈ Λ)).card : ℝ) *
          ((Fintype.card ι : ℝ) * ((Fintype.card ι - 1 : ℕ) : ℝ)) =
          (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (Nat.choose (Fintype.card ι) m : ℝ) := by
        exact_mod_cast card_patterns_mem_pair (Finset.ne_of_mem_erase hj).symm hm1 hmN
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_sub hm1, Nat.cast_one] at hcast
      exact eq_div_of_mul_eq (mul_ne_zero hN_pos.ne' hN1_pos.ne') hcast
  rw [hsum_pat, show O = (finrank 𝕜 E : ℝ) - D by linarith]
  have hden : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) ≠ 0 :=
    mul_ne_zero hN_pos.ne' hN1_pos.ne'
  field_simp [hchoose_pos.ne', hden]; ring

private lemma sum_canon_norm_sq_mul [Nonempty ι] {A : ℝ} {F : ι → E}
    (hF : IsTight 𝕜 A F) (heq : IsEqualNorm F) :
    ∑ i : ι, ‖canonicalDual 𝕜 F i‖ ^ 2 * ‖F i‖ ^ 2 =
      (finrank 𝕜 E : ℝ) ^ 2 / (Fintype.card ι : ℝ) := by
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i : ι, ‖canonicalDual 𝕜 F i‖ ^ 2 * ‖F i‖ ^ 2 =
      ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ 2 := fun i ↦ by
    rw [canonicalDual_eq_inv_smul hF i, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.mpr hF.pos), mul_pow, mul_assoc, ← sq (‖F i‖ ^ 2),
      norm_sq_of_isTight_isEqualNorm hF heq i]; field_simp [hF.pos.ne', hN_pos.ne']
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hN_pos.ne']

private lemma sum_norm_sq_mul_ge_of_isTight_isEqualNorm [Nonempty ι]
    {A : ℝ} {F G : ι → E} (hF : IsTight 𝕜 A F) (heq : IsEqualNorm F) (hG : IsDualFrame 𝕜 F G) :
    (finrank 𝕜 E : ℝ) ^ 2 / (Fintype.card ι : ℝ) ≤ ∑ i : ι, ‖G i‖ ^ 2 * ‖F i‖ ^ 2 ∧
      (0 < finrank 𝕜 E →
        ∑ i : ι, ‖G i‖ ^ 2 * ‖F i‖ ^ 2 = (finrank 𝕜 E : ℝ) ^ 2 / (Fintype.card ι : ℝ) →
        G = canonicalDual 𝕜 F) := by
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨U, hGU, hU⟩ := (isDualFrame_iff_exists_perturbation hF.isFrame).mp hG
  have htr_U : ∑ i : ι, ⟪canonicalDual 𝕜 F i, U i⟫_𝕜 = 0 := by
    have h1 : ∑ i : ι, ⟪canonicalDual 𝕜 F i, U i⟫_𝕜 = ((A⁻¹ : ℝ) : 𝕜) * ∑ i : ι, ⟪F i, U i⟫_𝕜 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [canonicalDual_eq_inv_smul hF i, inner_smul_left, RCLike.conj_ofReal]
    rw [h1, (sum_inner_perturbation_eq_zero hU).2, mul_zero]
  have hsum_G_sq : ∑ i : ι, ‖G i‖ ^ 2 = (finrank 𝕜 E : ℝ) / A + ∑ i : ι, ‖U i‖ ^ 2 := by
    have hcanon_sum : ∑ i : ι, ‖canonicalDual 𝕜 F i‖ ^ 2 = (finrank 𝕜 E : ℝ) / A := by
      have ht : ∀ i : ι, ‖canonicalDual 𝕜 F i‖ ^ 2 = (A⁻¹) ^ 2 * ‖F i‖ ^ 2 := fun i ↦ by
        rw [canonicalDual_eq_inv_smul hF i, norm_smul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hF.pos), mul_pow]
      simp_rw [ht, ← Finset.mul_sum, sum_norm_sq_of_isTight hF]; field_simp [hF.pos.ne']
    have hG_sq_i : ∀ i : ι, ‖G i‖ ^ 2 =
        ‖canonicalDual 𝕜 F i‖ ^ 2 + 2 * RCLike.re ⟪canonicalDual 𝕜 F i, U i⟫_𝕜 + ‖U i‖ ^ 2 :=
      fun i ↦ by rw [hGU i, norm_add_sq (𝕜 := 𝕜)]
    simp_rw [hG_sq_i, Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, htr_U, map_zero,
      mul_zero, add_zero, hcanon_sum]
  have hsum_prod : ∑ i : ι, ‖G i‖ ^ 2 * ‖F i‖ ^ 2 =
      (A * (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) * ∑ i : ι, ‖G i‖ ^ 2 := by
    simp_rw [norm_sq_of_isTight_isEqualNorm hF heq, ← Finset.sum_mul, mul_comm]
  rw [hsum_prod, hsum_G_sq]
  have hc_nonneg : 0 ≤ A * (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) :=
    div_nonneg (mul_nonneg hF.pos.le (Nat.cast_nonneg _)) hN_pos.le
  have hU_nonneg : 0 ≤ ∑ i : ι, ‖U i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbase : (A * (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) * ((finrank 𝕜 E : ℝ) / A) =
      (finrank 𝕜 E : ℝ) ^ 2 / (Fintype.card ι : ℝ) := by field_simp [hF.pos.ne', hN_pos.ne']
  refine ⟨?_, fun hd heq_sum ↦ ?_⟩
  · rw [← hbase]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hU_nonneg) hc_nonneg
  · rw [mul_add, hbase] at heq_sum
    have hc_pos : 0 < A * (finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) :=
      div_pos (mul_pos hF.pos (Nat.cast_pos.mpr hd)) hN_pos
    have hUi0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (by nlinarith : ∑ i : ι, ‖U i‖ ^ 2 = 0)
    funext i; rw [hGU i, norm_eq_zero.mp (sq_eq_zero_iff.mp (hUi0 i (Finset.mem_univ i))), add_zero]

omit [FiniteDimensional 𝕜 E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
private lemma rpow_mean_erasureErrorOp_sq_le {F G : ι → E} {p : ℝ} (hp : 2 ≤ p)
    {m : ℕ} (hmN : m ≤ Fintype.card ι) :
    ((∑ Λ ∈ erasurePatterns ι m, (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ 2) /
      (Nat.choose (Fintype.card ι) m : ℝ)) ^ (p / 2) ≤
    (∑ Λ ∈ erasurePatterns ι m, (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ p) /
      (Nat.choose (Fintype.card ι) m : ℝ) := by
  have : Nonempty (erasurePatterns ι m) := (erasurePatterns_nonempty hmN).coe_sort
  let f2 : erasurePatterns ι m → ℝ := fun Λ ↦ (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ.1)) ^ 2
  have hpm := rpow_mean_ge
    (fun Λ : erasurePatterns ι m ↦ sq_nonneg (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ.1)))
    (show 1 ≤ p / 2 by linarith)
  have hsum1 : ∑ Λ : erasurePatterns ι m, f2 Λ =
      ∑ Λ ∈ erasurePatterns ι m, (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ 2 :=
    Finset.sum_coe_sort (erasurePatterns ι m)
      (fun Λ ↦ (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ 2)
  have hsum2 : ∑ Λ : erasurePatterns ι m, (f2 Λ) ^ (p / 2) =
      ∑ Λ ∈ erasurePatterns ι m, (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ p := by
    rw [Finset.sum_coe_sort (erasurePatterns ι m)
      (fun Λ ↦ ((hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ 2) ^ (p / 2))]
    refine Finset.sum_congr rfl fun Λ _ ↦ ?_
    rw [← Real.rpow_natCast (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) 2,
      ← Real.rpow_mul (hilbertSchmidtNorm_nonneg _)]; congr 1; push_cast; ring
  rwa [hsum1, hsum2, Fintype.card_coe, card_erasurePatterns] at hpm

private lemma rpow_mean_erasureErrorOp_sq_canon_eq
    {A : ℝ} {F : ι → E} (hF : IsTight 𝕜 A F) (heq : IsEqualNorm F)
    (hcard : 2 ≤ Fintype.card ι) (hoff : ∃ c_off : ℝ, ∀ i j : ι, i ≠ j → ‖⟪F j, F i⟫_𝕜‖ = c_off)
    {p : ℝ} (hp : 0 < p) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card ι) :
    ((∑ Λ ∈ erasurePatterns ι m,
        (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F (canonicalDual 𝕜 F) Λ)) ^ 2) /
      (Nat.choose (Fintype.card ι) m : ℝ)) ^ (p / 2) =
    (∑ Λ ∈ erasurePatterns ι m,
        (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F (canonicalDual 𝕜 F) Λ)) ^ p) /
      (Nat.choose (Fintype.card ι) m : ℝ) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos := card_sub_one_pos_of_two_le (ι := ι) hcard
  have havg := avgFrobeniusError_canonicalDual_of_equiangular_tight hF heq hcard hoff hm1 hmN hp
  set C : ℝ := (m : ℝ) * ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ 2 +
    ((m : ℝ) * ((m : ℝ) - 1) *
      ((finrank 𝕜 E : ℝ) * (Fintype.card ι : ℝ) - (finrank 𝕜 E : ℝ) ^ 2)) /
      ((Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) - 1))
  have hmean_C : (∑ Λ ∈ erasurePatterns ι m,
        (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F (canonicalDual 𝕜 F) Λ)) ^ 2) /
      (Nat.choose (Fintype.card ι) m : ℝ) = C := by
    rw [mean_erasureErrorOp_sq_eq (isDualFrame_canonicalDual hF.isFrame) hcard hm1 hmN,
      sum_canon_norm_sq_mul hF heq]; dsimp [C]
    have hden : (Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) - 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hN_pos.ne') hN1_pos.ne'
    field_simp [hN_pos.ne', hN1_pos.ne', hden]; ring
  have hC_nonneg : 0 ≤ C := by
    rw [← hmean_C]; exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  have hrhs_C : (∑ Λ ∈ erasurePatterns ι m,
        (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F (canonicalDual 𝕜 F) Λ)) ^ p) /
      (Nat.choose (Fintype.card ι) m : ℝ) = (Real.sqrt C) ^ p := by
    have hpow := congrArg (fun t : ℝ ↦ t ^ p) havg
    rwa [avgFrobeniusError_def, ← Real.rpow_mul (avgFrobeniusError_base_nonneg m p F _),
      one_div_mul_cancel hp.ne', Real.rpow_one, one_div, inv_mul_eq_div] at hpow
  rw [hmean_C, hrhs_C, Real.sqrt_eq_rpow, ← Real.rpow_mul hC_nonneg]; congr 1; ring

private lemma mean_erasureErrorOp_sq_canon_le
    {A : ℝ} {F G : ι → E} (hF : IsTight 𝕜 A F) (heq : IsEqualNorm F)
    (hcard : 2 ≤ Fintype.card ι) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card ι)
    (hG : IsDualFrame 𝕜 F G) :
    (∑ Λ ∈ erasurePatterns ι m,
        (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F (canonicalDual 𝕜 F) Λ)) ^ 2) /
      (Nat.choose (Fintype.card ι) m : ℝ) ≤
    (∑ Λ ∈ erasurePatterns ι m, (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ 2) /
      (Nat.choose (Fintype.card ι) m : ℝ) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos := card_sub_one_pos_of_two_le (ι := ι) hcard
  have hNm_nonneg : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - (m : ℝ) := by
    have : (m : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hmN
    linarith
  have hcoeff_nonneg : 0 ≤ (m : ℝ) * ((Fintype.card ι : ℝ) - (m : ℝ)) /
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by positivity
  rw [mean_erasureErrorOp_sq_eq (isDualFrame_canonicalDual hF.isFrame) hcard hm1 hmN,
    mean_erasureErrorOp_sq_eq hG hcard hm1 hmN, sum_canon_norm_sq_mul hF heq]
  have hmul := mul_le_mul_of_nonneg_left
    (sum_norm_sq_mul_ge_of_isTight_isEqualNorm hF heq hG).1 hcoeff_nonneg
  linarith

/-- **Theorem 3.4 (`\label{thm3point4}`, global `2 ≤ p` lower bound)**: For an equal-norm
`A`-tight frame `F` with constant off-diagonal inner-product modulus, `2 ≤ p`, and
`1 ≤ m ≤ Fintype.card ι`, `canonicalDual 𝕜 F` minimizes `avgFrobeniusError 𝕜 m p F G` globally
over **all** dual frames `G` of `F`. -/
theorem equiangular_tight_canonicalDual_le_avgFrobeniusError
    {A : ℝ} {F G : ι → E} (hF : IsTight 𝕜 A F) (heq : IsEqualNorm F)
    (hcard : 2 ≤ Fintype.card ι) (hoff : ∃ c_off : ℝ, ∀ i j : ι, i ≠ j → ‖⟪F j, F i⟫_𝕜‖ = c_off)
    {p : ℝ} (hp : 2 ≤ p) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card ι)
    (hG : IsDualFrame 𝕜 F G) :
    avgFrobeniusError 𝕜 m p F (canonicalDual 𝕜 F) ≤ avgFrobeniusError 𝕜 m p F G := by
  have hp0 : 0 < p := by linarith
  have hmean_nonneg : 0 ≤ (∑ Λ ∈ erasurePatterns ι m,
        (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F (canonicalDual 𝕜 F) Λ)) ^ 2) /
      (Nat.choose (Fintype.card ι) m : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  have hcomb :
      (1 / (Nat.choose (Fintype.card ι) m : ℝ)) *
        ∑ Λ ∈ erasurePatterns ι m,
          (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F (canonicalDual 𝕜 F) Λ)) ^ p ≤
      (1 / (Nat.choose (Fintype.card ι) m : ℝ)) *
        ∑ Λ ∈ erasurePatterns ι m, (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ p := by
    simp only [one_div, inv_mul_eq_div]
    rw [← rpow_mean_erasureErrorOp_sq_canon_eq hF heq hcard hoff hp0 hm1 hmN]
    exact (Real.rpow_le_rpow hmean_nonneg
      (mean_erasureErrorOp_sq_canon_le hF heq hcard hm1 hmN hG) (by linarith)).trans
      (rpow_mean_erasureErrorOp_sq_le hp hmN)
  rw [avgFrobeniusError_def, avgFrobeniusError_def]
  exact Real.rpow_le_rpow (avgFrobeniusError_base_nonneg m p F _) hcomb (one_div_nonneg.mpr hp0.le)

/-- **Theorem 3.4 (`\label{thm3point4}`, global `2 ≤ p` uniqueness for `m < Fintype.card ι`)**:
When `2 ≤ p` and `1 ≤ m < Fintype.card ι`, `canonicalDual 𝕜 F` is the unique global minimizer of
`avgFrobeniusError 𝕜 m p F` among all dual frames `G` of `F`. -/
theorem equiangular_tight_canonicalDual_unique_global_of_lt_card
    {A : ℝ} {F G : ι → E} (hF : IsTight 𝕜 A F) (heq : IsEqualNorm F) (hd : 0 < finrank 𝕜 E)
    (hcard : 2 ≤ Fintype.card ι) (hoff : ∃ c_off : ℝ, ∀ i j : ι, i ≠ j → ‖⟪F j, F i⟫_𝕜‖ = c_off)
    {p : ℝ} (hp : 2 ≤ p) {m : ℕ} (hm1 : 1 ≤ m) (hm_lt : m < Fintype.card ι)
    (hG : IsDualFrame 𝕜 F G)
    (hopt : avgFrobeniusError 𝕜 m p F G = avgFrobeniusError 𝕜 m p F (canonicalDual 𝕜 F)) :
    G = canonicalDual 𝕜 F := by
  have hp0 : 0 < p := by linarith
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos := card_sub_one_pos_of_two_le (ι := ι) hcard
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - (m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hm_lt)
  have hcoeff_pos : 0 < (m : ℝ) * ((Fintype.card ι : ℝ) - (m : ℝ)) /
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by positivity
  set M_canon : ℝ := (∑ Λ ∈ erasurePatterns ι m,
    (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F (canonicalDual 𝕜 F) Λ)) ^ 2) /
    (Nat.choose (Fintype.card ι) m : ℝ)
  set M_G : ℝ := (∑ Λ ∈ erasurePatterns ι m,
    (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ 2) / (Nat.choose (Fintype.card ι) m : ℝ)
  have hM_le := mean_erasureErrorOp_sq_canon_le hF heq hcard hm1 hm_lt.le hG
  have hM_nonneg : 0 ≤ M_canon :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  have hpow_eq : (∑ Λ ∈ erasurePatterns ι m, (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Λ)) ^ p) /
      (Nat.choose (Fintype.card ι) m : ℝ) =
    (∑ Λ ∈ erasurePatterns ι m,
      (hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F (canonicalDual 𝕜 F) Λ)) ^ p) /
      (Nat.choose (Fintype.card ι) m : ℝ) := by
    have h := congrArg (fun t : ℝ ↦ t ^ p) hopt
    rw [avgFrobeniusError_def, avgFrobeniusError_def,
      ← Real.rpow_mul (avgFrobeniusError_base_nonneg m p F G),
      ← Real.rpow_mul (avgFrobeniusError_base_nonneg m p F (canonicalDual 𝕜 F)),
      one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at h
    simpa only [one_div, inv_mul_eq_div] using h
  have hM_eq : M_G = M_canon := by
    apply le_antisymm _ hM_le; by_contra hlt; push Not at hlt
    have hstrict := Real.rpow_lt_rpow hM_nonneg hlt (show 0 < p / 2 by linarith)
    have hpm := rpow_mean_erasureErrorOp_sq_le (𝕜 := 𝕜) (F := F) (G := G) hp hm_lt.le
    have hcanon := rpow_mean_erasureErrorOp_sq_canon_eq hF heq hcard hoff hp0 hm1 hm_lt.le
    linarith
  dsimp [M_G, M_canon] at hM_eq
  rw [mean_erasureErrorOp_sq_eq hG hcard hm1 hm_lt.le,
    mean_erasureErrorOp_sq_eq (isDualFrame_canonicalDual hF.isFrame) hcard hm1 hm_lt.le] at hM_eq
  have hD_eq : ∑ i : ι, ‖G i‖ ^ 2 * ‖F i‖ ^ 2 =
      ∑ i : ι, ‖canonicalDual 𝕜 F i‖ ^ 2 * ‖F i‖ ^ 2 :=
    mul_left_cancel₀ hcoeff_pos.ne' (add_left_cancel hM_eq)
  exact (sum_norm_sq_mul_ge_of_isTight_isEqualNorm hF heq hG).2 hd
    (hD_eq.trans (sum_canon_norm_sq_mul hF heq))

/-- **Corollary 3.5**: For an equal-norm `A`-tight frame `F` with constant off-diagonal
inner-product modulus in a nontrivial finite-dimensional space and `1 < p`, every `1`-erasure
Frobenius-optimal dual frame `G ∈ frobOptimalDualsOne 𝕜 p F` is a `1`-uniform dual of `F`. -/
theorem frobOptimalDualsOne_subset_isOneUniformDual
    {A : ℝ} {F G : ι → E} (hF : IsTight 𝕜 A F) (heq : IsEqualNorm F) (hd : 0 < finrank 𝕜 E)
    (hcard : 2 ≤ Fintype.card ι) (hoff : ∃ c_off : ℝ, ∀ i j : ι, i ≠ j → ‖⟪F j, F i⟫_𝕜‖ = c_off)
    {p : ℝ} (hp : 1 < p) (hG : G ∈ frobOptimalDualsOne 𝕜 p F) :
    IsOneUniformDual 𝕜 F G := by
  have hcanon := equiangular_tight_canonicalDual_unique_inductiveFrobOptimalDuals
    hF heq hd hcard hoff hp le_rfl (by omega : 1 ≤ Fintype.card ι)
  have hG1 : G ∈ inductiveFrobOptimalDuals 𝕜 p F 1 := by
    rwa [inductiveFrobOptimalDuals_one_eq_frobOptimalDualsOne
      ⟨canonicalDual 𝕜 F, isDualFrame_canonicalDual hF.isFrame⟩]
  rw [hcanon.1, Set.mem_singleton_iff] at hG1; rw [hG1]
  exact isOneUniformDual_canonicalDual hF heq

omit [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
/-- Full-erasure invariance: at `m = Fintype.card ι` (when `0 < p`), every dual frame `G` of `F`
achieves the identical `m`-erasure average Frobenius-norm error `Real.sqrt (finrank 𝕜 E)`. -/
theorem avgFrobeniusError_card_eq_sqrt_finrank {p : ℝ} (hp : 0 < p) {F G : ι → E}
    (hG : IsDualFrame 𝕜 F G) :
    avgFrobeniusError 𝕜 (Fintype.card ι) p F G = Real.sqrt (finrank 𝕜 E : ℝ) := by
  have hpat_univ : erasurePatterns ι (Fintype.card ι) = {Finset.univ} := by
    ext Λ; simp [Finset.card_eq_iff_eq_univ]
  have hnorm_univ : hilbertSchmidtNorm 𝕜 (erasureErrorOp 𝕜 F G Finset.univ) =
      Real.sqrt (finrank 𝕜 E : ℝ) := by
    rw [hG.erasureErrorOp_univ, hilbertSchmidtNorm_def]; congr 1
    have h1 : ((1 : E →L[𝕜] E).adjoint ∘L (1 : E →L[𝕜] E)).toLinearMap = LinearMap.id := by
      ext x; refine ext_inner_right 𝕜 fun y ↦ ?_; simp [ContinuousLinearMap.adjoint_inner_left]
    rw [h1, LinearMap.trace_id, RCLike.natCast_re]
  rw [avgFrobeniusError_def, Nat.choose_self, Nat.cast_one, div_one, one_mul, hpat_univ,
    Finset.sum_singleton, hnorm_univ, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_assoc, mul_one_div_cancel hp.ne', mul_one]

/-- Counterexample showing that Theorem 3.4 fails for `p = 1 / 2`: on
`mercedesBenzParsevalFrameFinTwo`, the non-canonical dual `G i = F i - F 0` achieves
`avgFrobeniusError ℝ 1 (1 / 2) F G = 8 / (9 * Real.sqrt 3) < 2 / 3`, strictly below the
canonical dual error `2 / 3`. -/
theorem not_avgFrobeniusError_canonicalDual_le_at_half :
    let F := mercedesBenzParsevalFrameFinTwo
    let G : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ F i - F 0
    IsDualFrame ℝ F G ∧ avgFrobeniusError ℝ 1 (1 / 2) F (canonicalDual ℝ F) = 2 / 3 ∧
      avgFrobeniusError ℝ 1 (1 / 2) F G = 8 / (9 * Real.sqrt 3) ∧
      avgFrobeniusError ℝ 1 (1 / 2) F G < avgFrobeniusError ℝ 1 (1 / 2) F (canonicalDual ℝ F) := by
  dsimp only; set F := mercedesBenzParsevalFrameFinTwo
  set G : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ F i - F 0
  have hEP := isEqualNormParseval_mercedesBenzParsevalFrameFinTwo
  have hF0 : F 0 = Real.sqrt (2 / 3) • WithLp.toLp 2 ![1, 0] := rfl
  have hF1 : F 1 = Real.sqrt (2 / 3) • WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2] := rfl
  have hF2 : F 2 = Real.sqrt (2 / 3) • WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2] := rfl
  have hsumF0 : F 0 + F 1 + F 2 = 0 := by
    ext j; rw [PiLp.add_apply, PiLp.add_apply, hF0, hF1, hF2]; fin_cases j <;> simp <;> ring
  have hG_dual : IsDualFrame ℝ F G := fun x ↦ by
    have hrecon : ∑ i : Fin 3, ⟪F i, x⟫_ℝ • F i = x := by
      have h := isDualFrame_canonicalDual hEP.isFrame x
      rwa [canonicalDual_eq_self hEP.isParseval] at h
    have hsum_inner : ∑ i : Fin 3, ⟪F i, x⟫_ℝ = 0 := by
      rw [Fin.sum_univ_three, ← inner_add_left, ← inner_add_left, hsumF0, inner_zero_left]
    calc ∑ i : Fin 3, ⟪F i, x⟫_ℝ • (F i - F 0)
        = (∑ i : Fin 3, ⟪F i, x⟫_ℝ • F i) - (∑ i : Fin 3, ⟪F i, x⟫_ℝ) • F 0 := by
          simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      _ = x := by rw [hrecon, hsum_inner, zero_smul, sub_zero]
  have hfin2 : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hcard3 : (Fintype.card (Fin 3) : ℝ) = 3 := by simp
  have hcanon_err : avgFrobeniusError ℝ 1 (1 / 2) F (canonicalDual ℝ F) = 2 / 3 := by
    rw [avgFrobeniusError_one_eq, canonicalDual_eq_self hEP.isParseval]
    have hsqF : ∀ i : Fin 3, (‖F i‖ * ‖F i‖) ^ ((1 : ℝ) / 2) = ((2 : ℝ) / 3) ^ ((1 : ℝ) / 2) :=
      fun i ↦ by rw [← sq, hEP.norm_sq_eq_finrank_div_card i, hfin2, hcard3]
    rw [Finset.sum_congr rfl fun i _ ↦ hsqF i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, one_div, ← mul_assoc, inv_mul_cancel₀ (by norm_num),
      one_mul, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num
  have hG0 : ‖F 0‖ * ‖G 0‖ = 0 := by simp [G]
  have hGi : ∀ i ∈ ({1, 2} : Finset (Fin 3)), ‖F i‖ * ‖G i‖ = 2 / Real.sqrt 3 := fun i hi ↦ by
    have hFi_sq : ‖F i‖ ^ 2 = 2 / 3 := by rw [hEP.norm_sq_eq_finrank_div_card i, hfin2, hcard3]
    have hGi_sq : ‖G i‖ ^ 2 = 2 := by
      have hs23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      fin_cases i
      · simp at hi
      · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; dsimp [G]; rw [hF1, hF0]
        simp only [sq_abs, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one]; nlinarith [hs23, hs3]
      · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; dsimp [G]; rw [hF2, hF0]
        simp only [sq_abs, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one]; nlinarith [hs23, hs3]
    refine (pow_left_inj₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, hFi_sq, hGi_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hG_err : avgFrobeniusError ℝ 1 (1 / 2) F G = 8 / (9 * Real.sqrt 3) := by
    rw [avgFrobeniusError_one_eq, Fin.sum_univ_three, hG0, hGi 1 (by simp), hGi 2 (by simp),
      Real.zero_rpow (by norm_num), ← Real.sqrt_eq_rpow]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hdiv : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    rw [hdiv, Real.rpow_two, mul_pow, zero_add, ← two_mul, mul_pow,
      Real.sq_sqrt (by positivity)]; ring
  have hlt : 8 / (9 * Real.sqrt 3) < 2 / 3 := by
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]; nlinarith
  exact ⟨hG_dual, hcanon_err, hG_err, by rw [hG_err, hcanon_err]; exact hlt⟩

end Theorem34AndCorollary35

end Papers.arxiv_2508_07158
