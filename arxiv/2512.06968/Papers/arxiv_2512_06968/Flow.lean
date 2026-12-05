module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Alternating Weighted Residual
   Flows and the Non-Commutative Gap", arXiv:2512.06968, https://arxiv.org/abs/2512.06968v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06968.Residual

/-!
# Alternating Weighted Residual Flows and Energy Decomposition

This module formalizes the alternating weighted-residual dynamical system and global energy
decomposition for bounded positive operators on a Hilbert space `H` over `RCLike 𝕜`:

1. **Alternating weighted residual flow and strong convergence**: `altWRProj P_A P_B n`,
   `altWRSeq P_A P_B R₀`, and its strong-operator-topology limit `altWRLimit P_A P_B R₀`, proving
   monotone decrease in the Loewner order, strong convergence to a unique positive operator
   supported on `K := P_A.ker ⊓ P_B.ker` that is simultaneously fixed by `weightedResidual P_A`
   and `weightedResidual P_B`, and exact identification of the set of attainable limits both as
   the ambient cone `{T ≥ 0 | T.range ≤ K}` and as lifts of positive operators `B(K)_+`
   (`K →L[𝕜] K`).
2. **Energy decomposition and dissipation**: the step-wise dissipated operators
   `altWRDissip P_A P_B R₀ n`, the telescoping identity, strong and unconditional `HasSum`
   convergence of `∑ n, altWRDissip P_A P_B R₀ n` to `R₀ - altWRLimit P_A P_B R₀`, and the
   vanishing-limit criterion `altWRLimit P_A P_B R₀ = 0`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2512_06968.altWRProj`
* `Papers.arxiv_2512_06968.altWRSeq`
* `Papers.arxiv_2512_06968.altWRLimit`
* `Papers.arxiv_2512_06968.alternating_residual_flow_thm`
* `Papers.arxiv_2512_06968.range_altWRLimit_eq_cone`
* `Papers.arxiv_2512_06968.altWRLimit_subspace_lift_eq_self`
* `Papers.arxiv_2512_06968.subspace_compress_altWRLimit`
* `Papers.arxiv_2512_06968.range_altWRLimit_eq_subspace_cone`
* `Papers.arxiv_2512_06968.altWRDissip`
* `Papers.arxiv_2512_06968.hasSum_altWRDissip_eq_init`
* `Papers.arxiv_2512_06968.altWRLimit_eq_zero_iff_tendsto_sum_altWRDissip`
* `Papers.arxiv_2512_06968.altWRLimit_eq_zero_iff_hasSum_altWRDissip`

## Source correspondence

`iwr.tex` (arXiv:2512.06968v1):
* Section 2 (`thm:it`): `altWRSeq`, `altWRLimit`, `alternating_residual_flow_thm`.
* Section 2 (unlabelled Corollary): `altWRLimit_eq_self_of_nonneg_of_range_le`,
  `range_altWRLimit_eq_cone`, `altWRLimit_subspace_lift_eq_self`, `subspace_compress_altWRLimit`,
  `range_altWRLimit_eq_subspace_cone`.
* Section 3 (`thm:4-1`, `cor:4-2`): `altWRProj`, `altWRDissip`, `sum_range_altWRDissip_eq_sub`,
  `tendsto_sum_range_altWRDissip`, `hasSum_altWRDissip`, `hasSum_altWRDissip_eq_init`,
  `altWRLimit_eq_zero_iff_tendsto_sum_altWRDissip`, `altWRLimit_eq_zero_iff_hasSum_altWRDissip`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06968

open Filter Topology
open scoped InnerProductSpace InnerProduct

section AlternatingFlow

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The projection selected at step `n` of the alternating weighted residual flow: `P_B` for
even `n` and `P_A` for odd `n`. -/
noncomputable def altWRProj (P_A P_B : H →L[𝕜] H) (n : ℕ) : H →L[𝕜] H :=
  if n % 2 = 0 then P_B else P_A

/-- Definitional unfolding of `altWRProj`. -/
theorem altWRProj_def (P_A P_B : H →L[𝕜] H) (n : ℕ) :
    altWRProj P_A P_B n = if n % 2 = 0 then P_B else P_A := by
  rfl

/-- At an even step `n`, `altWRProj P_A P_B n = P_B`. -/
@[simp, grind =]
theorem altWRProj_even (P_A P_B : H →L[𝕜] H) {n : ℕ} (hn : Even n) :
    altWRProj P_A P_B n = P_B := by
  rw [altWRProj_def]
  split_ifs with h
  · rfl
  · exact False.elim (h (Nat.even_iff.mp hn))

/-- At an odd step `n`, `altWRProj P_A P_B n = P_A`. -/
@[simp, grind =]
theorem altWRProj_odd (P_A P_B : H →L[𝕜] H) {n : ℕ} (hn : Odd n) :
    altWRProj P_A P_B n = P_A := by
  rw [altWRProj_def]
  split_ifs with h
  · exact False.elim (Nat.not_even_iff_odd.mpr hn (Nat.even_iff.mpr h))
  · rfl

/-- At `2 * n`, `altWRProj P_A P_B (2 * n) = P_B`. -/
theorem altWRProj_two_mul (P_A P_B : H →L[𝕜] H) (n : ℕ) :
    altWRProj P_A P_B (2 * n) = P_B :=
  altWRProj_even P_A P_B (even_two_mul n)

/-- At `2 * n + 1`, `altWRProj P_A P_B (2 * n + 1) = P_A`. -/
@[simp]
theorem altWRProj_two_mul_add_one (P_A P_B : H →L[𝕜] H) (n : ℕ) :
    altWRProj P_A P_B (2 * n + 1) = P_A :=
  altWRProj_odd P_A P_B ⟨n, rfl⟩

section FlowConvergence

variable [CompleteSpace H]

/-- Every term `altWRProj P_A P_B n` is an orthogonal projection when `P_A` and `P_B` are. -/
theorem isStarProjection_altWRProj {P_A P_B : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (n : ℕ) :
    IsStarProjection (altWRProj P_A P_B n) := by
  rcases Nat.even_or_odd n with hn | hn
  · simpa [altWRProj_even _ _ hn] using hB
  · simpa [altWRProj_odd _ _ hn] using hA

/-- The **alternating weighted residual sequence** starting at `R₀`:
`R_{n+1} = Φ_{P_B}(R_n)` for `n` even and `R_{n+1} = Φ_{P_A}(R_n)` for `n` odd. -/
noncomputable def altWRSeq (P_A P_B R₀ : H →L[𝕜] H) : ℕ → H →L[𝕜] H
  | 0 => R₀
  | n + 1 => weightedResidual (altWRProj P_A P_B n) (altWRSeq P_A P_B R₀ n)

/-- Base step of `altWRSeq`. -/
@[simp, grind =]
theorem altWRSeq_zero (P_A P_B R₀ : H →L[𝕜] H) : altWRSeq P_A P_B R₀ 0 = R₀ := by
  rfl

/-- Inductive step of `altWRSeq`. -/
@[simp, grind =]
theorem altWRSeq_succ (P_A P_B R₀ : H →L[𝕜] H) (n : ℕ) :
    altWRSeq P_A P_B R₀ (n + 1) =
      weightedResidual (altWRProj P_A P_B n) (altWRSeq P_A P_B R₀ n) := by
  rfl

/-- Even step update `R_{n+1} = Φ_{P_B}(R_n)`. -/
theorem altWRSeq_even_succ (P_A P_B R₀ : H →L[𝕜] H) {n : ℕ} (hn : Even n) :
    altWRSeq P_A P_B R₀ (n + 1) = weightedResidual P_B (altWRSeq P_A P_B R₀ n) := by
  rw [altWRSeq_succ, altWRProj_even P_A P_B hn]

/-- Odd step update `R_{n+1} = Φ_{P_A}(R_n)`. -/
theorem altWRSeq_odd_succ (P_A P_B R₀ : H →L[𝕜] H) {n : ℕ} (hn : Odd n) :
    altWRSeq P_A P_B R₀ (n + 1) = weightedResidual P_A (altWRSeq P_A P_B R₀ n) := by
  rw [altWRSeq_succ, altWRProj_odd P_A P_B hn]

/-- Explicit even-indexed step `R_{2n+1} = Φ_{P_B}(R_{2n})`. -/
theorem altWRSeq_two_mul_add_one (P_A P_B R₀ : H →L[𝕜] H) (n : ℕ) :
    altWRSeq P_A P_B R₀ (2 * n + 1) = weightedResidual P_B (altWRSeq P_A P_B R₀ (2 * n)) :=
  altWRSeq_even_succ P_A P_B R₀ (even_two_mul n)

/-- Explicit odd-indexed step `R_{2n+2} = Φ_{P_A}(R_{2n+1})`. -/
theorem altWRSeq_two_mul_add_two (P_A P_B R₀ : H →L[𝕜] H) (n : ℕ) :
    altWRSeq P_A P_B R₀ (2 * n + 2) = weightedResidual P_A (altWRSeq P_A P_B R₀ (2 * n + 1)) :=
  altWRSeq_odd_succ P_A P_B R₀ ⟨n, rfl⟩

/-- Every term of `altWRSeq` is nonnegative in the Loewner order. -/
theorem altWRSeq_nonneg {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    ∀ n, 0 ≤ altWRSeq P_A P_B R₀ n
  | 0 => hR₀
  | n + 1 => weightedResidual_nonneg (isStarProjection_altWRProj hA hB n) _

/-- Step-wise Loewner decrease `R_{n+1} ≤ R_n`. -/
theorem altWRSeq_succ_le {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) (n : ℕ) :
    altWRSeq P_A P_B R₀ (n + 1) ≤ altWRSeq P_A P_B R₀ n :=
  weightedResidual_le_self (isStarProjection_altWRProj hA hB n) (altWRSeq_nonneg hA hB hR₀ n)

/-- The alternating weighted residual sequence is antitone in the Loewner order. -/
theorem altWRSeq_antitone {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    Antitone (altWRSeq P_A P_B R₀) :=
  antitone_nat_of_succ_le (altWRSeq_succ_le hA hB hR₀)

/-- Every term of `altWRSeq` is bounded above by the initial operator `R₀`. -/
theorem altWRSeq_le_init {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) (n : ℕ) :
    altWRSeq P_A P_B R₀ n ≤ R₀ := by
  simpa only [altWRSeq_zero] using (altWRSeq_antitone hA hB hR₀) (Nat.zero_le n)

/-- Existence of the strong-operator-topology limit of `altWRSeq` by Vigier's theorem. -/
theorem exists_sotLimit_altWRSeq {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    ∃ R_inf : H →L[𝕜] H, IsSelfAdjoint R_inf ∧
      (∀ x, Tendsto (fun n ↦ altWRSeq P_A P_B R₀ n x) atTop (𝓝 (R_inf x))) ∧
      (∀ n, R_inf ≤ altWRSeq P_A P_B R₀ n) ∧ 0 ≤ R_inf :=
  ContinuousLinearMap.exists_sotLimit_of_antitone_bddBelow (IsSelfAdjoint.zero _)
    (altWRSeq_antitone hA hB hR₀) (altWRSeq_nonneg hA hB hR₀)

/-- The **limit operator** `R_∞` of the alternating weighted residual flow generated by
`(P_A, P_B, R₀)` in the strong operator topology (defaulting to `0` off the domain where
`P_A, P_B` are orthogonal projections and `0 ≤ R₀`). -/
noncomputable def altWRLimit (P_A P_B R₀ : H →L[𝕜] H) : H →L[𝕜] H := by
  classical
  exact if h : IsStarProjection P_A ∧ IsStarProjection P_B ∧ 0 ≤ R₀ then
    (exists_sotLimit_altWRSeq h.1 h.2.1 h.2.2).choose
  else 0

private lemma altWRLimit_eq_choose {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    altWRLimit P_A P_B R₀ = (exists_sotLimit_altWRSeq hA hB hR₀).choose := by
  classical
  dsimp only [altWRLimit]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hA, hB, hR₀⟩)

/-- Strong-operator-topology convergence of `altWRSeq P_A P_B R₀` to `altWRLimit P_A P_B R₀`. -/
theorem tendsto_altWRSeq_altWRLimit {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) (x : H) :
    Tendsto (fun n ↦ altWRSeq P_A P_B R₀ n x) atTop (𝓝 (altWRLimit P_A P_B R₀ x)) := by
  rw [altWRLimit_eq_choose hA hB hR₀]
  exact (exists_sotLimit_altWRSeq hA hB hR₀).choose_spec.2.1 x

/-- Uniqueness of the strong-operator-topology limit of `altWRSeq`. -/
theorem eq_altWRLimit_of_tendsto {P_A P_B R₀ L : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀)
    (hL : ∀ x, Tendsto (fun n ↦ altWRSeq P_A P_B R₀ n x) atTop (𝓝 (L x))) :
    L = altWRLimit P_A P_B R₀ := by
  ext x
  exact tendsto_nhds_unique (hL x) (tendsto_altWRSeq_altWRLimit hA hB hR₀ x)

/-- Positivity of `altWRLimit P_A P_B R₀`. -/
theorem altWRLimit_nonneg {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    0 ≤ altWRLimit P_A P_B R₀ := by
  rw [altWRLimit_eq_choose hA hB hR₀]
  exact (exists_sotLimit_altWRSeq hA hB hR₀).choose_spec.2.2.2

/-- Self-adjointness of `altWRLimit P_A P_B R₀`. -/
theorem isSelfAdjoint_altWRLimit {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    IsSelfAdjoint (altWRLimit P_A P_B R₀) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (altWRLimit_nonneg hA hB hR₀)).isSelfAdjoint

/-- `altWRLimit P_A P_B R₀` bounds every term `altWRSeq P_A P_B R₀ n` from below in the Loewner
order. -/
theorem altWRLimit_le_altWRSeq {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) (n : ℕ) :
    altWRLimit P_A P_B R₀ ≤ altWRSeq P_A P_B R₀ n := by
  rw [altWRLimit_eq_choose hA hB hR₀]
  exact (exists_sotLimit_altWRSeq hA hB hR₀).choose_spec.2.2.1 n

/-- `altWRLimit P_A P_B R₀ ≤ R₀` in the Loewner order. -/
theorem altWRLimit_le_init {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    altWRLimit P_A P_B R₀ ≤ R₀ := by
  simpa only [altWRSeq_zero] using altWRLimit_le_altWRSeq hA hB hR₀ 0

private lemma eq_of_isSelfAdjoint_of_re_inner_eq {A B : H →L[𝕜] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : ∀ x, RCLike.re ⟪A x, x⟫_𝕜 = RCLike.re ⟪B x, x⟫_𝕜) : A = B := by
  refine le_antisymm
    (ContinuousLinearMap.le_def.mpr
      (ContinuousLinearMap.isPositive_def'.mpr ⟨hB.sub hA, fun x ↦ ?_⟩))
    (ContinuousLinearMap.le_def.mpr
      (ContinuousLinearMap.isPositive_def'.mpr ⟨hA.sub hB, fun x ↦ ?_⟩))
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply,
      inner_sub_left, map_sub, h x, sub_self]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply,
      inner_sub_left, map_sub, h x, sub_self]

private lemma weightedResidual_eq_of_antitone_sotLimit {P L : H →L[𝕜] H} {S : ℕ → H →L[𝕜] H}
    (hP : IsStarProjection P) (hL : 0 ≤ L) (hanti : Antitone S) (hle : ∀ n, L ≤ S n)
    (hS_lim : ∀ x, Tendsto (fun n ↦ S n x) atTop (𝓝 (L x)))
    (hPhi_lim : ∀ x, Tendsto (fun n ↦ weightedResidual P (S n) x) atTop (𝓝 (L x))) :
    weightedResidual P L = L := by
  have hsaL : IsSelfAdjoint L := (ContinuousLinearMap.nonneg_iff_isPositive.mp hL).isSelfAdjoint
  refine eq_of_isSelfAdjoint_of_re_inner_eq (isSelfAdjoint_weightedResidual hP L) hsaL fun x ↦ ?_
  have hsqrt : Tendsto (fun n ↦ (S n).posSqrt x) atTop (𝓝 (L.posSqrt x)) :=
    ContinuousLinearMap.tendsto_posSqrt_of_antitone hanti hL hle hS_lim x
  have hproj : Tendsto (fun n ↦ (1 - P) ((S n).posSqrt x)) atTop (𝓝 ((1 - P) (L.posSqrt x))) :=
    ((1 - P).continuous.tendsto _).comp hsqrt
  have hnorm_sq : Tendsto (fun n ↦ ‖(1 - P) ((S n).posSqrt x)‖ ^ 2) atTop
      (𝓝 (‖(1 - P) (L.posSqrt x)‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto _).comp hproj
  have hre_lhs : Tendsto (fun n ↦ RCLike.re ⟪weightedResidual P (S n) x, x⟫_𝕜) atTop
      (𝓝 (RCLike.re ⟪L x, x⟫_𝕜)) :=
    (RCLike.reCLM.continuous.tendsto _).comp ((hPhi_lim x).inner tendsto_const_nhds)
  have hre_eq : (fun n ↦ RCLike.re ⟪weightedResidual P (S n) x, x⟫_𝕜) =
      fun n ↦ ‖(1 - P) ((S n).posSqrt x)‖ ^ 2 := by
    ext n
    exact re_inner_weightedResidual_eq_norm_sq hP (S n) x
  rw [hre_eq] at hre_lhs
  rw [re_inner_weightedResidual_eq_norm_sq hP L x]
  exact tendsto_nhds_unique hnorm_sq hre_lhs

/-- `altWRLimit P_A P_B R₀` is a fixed point of `weightedResidual P_B`. -/
theorem altWRLimit_fixed_right {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    weightedResidual P_B (altWRLimit P_A P_B R₀) = altWRLimit P_A P_B R₀ := by
  have hlim := tendsto_altWRSeq_altWRLimit hA hB hR₀
  have hanti : Antitone (fun n ↦ altWRSeq P_A P_B R₀ (2 * n)) :=
    (altWRSeq_antitone hA hB hR₀).comp_monotone fun _ _ h ↦ by omega
  have hle : ∀ n, altWRLimit P_A P_B R₀ ≤ altWRSeq P_A P_B R₀ (2 * n) :=
    fun n ↦ altWRLimit_le_altWRSeq hA hB hR₀ (2 * n)
  have h2 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have h21 : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  refine weightedResidual_eq_of_antitone_sotLimit hB (altWRLimit_nonneg hA hB hR₀) hanti hle
    (fun x ↦ (hlim x).comp h2) (fun x ↦ ?_)
  have h21_lim : Tendsto (fun n ↦ altWRSeq P_A P_B R₀ (2 * n + 1) x) atTop
      (𝓝 (altWRLimit P_A P_B R₀ x)) := (hlim x).comp h21
  simpa only [altWRSeq_two_mul_add_one] using h21_lim

/-- `altWRLimit P_A P_B R₀` is a fixed point of `weightedResidual P_A`. -/
theorem altWRLimit_fixed_left {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    weightedResidual P_A (altWRLimit P_A P_B R₀) = altWRLimit P_A P_B R₀ := by
  have hlim := tendsto_altWRSeq_altWRLimit hA hB hR₀
  have hanti : Antitone (fun n ↦ altWRSeq P_A P_B R₀ (2 * n + 1)) :=
    (altWRSeq_antitone hA hB hR₀).comp_monotone fun _ _ h ↦ by omega
  have hle : ∀ n, altWRLimit P_A P_B R₀ ≤ altWRSeq P_A P_B R₀ (2 * n + 1) :=
    fun n ↦ altWRLimit_le_altWRSeq hA hB hR₀ (2 * n + 1)
  have h21 : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have h22 : Tendsto (fun n : ℕ ↦ 2 * n + 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  refine weightedResidual_eq_of_antitone_sotLimit hA (altWRLimit_nonneg hA hB hR₀) hanti hle
    (fun x ↦ (hlim x).comp h21) (fun x ↦ ?_)
  have h22_lim : Tendsto (fun n ↦ altWRSeq P_A P_B R₀ (2 * n + 2) x) atTop
      (𝓝 (altWRLimit P_A P_B R₀ x)) := (hlim x).comp h22
  simpa only [altWRSeq_two_mul_add_two] using h22_lim

/-- The range of `altWRLimit P_A P_B R₀` is contained in `P_A.ker ⊓ P_B.ker`. -/
theorem range_altWRLimit_le_inf_ker {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    (altWRLimit P_A P_B R₀).range ≤ P_A.ker ⊓ P_B.ker :=
  le_inf
    ((weightedResidual_eq_self_iff hA (altWRLimit_nonneg hA hB hR₀)).mp
      (altWRLimit_fixed_left hA hB hR₀))
    ((weightedResidual_eq_self_iff hB (altWRLimit_nonneg hA hB hR₀)).mp
      (altWRLimit_fixed_right hA hB hR₀))

/-- **Alternating weighted residual flow convergence**: for orthogonal projections `P_A, P_B` and
`0 ≤ R₀`, the sequence `altWRSeq P_A P_B R₀` decreases in the Loewner order, `0 ≤ R_n ≤ R₀`,
converges strongly to a unique positive operator `R_∞`, and `R_∞` satisfies `0 ≤ R_∞ ≤ R₀`,
`ran(R_∞) ≤ ker P_A ⊓ ker P_B`, and `Φ_{P_A}(R_∞) = Φ_{P_B}(R_∞) = R_∞`. -/
theorem alternating_residual_flow_thm {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    Antitone (altWRSeq P_A P_B R₀) ∧
      (∀ n, 0 ≤ altWRSeq P_A P_B R₀ n ∧ altWRSeq P_A P_B R₀ n ≤ R₀) ∧
      (∃! R_inf : H →L[𝕜] H, 0 ≤ R_inf ∧
        ∀ x, Tendsto (fun n ↦ altWRSeq P_A P_B R₀ n x) atTop (𝓝 (R_inf x))) ∧
      (0 ≤ altWRLimit P_A P_B R₀ ∧ altWRLimit P_A P_B R₀ ≤ R₀ ∧
        (altWRLimit P_A P_B R₀).range ≤ P_A.ker ⊓ P_B.ker ∧
        weightedResidual P_A (altWRLimit P_A P_B R₀) = altWRLimit P_A P_B R₀ ∧
        weightedResidual P_B (altWRLimit P_A P_B R₀) = altWRLimit P_A P_B R₀) :=
  ⟨altWRSeq_antitone hA hB hR₀,
    fun n ↦ ⟨altWRSeq_nonneg hA hB hR₀ n, altWRSeq_le_init hA hB hR₀ n⟩,
    ⟨altWRLimit P_A P_B R₀, ⟨altWRLimit_nonneg hA hB hR₀, tendsto_altWRSeq_altWRLimit hA hB hR₀⟩,
      fun _ ⟨_, hlim⟩ ↦ eq_altWRLimit_of_tendsto hA hB hR₀ hlim⟩,
    ⟨altWRLimit_nonneg hA hB hR₀, altWRLimit_le_init hA hB hR₀,
      range_altWRLimit_le_inf_ker hA hB hR₀, altWRLimit_fixed_left hA hB hR₀,
      altWRLimit_fixed_right hA hB hR₀⟩⟩

/-- Any positive operator `T` with `T.range ≤ P_A.ker ⊓ P_B.ker` makes `altWRSeq P_A P_B T`
constant equal to `T`. -/
theorem altWRSeq_eq_self_of_nonneg_of_range_le {P_A P_B T : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hT : 0 ≤ T) (hTK : T.range ≤ P_A.ker ⊓ P_B.ker) :
    ∀ n, altWRSeq P_A P_B T n = T
  | 0 => rfl
  | n + 1 => by
      rw [altWRSeq_succ, altWRSeq_eq_self_of_nonneg_of_range_le hA hB hT hTK n]
      rcases Nat.even_or_odd n with hn | hn
      · rw [altWRProj_even P_A P_B hn]
        exact (weightedResidual_eq_self_iff hB hT).mpr (hTK.trans inf_le_right)
      · rw [altWRProj_odd P_A P_B hn]
        exact (weightedResidual_eq_self_iff hA hT).mpr (hTK.trans inf_le_left)

/-- Any positive operator `T` with `T.range ≤ P_A.ker ⊓ P_B.ker` is a fixed point of the
limiting flow: `altWRLimit P_A P_B T = T`. -/
theorem altWRLimit_eq_self_of_nonneg_of_range_le {P_A P_B T : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) (hT : 0 ≤ T)
    (hTK : T.range ≤ P_A.ker ⊓ P_B.ker) :
    altWRLimit P_A P_B T = T := by
  refine (eq_altWRLimit_of_tendsto hA hB hT fun x ↦ ?_).symm
  simp_rw [altWRSeq_eq_self_of_nonneg_of_range_le hA hB hT hTK]
  exact tendsto_const_nhds

/-- Characterization of the attainable limits of the alternating weighted residual flow: the image
of `{R : H →L[𝕜] H // 0 ≤ R}` under `altWRLimit P_A P_B` equals `{T ≥ 0 | T.range ≤ K}`. -/
theorem range_altWRLimit_eq_cone {P_A P_B : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) :
    Set.range (fun R : {R : H →L[𝕜] H // 0 ≤ R} ↦ altWRLimit P_A P_B R.1) =
      {T : H →L[𝕜] H | 0 ≤ T ∧ T.range ≤ P_A.ker ⊓ P_B.ker} := by
  ext T
  constructor
  · rintro ⟨⟨R, hR⟩, rfl⟩
    exact ⟨altWRLimit_nonneg hA hB hR, range_altWRLimit_le_inf_ker hA hB hR⟩
  · rintro ⟨hT, hTK⟩
    exact ⟨⟨T, hT⟩, altWRLimit_eq_self_of_nonneg_of_range_le hA hB hT hTK⟩

/-- The common kernel `P_A.ker ⊓ P_B.ker` of two bounded operators is closed and hence admits an
orthogonal projection. -/
theorem hasOrthogonalProjection_inf_ker (P_A P_B : H →L[𝕜] H) :
    (P_A.ker ⊓ P_B.ker).HasOrthogonalProjection :=
  let _ : CompleteSpace ↥(P_A.ker ⊓ P_B.ker) :=
    (P_A.isClosed_ker.inter P_B.isClosed_ker).isComplete.completeSpace_coe
  inferInstance

/-- Lifting any positive operator `T : K →L[𝕜] K` on `K := P_A.ker ⊓ P_B.ker` via
`K.subtypeL ∘L T ∘L K.orthogonalProjectionOnto` produces a positive operator supported in `K`
that is fixed by `altWRLimit P_A P_B`. -/
theorem altWRLimit_subspace_lift_eq_self {P_A P_B : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B)
    {T : ↥(P_A.ker ⊓ P_B.ker) →L[𝕜] ↥(P_A.ker ⊓ P_B.ker)} (hT : 0 ≤ T) :
    let K := P_A.ker ⊓ P_B.ker
    have : K.HasOrthogonalProjection := hasOrthogonalProjection_inf_ker P_A P_B
    0 ≤ K.subtypeL ∘L T ∘L K.orthogonalProjectionOnto ∧
      (K.subtypeL ∘L T ∘L K.orthogonalProjectionOnto).range ≤ K ∧
      altWRLimit P_A P_B (K.subtypeL ∘L T ∘L K.orthogonalProjectionOnto) =
        K.subtypeL ∘L T ∘L K.orthogonalProjectionOnto := by
  intro K
  have : CompleteSpace K := (P_A.isClosed_ker.inter P_B.isClosed_ker).isComplete.completeSpace_coe
  have hR_pos : (K.subtypeL ∘L T ∘L K.orthogonalProjectionOnto).IsPositive := by
    rw [← Submodule.adjoint_orthogonalProjectionOnto K]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).adjoint_conj
      K.orthogonalProjectionOnto
  have hR_nn : 0 ≤ K.subtypeL ∘L T ∘L K.orthogonalProjectionOnto :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr hR_pos
  have hR_range : (K.subtypeL ∘L T ∘L K.orthogonalProjectionOnto).range ≤ K := by
    rintro _ ⟨x, rfl⟩
    exact (T (K.orthogonalProjectionOnto x)).2
  exact ⟨hR_nn, hR_range, altWRLimit_eq_self_of_nonneg_of_range_le hA hB hR_nn hR_range⟩

/-- Compressing `altWRLimit P_A P_B R₀` to `K := P_A.ker ⊓ P_B.ker` gives a positive operator
`T : K →L[𝕜] K` whose pushforward `K.subtypeL ∘L T ∘L K.orthogonalProjectionOnto` recovers
`altWRLimit P_A P_B R₀`. -/
theorem subspace_compress_altWRLimit {P_A P_B R₀ : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    let K := P_A.ker ⊓ P_B.ker
    have : K.HasOrthogonalProjection := hasOrthogonalProjection_inf_ker P_A P_B
    0 ≤ K.orthogonalProjectionOnto ∘L altWRLimit P_A P_B R₀ ∘L K.subtypeL ∧
      K.subtypeL ∘L
          (K.orthogonalProjectionOnto ∘L altWRLimit P_A P_B R₀ ∘L K.subtypeL) ∘L
          K.orthogonalProjectionOnto =
        altWRLimit P_A P_B R₀ := by
  intro K
  have : K.HasOrthogonalProjection := hasOrthogonalProjection_inf_ker P_A P_B
  set L := altWRLimit P_A P_B R₀
  have hL_pos : L.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (altWRLimit_nonneg hA hB hR₀)
  have hL_range : L.range ≤ K := range_altWRLimit_le_inf_ker hA hB hR₀
  have hKL : K.starProjection ∘L L = L := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (hL_range ⟨x, rfl⟩)
  have hLK : L ∘L K.starProjection = L := by
    have hadj := congrArg ContinuousLinearMap.adjoint hKL
    rw [ContinuousLinearMap.adjoint_comp, hL_pos.isSelfAdjoint.adjoint_eq,
      (isStarProjection_starProjection (U := K)).isSelfAdjoint.adjoint_eq] at hadj
    exact hadj
  refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (hL_pos.orthogonalProjectionOnto_comp K), ?_⟩
  calc K.subtypeL ∘L (K.orthogonalProjectionOnto ∘L L ∘L K.subtypeL) ∘L
        K.orthogonalProjectionOnto
      = K.starProjection ∘L L ∘L K.starProjection := by
        simp only [Submodule.starProjection, ContinuousLinearMap.comp_assoc]
    _ = K.starProjection ∘L L := by rw [hLK]
    _ = L := hKL

/-- Subspace-operator form of `range_altWRLimit_eq_cone`: the attainable limits of
`altWRLimit P_A P_B` coincide with the positive operators `B(K)_+` on `K := P_A.ker ⊓ P_B.ker`,
embedded into `B(H)` via `K.subtypeL ∘L T ∘L K.orthogonalProjectionOnto`. -/
theorem range_altWRLimit_eq_subspace_cone {P_A P_B : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) :
    let K := P_A.ker ⊓ P_B.ker
    have : K.HasOrthogonalProjection := hasOrthogonalProjection_inf_ker P_A P_B
    Set.range (fun R : {R : H →L[𝕜] H // 0 ≤ R} ↦ altWRLimit P_A P_B R.1) =
      Set.range (fun T : {T : K →L[𝕜] K // 0 ≤ T} ↦
        K.subtypeL ∘L T.1 ∘L K.orthogonalProjectionOnto) := by
  intro K
  have : K.HasOrthogonalProjection := hasOrthogonalProjection_inf_ker P_A P_B
  ext R
  constructor
  · rintro ⟨⟨R₀, hR₀⟩, rfl⟩
    obtain ⟨hT_nn, hT_eq⟩ := subspace_compress_altWRLimit hA hB hR₀
    exact ⟨⟨K.orthogonalProjectionOnto ∘L altWRLimit P_A P_B R₀ ∘L K.subtypeL, hT_nn⟩, hT_eq⟩
  · rintro ⟨⟨T, hT⟩, rfl⟩
    obtain ⟨hR_nn, -, hR_fix⟩ := altWRLimit_subspace_lift_eq_self hA hB hT
    exact ⟨⟨K.subtypeL ∘L T ∘L K.orthogonalProjectionOnto, hR_nn⟩, hR_fix⟩

end FlowConvergence

end AlternatingFlow

section EnergyDecomposition

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The **dissipated operator** `D_n := R_n^{1/2} P_n R_n^{1/2}` removed at step `n` of the
alternating weighted residual flow. -/
noncomputable def altWRDissip (P_A P_B R₀ : H →L[𝕜] H) (n : ℕ) : H →L[𝕜] H :=
  (altWRSeq P_A P_B R₀ n).posSqrt ∘L altWRProj P_A P_B n ∘L (altWRSeq P_A P_B R₀ n).posSqrt

/-- Definitional unfolding of `altWRDissip`. -/
theorem altWRDissip_def (P_A P_B R₀ : H →L[𝕜] H) (n : ℕ) :
    altWRDissip P_A P_B R₀ n =
      (altWRSeq P_A P_B R₀ n).posSqrt ∘L altWRProj P_A P_B n ∘L
        (altWRSeq P_A P_B R₀ n).posSqrt := by
  rfl

/-- Pointwise evaluation of `altWRDissip`. -/
@[simp, grind =]
theorem altWRDissip_apply (P_A P_B R₀ : H →L[𝕜] H) (n : ℕ) (x : H) :
    altWRDissip P_A P_B R₀ n x =
      (altWRSeq P_A P_B R₀ n).posSqrt
        (altWRProj P_A P_B n ((altWRSeq P_A P_B R₀ n).posSqrt x)) := by
  rfl

/-- Every dissipated term `altWRDissip P_A P_B R₀ n` is nonnegative in the Loewner order. -/
theorem altWRDissip_nonneg {P_A P_B : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (R₀ : H →L[𝕜] H) (n : ℕ) :
    0 ≤ altWRDissip P_A P_B R₀ n :=
  posSqrt_comp_proj_comp_posSqrt_nonneg (isStarProjection_altWRProj hA hB n) _

/-- Step-wise dissipation identity `R_n - R_{n+1} = D_n`. -/
theorem altWRSeq_sub_succ_eq_altWRDissip {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) (n : ℕ) :
    altWRSeq P_A P_B R₀ n - altWRSeq P_A P_B R₀ (n + 1) = altWRDissip P_A P_B R₀ n := by
  rw [altWRSeq_succ, weightedResidual_eq_sub _ (altWRSeq_nonneg hA hB hR₀ n), sub_sub_cancel,
    altWRDissip_def]

/-- Telescoping partial-sum identity `∑_{n < N} D_n = R₀ - R_N`. -/
theorem sum_range_altWRDissip_eq_sub {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) (N : ℕ) :
    ∑ n ∈ Finset.range N, altWRDissip P_A P_B R₀ n = R₀ - altWRSeq P_A P_B R₀ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, ← altWRSeq_sub_succ_eq_altWRDissip hA hB hR₀ N]
      abel

/-- Strong-operator-topology convergence of the partial sums `∑_{n < N} D_n` to
`R₀ - R_∞`. -/
theorem tendsto_sum_range_altWRDissip {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) (x : H) :
    Tendsto (fun N ↦ (∑ n ∈ Finset.range N, altWRDissip P_A P_B R₀ n) x) atTop
      (𝓝 ((R₀ - altWRLimit P_A P_B R₀) x)) := by
  simp_rw [sum_range_altWRDissip_eq_sub hA hB hR₀, sub_apply]
  exact tendsto_const_nhds.sub (tendsto_altWRSeq_altWRLimit hA hB hR₀ x)

/-- Strong-operator-topology convergence of `R_∞ + ∑_{n < N} D_n` to `R₀`. -/
theorem tendsto_add_altWRLimit_sum_range_altWRDissip {P_A P_B R₀ : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) (x : H) :
    Tendsto (fun N ↦ altWRLimit P_A P_B R₀ x +
      (∑ n ∈ Finset.range N, altWRDissip P_A P_B R₀ n) x) atTop (𝓝 (R₀ x)) := by
  have hlim := (tendsto_const_nhds (x := altWRLimit P_A P_B R₀ x)).add
    (tendsto_sum_range_altWRDissip hA hB hR₀ x)
  simpa only [sub_apply, add_sub_cancel] using hlim

/-- Unconditional strong summability (`HasSum`) of the dissipated series `∑_{n=0}^∞ D_n x`
to `(R₀ - R_∞) x`. -/
theorem hasSum_altWRDissip {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) (x : H) :
    HasSum (fun n ↦ altWRDissip P_A P_B R₀ n x) ((R₀ - altWRLimit P_A P_B R₀) x) := by
  have hR₀_sa : IsSelfAdjoint R₀ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hR₀).isSelfAdjoint
  have hbdd : ∀ s : Finset ℕ, ∑ n ∈ s, altWRDissip P_A P_B R₀ n ≤ R₀ := fun s ↦ by
    let N : ℕ := s.sup id + 1
    have hsub : s ⊆ Finset.range N := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    have hle1 : ∑ n ∈ s, altWRDissip P_A P_B R₀ n ≤
        ∑ n ∈ Finset.range N, altWRDissip P_A P_B R₀ n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ altWRDissip_nonneg hA hB R₀ n
    rw [sum_range_altWRDissip_eq_sub hA hB hR₀ N] at hle1
    exact hle1.trans (sub_le_self R₀ (altWRSeq_nonneg hA hB hR₀ N))
  obtain ⟨S, -, -, hS_sum⟩ := ContinuousLinearMap.exists_hasSum_of_nonneg_finset_sum_le
    hR₀_sa (altWRDissip_nonneg hA hB R₀) hbdd
  have hS_lim : Tendsto (fun N ↦ (∑ n ∈ Finset.range N, altWRDissip P_A P_B R₀ n) x)
      atTop (𝓝 (S x)) := by
    simpa only [sum_apply] using (hS_sum x).tendsto_sum_nat
  have hSx : S x = (R₀ - altWRLimit P_A P_B R₀) x :=
    tendsto_nhds_unique hS_lim (tendsto_sum_range_altWRDissip hA hB hR₀ x)
  exact hSx ▸ hS_sum x

/-- Global energy decomposition at the `tsum` level:
`R₀ x = R_∞ x + ∑' n, D_n x` for every `x : H`. -/
theorem init_eq_altWRLimit_add_tsum_altWRDissip {P_A P_B R₀ : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) (x : H) :
    R₀ x = altWRLimit P_A P_B R₀ x + ∑' n, altWRDissip P_A P_B R₀ n x := by
  rw [(hasSum_altWRDissip hA hB hR₀ x).tsum_eq, sub_apply, add_sub_cancel]

/-- **Global energy decomposition**: for `R₀ ≥ 0`, every dissipated term `D_n` is nonnegative,
`R_∞ + ∑_{n < N} D_n` converges strongly to `R₀`, `D_n x` is unconditionally summable to
`(R₀ - R_∞) x`, and `R₀ x = R_∞ x + ∑' n, D_n x` for every `x : H`. -/
theorem hasSum_altWRDissip_eq_init {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    (∀ n, 0 ≤ altWRDissip P_A P_B R₀ n) ∧
      (∀ x, Tendsto (fun N ↦ altWRLimit P_A P_B R₀ x +
        (∑ n ∈ Finset.range N, altWRDissip P_A P_B R₀ n) x) atTop (𝓝 (R₀ x))) ∧
      (∀ x, HasSum (fun n ↦ altWRDissip P_A P_B R₀ n x) ((R₀ - altWRLimit P_A P_B R₀) x)) ∧
      (∀ x, R₀ x = altWRLimit P_A P_B R₀ x + ∑' n, altWRDissip P_A P_B R₀ n x) :=
  ⟨altWRDissip_nonneg hA hB R₀, tendsto_add_altWRLimit_sum_range_altWRDissip hA hB hR₀,
    hasSum_altWRDissip hA hB hR₀, init_eq_altWRLimit_add_tsum_altWRDissip hA hB hR₀⟩

/-- Vanishing-limit criterion (SOT partial-sum form): `R_∞ = 0` if and only if
`∑_{n < N} D_n` converges strongly to `R₀`. -/
theorem altWRLimit_eq_zero_iff_tendsto_sum_altWRDissip {P_A P_B R₀ : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    altWRLimit P_A P_B R₀ = 0 ↔
      ∀ x, Tendsto (fun N ↦ (∑ n ∈ Finset.range N, altWRDissip P_A P_B R₀ n) x) atTop
        (𝓝 (R₀ x)) := by
  constructor
  · intro h x
    simpa only [h, sub_zero] using tendsto_sum_range_altWRDissip hA hB hR₀ x
  · intro h
    ext x
    have hx := tendsto_nhds_unique (tendsto_sum_range_altWRDissip hA hB hR₀ x) (h x)
    rw [sub_apply, sub_eq_self] at hx
    exact hx

/-- Vanishing-limit criterion (`HasSum` form): `R_∞ = 0` if and only if for every `x : H`,
`D_n x` sums to `R₀ x`. -/
theorem altWRLimit_eq_zero_iff_hasSum_altWRDissip {P_A P_B R₀ : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    altWRLimit P_A P_B R₀ = 0 ↔
      ∀ x, HasSum (fun n ↦ altWRDissip P_A P_B R₀ n x) (R₀ x) := by
  constructor
  · intro h x
    simpa only [h, sub_zero] using hasSum_altWRDissip hA hB hR₀ x
  · intro h
    refine (altWRLimit_eq_zero_iff_tendsto_sum_altWRDissip hA hB hR₀).mpr fun x ↦ ?_
    simpa only [sum_apply] using (h x).tendsto_sum_nat

end EnergyDecomposition

end Papers.arxiv_2512_06968
