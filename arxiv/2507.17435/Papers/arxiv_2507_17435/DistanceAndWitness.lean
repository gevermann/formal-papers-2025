module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye-Chao Liu, Jannis Halbey, Sebastian
   Pokutta, Sébastien Designolle, "Unified Toolbox for Multipartite Entanglement Certification",
   arXiv:2507.17435 (v3), https://arxiv.org/abs/2507.17435, DOI:
   https://doi.org/10.1103/tfsh-lwdj. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strict
public import Papers.arxiv_2507_17435.Defs

/-!
# Hilbert-Schmidt Distance Projection and Multipartite Entanglement Witnesses

Squared Hilbert-Schmidt distance objective, unique closest `k`-separable quantum state, first-order
variational and Pythagorean projection inequalities, and canonical Hilbert-Schmidt projection
entanglement witnesses (`arXiv:2507.17435v3`), proved under standard Lean axioms.

## Main declarations

- **Squared Hilbert-Schmidt distance and closest `k`-separable state**: `stateDistSq`,
  `re_trace_conjTranspose_sub_mul_sub_eq_stateDistSq`, `re_trace_sub_mul_sub_eq_stateDistSq`,
  `norm_sub_sq_ge_add_of_re_trace_le_zero`, `strictConvexOn_stateDistSq`, `convexOn_stateDistSq`,
  `sepDistSq`, `existsUnique_closest_kSeparableState`, `closestSeparableState`,
  `stateDistSq_closestSeparableState_eq_sepDistSq`,
  `re_trace_closestSeparableState_sub_mul_le_zero`, `sepDistSq_eq_zero_iff`, and
  `sepDistSq_pos_iff_isKEntangled`.
- **Multipartite entanglement witnesses and canonical projection witness**:
  `IsEntanglementWitness`, `CertifiesKEntanglement`, `CertifiesKEntanglement.isKEntangled`,
  `CertifiesKEntanglement.isEntanglementWitness`, `projectionWitness`,
  `certifiesKEntanglement_projectionWitness`, and `isKEntangled_iff_exists_certifiesKEntanglement`.

## Source correspondence

Read against `LHPD25_v3.tex` (`arXiv:2507.17435v3`):
- Lines 136-138: `IsEntanglementWitness`, `CertifiesKEntanglement`,
  `CertifiesKEntanglement.isKEntangled`, `CertifiesKEntanglement.isEntanglementWitness`, and
  `isKEntangled_iff_exists_certifiesKEntanglement`.
- Lines 178-190 (`\eqref{eq:opt}`): `stateDistSq`, `sepDistSq`, `strictConvexOn_stateDistSq`,
  `existsUnique_closest_kSeparableState`, `closestSeparableState`,
  `stateDistSq_closestSeparableState_eq_sepDistSq`, `sepDistSq_eq_zero_iff`, and
  `sepDistSq_pos_iff_isKEntangled`.
- Lines 241-254: `re_trace_sub_mul_sub_eq_stateDistSq`,
  `norm_sub_sq_ge_add_of_re_trace_le_zero`, and `re_trace_closestSeparableState_sub_mul_le_zero`.
- Lines 301-307: `projectionWitness` and `certifiesKEntanglement_projectionWitness`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_17435

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Squared Hilbert-Schmidt distance objective and closest separable state -/

section DistanceObjective

section GeneralMatrix

variable {m : Type*} [Fintype m]

/-- Half-squared Hilbert-Schmidt (Frobenius) distance objective
`f(ρ, σ) = (1 / 2) * ‖ρ - σ‖ ^ 2`. -/
def stateDistSq (ρ σ : Matrix m m ℂ) : ℝ :=
  (1 / 2 : ℝ) * ‖ρ - σ‖ ^ 2

/-- Definitional equation for `stateDistSq`. -/
theorem stateDistSq_def (ρ σ : Matrix m m ℂ) :
    stateDistSq ρ σ = (1 / 2 : ℝ) * ‖ρ - σ‖ ^ 2 := by rfl

/-- `stateDistSq ρ σ` is nonnegative for all matrices `ρ` and `σ`. -/
theorem stateDistSq_nonneg (ρ σ : Matrix m m ℂ) : 0 ≤ stateDistSq ρ σ := by
  rw [stateDistSq_def]; positivity

/-- `stateDistSq ρ ρ` vanishes. -/
@[simp] theorem stateDistSq_self (ρ : Matrix m m ℂ) : stateDistSq ρ ρ = 0 := by
  simp [stateDistSq_def]

/-- Symmetry of `stateDistSq`. -/
theorem stateDistSq_comm (ρ σ : Matrix m m ℂ) : stateDistSq ρ σ = stateDistSq σ ρ := by
  rw [stateDistSq_def, stateDistSq_def, norm_sub_rev]

/-- `stateDistSq ρ σ = 0` if and only if `ρ = σ`. -/
@[simp] theorem stateDistSq_eq_zero_iff {ρ σ : Matrix m m ℂ} : stateDistSq ρ σ = 0 ↔ ρ = σ := by
  rw [stateDistSq_def, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  norm_num

/-- `0 < stateDistSq ρ σ` if and only if `ρ ≠ σ`. -/
theorem stateDistSq_pos_iff {ρ σ : Matrix m m ℂ} : 0 < stateDistSq ρ σ ↔ ρ ≠ σ := by
  rw [lt_iff_le_and_ne, and_iff_right (stateDistSq_nonneg ρ σ), ne_comm, Ne,
    stateDistSq_eq_zero_iff]

/-- Polarization identity relating the trace inner product `Re Tr((σ - ρ)ᴴ (σ - τ))` to
`stateDistSq`. -/
theorem re_trace_conjTranspose_sub_mul_sub_eq_stateDistSq (ρ σ τ : Matrix m m ℂ) :
    (((σ - ρ)ᴴ * (σ - τ)).trace).re =
      stateDistSq ρ σ + stateDistSq σ τ - stateDistSq ρ τ := by
  have hnsq := norm_sub_sq (𝕜 := ℂ) (σ - ρ) (σ - τ)
  have hsub : (σ - ρ) - (σ - τ) = τ - ρ := by abel
  rw [hsub, norm_sub_rev σ ρ, norm_sub_rev τ ρ,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, RCLike.re_to_complex] at hnsq
  rw [stateDistSq_def, stateDistSq_def, stateDistSq_def]
  linarith

/-- Polarization identity for Hermitian matrices `ρ` and `σ`:
`Re Tr((σ - ρ)(σ - τ)) = f(ρ, σ) + f(σ, τ) - f(ρ, τ)`. -/
theorem re_trace_sub_mul_sub_eq_stateDistSq {ρ σ : Matrix m m ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (τ : Matrix m m ℂ) :
    (((σ - ρ) * (σ - τ)).trace).re =
      stateDistSq ρ σ + stateDistSq σ τ - stateDistSq ρ τ := by
  rw [← (hσ.sub hρ).eq, re_trace_conjTranspose_sub_mul_sub_eq_stateDistSq]

/-- Obtuse-angle Pythagorean inequality in Frobenius norm: if `Re Tr((σ - ρ)ᴴ (σ - τ)) ≤ 0`, then
`‖ρ - σ‖ ^ 2 + ‖σ - τ‖ ^ 2 ≤ ‖ρ - τ‖ ^ 2`. -/
theorem norm_sub_sq_ge_add_of_re_trace_conjTranspose_le_zero {ρ σ τ : Matrix m m ℂ}
    (h : (((σ - ρ)ᴴ * (σ - τ)).trace).re ≤ 0) :
    ‖ρ - σ‖ ^ 2 + ‖σ - τ‖ ^ 2 ≤ ‖ρ - τ‖ ^ 2 := by
  have hpol := re_trace_conjTranspose_sub_mul_sub_eq_stateDistSq ρ σ τ
  rw [stateDistSq_def, stateDistSq_def, stateDistSq_def] at hpol
  linarith

/-- Obtuse-angle Pythagorean inequality for Hermitian `ρ` and `σ`: if
`Re Tr((σ - ρ)(σ - τ)) ≤ 0`, then `‖ρ - σ‖ ^ 2 + ‖σ - τ‖ ^ 2 ≤ ‖ρ - τ‖ ^ 2`. -/
theorem norm_sub_sq_ge_add_of_re_trace_le_zero {ρ σ τ : Matrix m m ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (h : (((σ - ρ) * (σ - τ)).trace).re ≤ 0) :
    ‖ρ - σ‖ ^ 2 + ‖σ - τ‖ ^ 2 ≤ ‖ρ - τ‖ ^ 2 := by
  refine norm_sub_sq_ge_add_of_re_trace_conjTranspose_le_zero ?_
  rwa [(hσ.sub hρ).eq]

/-- The half-squared Hilbert-Schmidt distance `σ ↦ stateDistSq ρ σ` is strictly convex on the
entire matrix space. -/
theorem strictConvexOn_stateDistSq (ρ : Matrix m m ℂ) :
    StrictConvexOn ℝ Set.univ (stateDistSq ρ) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hcomb : ρ - (a • x + b • y) = a • (ρ - x) + b • (ρ - y) := by
    calc
      ρ - (a • x + b • y) = (a + b) • ρ - (a • x + b • y) := by rw [hab, one_smul]
      _ = a • (ρ - x) + b • (ρ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hadd := norm_add_sq (𝕜 := ℂ) (a • (ρ - x)) (b • (ρ - y))
  have hinn : RCLike.re ⟪a • (ρ - x), b • (ρ - y)⟫_ℂ = a * b * RCLike.re ⟪ρ - x, ρ - y⟫_ℂ := by
    simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_smul,
      star_trivial, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, RCLike.re_to_complex,
      Complex.real_smul, Complex.re_ofReal_mul]
    ring
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, hinn] at hadd
  have hdiff := norm_sub_sq (𝕜 := ℂ) (ρ - x) (ρ - y)
  have hxy_sub : (ρ - x) - (ρ - y) = y - x := by abel
  rw [hxy_sub] at hdiff
  have hpos : 0 < a * b * ‖y - x‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)))
  have hident :
      a * ‖ρ - x‖ ^ 2 + b * ‖ρ - y‖ ^ 2 - ‖a • (ρ - x) + b • (ρ - y)‖ ^ 2 =
        a * b * ‖y - x‖ ^ 2 := by
    have ha2 : a - a ^ 2 = a * b := by nlinarith
    have hb2 : b - b ^ 2 = a * b := by nlinarith
    nlinarith [hadd, hdiff, ha2, hb2]
  simp only [stateDistSq_def, smul_eq_mul]
  rw [hcomb]
  linarith

/-- Convexity of `σ ↦ stateDistSq ρ σ` on the entire matrix space. -/
theorem convexOn_stateDistSq (ρ : Matrix m m ℂ) :
    ConvexOn ℝ Set.univ (stateDistSq ρ) :=
  (strictConvexOn_stateDistSq ρ).convexOn

end GeneralMatrix

section MultipartiteProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Minimum half-squared Hilbert-Schmidt distance `f(ρ) = inf_{σ ∈ 𝒮_k} f(ρ, σ)` from `ρ` to the
`k`-separable state set `𝒮_k`. -/
def sepDistSq (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) : ℝ :=
  sInf (stateDistSq ρ '' kSeparableStates α k)

/-- Definitional equation for `sepDistSq`. -/
theorem sepDistSq_def (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    sepDistSq α k ρ = sInf (stateDistSq ρ '' kSeparableStates α k) := by rfl

/-- `sepDistSq α k ρ` is nonnegative. -/
theorem sepDistSq_nonneg (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    0 ≤ sepDistSq α k ρ := by
  rw [sepDistSq_def]
  exact Real.sInf_nonneg fun _ ⟨τ, _, hτ⟩ ↦ hτ ▸ stateDistSq_nonneg ρ τ

/-- Upper bound `sepDistSq α k ρ ≤ stateDistSq ρ σ` for any feasible `σ ∈ kSeparableStates α k`. -/
theorem sepDistSq_le_of_mem {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) {σ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hσ : σ ∈ kSeparableStates α k) :
    sepDistSq α k ρ ≤ stateDistSq ρ σ := by
  rw [sepDistSq_def]
  exact csInf_le ⟨0, fun _ ⟨τ, _, hτ⟩ ↦ hτ ▸ stateDistSq_nonneg ρ τ⟩ ⟨σ, hσ, rfl⟩

/-- Existence and uniqueness of the closest `k`-separable state to `ρ` in Frobenius norm. -/
theorem existsUnique_closest_kSeparableState (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    ∃! σ, σ ∈ kSeparableStates α k ∧ ∀ τ ∈ kSeparableStates α k, ‖ρ - σ‖ ≤ ‖ρ - τ‖ := by
  obtain ⟨σ, hσ_mem, hσ_min⟩ :=
    (isCompact_kSeparableStates α k).exists_isMinOn (nonempty_kSeparableStates α hk)
      (show ContinuousOn (fun τ ↦ ‖ρ - τ‖) (kSeparableStates α k) by fun_prop)
  refine ⟨σ, ⟨hσ_mem, fun τ hτ ↦ hσ_min hτ⟩, ?_⟩
  rintro σ' ⟨hσ'_mem, hσ'_min⟩
  by_contra hne
  have hnorm_eq : ‖ρ - σ'‖ = ‖ρ - σ‖ := le_antisymm (hσ'_min σ hσ_mem) (hσ_min hσ'_mem)
  set mid := (1 / 2 : ℝ) • σ' + (1 / 2 : ℝ) • σ
  have hmid_mem : mid ∈ kSeparableStates α k :=
    (convex_kSeparableStates α k) hσ'_mem hσ_mem (by norm_num) (by norm_num) (by norm_num)
  have hstrict : stateDistSq ρ mid <
      (1 / 2 : ℝ) • stateDistSq ρ σ' + (1 / 2 : ℝ) • stateDistSq ρ σ :=
    (strictConvexOn_stateDistSq ρ).2 (Set.mem_univ σ') (Set.mem_univ σ) hne
      (by norm_num) (by norm_num) (by norm_num)
  have hle : stateDistSq ρ σ ≤ stateDistSq ρ mid := by
    rw [stateDistSq_def, stateDistSq_def]; gcongr; exact hσ_min hmid_mem
  have heq_f : stateDistSq ρ σ' = stateDistSq ρ σ := by
    rw [stateDistSq_def, stateDistSq_def, hnorm_eq]
  simp only [smul_eq_mul, heq_f] at hstrict
  linarith

/-- Unique Frobenius-norm projection of `ρ` onto `kSeparableStates α k` (with fallback `0` when
`kSeparableStates α k` is empty). -/
def closestSeparableState (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) : Matrix (∀ i, α i) (∀ i, α i) ℂ :=
  @dite _ (∃ σ ∈ kSeparableStates α k, ∀ τ ∈ kSeparableStates α k, ‖ρ - σ‖ ≤ ‖ρ - τ‖)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional equation for `closestSeparableState`. -/
theorem closestSeparableState_def (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    closestSeparableState α k ρ =
      @dite _ (∃ σ ∈ kSeparableStates α k, ∀ τ ∈ kSeparableStates α k, ‖ρ - σ‖ ≤ ‖ρ - τ‖)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

/-- For `k ≤ Fintype.card ι` on a nonempty system, `closestSeparableState α k ρ` belongs to
`kSeparableStates α k`. -/
theorem closestSeparableState_mem (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card ι) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    closestSeparableState α k ρ ∈ kSeparableStates α k := by
  obtain ⟨σ, ⟨hσ, hmin⟩, -⟩ := existsUnique_closest_kSeparableState α hk ρ
  rw [closestSeparableState_def]
  split_ifs with hex
  · exact (Classical.choose_spec hex).1
  · exact False.elim (hex ⟨σ, hσ, hmin⟩)

/-- For `k ≤ Fintype.card ι` on a nonempty system, `closestSeparableState α k ρ` is a density
matrix. -/
theorem isDensityMatrix_closestSeparableState (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    (closestSeparableState α k ρ).IsDensityMatrix :=
  isDensityMatrix_of_mem_kSeparableStates (closestSeparableState_mem α hk ρ)

/-- Minimality of `closestSeparableState α k ρ` in Frobenius norm over `kSeparableStates α k`. -/
theorem norm_sub_closestSeparableState_le (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) {τ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hτ : τ ∈ kSeparableStates α k) :
    ‖ρ - closestSeparableState α k ρ‖ ≤ ‖ρ - τ‖ := by
  obtain ⟨σ, ⟨hσ, hmin⟩, -⟩ := existsUnique_closest_kSeparableState α hk ρ
  rw [closestSeparableState_def]
  split_ifs with hex
  · exact (Classical.choose_spec hex).2 τ hτ
  · exact False.elim (hex ⟨σ, hσ, hmin⟩)

/-- Minimality of `closestSeparableState α k ρ` with respect to `stateDistSq`. -/
theorem stateDistSq_closestSeparableState_le (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) {τ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hτ : τ ∈ kSeparableStates α k) :
    stateDistSq ρ (closestSeparableState α k ρ) ≤ stateDistSq ρ τ := by
  rw [stateDistSq_def, stateDistSq_def]; gcongr
  exact norm_sub_closestSeparableState_le α hk ρ hτ

/-- Uniqueness characterization of `closestSeparableState α k ρ`. -/
theorem closestSeparableState_eq_iff (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card ι) (ρ σ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    closestSeparableState α k ρ = σ ↔
      σ ∈ kSeparableStates α k ∧ ∀ τ ∈ kSeparableStates α k, ‖ρ - σ‖ ≤ ‖ρ - τ‖ := by
  obtain ⟨_, _, huniq⟩ := existsUnique_closest_kSeparableState α hk ρ
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl
    exact ⟨closestSeparableState_mem α hk ρ, fun τ hτ ↦ norm_sub_closestSeparableState_le α hk ρ hτ⟩
  · exact (huniq _ ⟨closestSeparableState_mem α hk ρ,
      fun τ hτ ↦ norm_sub_closestSeparableState_le α hk ρ hτ⟩).trans (huniq σ h).symm

/-- Fixed-point property: `closestSeparableState α k ρ = ρ` whenever `ρ ∈ kSeparableStates α k`. -/
theorem closestSeparableState_eq_self {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card ι) {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hρ : ρ ∈ kSeparableStates α k) :
    closestSeparableState α k ρ = ρ :=
  (closestSeparableState_eq_iff α hk ρ ρ).mpr ⟨hρ, fun _ _ ↦ by simp⟩

/-- The closest `k`-separable state attains the infimum `sepDistSq α k ρ`. -/
theorem stateDistSq_closestSeparableState_eq_sepDistSq (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    stateDistSq ρ (closestSeparableState α k ρ) = sepDistSq α k ρ := by
  refine le_antisymm ?_ (sepDistSq_le_of_mem ρ (closestSeparableState_mem α hk ρ))
  rw [sepDistSq_def]
  refine le_csInf ⟨_, closestSeparableState α k ρ, closestSeparableState_mem α hk ρ, rfl⟩ ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact stateDistSq_closestSeparableState_le α hk ρ hτ

/-- First-order variational inequality for the closest `k`-separable state (general matrix `ρ`). -/
theorem re_trace_conjTranspose_closestSeparableState_sub_mul_le_zero (α : ι → Type*)
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) {τ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hτ : τ ∈ kSeparableStates α k) :
    (((closestSeparableState α k ρ - ρ)ᴴ * (closestSeparableState α k ρ - τ)).trace).re ≤ 0 := by
  set σ := closestSeparableState α k ρ
  set p : ℝ := (((σ - ρ)ᴴ * (σ - τ)).trace).re
  set q : ℝ := stateDistSq σ τ
  have hq_nn : 0 ≤ q := stateDistSq_nonneg σ τ
  have hstep : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → p ≤ θ * q := by
    intro θ hθ₀ hθ₁
    set σθ := (1 - θ) • σ + θ • τ
    have hσθ_mem : σθ ∈ kSeparableStates α k :=
      (convex_kSeparableStates α k) (closestSeparableState_mem α hk ρ) hτ
        (sub_nonneg.mpr hθ₁) hθ₀.le (sub_add_cancel 1 θ)
    have hdiff : σ - σθ = θ • (σ - τ) := by
      simp only [σθ, sub_smul, one_smul, smul_sub]; abel
    have hpol := re_trace_conjTranspose_sub_mul_sub_eq_stateDistSq ρ σ σθ
    have hlhs : (((σ - ρ)ᴴ * (σ - σθ)).trace).re = θ * p := by
      rw [hdiff, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    have hdist_θ : stateDistSq σ σθ = θ ^ 2 * q := by
      rw [stateDistSq_def, hdiff, norm_smul, Real.norm_of_nonneg hθ₀.le, mul_pow,
        show q = (1 / 2 : ℝ) * ‖σ - τ‖ ^ 2 from stateDistSq_def σ τ]
      ring
    have hmin : stateDistSq ρ σ ≤ stateDistSq ρ σθ :=
      stateDistSq_closestSeparableState_le α hk ρ hσθ_mem
    have hmul_le : θ * p ≤ θ * (θ * q) := by nlinarith [hpol, hlhs, hdist_θ, hmin]
    exact le_of_mul_le_mul_left hmul_le hθ₀
  by_contra hp_neg
  push Not at hp_neg
  have hq_pos : 0 < q := by
    rcases hq_nn.eq_or_lt with hq0 | hq_pos
    · linarith [hstep 1 zero_lt_one le_rfl, hq0]
    · exact hq_pos
  set θ₀ : ℝ := min 1 (p / (2 * q))
  have hθ₀_pos : 0 < θ₀ := lt_min zero_lt_one (div_pos hp_neg (by positivity))
  have hθ₀_le_one : θ₀ ≤ 1 := min_le_left _ _
  have hθ₀_q : θ₀ * q ≤ p / 2 := by
    calc
      θ₀ * q ≤ (p / (2 * q)) * q := mul_le_mul_of_nonneg_right (min_le_right _ _) hq_nn
      _ = p / 2 := by field_simp [hq_pos.ne']
  linarith [hstep θ₀ hθ₀_pos hθ₀_le_one, hθ₀_q]

/-- First-order variational inequality for the closest `k`-separable state to a Hermitian matrix
`ρ`: `Re Tr((σ* - ρ)(σ* - τ)) ≤ 0` for all `τ ∈ 𝒮_k`. -/
theorem re_trace_closestSeparableState_sub_mul_le_zero (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι)
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsHermitian)
    {τ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hτ : τ ∈ kSeparableStates α k) :
    (((closestSeparableState α k ρ - ρ) * (closestSeparableState α k ρ - τ)).trace).re ≤ 0 := by
  rw [← (((isDensityMatrix_closestSeparableState α hk ρ).isHermitian).sub hρ).eq]
  exact re_trace_conjTranspose_closestSeparableState_sub_mul_le_zero α hk ρ hτ

/-- Hilbert-space projection Pythagorean inequality onto `kSeparableStates α k`:
`‖ρ - σ*‖ ^ 2 + ‖σ* - τ‖ ^ 2 ≤ ‖ρ - τ‖ ^ 2` for every `τ ∈ 𝒮_k`. -/
theorem norm_sub_closestSeparableState_sq_add_le (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) {τ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hτ : τ ∈ kSeparableStates α k) :
    ‖ρ - closestSeparableState α k ρ‖ ^ 2 +
      ‖closestSeparableState α k ρ - τ‖ ^ 2 ≤ ‖ρ - τ‖ ^ 2 :=
  norm_sub_sq_ge_add_of_re_trace_conjTranspose_le_zero
    (re_trace_conjTranspose_closestSeparableState_sub_mul_le_zero α hk ρ hτ)

/-- The squared distance `sepDistSq α k ρ` vanishes if and only if `ρ ∈ 𝒮_k`. -/
@[simp] theorem sepDistSq_eq_zero_iff (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card ι) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    sepDistSq α k ρ = 0 ↔ ρ ∈ kSeparableStates α k := by
  rw [← stateDistSq_closestSeparableState_eq_sepDistSq α hk ρ, stateDistSq_eq_zero_iff]
  exact ⟨fun h ↦ h ▸ closestSeparableState_mem α hk ρ,
    fun h ↦ (closestSeparableState_eq_self hk h).symm⟩

/-- For a density matrix `ρ`, `0 < sepDistSq α k ρ` holds if and only if `ρ` is `k`-entangled. -/
theorem sepDistSq_pos_iff_isKEntangled {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card ι) {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    0 < sepDistSq α k ρ ↔ IsKEntangled α k ρ := by
  rw [lt_iff_le_and_ne, and_iff_right (sepDistSq_nonneg α k ρ), ne_comm, Ne,
    sepDistSq_eq_zero_iff α hk ρ, isKEntangled_iff]
  exact ⟨fun h ↦ ⟨hρ, h⟩, fun h ↦ h.2⟩

end MultipartiteProjection

end DistanceObjective

/-! ### 2. Entanglement witnesses and canonical Hilbert-Schmidt projection witness -/

section EntanglementWitnesses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Hermitian operator `W` is a `k`-entanglement witness if `Re Tr(W σ) ≥ 0` for all `σ ∈ 𝒮_k`
and `Re Tr(W ρ) < 0` for at least one quantum state `ρ`. -/
def IsEntanglementWitness (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (W : Matrix (∀ i, α i) (∀ i, α i) ℂ) : Prop :=
  W.IsHermitian ∧ (∀ σ ∈ kSeparableStates α k, 0 ≤ ((W * σ).trace).re) ∧
    ∃ ρ, ρ.IsDensityMatrix ∧ ((W * ρ).trace).re < 0

/-- Definitional equation for `IsEntanglementWitness`. -/
theorem isEntanglementWitness_def (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (W : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    IsEntanglementWitness α k W =
      (W.IsHermitian ∧ (∀ σ ∈ kSeparableStates α k, 0 ≤ ((W * σ).trace).re) ∧
        ∃ ρ, ρ.IsDensityMatrix ∧ ((W * ρ).trace).re < 0) := by rfl

/-- Characterization of `IsEntanglementWitness`. -/
theorem isEntanglementWitness_iff {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {W : Matrix (∀ i, α i) (∀ i, α i) ℂ} :
    IsEntanglementWitness α k W ↔
      W.IsHermitian ∧ (∀ σ ∈ kSeparableStates α k, 0 ≤ ((W * σ).trace).re) ∧
        ∃ ρ, ρ.IsDensityMatrix ∧ ((W * ρ).trace).re < 0 := by rfl

/-- Operator `W` certifies `k`-entanglement of `ρ` if `W` is Hermitian, nonnegative in expectation
on all `k`-separable states, and strictly negative in expectation on `ρ`. -/
def CertifiesKEntanglement (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (W ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) : Prop :=
  W.IsHermitian ∧ (∀ σ ∈ kSeparableStates α k, 0 ≤ ((W * σ).trace).re) ∧
    ((W * ρ).trace).re < 0

/-- Definitional equation for `CertifiesKEntanglement`. -/
theorem certifiesKEntanglement_def (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (W ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    CertifiesKEntanglement α k W ρ =
      (W.IsHermitian ∧ (∀ σ ∈ kSeparableStates α k, 0 ≤ ((W * σ).trace).re) ∧
        ((W * ρ).trace).re < 0) := by rfl

/-- Characterization of `CertifiesKEntanglement`. -/
theorem certifiesKEntanglement_iff {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {W ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} :
    CertifiesKEntanglement α k W ρ ↔
      W.IsHermitian ∧ (∀ σ ∈ kSeparableStates α k, 0 ≤ ((W * σ).trace).re) ∧
        ((W * ρ).trace).re < 0 := by rfl

/-- Hermiticity of an operator certifying `k`-entanglement. -/
theorem CertifiesKEntanglement.isHermitian {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {W ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hW : CertifiesKEntanglement α k W ρ) :
    W.IsHermitian :=
  (certifiesKEntanglement_iff.mp hW).1

/-- Nonnegative expectation `0 ≤ Re Tr(W σ)` of a certifying operator on every `σ ∈ 𝒮_k`. -/
theorem CertifiesKEntanglement.re_trace_mul_nonneg {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {W ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hW : CertifiesKEntanglement α k W ρ)
    {σ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hσ : σ ∈ kSeparableStates α k) :
    0 ≤ ((W * σ).trace).re :=
  (certifiesKEntanglement_iff.mp hW).2.1 σ hσ

/-- Strict negative expectation `Re Tr(W ρ) < 0` of a certifying operator on `ρ`. -/
theorem CertifiesKEntanglement.re_trace_mul_lt_zero {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {W ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hW : CertifiesKEntanglement α k W ρ) :
    ((W * ρ).trace).re < 0 :=
  (certifiesKEntanglement_iff.mp hW).2.2

/-- Witness soundness: if `W` certifies `k`-entanglement of a density matrix `ρ`, then `ρ` is
`k`-entangled. -/
theorem CertifiesKEntanglement.isKEntangled {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {W ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hW : CertifiesKEntanglement α k W ρ)
    (hρ : ρ.IsDensityMatrix) :
    IsKEntangled α k ρ :=
  isKEntangled_iff.mpr ⟨hρ, fun hmem ↦ (hW.re_trace_mul_nonneg hmem).not_gt hW.re_trace_mul_lt_zero⟩

/-- Any operator `W` that certifies `k`-entanglement of a density matrix `ρ` is a `k`-entanglement
witness. -/
theorem CertifiesKEntanglement.isEntanglementWitness {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {W ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hW : CertifiesKEntanglement α k W ρ)
    (hρ : ρ.IsDensityMatrix) :
    IsEntanglementWitness α k W :=
  isEntanglementWitness_iff.mpr ⟨hW.isHermitian, fun _ hσ ↦ hW.re_trace_mul_nonneg hσ,
    ρ, hρ, hW.re_trace_mul_lt_zero⟩

/-- Canonical Hilbert-Schmidt projection entanglement witness
`W = σ - ρ + Re Tr[σ (ρ - σ)] • 1`, where `σ = closestSeparableState α k ρ` is the closest
`k`-separable state to `ρ`. -/
def projectionWitness (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) : Matrix (∀ i, α i) (∀ i, α i) ℂ :=
  closestSeparableState α k ρ - ρ +
    (((closestSeparableState α k ρ * (ρ - closestSeparableState α k ρ)).trace).re : ℝ) • 1

/-- Definitional equation for `projectionWitness`. -/
theorem projectionWitness_def (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (k : ℕ) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    projectionWitness α k ρ =
      closestSeparableState α k ρ - ρ +
        (((closestSeparableState α k ρ * (ρ - closestSeparableState α k ρ)).trace).re : ℝ) • 1 :=
  by rfl

/-- Matrix entry `(x, y)` of `projectionWitness α k ρ`. -/
@[simp] theorem projectionWitness_apply (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (k : ℕ) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) (x y : ∀ i, α i) :
    projectionWitness α k ρ x y =
      closestSeparableState α k ρ x y - ρ x y +
        (((closestSeparableState α k ρ * (ρ - closestSeparableState α k ρ)).trace).re : ℝ) •
          (1 : Matrix (∀ i, α i) (∀ i, α i) ℂ) x y := by rfl

private lemma isHermitian_real_smul_one {m : Type*} [DecidableEq m] (r : ℝ) :
    (r • (1 : Matrix m m ℂ)).IsHermitian := by
  ext x y
  by_cases hxy : x = y <;> simp [hxy, eq_comm]

/-- For a Hermitian operator `ρ` on a nonempty system (`k ≤ Fintype.card ι`),
`projectionWitness α k ρ` is Hermitian. -/
theorem isHermitian_projectionWitness (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι)
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsHermitian) :
    (projectionWitness α k ρ).IsHermitian := by
  rw [projectionWitness_def]
  exact (((isDensityMatrix_closestSeparableState α hk ρ).isHermitian).sub hρ).add
    (isHermitian_real_smul_one _)

/-- Expectation identity for `projectionWitness α k ρ` on any unit-trace operator `τ`:
`Re Tr(W τ) = - Re Tr((σ - ρ)(σ - τ))`, where `σ = closestSeparableState α k ρ`. -/
theorem re_trace_projectionWitness_mul_of_trace_eq_one (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (k : ℕ) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    {τ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hτ : τ.trace = 1) :
    ((projectionWitness α k ρ * τ).trace).re =
      -(((closestSeparableState α k ρ - ρ) * (closestSeparableState α k ρ - τ)).trace).re := by
  set σ := closestSeparableState α k ρ
  set r : ℝ := ((σ * (ρ - σ)).trace).re
  have hmul : projectionWitness α k ρ * τ = (σ - ρ) * τ + r • τ := by
    rw [projectionWitness_def, add_mul, smul_mul_assoc, one_mul]
  have hshift : r = -(((σ - ρ) * σ).trace).re := by
    have hcomm : (σ * (ρ - σ)).trace = -((σ - ρ) * σ).trace := by
      rw [Matrix.trace_mul_comm, show ρ - σ = -(σ - ρ) by abel, neg_mul, Matrix.trace_neg]
    simpa [r] using congrArg Complex.re hcomm
  have hdiff : (σ - ρ) * (σ - τ) = (σ - ρ) * σ - (σ - ρ) * τ := mul_sub (σ - ρ) σ τ
  rw [hmul, Matrix.trace_add, Matrix.trace_smul, hτ, Complex.real_smul, mul_one,
    Complex.add_re, Complex.ofReal_re, hshift, hdiff, Matrix.trace_sub, Complex.sub_re]
  ring

/-- On any density matrix `ρ` (`k ≤ Fintype.card ι`), the expectation of `projectionWitness α k ρ`
equals `- ‖closestSeparableState α k ρ - ρ‖ ^ 2`. -/
theorem re_trace_projectionWitness_mul_self (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι)
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsDensityMatrix) :
    ((projectionWitness α k ρ * ρ).trace).re = -‖closestSeparableState α k ρ - ρ‖ ^ 2 := by
  rw [re_trace_projectionWitness_mul_of_trace_eq_one α k ρ hρ.trace]
  set σ := closestSeparableState α k ρ
  have hsub_herm : (σ - ρ).IsHermitian :=
    (isDensityMatrix_closestSeparableState α hk ρ).isHermitian.sub hρ.isHermitian
  have hnorm := norm_sq_eq_re_inner (𝕜 := ℂ) (σ - ρ)
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hsub_herm.eq,
    RCLike.re_to_complex] at hnorm
  linarith

/-- For any `k`-entangled state `ρ` with `k ≤ Fintype.card ι`, the canonical projection operator
`projectionWitness α k ρ` certifies `k`-entanglement of `ρ`. -/
theorem certifiesKEntanglement_projectionWitness {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {k : ℕ} {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hEnt : IsKEntangled α k ρ) (hk : k ≤ Fintype.card ι) :
    CertifiesKEntanglement α k (projectionWitness α k ρ) ρ := by
  have hρ : ρ.IsDensityMatrix := hEnt.isDensityMatrix
  obtain ⟨x₀⟩ := hρ.nonempty
  have : ∀ i, Nonempty (α i) := fun i ↦ ⟨x₀ i⟩
  refine certifiesKEntanglement_iff.mpr ⟨isHermitian_projectionWitness α hk hρ.isHermitian,
    fun τ hτ ↦ ?_, ?_⟩
  · rw [re_trace_projectionWitness_mul_of_trace_eq_one α k ρ
      (isDensityMatrix_of_mem_kSeparableStates hτ).trace]
    linarith [re_trace_closestSeparableState_sub_mul_le_zero α hk hρ.isHermitian hτ]
  · rw [re_trace_projectionWitness_mul_self α hk hρ]
    have hne : closestSeparableState α k ρ - ρ ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hEnt.not_mem_kSeparableStates (h ▸ closestSeparableState_mem α hk ρ)
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hne)]

/-- For any `k`-entangled state `ρ` with `k ≤ Fintype.card ι`, `projectionWitness α k ρ` is a
`k`-entanglement witness. -/
theorem isEntanglementWitness_projectionWitness {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {k : ℕ} {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    (hEnt : IsKEntangled α k ρ) (hk : k ≤ Fintype.card ι) :
    IsEntanglementWitness α k (projectionWitness α k ρ) :=
  (certifiesKEntanglement_projectionWitness hEnt hk).isEntanglementWitness hEnt.isDensityMatrix

/-- Entanglement witness completeness: for `k ≤ Fintype.card ι`, a density matrix `ρ` is
`k`-entangled if and only if there exists a Hermitian witness `W` certifying `k`-entanglement of
`ρ`. -/
theorem isKEntangled_iff_exists_certifiesKEntanglement {α : ι → Type*} [∀ i, Fintype (α i)]
    {k : ℕ} {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsDensityMatrix)
    (hk : k ≤ Fintype.card ι) :
    IsKEntangled α k ρ ↔ ∃ W, CertifiesKEntanglement α k W ρ := by
  refine ⟨fun hEnt ↦ ?_, fun ⟨W, hW⟩ ↦ hW.isKEntangled hρ⟩
  classical
  exact ⟨projectionWitness α k ρ, certifiesKEntanglement_projectionWitness hEnt hk⟩

end EntanglementWitnesses

end Papers.arxiv_2507_17435
