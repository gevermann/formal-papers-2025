module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya V. Marmary, Christian Grussler,
   "Tractable Downfall of Basis Pursuit in Structured Sparse Optimization", arXiv:2503.19126,
   https://arxiv.org/abs/2503.19126, DOI: https://doi.org/10.1137/25m178122x. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_19126/README.md.
-/

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Sparse Optimization Carriers and Dual Approximation Theory (arXiv:2503.19126)

Formalization of finite-dimensional sparse optimization carriers ($\ell_0$ count, $\ell_1$ and
$\ell_\infty$ norms, and primal optimality predicates for $(\ell_0)$ and Basis Pursuit `(BP)`)
together with dual seminorms, vector alignment, the Hahn–Banach dual approximation theorem, and
the $\ell_1$/$\ell_\infty$ optimality characterization of `(BP)` from Marmary and Grussler
(arXiv:2503.19126).

## Main declarations

- `Papers.arxiv_2503_19126.vecL0Count`, `Papers.arxiv_2503_19126.vecL1Norm`,
  `Papers.arxiv_2503_19126.l1Seminorm`, `Papers.arxiv_2503_19126.vecLInfNorm`,
  `Papers.arxiv_2503_19126.IsL0Minimizer`, `Papers.arxiv_2503_19126.IsBPMinimizer`:
  $\ell_0$/$\ell_1$/$\ell_\infty$ functionals and optimality predicates for `(\ell_0)` and `(BP)`.
- `Papers.arxiv_2503_19126.dualSeminorm`, `Papers.arxiv_2503_19126.IsAlignedWith`,
  `Papers.arxiv_2503_19126.dualSeminorm_l1Seminorm`,
  `Papers.arxiv_2503_19126.dual_approx_min_eq_max`,
  `Papers.arxiv_2503_19126.sInf_primal_eq_sSup_dual`,
  `Papers.arxiv_2503_19126.isAlignedWith_of_primal_min_dual_max`,
  `Papers.arxiv_2503_19126.isBPMinimizer_iff_exists_dual_aligned`: dual seminorms, Hahn–Banach
  strong duality, primal–dual alignment, and `(BP)` optimality characterization.

## Source correspondence

- `\label{eq:ell_0}`, `\label{eq:ell_1}` (`sec_intro.tex`): `vecL0Count`,
  `sum_abs_sign_eq_vecL0Count`, `vecL1Norm`, `l1Seminorm`, `vecLInfNorm`, `IsL0Minimizer`,
  `IsBPMinimizer`.
- `\label[proposition]{lem:opt_cond}` (`sec_prelim.tex:37–45`, `sec_appendix.tex:3–7`):
  `dualSeminorm`, `dualSeminorm_l1Seminorm`, `IsAlignedWith`, `dual_approx_min_eq_max`,
  `sInf_primal_eq_sSup_dual`, `isAlignedWith_of_primal_min_dual_max`,
  `isBPMinimizer_iff_exists_dual_aligned`.

## Formalization Notes

None.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2503_19126

open Matrix

/-! ### Section 1: Sparse Optimization Carriers -/

section SparseCarriers

/-- Number of nonzero coordinates (`ℓ_0` count) of a finite-dimensional vector `u : Fin n → R`. -/
noncomputable def vecL0Count {n : ℕ} {R : Type*} [Zero R] (u : Fin n → R) : ℕ := by
  classical exact (Finset.univ.filter fun i ↦ u i ≠ 0).card

/-- Definitional unfolding of `vecL0Count` with respect to any decidable predicate. -/
theorem vecL0Count_def {n : ℕ} {R : Type*} [Zero R] (u : Fin n → R)
    [DecidablePred fun i : Fin n ↦ u i ≠ 0] :
    vecL0Count u = (Finset.univ.filter fun i ↦ u i ≠ 0).card := by
  classical
  rw [vecL0Count]
  convert rfl

/-- The `ℓ_0` count of the zero vector is `0`. -/
@[simp, grind =] theorem vecL0Count_zero {n : ℕ} {R : Type*} [Zero R] :
    vecL0Count (0 : Fin n → R) = 0 := by
  classical simp [vecL0Count]

/-- A vector has `ℓ_0` count `0` if and only if it is the zero vector. -/
theorem vecL0Count_eq_zero_iff {n : ℕ} {R : Type*} [Zero R] (u : Fin n → R) :
    vecL0Count u = 0 ↔ u = 0 := by
  classical
  rw [vecL0Count, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h ↦ funext fun i ↦ by_contra fun hi ↦ h (Finset.mem_univ i) hi,
    fun h ↦ h ▸ fun _ _ hi ↦ hi rfl⟩

/-- Negation preserves the `ℓ_0` count. -/
@[simp, grind =] theorem vecL0Count_neg {n : ℕ} {R : Type*} [AddGroup R] (u : Fin n → R) :
    vecL0Count (-u) = vecL0Count u := by
  classical
  rw [vecL0Count, vecL0Count]
  congr 1
  ext i
  simp

/-- Subadditivity of `vecL0Count` under vector addition. -/
theorem vecL0Count_add_le {n : ℕ} {R : Type*} [AddZeroClass R] (u v : Fin n → R) :
    vecL0Count (u + v) ≤ vecL0Count u + vecL0Count v := by
  classical
  rw [vecL0Count, vecL0Count, vecL0Count]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  rw [Finset.mem_filter] at hi
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  by_contra h
  push Not at h
  exact hi.2 (by simp [h.1 (Finset.mem_univ i), h.2 (Finset.mem_univ i)])

/-- Subadditivity of `vecL0Count` under vector subtraction. -/
theorem vecL0Count_sub_le {n : ℕ} {R : Type*} [AddGroup R] (u v : Fin n → R) :
    vecL0Count (u - v) ≤ vecL0Count u + vecL0Count v := by
  rw [sub_eq_add_neg]
  simpa only [vecL0Count_neg] using vecL0Count_add_le u (-v)

/-- Equivalence between `∑ i, |Real.sign (u i)|` and `(vecL0Count u : ℝ)`. -/
theorem sum_abs_sign_eq_vecL0Count {n : ℕ} (u : Fin n → ℝ) :
    ∑ i : Fin n, |Real.sign (u i)| = (vecL0Count u : ℝ) := by
  classical
  rw [vecL0Count_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : u i = 0
  · simp [hi]
  · rcases Real.sign_apply_eq_of_ne_zero (u i) hi with hs | hs <;> simp [hi, hs]

/-- Coordinate `ℓ_1` norm `‖u‖₁ = ∑ i, |u i|` on `Fin n → ℝ`. -/
noncomputable def vecL1Norm {n : ℕ} (u : Fin n → ℝ) : ℝ := ∑ i : Fin n, |u i|

/-- Definitional unfolding of `vecL1Norm`. -/
theorem vecL1Norm_def {n : ℕ} (u : Fin n → ℝ) : vecL1Norm u = ∑ i : Fin n, |u i| := by rfl

/-- The `ℓ_1` norm of the zero vector is `0`. -/
@[simp, grind =] theorem vecL1Norm_zero {n : ℕ} : vecL1Norm (0 : Fin n → ℝ) = 0 := by
  simp [vecL1Norm]

/-- The `ℓ_1` norm is always nonnegative. -/
theorem vecL1Norm_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ vecL1Norm u :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The `ℓ_1` norm vanishes if and only if the vector is zero. -/
theorem vecL1Norm_eq_zero_iff {n : ℕ} (u : Fin n → ℝ) : vecL1Norm u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ abs_eq_zero.mp ?_, fun h ↦ h ▸ vecL1Norm_zero⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (u j)).mp h i (Finset.mem_univ i)

/-- Triangle inequality for `vecL1Norm`. -/
theorem vecL1Norm_add_le {n : ℕ} (u v : Fin n → ℝ) :
    vecL1Norm (u + v) ≤ vecL1Norm u + vecL1Norm v := by
  rw [vecL1Norm, vecL1Norm, vecL1Norm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)

/-- Absolute homogeneity of `vecL1Norm` under scalar multiplication. -/
@[simp, grind =] theorem vecL1Norm_smul {n : ℕ} (c : ℝ) (u : Fin n → ℝ) :
    vecL1Norm (c • u) = |c| * vecL1Norm u := by
  simp [vecL1Norm, abs_mul, Finset.mul_sum]

/-- The `ℓ_1` norm bundled as a `Seminorm ℝ (Fin n → ℝ)`. -/
noncomputable def l1Seminorm (n : ℕ) : Seminorm ℝ (Fin n → ℝ) :=
  Seminorm.of vecL1Norm vecL1Norm_add_le fun c u ↦ by simp [Real.norm_eq_abs]

/-- Pointwise evaluation of `l1Seminorm` equals `vecL1Norm`. -/
@[simp, grind =] theorem l1Seminorm_apply (n : ℕ) (u : Fin n → ℝ) :
    l1Seminorm n u = vecL1Norm u := by rfl

/-- Coordinate `ℓ_∞` norm `‖u‖` on `Fin n → ℝ`. -/
noncomputable def vecLInfNorm {n : ℕ} (u : Fin n → ℝ) : ℝ := ‖u‖

/-- Definitional unfolding of `vecLInfNorm`. -/
theorem vecLInfNorm_def {n : ℕ} (u : Fin n → ℝ) : vecLInfNorm u = ‖u‖ := by rfl

/-- The `ℓ_∞` norm of the zero vector is `0`. -/
@[simp, grind =] theorem vecLInfNorm_zero {n : ℕ} : vecLInfNorm (0 : Fin n → ℝ) = 0 := by
  simp [vecLInfNorm]

/-- The `ℓ_∞` norm is always nonnegative. -/
theorem vecLInfNorm_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ vecLInfNorm u := norm_nonneg u

/-- Every coordinate magnitude is bounded above by `vecLInfNorm`. -/
theorem abs_apply_le_vecLInfNorm {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : |u i| ≤ vecLInfNorm u :=
  norm_le_pi_norm u i

/-- Characterization of `vecLInfNorm u ≤ C` for nonnegative `C`. -/
theorem vecLInfNorm_le_iff {n : ℕ} {u : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    vecLInfNorm u ≤ C ↔ ∀ i : Fin n, |u i| ≤ C := by
  rw [vecLInfNorm_def, pi_norm_le_iff_of_nonneg hC]
  simp only [Real.norm_eq_abs]

/-- For nonempty index type `[NeZero n]`, `vecLInfNorm u` is the maximum of `|u i|`. -/
theorem vecLInfNorm_eq_sup' {n : ℕ} [NeZero n] (u : Fin n → ℝ) :
    vecLInfNorm u = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |u i| := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ abs_apply_le_vecLInfNorm u i)
  have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ |u i| :=
    (abs_nonneg (u 0)).trans (Finset.le_sup' (fun i : Fin n ↦ |u i|) (Finset.mem_univ 0))
  exact (vecLInfNorm_le_iff hnonneg).mpr fun i ↦
    Finset.le_sup' (fun j : Fin n ↦ |u j|) (Finset.mem_univ i)

/-- For `1 ≤ n`, `vecLInfNorm u` is the maximum of `|u i|`. -/
theorem vecLInfNorm_eq_sup'_of_pos {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℝ) :
    vecLInfNorm u = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ |u i| := by
  have : NeZero n := ⟨by omega⟩
  rw [vecLInfNorm_eq_sup']

/-- `uStar` solves the `ℓ_0` minimization problem `min { ‖u‖₀ | V *ᵥ u = y }`. -/
def IsL0Minimizer {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (uStar : Fin n → ℝ) : Prop :=
  V *ᵥ uStar = y ∧ ∀ u : Fin n → ℝ, V *ᵥ u = y → vecL0Count uStar ≤ vecL0Count u

/-- Definitional unfolding of `IsL0Minimizer`. -/
theorem isL0Minimizer_def {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (uStar : Fin n → ℝ) :
    IsL0Minimizer V y uStar ↔
      V *ᵥ uStar = y ∧ ∀ u : Fin n → ℝ, V *ᵥ u = y → vecL0Count uStar ≤ vecL0Count u :=
  Iff.rfl

/-- Characterization of `IsL0Minimizer`. -/
@[simp, grind =] theorem isL0Minimizer_iff {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (uStar : Fin n → ℝ) :
    IsL0Minimizer V y uStar ↔
      V *ᵥ uStar = y ∧ ∀ u : Fin n → ℝ, V *ᵥ u = y → vecL0Count uStar ≤ vecL0Count u :=
  Iff.rfl

/-- `uStar` solves the Basis Pursuit problem `(BP)` `min { ‖u‖₁ | V *ᵥ u = y }`. -/
def IsBPMinimizer {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (uStar : Fin n → ℝ) : Prop :=
  V *ᵥ uStar = y ∧ ∀ u : Fin n → ℝ, V *ᵥ u = y → vecL1Norm uStar ≤ vecL1Norm u

/-- Definitional unfolding of `IsBPMinimizer`. -/
theorem isBPMinimizer_def {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (uStar : Fin n → ℝ) :
    IsBPMinimizer V y uStar ↔
      V *ᵥ uStar = y ∧ ∀ u : Fin n → ℝ, V *ᵥ u = y → vecL1Norm uStar ≤ vecL1Norm u :=
  Iff.rfl

/-- Characterization of `IsBPMinimizer`. -/
@[simp, grind =] theorem isBPMinimizer_iff {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (uStar : Fin n → ℝ) :
    IsBPMinimizer V y uStar ↔
      V *ᵥ uStar = y ∧ ∀ u : Fin n → ℝ, V *ᵥ u = y → vecL1Norm uStar ≤ vecL1Norm u :=
  Iff.rfl

end SparseCarriers

/-! ### Section 2: Dual Norm, Vector Alignment, and Dual Approximation Theorem -/

section DualApproximation

/-- Dual seminorm `p*(x) = sup { x ⬝ᵥ d | p d ≤ 1 }` of a seminorm `p` on `Fin n → ℝ`. -/
noncomputable def dualSeminorm {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ d : Fin n → ℝ, p d ≤ 1 ∧ r = x ⬝ᵥ d }

/-- Definitional unfolding of `dualSeminorm`. -/
theorem dualSeminorm_def {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    dualSeminorm p x = sSup { r : ℝ | ∃ d : Fin n → ℝ, p d ≤ 1 ∧ r = x ⬝ᵥ d } := by rfl

private lemma pi_eq_sum_smul_single {n : ℕ} (u : Fin n → ℝ) :
    u = ∑ i : Fin n, u i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma seminorm_sum_le {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) (s : Finset (Fin n))
    (f : Fin n → Fin n → ℝ) : p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add p _ _).trans (add_le_add le_rfl ih)

/-- Every seminorm on `Fin n → ℝ` is continuous. -/
theorem continuous_of_seminorm {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) : Continuous p := by
  let C : ℝ≥0 := ⟨∑ i : Fin n, p (Pi.single i (1 : ℝ)),
    Finset.sum_nonneg fun _ _ ↦ apply_nonneg p _⟩
  have hle : p ≤ C • normSeminorm ℝ (Fin n → ℝ) := fun u ↦ by
    calc p u
        = p (∑ i : Fin n, u i • Pi.single i (1 : ℝ)) := by
            conv_lhs => rw [pi_eq_sum_smul_single u]
      _ ≤ ∑ i : Fin n, p (u i • Pi.single i (1 : ℝ)) := seminorm_sum_le p _ _
      _ = ∑ i : Fin n, |u i| * p (Pi.single i (1 : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul_eq_mul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin n, ‖u‖ * p (Pi.single i (1 : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (norm_le_pi_norm u i) (apply_nonneg p _)
      _ = (C • normSeminorm ℝ (Fin n → ℝ)) u := by
            change ∑ i : Fin n, ‖u‖ * p (Pi.single i (1 : ℝ)) =
              (C : ℝ) * ‖u‖
            rw [← Finset.mul_sum, mul_comm]
            rfl
  exact Seminorm.continuous_of_le (continuous_norm.const_smul (C : ℝ)) hle

/-- Every positive-definite seminorm `p` on `Fin n → ℝ` dominates a positive multiple of `‖·‖`. -/
theorem exists_pos_mul_norm_le_of_eq_zero_imp {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ))
    (hp : ∀ u, p u = 0 → u = 0) :
    ∃ c > 0, ∀ d : Fin n → ℝ, c * ‖d‖ ≤ p d := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, one_pos, fun d ↦ ?_⟩
    have hd : d = 0 := Subsingleton.elim d 0
    rw [hd, norm_zero, mul_zero]
    exact apply_nonneg p 0
  · have : NeZero n := ⟨hn⟩
    have hsne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨d₀, hd₀_mem, hd₀_min⟩ :=
      (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hsne
        (continuous_of_seminorm p).continuousOn
    have hd₀_norm : ‖d₀‖ = 1 := mem_sphere_zero_iff_norm.mp hd₀_mem
    have hd₀_ne : d₀ ≠ 0 := fun h ↦ by simp [h] at hd₀_norm
    have hc_pos : 0 < p d₀ :=
      lt_of_le_of_ne (apply_nonneg p d₀) (Ne.symm fun h ↦ hd₀_ne (hp d₀ h))
    refine ⟨p d₀, hc_pos, fun d ↦ ?_⟩
    by_cases hd : d = 0
    · simp [hd]
    · have hnd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
      have hunit : (‖d‖⁻¹ • d) ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnd_pos,
          inv_mul_cancel₀ hnd_pos.ne']
      have hle : p d₀ ≤ p (‖d‖⁻¹ • d) := hd₀_min hunit
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hnd_pos] at hle
      calc p d₀ * ‖d‖
          ≤ (‖d‖⁻¹ * p d) * ‖d‖ := mul_le_mul_of_nonneg_right hle hnd_pos.le
        _ = p d := by field_simp [hnd_pos.ne']

/-- The unit ball `{ d | p d ≤ 1 }` of a positive-definite seminorm on `Fin n → ℝ` is compact. -/
theorem isCompact_seminorm_unitBall {n : ℕ} {p : Seminorm ℝ (Fin n → ℝ)}
    (hp : ∀ u, p u = 0 → u = 0) :
    IsCompact { d : Fin n → ℝ | p d ≤ 1 } := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_le_of_eq_zero_imp p hp
  have hclosed : IsClosed { d : Fin n → ℝ | p d ≤ 1 } :=
    isClosed_le (continuous_of_seminorm p) continuous_const
  have hsub : { d : Fin n → ℝ | p d ≤ 1 } ⊆ Metric.closedBall (0 : Fin n → ℝ) (1 / c) := by
    intro d hd
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_div_iff₀' hc_pos).mpr ((hc d).trans hd)
  exact (isCompact_closedBall (0 : Fin n → ℝ) (1 / c)).of_isClosed_subset hclosed hsub

/-- The set defining `dualSeminorm p x` is always nonempty (`0` belongs to its image). -/
theorem dualSeminorm_set_nonempty {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    { r : ℝ | ∃ d : Fin n → ℝ, p d ≤ 1 ∧ r = x ⬝ᵥ d }.Nonempty :=
  ⟨0, 0, by simp, by simp⟩

/-- The set defining `dualSeminorm p x` is bounded above for positive-definite `p`. -/
theorem dualSeminorm_set_bddAbove {n : ℕ} {p : Seminorm ℝ (Fin n → ℝ)}
    (hp : ∀ u, p u = 0 → u = 0) (x : Fin n → ℝ) :
    BddAbove { r : ℝ | ∃ d : Fin n → ℝ, p d ≤ 1 ∧ r = x ⬝ᵥ d } := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_le_of_eq_zero_imp p hp
  refine ⟨vecL1Norm x / c, ?_⟩
  rintro r ⟨d, hd, rfl⟩
  have hnorm : ‖d‖ ≤ 1 / c := (le_div_iff₀' hc_pos).mpr ((hc d).trans hd)
  calc x ⬝ᵥ d
      = ∑ i : Fin n, x i * d i := rfl
    _ ≤ ∑ i : Fin n, |x i * d i| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
    _ = ∑ i : Fin n, |x i| * |d i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin n, |x i| * (1 / c) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((norm_le_pi_norm d i).trans hnorm) (abs_nonneg _)
    _ = vecL1Norm x / c := by rw [← Finset.sum_mul, vecL1Norm_def, mul_one_div]

/-- The dual seminorm is nonnegative for every positive-definite seminorm `p`. -/
theorem dualSeminorm_nonneg {n : ℕ} {p : Seminorm ℝ (Fin n → ℝ)}
    (hp : ∀ u, p u = 0 → u = 0) (x : Fin n → ℝ) : 0 ≤ dualSeminorm p x :=
  le_csSup (dualSeminorm_set_bddAbove hp x) ⟨0, by simp, by simp⟩

/-- Upper-bound characterization of `dualSeminorm`. -/
theorem dualSeminorm_le_iff {n : ℕ} {p : Seminorm ℝ (Fin n → ℝ)}
    (hp : ∀ u, p u = 0 → u = 0) (x : Fin n → ℝ) {C : ℝ} :
    dualSeminorm p x ≤ C ↔ ∀ d : Fin n → ℝ, p d ≤ 1 → x ⬝ᵥ d ≤ C := by
  refine ⟨fun h d hd ↦ ?_, fun h ↦ ?_⟩
  · exact (le_csSup (dualSeminorm_set_bddAbove hp x) ⟨d, hd, rfl⟩).trans h
  · refine csSup_le (dualSeminorm_set_nonempty p x) ?_
    rintro r ⟨d, hd, rfl⟩
    exact h d hd

/-- Hölder-type pairing inequality `x ⬝ᵥ u ≤ dualSeminorm p x * p u`. -/
theorem dotProduct_le_dualSeminorm_mul {n : ℕ} {p : Seminorm ℝ (Fin n → ℝ)}
    (hp : ∀ u, p u = 0 → u = 0) (x u : Fin n → ℝ) :
    x ⬝ᵥ u ≤ dualSeminorm p x * p u := by
  by_cases hpu : p u = 0
  · obtain rfl := hp u hpu
    simp
  · have hpos : 0 < p u := lt_of_le_of_ne (apply_nonneg p u) (Ne.symm hpu)
    have hd : p ((p u)⁻¹ • u) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have hle : x ⬝ᵥ ((p u)⁻¹ • u) ≤ dualSeminorm p x :=
      le_csSup (dualSeminorm_set_bddAbove hp x) ⟨(p u)⁻¹ • u, hd, rfl⟩
    rw [dotProduct_smul, smul_eq_mul] at hle
    calc x ⬝ᵥ u
        = ((p u)⁻¹ * (x ⬝ᵥ u)) * p u := by field_simp [hpos.ne']
      _ ≤ dualSeminorm p x * p u := mul_le_mul_of_nonneg_right hle hpos.le

/-- The dual norm of `l1Seminorm` is `vecLInfNorm`. -/
@[simp, grind =] theorem dualSeminorm_l1Seminorm {n : ℕ} (x : Fin n → ℝ) :
    dualSeminorm (l1Seminorm n) x = vecLInfNorm x := by
  have hp : ∀ u : Fin n → ℝ, l1Seminorm n u = 0 → u = 0 := fun u hu ↦
    (vecL1Norm_eq_zero_iff u).mp hu
  refine le_antisymm ?_ ?_
  · refine (dualSeminorm_le_iff hp x).mpr fun d hd ↦ ?_
    calc x ⬝ᵥ d
        = ∑ i : Fin n, x i * d i := rfl
      _ ≤ ∑ i : Fin n, |x i| * |d i| :=
            Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul (x i) (d i))
      _ ≤ ∑ i : Fin n, vecLInfNorm x * |d i| :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (abs_apply_le_vecLInfNorm x i) (abs_nonneg _)
      _ = vecLInfNorm x * vecL1Norm d := by rw [← Finset.mul_sum, vecL1Norm_def]
      _ ≤ vecLInfNorm x * 1 := mul_le_mul_of_nonneg_left hd (vecLInfNorm_nonneg x)
      _ = vecLInfNorm x := mul_one _
  · by_cases hn : n = 0
    · subst hn
      have hx : x = 0 := Subsingleton.elim x 0
      rw [hx, vecLInfNorm_zero]
      exact dualSeminorm_nonneg hp 0
    · have : NeZero n := ⟨hn⟩
      obtain ⟨i₀, -, hi₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n ↦ |x i|)
      have hmax : vecLInfNorm x = |x i₀| := by rw [vecLInfNorm_eq_sup', hi₀]
      let d : Fin n → ℝ := Real.sign (x i₀) • Pi.single i₀ (1 : ℝ)
      have hd_l1 : l1Seminorm n d ≤ 1 := by
        rw [l1Seminorm_apply, vecL1Norm_def]
        have hterm : ∀ i : Fin n, |d i| = if i = i₀ then |Real.sign (x i₀)| else 0 := fun i ↦ by
          by_cases hi : i = i₀ <;> simp [d, hi]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]
        by_cases hx0 : x i₀ = 0
        · simp [hx0]
        · rcases Real.sign_apply_eq_of_ne_zero (x i₀) hx0 with hs | hs <;> simp [hs]
      have hdot : x ⬝ᵥ d = vecLInfNorm x := by
        rw [hmax, dotProduct_smul, smul_eq_mul]
        have hsingle : x ⬝ᵥ Pi.single i₀ (1 : ℝ) = x i₀ := by
          simp [dotProduct, Pi.single_apply]
        rw [hsingle]
        by_cases hx0 : x i₀ = 0
        · simp [hx0]
        · rcases lt_or_gt_of_ne hx0 with hlt | hgt
          · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
          · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
      exact hdot ▸ le_csSup (dualSeminorm_set_bddAbove hp x) ⟨d, hd_l1, rfl⟩

/-- `u` is aligned with `y` under seminorm `p` if `u ⬝ᵥ y = dualSeminorm p y * p u`. -/
def IsAlignedWith {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) (u y : Fin n → ℝ) : Prop :=
  u ⬝ᵥ y = dualSeminorm p y * p u

/-- Definitional unfolding of `IsAlignedWith`. -/
theorem isAlignedWith_def {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) (u y : Fin n → ℝ) :
    IsAlignedWith p u y ↔ u ⬝ᵥ y = dualSeminorm p y * p u := Iff.rfl

/-- Characterization of `IsAlignedWith`. -/
@[simp, grind =] theorem isAlignedWith_iff {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) (u y : Fin n → ℝ) :
    IsAlignedWith p u y ↔ u ⬝ᵥ y = dualSeminorm p y * p u := Iff.rfl

private lemma dotProduct_mulVec_transpose {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin n → ℝ) (β : Fin m → ℝ) :
    (V *ᵥ u) ⬝ᵥ β = u ⬝ᵥ (Vᵀ *ᵥ β) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma weak_duality_le {m n : ℕ} {V : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ}
    {p : Seminorm ℝ (Fin n → ℝ)} (hp : ∀ u, p u = 0 → u = 0)
    {u : Fin n → ℝ} (hu : V *ᵥ u = y) {β : Fin m → ℝ} (hβ : dualSeminorm p (Vᵀ *ᵥ β) ≤ 1) :
    y ⬝ᵥ β ≤ p u := by
  calc y ⬝ᵥ β
      = (V *ᵥ u) ⬝ᵥ β := by rw [hu]
    _ = (Vᵀ *ᵥ β) ⬝ᵥ u := by rw [dotProduct_mulVec_transpose, dotProduct_comm]
    _ ≤ dualSeminorm p (Vᵀ *ᵥ β) * p u := dotProduct_le_dualSeminorm_mul hp _ u
    _ ≤ 1 * p u := mul_le_mul_of_nonneg_right hβ (apply_nonneg p u)
    _ = p u := one_mul _

private lemma exists_primal_min_of_seminorm {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (hD : ({u : Fin n → ℝ | V *ᵥ u = y}).Nonempty)
    {p : Seminorm ℝ (Fin n → ℝ)} (hp : ∀ u, p u = 0 → u = 0) :
    ∃ uStar : Fin n → ℝ, IsLeast (p '' {u : Fin n → ℝ | V *ᵥ u = y}) (p uStar) ∧
      V *ᵥ uStar = y := by
  obtain ⟨u₀, hu₀⟩ := hD
  let K : Set (Fin n → ℝ) := {u : Fin n → ℝ | V *ᵥ u = y} ∩ {u : Fin n → ℝ | p u ≤ p u₀}
  have hD_closed : IsClosed {u : Fin n → ℝ | V *ᵥ u = y} :=
    isClosed_eq V.mulVecLin.continuous_of_finiteDimensional continuous_const
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_le_of_eq_zero_imp p hp
  have hB_compact : IsCompact {u : Fin n → ℝ | p u ≤ p u₀} := by
    refine (isCompact_closedBall (0 : Fin n → ℝ) (p u₀ / c)).of_isClosed_subset
      (isClosed_le (continuous_of_seminorm p) continuous_const) fun u hu ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_div_iff₀' hc_pos).mpr ((hc u).trans hu)
  have hK_compact : IsCompact K := hB_compact.inter_left hD_closed
  have hK_ne : K.Nonempty := ⟨u₀, hu₀, show p u₀ ≤ p u₀ from le_rfl⟩
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    hK_compact.exists_isMinOn hK_ne (continuous_of_seminorm p).continuousOn
  refine ⟨uStar, ⟨⟨uStar, huStar_mem.1, rfl⟩, ?_⟩, huStar_mem.1⟩
  rintro _ ⟨u, hu, rfl⟩
  by_cases hle : p u ≤ p u₀
  · exact huStar_min ⟨hu, hle⟩
  · exact (huStar_min hK_ne.some_mem).trans
      (le_trans hK_ne.some_mem.2 (lt_of_not_ge hle).le)

private noncomputable def quotientSeminorm {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ))
    (K : Submodule ℝ (Fin n → ℝ)) : Seminorm ℝ ((Fin n → ℝ) ⧸ K) :=
  let mk := K.mkQ
  let f : (Fin n → ℝ) ⧸ K → ℝ := fun z ↦ sInf { r : ℝ | ∃ u, mk u = z ∧ r = p u }
  have hne : ∀ z, { r : ℝ | ∃ u, mk u = z ∧ r = p u }.Nonempty := fun z ↦ by
    obtain ⟨u, hu⟩ := K.mkQ_surjective z
    exact ⟨p u, u, hu, rfl⟩
  have hbdd : ∀ z, BddBelow { r : ℝ | ∃ u, mk u = z ∧ r = p u } := fun _ ↦
    ⟨0, by rintro _ ⟨u, _, rfl⟩; exact apply_nonneg p u⟩
  Seminorm.ofSMulLE f
    (le_antisymm (csInf_le (hbdd 0) ⟨0, map_zero mk, (map_zero p).symm⟩)
      (le_csInf (hne 0) (by rintro _ ⟨u, _, rfl⟩; exact apply_nonneg p u)))
    (fun z₁ z₂ ↦ le_of_forall_pos_lt_add fun ε hε ↦ by
      have hex : ∀ z, ∃ u, mk u = z ∧ p u < f z + ε / 2 := fun z ↦ by
        by_contra h
        push Not at h
        have hle : f z + ε / 2 ≤ f z := le_csInf (hne z) (by
          rintro _ ⟨u, hu, rfl⟩
          exact h u hu)
        linarith [half_pos hε]
      obtain ⟨u₁, hu₁, hr₁⟩ := hex z₁
      obtain ⟨u₂, hu₂, hr₂⟩ := hex z₂
      have hle : f (z₁ + z₂) ≤ p (u₁ + u₂) :=
        csInf_le (hbdd (z₁ + z₂)) ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂], rfl⟩
      linarith [map_add_le_add p u₁ u₂])
    (fun r z ↦ by
      by_cases hr : r = 0
      · subst hr
        simpa [f] using csInf_le (hbdd 0) ⟨0, map_zero mk, (map_zero p).symm⟩
      · have hnonneg : 0 ≤ f (r • z) :=
          le_csInf (hne (r • z)) (by rintro _ ⟨u, _, rfl⟩; exact apply_nonneg p u)
        have hdiv : |r|⁻¹ * f (r • z) ≤ f z := by
          refine le_csInf (hne z) ?_
          rintro _ ⟨u, rfl, rfl⟩
          have hle : f (r • mk u) ≤ p (r • u) :=
            csInf_le (hbdd (r • mk u)) ⟨r • u, map_smul mk r u, rfl⟩
          rw [map_smul_eq_mul, Real.norm_eq_abs] at hle
          calc |r|⁻¹ * f (r • mk u)
              ≤ |r|⁻¹ * (|r| * p u) :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (abs_nonneg r))
            _ = p u := by field_simp [abs_ne_zero.mpr hr]
        calc f (r • z)
            = ‖r‖ * (|r|⁻¹ * f (r • z)) := by
              rw [Real.norm_eq_abs]; field_simp [abs_ne_zero.mpr hr]
          _ ≤ ‖r‖ * f z := mul_le_mul_of_nonneg_left hdiv (norm_nonneg r))

/-- **Dual approximation theorem.**
For a feasible linear system `V *ᵥ u = y` and positive-definite seminorm `p` on `Fin n → ℝ`,
both the primal minimum `min { p u | V *ᵥ u = y }` and dual maximum
`max { y ⬝ᵥ β | dualSeminorm p (Vᵀ *ᵥ β) ≤ 1 }` are attained and equal. -/
theorem dual_approx_min_eq_max {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (hD : ({u : Fin n → ℝ | V *ᵥ u = y}).Nonempty) {p : Seminorm ℝ (Fin n → ℝ)}
    (hp : ∀ u, p u = 0 → u = 0) :
    ∃ (uStar : Fin n → ℝ) (βStar : Fin m → ℝ),
      IsLeast (p '' {u : Fin n → ℝ | V *ᵥ u = y}) (p uStar) ∧
      IsGreatest ((fun β ↦ y ⬝ᵥ β) '' {β : Fin m → ℝ | dualSeminorm p (Vᵀ *ᵥ β) ≤ 1})
        (y ⬝ᵥ βStar) ∧
      p uStar = y ⬝ᵥ βStar := by
  obtain ⟨uStar, hmin, huStar⟩ := exists_primal_min_of_seminorm V y hD hp
  by_cases hμ : p uStar = 0
  · obtain rfl := hp uStar hμ
    have hy0 : y = 0 := by simpa using huStar.symm
    refine ⟨0, 0, hmin, ⟨⟨0, ?_, rfl⟩, ?_⟩, by simp [hy0]⟩
    · change dualSeminorm p (Vᵀ *ᵥ 0) ≤ 1
      rw [mulVec_zero]
      exact (dualSeminorm_le_iff hp 0).mpr fun d _ ↦ by simp
    · rintro _ ⟨β, -, rfl⟩
      simp [hy0]
  · have hμ_pos : 0 < p uStar := lt_of_le_of_ne (apply_nonneg p uStar) (Ne.symm hμ)
    let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker V.mulVecLin
    let Q := (Fin n → ℝ) ⧸ K
    let mk := K.mkQ
    let q : Seminorm ℝ Q := quotientSeminorm p K
    have huStar_not_ker : mk uStar ≠ 0 := by
      intro h0
      have hker : V *ᵥ uStar = 0 := (Submodule.Quotient.mk_eq_zero K).mp h0
      have h0_mem : (0 : Fin n → ℝ) ∈ {u | V *ᵥ u = y} := by
        change V *ᵥ 0 = y
        simpa [hker] using huStar
      have hle0 : p uStar ≤ p 0 := hmin.2 ⟨0, h0_mem, rfl⟩
      rw [map_zero] at hle0
      linarith
    have hq_val : q (mk uStar) = p uStar := by
      refine le_antisymm ?_ ?_
      · exact csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact apply_nonneg p u⟩ ⟨uStar, rfl, rfl⟩
      · refine le_csInf ⟨p uStar, uStar, rfl, rfl⟩ ?_
        rintro _ ⟨u, hu, rfl⟩
        have hsub : u - uStar ∈ K := (Submodule.Quotient.eq K).mp hu
        have hVu : V *ᵥ u = y := by
          have : V *ᵥ (u - uStar) = 0 := hsub
          rw [mulVec_sub, sub_eq_zero] at this
          exact this.trans huStar
        exact hmin.2 ⟨u, hVu, rfl⟩
    let S : Submodule ℝ Q := Submodule.span ℝ {mk uStar}
    let eS : ℝ ≃ₗ[ℝ] S := LinearEquiv.toSpanNonzeroSingleton ℝ Q (mk uStar) huStar_not_ker
    let fS : Module.Dual ℝ S := (p uStar • LinearMap.id).comp eS.symm.toLinearMap
    have hfS_le : ∀ z : S, fS z ≤ q z.1 := fun z ↦ by
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp z.2
      have hzt : z = eS t := Subtype.ext ht.symm
      rw [hzt]
      simp only [fS, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      have heS : (eS t : Q) = t • mk uStar := rfl
      rw [heS, map_smul_eq_mul, Real.norm_eq_abs, hq_val, mul_comm (p uStar) t]
      exact mul_le_mul_of_nonneg_right (le_abs_self t) hμ_pos.le
    obtain ⟨g, hg_ext, hg_le⟩ := Module.Dual.exists_extension_of_le_seminorm_real S fS hfS_le
    let φ₀ : LinearMap.range V.mulVecLin →ₗ[ℝ] ℝ :=
      g.comp V.mulVecLin.quotKerEquivRange.symm.toLinearMap
    obtain ⟨φ, hφ_ext⟩ := LinearMap.exists_extend φ₀
    let βStar : Fin m → ℝ := fun i ↦ φ (Pi.single i (1 : ℝ))
    have hφ_dot : ∀ z : Fin m → ℝ, φ z = z ⬝ᵥ βStar := fun z ↦ by
      conv_lhs => rw [pi_eq_sum_smul_single z]
      simp [map_sum, map_smul, dotProduct, βStar]
    have hg_uStar : g (mk uStar) = p uStar := by
      have h1 := hg_ext ⟨mk uStar, Submodule.subset_span rfl⟩
      have hmk : (⟨mk uStar, Submodule.subset_span rfl⟩ : S) = eS 1 :=
        Subtype.ext (one_smul ℝ _).symm
      rw [hmk] at h1
      have heS1 : (eS 1 : Q) = mk uStar := one_smul ℝ (mk uStar)
      rw [heS1] at h1
      simpa [fS] using h1
    have hφ_eval : ∀ u : Fin n → ℝ, φ (V *ᵥ u) = g (mk u) := fun u ↦ by
      have hsub : φ (V *ᵥ u) = φ₀ (V.mulVecLin.rangeRestrict u) := by
        simpa [LinearMap.comp_apply] using DFunLike.congr_fun hφ_ext (V.mulVecLin.rangeRestrict u)
      rw [hsub]
      simp only [φ₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have hq : V.mulVecLin.quotKerEquivRange (mk u) = V.mulVecLin.rangeRestrict u := rfl
      rw [← hq, LinearEquiv.symm_apply_apply]
    have hdual_eq : p uStar = y ⬝ᵥ βStar := by
      rw [← hφ_dot y, ← huStar, hφ_eval uStar, hg_uStar]
    have hβ_feas : dualSeminorm p (Vᵀ *ᵥ βStar) ≤ 1 := by
      refine (dualSeminorm_le_iff hp (Vᵀ *ᵥ βStar)).mpr fun d hd ↦ ?_
      calc (Vᵀ *ᵥ βStar) ⬝ᵥ d
          = (V *ᵥ d) ⬝ᵥ βStar := by rw [dotProduct_comm, dotProduct_mulVec_transpose]
        _ = φ (V *ᵥ d) := (hφ_dot (V *ᵥ d)).symm
        _ = g (mk d) := hφ_eval d
        _ ≤ |g (mk d)| := le_abs_self _
        _ ≤ q (mk d) := hg_le (mk d)
        _ ≤ p d := csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact apply_nonneg p u⟩ ⟨d, rfl, rfl⟩
        _ ≤ 1 := hd
    refine ⟨uStar, βStar, hmin, ⟨⟨βStar, hβ_feas, rfl⟩, ?_⟩, hdual_eq⟩
    rintro _ ⟨β, hβ, rfl⟩
    exact (weak_duality_le hp huStar hβ).trans_eq hdual_eq

/-- Set-infimum / set-supremum equality form of the dual approximation theorem. -/
theorem sInf_primal_eq_sSup_dual {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (hD : ({u : Fin n → ℝ | V *ᵥ u = y}).Nonempty) {p : Seminorm ℝ (Fin n → ℝ)}
    (hp : ∀ u, p u = 0 → u = 0) :
    sInf (p '' {u : Fin n → ℝ | V *ᵥ u = y}) =
      sSup ((fun β ↦ y ⬝ᵥ β) '' {β : Fin m → ℝ | dualSeminorm p (Vᵀ *ᵥ β) ≤ 1}) := by
  obtain ⟨uStar, βStar, hmin, hmax, heq⟩ := dual_approx_min_eq_max V y hD hp
  rw [hmin.csInf_eq, hmax.csSup_eq, heq]

/-- Alignment of any primal minimizer `uStar` with `Vᵀ *ᵥ βStar` for any dual maximizer `βStar`. -/
theorem isAlignedWith_of_primal_min_dual_max {m n : ℕ} {V : Matrix (Fin m) (Fin n) ℝ}
    {y : Fin m → ℝ} {p : Seminorm ℝ (Fin n → ℝ)} (hp : ∀ u, p u = 0 → u = 0)
    {uStar : Fin n → ℝ} (hu_feas : V *ᵥ uStar = y)
    (hu_min : ∀ u : Fin n → ℝ, V *ᵥ u = y → p uStar ≤ p u)
    {βStar : Fin m → ℝ} (hβ_feas : dualSeminorm p (Vᵀ *ᵥ βStar) ≤ 1)
    (hβ_max : ∀ β : Fin m → ℝ, dualSeminorm p (Vᵀ *ᵥ β) ≤ 1 → y ⬝ᵥ β ≤ y ⬝ᵥ βStar) :
    IsAlignedWith p uStar (Vᵀ *ᵥ βStar) := by
  obtain ⟨u₀, β₀, hmin₀, hmax₀, heq₀⟩ := dual_approx_min_eq_max V y ⟨uStar, hu_feas⟩ hp
  obtain ⟨u₀', hu₀'_feas, hu₀'_eq⟩ := hmin₀.1
  obtain ⟨β₀', hβ₀'_feas, hβ₀'_eq⟩ := hmax₀.1
  have hu_eq : p uStar = p u₀ :=
    le_antisymm (hu₀'_eq ▸ hu_min u₀' hu₀'_feas) (hmin₀.2 ⟨uStar, hu_feas, rfl⟩)
  have hβ_eq : y ⬝ᵥ βStar = y ⬝ᵥ β₀ :=
    le_antisymm (hmax₀.2 ⟨βStar, hβ_feas, rfl⟩) (hβ₀'_eq ▸ hβ_max β₀' hβ₀'_feas)
  have hval : uStar ⬝ᵥ (Vᵀ *ᵥ βStar) = p uStar := by
    rw [← dotProduct_mulVec_transpose, hu_feas, hβ_eq, ← heq₀, hu_eq]
  rw [isAlignedWith_iff]
  refine le_antisymm ?_ ?_
  · rw [dotProduct_comm]
    exact dotProduct_le_dualSeminorm_mul hp (Vᵀ *ᵥ βStar) uStar
  · rw [hval]
    exact (mul_le_mul_of_nonneg_right hβ_feas (apply_nonneg p uStar)).trans_eq (one_mul _)

/-- Existence of an aligned `ℓ_∞`-bounded dual certificate `βStar` for any feasible `ℓ_1`
minimizer `uStar`. -/
theorem exists_dual_aligned_of_l1_min {m n : ℕ} {V : Matrix (Fin m) (Fin n) ℝ}
    {y : Fin m → ℝ} {uStar : Fin n → ℝ} (hfeas : V *ᵥ uStar = y)
    (hmin : ∀ u : Fin n → ℝ, V *ᵥ u = y → vecL1Norm uStar ≤ vecL1Norm u) :
    ∃ βStar : Fin m → ℝ,
      vecLInfNorm (Vᵀ *ᵥ βStar) ≤ 1 ∧
      IsAlignedWith (l1Seminorm n) uStar (Vᵀ *ᵥ βStar) ∧
      uStar ⬝ᵥ (Vᵀ *ᵥ βStar) = vecL1Norm uStar := by
  have hp : ∀ u : Fin n → ℝ, l1Seminorm n u = 0 → u = 0 := fun u hu ↦
    (vecL1Norm_eq_zero_iff u).mp hu
  obtain ⟨u₀, βStar, hmin₀, hmax₀, heq₀⟩ :=
    dual_approx_min_eq_max V y ⟨uStar, hfeas⟩ (p := l1Seminorm n) hp
  obtain ⟨u₀', hu₀'_feas, hu₀'_eq⟩ := hmin₀.1
  obtain ⟨β₀', hβ₀'_feas, hβ₀'_eq⟩ := hmax₀.1
  have hβ_inf : vecLInfNorm (Vᵀ *ᵥ β₀') ≤ 1 := by
    rw [← dualSeminorm_l1Seminorm]
    exact hβ₀'_feas
  have hu_eq : vecL1Norm uStar = vecL1Norm u₀ := by
    have hle1 : vecL1Norm uStar ≤ vecL1Norm u₀' := hmin u₀' hu₀'_feas
    have hu₀'_l1 : vecL1Norm u₀' = vecL1Norm u₀ := hu₀'_eq
    rw [hu₀'_l1] at hle1
    exact le_antisymm hle1 (hmin₀.2 ⟨uStar, hfeas, rfl⟩)
  have halign : IsAlignedWith (l1Seminorm n) uStar (Vᵀ *ᵥ β₀') :=
    isAlignedWith_of_primal_min_dual_max hp hfeas hmin hβ₀'_feas
      fun β hβ ↦ (hmax₀.2 ⟨β, hβ, rfl⟩).trans_eq hβ₀'_eq.symm
  have hdot : uStar ⬝ᵥ (Vᵀ *ᵥ β₀') = vecL1Norm uStar := by
    change y ⬝ᵥ β₀' = y ⬝ᵥ βStar at hβ₀'_eq
    rw [← dotProduct_mulVec_transpose, hfeas, hβ₀'_eq, ← heq₀]
    exact hu_eq.symm
  exact ⟨β₀', hβ_inf, halign, hdot⟩

/-- `ℓ_1` / `ℓ_∞` duality characterization of Basis Pursuit minimizers. -/
theorem isBPMinimizer_iff_exists_dual_aligned {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (uStar : Fin n → ℝ) :
    IsBPMinimizer V y uStar ↔
      V *ᵥ uStar = y ∧ ∃ βStar : Fin m → ℝ,
        vecLInfNorm (Vᵀ *ᵥ βStar) ≤ 1 ∧
        IsAlignedWith (l1Seminorm n) uStar (Vᵀ *ᵥ βStar) ∧
        uStar ⬝ᵥ (Vᵀ *ᵥ βStar) = vecL1Norm uStar := by
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ⟨hfeas, exists_dual_aligned_of_l1_min hfeas hmin⟩, ?_⟩
  rintro ⟨hfeas, βStar, hβ_inf, -, hdot⟩
  refine ⟨hfeas, fun u hu ↦ ?_⟩
  have hfeas_dual : dualSeminorm (l1Seminorm n) (Vᵀ *ᵥ βStar) ≤ 1 := by
    simpa [dualSeminorm_l1Seminorm] using hβ_inf
  calc vecL1Norm uStar
      = uStar ⬝ᵥ (Vᵀ *ᵥ βStar) := hdot.symm
    _ = y ⬝ᵥ βStar := by rw [← dotProduct_mulVec_transpose, hfeas]
    _ ≤ l1Seminorm n u := weak_duality_le (fun v hv ↦ (vecL1Norm_eq_zero_iff v).mp hv) hu hfeas_dual
    _ = vecL1Norm u := by rw [l1Seminorm_apply]

end DualApproximation

end Papers.arxiv_2503_19126
