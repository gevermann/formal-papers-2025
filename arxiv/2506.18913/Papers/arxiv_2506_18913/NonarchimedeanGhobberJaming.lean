module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "p-adic Ghobber-Jaming
   Uncertainty Principle", arXiv:2506.18913, https://arxiv.org/abs/2506.18913. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.PadicHilbert
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2506_18913.NonarchimedeanBanachBasis

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Non-Archimedean Ghobber-Jaming Uncertainty Principle

This module formalizes Section 3 (following the orthonormal-basis characterization) of K. Mahesh
Krishna, *p-adic Ghobber-Jaming Uncertainty Principle* (`arXiv:2506.18913`, source
`P-ADIC_GHOBBER-JAMING.tex`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Subset seminorms, projections, and basis-change isometry**: `banachSubsetNorm`, `banachProj`,
  and `banachBasisChangeEquiv`, together with norm identities `norm_banachProj_eq` and
  `norm_banachProj_comp_equiv`.
* **Cross-projection operator norm and support lower bound**: `banachCrossCoherence`,
  `opNorm_banachCrossProj_le`, and `banachSupport_lower_bound`.
* **Non-Archimedean Ghobber-Jaming Uncertainty Principle**:
  `nonarchimedeanGhobberJaming_uncertainty`, `nonarchimedeanGhobberJaming_support_uniqueness`, and
  the nonempty `Finset.sup'` variant `nonarchimedeanGhobberJaming_uncertainty_sup'`.
* **Swapped Theorem (erratum disproof and sharp repair)**:
  `nonarchimedeanGhobberJaming_swapped_literal_false`, `nonarchimedeanGhobberJaming_swapped`, and
  `nonarchimedeanGhobberJaming_swapped_support_uniqueness`.
* **Non-vacuity and inner-product separation witnesses**:
  `nonarchimedeanGhobberJaming_witness_padicThree` (nontrivial coherence `1 / 3` on `Fin 2 → ℚ_[3]`)
  and `padicNorm_strictly_gt_inner_sq_witness` on `Fin 2 → ℚ_[5]`.

## Source correspondence

- Theorem `\label{NGJ}` / Inequality `\label{NGH}` (lines 384--395 & 441--456):
  `nonarchimedeanGhobberJaming_uncertainty`, `nonarchimedeanGhobberJaming_support_uniqueness`,
  `nonarchimedeanGhobberJaming_uncertainty_sup'`.
- Subset projections, subset norms, and basis-change isometry (lines 397--412):
  `banachSubsetNorm`, `banachProj`, `norm_banachProj_eq`, `banachBasisChangeEquiv`,
  `norm_banachProj_comp_equiv`.
- Inequality `\label{FPVP}` (lines 413--425): `banachCrossCoherence`, `opNorm_banachCrossProj_le`.
- Inequality `\label{INP}` (lines 426--440): `banachSupport_lower_bound`.
- Swapped Theorem (lines 458--469): `nonarchimedeanGhobberJaming_swapped_literal_false` (disproof
  of the literal printed `Mᶜ`/`Nᶜ` swap typo), `nonarchimedeanGhobberJaming_swapped` (sharp
  repair), and `nonarchimedeanGhobberJaming_swapped_support_uniqueness` (line 468).
- Remark on `p`-adic norm vs `p`-adic inner product (line 470):
  `padicNorm_strictly_gt_inner_sq_witness`.
-/

public section

namespace Papers.arxiv_2506_18913

open Finset
open scoped NNReal

/-! ### Subset seminorms, projections, and basis-change isometry -/

section SubsetNormAndProjection

variable {K X ι : Type*} [NontriviallyNormedField K] [NormedAddCommGroup X] [NormedSpace K X]

/-- The subset seminorm `‖x‖_{S, f} = max_{j ∈ S} ‖f j x‖` attached to a family of continuous
linear functionals `f : ι → StrongDual K X` and a finite subset `S : Finset ι` (returning `0` when
`S` is empty). -/
noncomputable def banachSubsetNorm (f : ι → StrongDual K X) (S : Finset ι) (x : X) : ℝ :=
  ((S.sup fun j ↦ ‖f j x‖₊ : ℝ≥0) : ℝ)

/-- Definitional unfolding of `banachSubsetNorm`. -/
theorem banachSubsetNorm_def (f : ι → StrongDual K X) (S : Finset ι) (x : X) :
    banachSubsetNorm f S x = ((S.sup fun j ↦ ‖f j x‖₊ : ℝ≥0) : ℝ) := by
  rfl

/-- The subset seminorm `banachSubsetNorm f ∅ x` over the empty index set equals `0`. -/
@[simp]
theorem banachSubsetNorm_empty (f : ι → StrongDual K X) (x : X) :
    banachSubsetNorm f ∅ x = 0 := by
  simp [banachSubsetNorm_def]

/-- `banachSubsetNorm f S x` is always nonnegative. -/
theorem banachSubsetNorm_nonneg (f : ι → StrongDual K X) (S : Finset ι) (x : X) :
    0 ≤ banachSubsetNorm f S x :=
  NNReal.coe_nonneg _

/-- Every coordinate functional norm `‖f j x‖` for `j ∈ S` is bounded by
`banachSubsetNorm f S x`. -/
theorem norm_apply_le_banachSubsetNorm {f : ι → StrongDual K X} {S : Finset ι} {j : ι}
    (hj : j ∈ S) (x : X) :
    ‖f j x‖ ≤ banachSubsetNorm f S x := by
  rw [banachSubsetNorm_def, ← coe_nnNorm, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun i ↦ ‖f i x‖₊) hj

/-- Characterization of `banachSubsetNorm f S x ≤ c` for `0 ≤ c` in terms of coordinatewise
bounds on `S`. -/
theorem banachSubsetNorm_le_iff {f : ι → StrongDual K X} {S : Finset ι} {x : X} {c : ℝ}
    (hc : 0 ≤ c) :
    banachSubsetNorm f S x ≤ c ↔ ∀ j ∈ S, ‖f j x‖ ≤ c := by
  lift c to ℝ≥0 using hc
  rw [banachSubsetNorm_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  simp only [← coe_nnNorm, NNReal.coe_le_coe]

/-- For an orthonormal basis `(f, τ)`, `banachSubsetNorm f S x ≤ ‖x‖`. -/
theorem banachSubsetNorm_le_norm {f : ι → StrongDual K X} {τ : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (S : Finset ι) (x : X) :
    banachSubsetNorm f S x ≤ ‖x‖ := by
  refine (banachSubsetNorm_le_iff (norm_nonneg x)).2 fun j _ ↦ ?_
  simpa only [hfτ.norm_dual_eq_one j, one_mul] using (f j).le_opNorm x

/-- If `f j x = 0` for all `j ∈ S`, then `banachSubsetNorm f S x = 0`. -/
theorem banachSubsetNorm_eq_zero_of_forall {f : ι → StrongDual K X} {S : Finset ι} {x : X}
    (hx : ∀ j ∈ S, f j x = 0) :
    banachSubsetNorm f S x = 0 := by
  refine le_antisymm ((banachSubsetNorm_le_iff le_rfl).2 fun j hj ↦ ?_)
    (banachSubsetNorm_nonneg f S x)
  rw [hx j hj, norm_zero]

/-- On a nonempty finite subset `S`, `banachSubsetNorm f S x` equals `S.sup' hS (‖f · x‖)`. -/
theorem banachSubsetNorm_eq_sup' (f : ι → StrongDual K X) {S : Finset ι} (hS : S.Nonempty)
    (x : X) :
    banachSubsetNorm f S x = S.sup' hS fun j ↦ ‖f j x‖ := by
  rw [banachSubsetNorm_def, ← Finset.sup'_eq_sup hS]
  exact Finset.apply_sup'_eq_sup'_comp hS (fun r : ℝ≥0 ↦ (r : ℝ)) fun a b ↦ NNReal.coe_max a b

/-- The continuous coordinate projection `P_S x = ∑ j ∈ S, f j x • τ j` onto the span of
`{τ j | j ∈ S}`. -/
noncomputable def banachProj (f : ι → StrongDual K X) (τ : ι → X) (S : Finset ι) :
    X →L[K] X :=
  ∑ j ∈ S, (f j).smulRight (τ j)

/-- Definitional sum-of-rank-one-operators formula for `banachProj`. -/
theorem banachProj_def (f : ι → StrongDual K X) (τ : ι → X) (S : Finset ι) :
    banachProj f τ S = ∑ j ∈ S, (f j).smulRight (τ j) := by
  rfl

/-- Pointwise action `banachProj f τ S x = ∑ j ∈ S, f j x • τ j`. -/
@[simp]
theorem banachProj_apply (f : ι → StrongDual K X) (τ : ι → X) (S : Finset ι) (x : X) :
    banachProj f τ S x = ∑ j ∈ S, f j x • τ j := by
  simp [banachProj_def]

/-- Applying a dual functional `f k` with `k ∈ S` to `banachProj f τ S x` recovers `f k x`. -/
theorem apply_banachProj_of_mem {f : ι → StrongDual K X} {τ : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) {S : Finset ι} {k : ι} (hk : k ∈ S) (x : X) :
    f k (banachProj f τ S x) = f k x := by
  rw [banachProj_apply]
  exact hfτ.toIsAuerbachSystem.apply_sum_smul S (fun j ↦ f j x) hk

/-- Applying a dual functional `f k` with `k ∉ S` to `banachProj f τ S x` yields `0`. -/
theorem apply_banachProj_of_notMem {f : ι → StrongDual K X} {τ : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) {S : Finset ι} {k : ι} (hk : k ∉ S) (x : X) :
    f k (banachProj f τ S x) = 0 := by
  rw [banachProj_apply, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
  rw [map_smul, smul_eq_mul, hfτ.apply_ne hkj, mul_zero]

/-- Coordinate formula for `f k (banachProj f τ S x)`. -/
theorem apply_banachProj_eq_ite [DecidableEq ι] {f : ι → StrongDual K X} {τ : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (S : Finset ι) (x : X) (k : ι) :
    f k (banachProj f τ S x) = if k ∈ S then f k x else 0 := by
  split_ifs with hk
  · exact apply_banachProj_of_mem hfτ hk x
  · exact apply_banachProj_of_notMem hfτ hk x

section FiniteProj

/-- Complementary decomposition `P_{Sᶜ} x + P_S x = x`. -/
theorem banachProj_compl_add [Fintype ι] [DecidableEq ι] {f : ι → StrongDual K X} {τ : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (S : Finset ι) (x : X) :
    banachProj f τ Sᶜ x + banachProj f τ S x = x := by
  rw [banachProj_apply, banachProj_apply, Finset.sum_compl_add_sum S]
  exact (hfτ.basis_expansion x).symm

/-- Complementary projection identity `P_S x = x - P_{Sᶜ} x`. -/
theorem banachProj_eq_sub_compl [Fintype ι] [DecidableEq ι] {f : ι → StrongDual K X} {τ : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (S : Finset ι) (x : X) :
    banachProj f τ S x = x - banachProj f τ Sᶜ x :=
  eq_sub_of_add_eq' (banachProj_compl_add hfτ S x)

/-- If `y` is supported on `M` in the basis `(f, τ)`, then `P_M y = y`. -/
theorem banachProj_eq_self_of_forall [Finite ι] {f : ι → StrongDual K X} {τ : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) {M : Finset ι} {y : X}
    (hy : ∀ j ∉ M, f j y = 0) :
    banachProj f τ M y = y := by
  let _ := Fintype.ofFinite ι
  classical
  rw [banachProj_apply]
  calc
    ∑ j ∈ M, f j y • τ j = ∑ j : ι, if j ∈ M then f j y • τ j else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ j : ι, f j y • τ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rfl
      · rw [hy j hj, zero_smul]
    _ = y := (hfτ.basis_expansion y).symm

end FiniteProj

section FiniteUltrametric

variable [IsUltrametricDist X]

/-- Norm identity `‖P_S x‖ = ‖x‖_{S, f}` for the subset projection `banachProj`. -/
theorem norm_banachProj_eq [Finite ι] {f : ι → StrongDual K X} {τ : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (S : Finset ι) (x : X) :
    ‖banachProj f τ S x‖ = banachSubsetNorm f S x := by
  let _ := Fintype.ofFinite ι
  classical
  rw [hfτ.parseval_norm (banachProj f τ S x), banachSubsetNorm_def]
  congr 1
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) (Finset.sup_le fun k hk ↦ ?_)
  · by_cases hk : k ∈ S
    · rw [apply_banachProj_of_mem hfτ hk x]
      exact Finset.le_sup (f := fun j ↦ ‖f j x‖₊) hk
    · rw [apply_banachProj_of_notMem hfτ hk x, nnNorm_zero]
      exact bot_le
  · rw [← apply_banachProj_of_mem hfτ hk x]
    exact Finset.le_sup (f := fun j ↦ ‖f j (banachProj f τ S x)‖₊) (Finset.mem_univ k)

/-- Contraction estimate `‖P_S x‖ ≤ ‖x‖` for subset projections. -/
theorem norm_banachProj_le [Finite ι] {f : ι → StrongDual K X} {τ : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (S : Finset ι) (x : X) :
    ‖banachProj f τ S x‖ ≤ ‖x‖ := by
  rw [norm_banachProj_eq hfτ S x]
  exact banachSubsetNorm_le_norm hfτ S x

/-- Operator norm bound `‖P_S‖ ≤ 1` for subset projections. -/
theorem norm_banachProj_le_one [Finite ι] {f : ι → StrongDual K X} {τ : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (S : Finset ι) :
    ‖banachProj f τ S‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_banachProj_le hfτ S x

/-- Given orthonormal bases `(f, τ)` and `(g, ω)`, the canonical invertible linear isometry
`V : X ≃ₗᵢ[K] X` mapping `x ↦ ∑ k, g k x • τ k` (sending `ω k` to `τ k`). -/
noncomputable def banachBasisChangeEquiv [Fintype ι] {f g : ι → StrongDual K X} {τ ω : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (hgω : IsDualOrthonormalBasis K g ω) :
    X ≃ₗᵢ[K] X where
  toFun x := ∑ k : ι, g k x • τ k
  invFun x := ∑ j : ι, f j x • ω j
  map_add' x y := by simp [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [map_smul, smul_eq_mul, mul_smul, Finset.smul_sum]
  left_inv x := by
    simp_rw [hfτ.toIsAuerbachSystem.apply_fintype_sum_smul]
    exact (hgω.basis_expansion x).symm
  right_inv x := by
    simp_rw [hgω.toIsAuerbachSystem.apply_fintype_sum_smul]
    exact (hfτ.basis_expansion x).symm
  norm_map' x := by
    change ‖∑ k : ι, g k x • τ k‖ = ‖x‖
    rw [hfτ.norm_sum_vec, ← hgω.parseval_norm x]

/-- Pointwise formula `banachBasisChangeEquiv hfτ hgω x = ∑ k, g k x • τ k`. -/
@[simp]
theorem banachBasisChangeEquiv_apply [Fintype ι] {f g : ι → StrongDual K X} {τ ω : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (hgω : IsDualOrthonormalBasis K g ω) (x : X) :
    banachBasisChangeEquiv hfτ hgω x = ∑ k : ι, g k x • τ k := by
  rfl

/-- Inverse pointwise formula `(banachBasisChangeEquiv hfτ hgω).symm x = ∑ j, f j x • ω j`. -/
@[simp]
theorem banachBasisChangeEquiv_symm_apply [Fintype ι] {f g : ι → StrongDual K X} {τ ω : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (hgω : IsDualOrthonormalBasis K g ω) (x : X) :
    (banachBasisChangeEquiv hfτ hgω).symm x = ∑ j : ι, f j x • ω j := by
  rfl

/-- Intertwining norm identity `‖P_S (V x)‖ = ‖x‖_{S, g}` for the basis-change isometry `V`. -/
theorem norm_banachProj_comp_equiv [Fintype ι] {f g : ι → StrongDual K X} {τ ω : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (hgω : IsDualOrthonormalBasis K g ω)
    (S : Finset ι) (x : X) :
    ‖banachProj f τ S (banachBasisChangeEquiv hfτ hgω x)‖ = banachSubsetNorm g S x := by
  rw [norm_banachProj_eq hfτ S, banachSubsetNorm_def, banachSubsetNorm_def]
  apply congrArg ((↑) : ℝ≥0 → ℝ)
  refine Finset.sup_congr rfl fun j _ ↦ ?_
  rw [banachBasisChangeEquiv_apply, hfτ.toIsAuerbachSystem.apply_fintype_sum_smul]

end FiniteUltrametric

end SubsetNormAndProjection

/-! ### Cross-coherence, cross-projection bound, and support lower bound -/

section CrossCoherenceAndBounds

variable {K X ι : Type*} [NontriviallyNormedField K] [NormedAddCommGroup X] [NormedSpace K X]

/-- Cross-coherence `max_{j ∈ M, k ∈ N} ‖g k (τ j)‖` between basis vectors `τ` on `M` and dual
functionals `g` on `N` (returning `0` when `M ×ˢ N` is empty). -/
noncomputable def banachCrossCoherence (τ : ι → X) (g : ι → StrongDual K X)
    (M N : Finset ι) : ℝ :=
  (((M ×ˢ N).sup fun p : ι × ι ↦ ‖g p.2 (τ p.1)‖₊ : ℝ≥0) : ℝ)

/-- Definitional supremum formula for `banachCrossCoherence`. -/
theorem banachCrossCoherence_def (τ : ι → X) (g : ι → StrongDual K X) (M N : Finset ι) :
    banachCrossCoherence τ g M N =
      (((M ×ˢ N).sup fun p : ι × ι ↦ ‖g p.2 (τ p.1)‖₊ : ℝ≥0) : ℝ) := by
  rfl

/-- `banachCrossCoherence τ g M N` is nonnegative. -/
theorem banachCrossCoherence_nonneg (τ : ι → X) (g : ι → StrongDual K X) (M N : Finset ι) :
    0 ≤ banachCrossCoherence τ g M N :=
  NNReal.coe_nonneg _

/-- Entrywise bound `‖g k (τ j)‖ ≤ banachCrossCoherence τ g M N` for `j ∈ M` and `k ∈ N`. -/
theorem norm_apply_le_banachCrossCoherence {τ : ι → X} {g : ι → StrongDual K X}
    {M N : Finset ι} {j k : ι} (hj : j ∈ M) (hk : k ∈ N) :
    ‖g k (τ j)‖ ≤ banachCrossCoherence τ g M N := by
  rw [banachCrossCoherence_def, ← coe_nnNorm, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun p : ι × ι ↦ ‖g p.2 (τ p.1)‖₊) (Finset.mk_mem_product hj hk)

/-- `Finset.sup'` form of `banachCrossCoherence` when `M ×ˢ N` is nonempty. -/
theorem banachCrossCoherence_eq_sup' (τ : ι → X) (g : ι → StrongDual K X) {M N : Finset ι}
    (hMN : (M ×ˢ N).Nonempty) :
    banachCrossCoherence τ g M N = (M ×ˢ N).sup' hMN fun p : ι × ι ↦ ‖g p.2 (τ p.1)‖ := by
  rw [banachCrossCoherence_def, ← Finset.sup'_eq_sup hMN]
  exact Finset.apply_sup'_eq_sup'_comp hMN (fun r : ℝ≥0 ↦ (r : ℝ)) fun a b ↦ NNReal.coe_max a b

/-- Equivalence of `banachCrossCoherence ω f N M` with `max_{j ∈ M, k ∈ N} ‖f j (ω k)‖`. -/
theorem banachCrossCoherence_swap (ω : ι → X) (f : ι → StrongDual K X) (M N : Finset ι) :
    banachCrossCoherence ω f N M =
      (((M ×ˢ N).sup fun p : ι × ι ↦ ‖f p.1 (ω p.2)‖₊ : ℝ≥0) : ℝ) := by
  rw [banachCrossCoherence_def]
  congr 1
  refine le_antisymm (Finset.sup_le fun q hq ↦ ?_) (Finset.sup_le fun p hp ↦ ?_)
  · rcases Finset.mem_product.1 hq with ⟨hq1, hq2⟩
    exact Finset.le_sup (f := fun p : ι × ι ↦ ‖f p.1 (ω p.2)‖₊) (Finset.mk_mem_product hq2 hq1)
  · rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
    exact Finset.le_sup (f := fun q : ι × ι ↦ ‖f q.2 (ω q.1)‖₊) (Finset.mk_mem_product hp2 hp1)

/-- `Finset.sup'` form of `banachCrossCoherence ω f N M` indexed over `M ×ˢ N`. -/
theorem banachCrossCoherence_swap_eq_sup' (ω : ι → X) (f : ι → StrongDual K X) {M N : Finset ι}
    (hMN : (M ×ˢ N).Nonempty) :
    banachCrossCoherence ω f N M = (M ×ˢ N).sup' hMN fun p : ι × ι ↦ ‖f p.1 (ω p.2)‖ := by
  rw [banachCrossCoherence_swap, ← Finset.sup'_eq_sup hMN]
  exact Finset.apply_sup'_eq_sup'_comp hMN (fun r : ℝ≥0 ↦ (r : ℝ)) fun a b ↦ NNReal.coe_max a b

section MainBounds

variable [IsUltrametricDist X] [Fintype ι]

/-- Cross-projection operator norm bound:
`‖P_N V P_M‖ ≤ max_{j ∈ M, k ∈ N} ‖g k (τ j)‖`. -/
theorem opNorm_banachCrossProj_le {f g : ι → StrongDual K X} {τ ω : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (hgω : IsDualOrthonormalBasis K g ω)
    (M N : Finset ι) :
    ‖(banachProj f τ N).comp
      ((banachBasisChangeEquiv hfτ hgω).toLinearIsometry.toContinuousLinearMap.comp
        (banachProj f τ M))‖ ≤ banachCrossCoherence τ g M N := by
  set V := banachBasisChangeEquiv hfτ hgω
  refine ContinuousLinearMap.opNorm_le_bound _ (banachCrossCoherence_nonneg τ g M N) fun x ↦ ?_
  change ‖banachProj f τ N (V (banachProj f τ M x))‖ ≤ banachCrossCoherence τ g M N * ‖x‖
  rw [norm_banachProj_eq hfτ N]
  refine (banachSubsetNorm_le_iff
    (mul_nonneg (banachCrossCoherence_nonneg τ g M N) (norm_nonneg x))).2 fun k hk ↦ ?_
  have hcoord : f k (V (banachProj f τ M x)) = ∑ j ∈ M, f j x * g k (τ j) := by
    rw [banachProj_apply, map_sum V, map_sum (f k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul]
    congr 1
    change f k (V (τ j)) = g k (τ j)
    rw [banachBasisChangeEquiv_apply, hfτ.toIsAuerbachSystem.apply_fintype_sum_smul]
  rw [hcoord]
  by_cases hM : M.Nonempty
  · obtain ⟨j₀, _⟩ := hM
    have hunit : ‖τ j₀‖ = 1 := hfτ.norm_vec_eq_one j₀
    calc
      ‖∑ j ∈ M, f j x * g k (τ j)‖
        = ‖(∑ j ∈ M, f j x * g k (τ j)) • τ j₀‖ := by
          rw [norm_smul, hunit, mul_one]
      _ = ‖∑ j ∈ M, (f j x * g k (τ j)) • τ j₀‖ := by
          rw [Finset.sum_smul]
      _ ≤ banachCrossCoherence τ g M N * ‖x‖ := by
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
            (mul_nonneg (banachCrossCoherence_nonneg τ g M N) (norm_nonneg x)) fun j hj ↦ ?_
          rw [norm_smul, hunit, mul_one, norm_mul, mul_comm]
          exact mul_le_mul (norm_apply_le_banachCrossCoherence hj hk)
            (hfτ.toIsAuerbachSystem.norm_apply_le j x) (norm_nonneg _)
            (banachCrossCoherence_nonneg τ g M N)
  · have hMe : M = ∅ := Finset.not_nonempty_iff_eq_empty.1 hM
    calc
      ‖∑ j ∈ M, f j x * g k (τ j)‖ = ‖∑ j ∈ (∅ : Finset ι), f j x * g k (τ j)‖ := by rw [hMe]
      _ = 0 := by simp
      _ ≤ banachCrossCoherence τ g M N * ‖x‖ :=
        mul_nonneg (banachCrossCoherence_nonneg τ g M N) (norm_nonneg x)

/-- Support lower bound: if `y` is supported on `M` in the basis `(f, τ)`, then
`(1 - ‖P_N V P_M‖) * ‖y‖ ≤ ‖y‖_{Nᶜ, g}`. -/
theorem banachSupport_lower_bound [DecidableEq ι] {f g : ι → StrongDual K X} {τ ω : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (hgω : IsDualOrthonormalBasis K g ω)
    (M N : Finset ι) {y : X} (hy : ∀ j ∉ M, f j y = 0) :
    (1 - ‖(banachProj f τ N).comp
      ((banachBasisChangeEquiv hfτ hgω).toLinearIsometry.toContinuousLinearMap.comp
        (banachProj f τ M))‖) * ‖y‖ ≤ banachSubsetNorm g Nᶜ y := by
  set V := banachBasisChangeEquiv hfτ hgω
  set T : X →L[K] X :=
    (banachProj f τ N).comp (V.toLinearIsometry.toContinuousLinearMap.comp (banachProj f τ M))
  have hPy : banachProj f τ M y = y := banachProj_eq_self_of_forall hfτ hy
  have hPVy : ‖banachProj f τ N (V y)‖ ≤ ‖T‖ * ‖y‖ := by
    have hEq : banachProj f τ N (V y) = T y := by
      change banachProj f τ N (V y) = banachProj f τ N (V (banachProj f τ M y))
      rw [hPy]
    rw [hEq]
    exact T.le_opNorm y
  have hCompl : banachProj f τ Nᶜ (V y) = V y - banachProj f τ N (V y) :=
    eq_sub_of_add_eq (banachProj_compl_add hfτ N (V y))
  calc
    (1 - ‖T‖) * ‖y‖ = ‖y‖ - ‖T‖ * ‖y‖ := by ring
    _ ≤ ‖y‖ - ‖banachProj f τ N (V y)‖ := sub_le_sub_left hPVy ‖y‖
    _ = ‖V y‖ - ‖banachProj f τ N (V y)‖ := by rw [V.norm_map y]
    _ ≤ ‖V y - banachProj f τ N (V y)‖ := norm_sub_norm_le _ _
    _ = ‖banachProj f τ Nᶜ (V y)‖ := by rw [← hCompl]
    _ = banachSubsetNorm g Nᶜ y := norm_banachProj_comp_equiv hfτ hgω Nᶜ y

end MainBounds

end CrossCoherenceAndBounds

/-! ### Non-Archimedean Ghobber-Jaming Uncertainty Principle -/

section MainUncertainty

variable {K X ι : Type*} [NontriviallyNormedField K] [NormedAddCommGroup X] [NormedSpace K X]
  [IsUltrametricDist X]

/-- **Non-Archimedean Ghobber-Jaming Uncertainty Principle**: for two orthonormal bases `(f, τ)`
and `(g, ω)` of `X` and subsets `M, N : Finset ι` satisfying `banachCrossCoherence τ g M N < 1`,
every `x : X` obeys
`‖x‖ ≤ (1 / (1 - banachCrossCoherence τ g M N)) * max ‖x‖_{Mᶜ, f} ‖x‖_{Nᶜ, g}`. -/
theorem nonarchimedeanGhobberJaming_uncertainty [Fintype ι] [DecidableEq ι]
    {f g : ι → StrongDual K X} {τ ω : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (hgω : IsDualOrthonormalBasis K g ω)
    {M N : Finset ι} (hMN : banachCrossCoherence τ g M N < 1) (x : X) :
    ‖x‖ ≤ (1 / (1 - banachCrossCoherence τ g M N)) *
      max (banachSubsetNorm f Mᶜ x) (banachSubsetNorm g Nᶜ x) := by
  set V := banachBasisChangeEquiv hfτ hgω
  set T : X →L[K] X :=
    (banachProj f τ N).comp (V.toLinearIsometry.toContinuousLinearMap.comp (banachProj f τ M))
  set μ : ℝ := banachCrossCoherence τ g M N
  have hT_le : ‖T‖ ≤ μ := opNorm_banachCrossProj_le hfτ hgω M N
  have hμ_pos : 0 < 1 - μ := sub_pos.2 hMN
  have hT_pos : 0 < 1 - ‖T‖ := lt_of_lt_of_le hμ_pos (sub_le_sub_left hT_le 1)
  have h1_le_invT : 1 ≤ 1 / (1 - ‖T‖) :=
    (le_div_iff₀ hT_pos).2 (by simpa only [one_mul] using sub_le_self 1 (norm_nonneg T))
  have hinv_le : 1 / (1 - ‖T‖) ≤ 1 / (1 - μ) :=
    one_div_le_one_div_of_le hμ_pos (sub_le_sub_left hT_le 1)
  have hPM_supp : ∀ j ∉ M, f j (banachProj f τ M x) = 0 := fun j hj ↦
    apply_banachProj_of_notMem hfτ hj x
  have hPM_lb : ‖banachProj f τ M x‖ ≤
      (1 / (1 - ‖T‖)) * banachSubsetNorm g Nᶜ (banachProj f τ M x) := by
    have hlb := banachSupport_lower_bound hfτ hgω M N hPM_supp
    rw [mul_comm (1 / (1 - ‖T‖)), one_div, ← div_eq_mul_inv]
    exact (le_div_iff₀ hT_pos).2 (by simpa only [mul_comm] using hlb)
  have hPM_nc : banachSubsetNorm g Nᶜ (banachProj f τ M x) ≤
      max (banachSubsetNorm f Mᶜ x) (banachSubsetNorm g Nᶜ x) := by
    have hPM_sub : banachProj f τ M x = x - banachProj f τ Mᶜ x :=
      banachProj_eq_sub_compl hfτ M x
    calc
      banachSubsetNorm g Nᶜ (banachProj f τ M x)
        = ‖banachProj f τ Nᶜ (V (banachProj f τ M x))‖ :=
          (norm_banachProj_comp_equiv hfτ hgω Nᶜ (banachProj f τ M x)).symm
      _ = ‖banachProj f τ Nᶜ (V x) - banachProj f τ Nᶜ (V (banachProj f τ Mᶜ x))‖ := by
          rw [hPM_sub, map_sub, map_sub]
      _ ≤ max ‖banachProj f τ Nᶜ (V x)‖ ‖banachProj f τ Nᶜ (V (banachProj f τ Mᶜ x))‖ := by
          rw [sub_eq_add_neg]
          simpa only [norm_neg] using IsUltrametricDist.norm_add_le_max
            (banachProj f τ Nᶜ (V x)) (-banachProj f τ Nᶜ (V (banachProj f τ Mᶜ x)))
      _ ≤ max (banachSubsetNorm g Nᶜ x) ‖banachProj f τ Mᶜ x‖ := by
          rw [norm_banachProj_comp_equiv hfτ hgω Nᶜ x]
          refine max_le_max_left _ ?_
          exact (norm_banachProj_le hfτ Nᶜ _).trans_eq (V.norm_map _)
      _ = max (banachSubsetNorm f Mᶜ x) (banachSubsetNorm g Nᶜ x) := by
          rw [norm_banachProj_eq hfτ Mᶜ x, max_comm]
  have hPMc_le : ‖banachProj f τ Mᶜ x‖ ≤
      (1 / (1 - ‖T‖)) * max (banachSubsetNorm f Mᶜ x) (banachSubsetNorm g Nᶜ x) := by
    rw [norm_banachProj_eq hfτ Mᶜ x]
    exact (le_max_left _ _).trans <|
      le_mul_of_one_le_left (le_max_of_le_left (banachSubsetNorm_nonneg f Mᶜ x)) h1_le_invT
  have hPM_le : ‖banachProj f τ M x‖ ≤
      (1 / (1 - ‖T‖)) * max (banachSubsetNorm f Mᶜ x) (banachSubsetNorm g Nᶜ x) :=
    hPM_lb.trans (mul_le_mul_of_nonneg_left hPM_nc (one_div_nonneg.2 hT_pos.le))
  have hx_bound : ‖x‖ ≤ (1 / (1 - ‖T‖)) *
      max (banachSubsetNorm f Mᶜ x) (banachSubsetNorm g Nᶜ x) := by
    calc
      ‖x‖ = ‖banachProj f τ Mᶜ x + banachProj f τ M x‖ := by
          rw [banachProj_compl_add hfτ M x]
      _ ≤ max ‖banachProj f τ Mᶜ x‖ ‖banachProj f τ M x‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ ≤ (1 / (1 - ‖T‖)) * max (banachSubsetNorm f Mᶜ x) (banachSubsetNorm g Nᶜ x) :=
          max_le hPMc_le hPM_le
  exact hx_bound.trans <| mul_le_mul_of_nonneg_right hinv_le
    (le_max_of_le_left (banachSubsetNorm_nonneg f Mᶜ x))

/-- **Non-Archimedean Ghobber-Jaming support uniqueness**: if `banachCrossCoherence τ g M N < 1`
and `x` is supported on `M` in `(f, τ)` and on `N` in `(g, ω)`, then `x = 0`. -/
theorem nonarchimedeanGhobberJaming_support_uniqueness [Finite ι]
    {f g : ι → StrongDual K X} {τ ω : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (hgω : IsDualOrthonormalBasis K g ω)
    {M N : Finset ι} (hMN : banachCrossCoherence τ g M N < 1) {x : X}
    (hxM : ∀ j ∉ M, f j x = 0) (hxN : ∀ k ∉ N, g k x = 0) :
    x = 0 := by
  let _ := Fintype.ofFinite ι
  classical
  have hle := nonarchimedeanGhobberJaming_uncertainty hfτ hgω hMN x
  have hf0 : banachSubsetNorm f Mᶜ x = 0 :=
    banachSubsetNorm_eq_zero_of_forall fun j hj ↦ hxM j (Finset.mem_compl.1 hj)
  have hg0 : banachSubsetNorm g Nᶜ x = 0 :=
    banachSubsetNorm_eq_zero_of_forall fun k hk ↦ hxN k (Finset.mem_compl.1 hk)
  rw [hf0, hg0, max_self, mul_zero] at hle
  exact norm_eq_zero.1 (le_antisymm hle (norm_nonneg x))

/-- `Finset.sup'` convenience form of `nonarchimedeanGhobberJaming_uncertainty` when `M ×ˢ N`,
`Mᶜ`, and `Nᶜ` are nonempty. -/
theorem nonarchimedeanGhobberJaming_uncertainty_sup' [Fintype ι] [DecidableEq ι]
    {f g : ι → StrongDual K X} {τ ω : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (hgω : IsDualOrthonormalBasis K g ω)
    {M N : Finset ι} (hMN_ne : (M ×ˢ N).Nonempty) (hMc_ne : Mᶜ.Nonempty) (hNc_ne : Nᶜ.Nonempty)
    (hMN : ((M ×ˢ N).sup' hMN_ne fun p : ι × ι ↦ ‖g p.2 (τ p.1)‖) < 1) (x : X) :
    ‖x‖ ≤ (1 / (1 - (M ×ˢ N).sup' hMN_ne fun p : ι × ι ↦ ‖g p.2 (τ p.1)‖)) *
      max (Mᶜ.sup' hMc_ne fun j ↦ ‖f j x‖) (Nᶜ.sup' hNc_ne fun k ↦ ‖g k x‖) := by
  rw [← banachCrossCoherence_eq_sup' τ g hMN_ne, ← banachSubsetNorm_eq_sup' f hMc_ne x,
    ← banachSubsetNorm_eq_sup' g hNc_ne x]
  exact nonarchimedeanGhobberJaming_uncertainty hfτ hgω
    ((banachCrossCoherence_eq_sup' τ g hMN_ne).symm ▸ hMN) x

end MainUncertainty

/-! ### Swapped Theorem: Literal Disproof, Sharp Repair, and Support Uniqueness -/

section SwappedTheorem

/-- Disproof of the literal swapped-basis inequality in which `f` and `g` are interchanged without
interchanging `Mᶜ` and `Nᶜ`. Using the standard basis `(f, τ)` on `Fin 3 → ℚ_[2]`, its cyclic
shift `(g, ω)`, `M = {0}`, `N = {1}`, and `x = ![0, 1, 0]`, the coherence satisfies
`banachCrossCoherence ω f N M = max_{j∈M, k∈N} ‖f j (ω k)‖ = 0 < 1`, yet `‖x‖ = 1` while
`max (banachSubsetNorm g Mᶜ x) (banachSubsetNorm f Nᶜ x) = 0`. -/
theorem nonarchimedeanGhobberJaming_swapped_literal_false :
    ∃ (f : Fin 3 → StrongDual ℚ_[2] (Fin 3 → ℚ_[2])) (τ : Fin 3 → (Fin 3 → ℚ_[2]))
      (g : Fin 3 → StrongDual ℚ_[2] (Fin 3 → ℚ_[2])) (ω : Fin 3 → (Fin 3 → ℚ_[2]))
      (M N : Finset (Fin 3)) (x : Fin 3 → ℚ_[2]),
      IsDualOrthonormalBasis ℚ_[2] f τ ∧ IsDualOrthonormalBasis ℚ_[2] g ω ∧
        banachCrossCoherence ω f N M < 1 ∧
        ¬ (‖x‖ ≤ (1 / (1 - banachCrossCoherence ω f N M)) *
          max (banachSubsetNorm g Mᶜ x) (banachSubsetNorm f Nᶜ x)) := by
  let f : Fin 3 → StrongDual ℚ_[2] (Fin 3 → ℚ_[2]) := fun j ↦ ContinuousLinearMap.proj j
  let τ : Fin 3 → (Fin 3 → ℚ_[2]) := fun j ↦ Pi.single j (1 : ℚ_[2])
  let hfτ : IsDualOrthonormalBasis ℚ_[2] f τ := isDualOrthonormalBasis_padicPi 2 3
  let σ : Equiv.Perm (Fin 3) := Equiv.addRight (1 : Fin 3)
  let g : Fin 3 → StrongDual ℚ_[2] (Fin 3 → ℚ_[2]) := fun k ↦ f (σ k)
  let ω : Fin 3 → (Fin 3 → ℚ_[2]) := fun k ↦ τ (σ k)
  have hgω : IsDualOrthonormalBasis ℚ_[2] g ω := by
    rw [isDualOrthonormalBasis_def]
    refine ⟨hfτ.linearIndependent.comp σ σ.injective, ?_, fun j k ↦ ?_,
      fun j ↦ hfτ.norm_vec_le_one (σ j), fun j ↦ hfτ.norm_dual_le_one (σ j)⟩
    · have hrange : Set.range ω = Set.range τ := by
        change Set.range (τ ∘ σ) = Set.range τ
        rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]
      rw [hrange, hfτ.span_eq]
    · simp only [g, ω, hfτ.apply_eq_ite, σ.apply_eq_iff_eq]
  let M : Finset (Fin 3) := {0}
  let N : Finset (Fin 3) := {1}
  let x : Fin 3 → ℚ_[2] := ![0, 1, 0]
  have hcoh : banachCrossCoherence ω f N M = 0 := by
    refine le_antisymm ?_ (banachCrossCoherence_nonneg ω f N M)
    rw [banachCrossCoherence_def, ← NNReal.coe_zero, NNReal.coe_le_coe]
    refine Finset.sup_le fun p hp ↦ ?_
    rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
    rw [Finset.mem_singleton] at hp1 hp2
    have hf0 : f p.2 (ω p.1) = 0 := by
      rw [hp1, hp2]
      change (Pi.single (σ 1) (1 : ℚ_[2]) : Fin 3 → ℚ_[2]) 0 = 0
      have h12 : (σ 1 : Fin 3) = 2 := by decide
      rw [h12, Pi.single_eq_of_ne (by decide)]
    rw [hf0, nnNorm_zero]
  have hgM : banachSubsetNorm g Mᶜ x = 0 := by
    refine banachSubsetNorm_eq_zero_of_forall fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Finset.mem_compl.1 hk ∘ Finset.mem_singleton.2
    fin_cases k
    · exact absurd rfl hk0
    · change x (σ 1) = 0
      have hσ : (σ 1 : Fin 3) = 2 := by decide
      rw [hσ]; rfl
    · change x (σ 2) = 0
      have hσ : (σ 2 : Fin 3) = 0 := by decide
      rw [hσ]; rfl
  have hfN : banachSubsetNorm f Nᶜ x = 0 := by
    refine banachSubsetNorm_eq_zero_of_forall fun j hj ↦ ?_
    have hj1 : j ≠ 1 := Finset.mem_compl.1 hj ∘ Finset.mem_singleton.2
    fin_cases j
    · rfl
    · exact absurd rfl hj1
    · rfl
  have hx1 : (1 : ℝ) ≤ ‖x‖ := by
    have h := norm_le_pi_norm x 1
    simpa [x] using h
  refine ⟨f, τ, g, ω, M, N, x, hfτ, hgω, ?_, ?_⟩
  · rw [hcoh]; norm_num
  · rw [hcoh, hgM, hfN, max_self, mul_zero]
    linarith

/-- Sharp repaired swapped Non-Archimedean Ghobber-Jaming Uncertainty Principle: interchanging
`(f, τ)` with `(g, ω)` and `M` with `N` in `nonarchimedeanGhobberJaming_uncertainty` yields,
whenever `banachCrossCoherence ω f N M < 1` (equivalently `max_{j∈M, k∈N} ‖f j (ω k)‖ < 1`),
`‖x‖ ≤ (1 / (1 - banachCrossCoherence ω f N M)) * max ‖x‖_{Mᶜ, f} ‖x‖_{Nᶜ, g}`. -/
theorem nonarchimedeanGhobberJaming_swapped {K X ι : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X] [Fintype ι] [DecidableEq ι]
    {f g : ι → StrongDual K X} {τ ω : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (hgω : IsDualOrthonormalBasis K g ω)
    {M N : Finset ι} (hMN : banachCrossCoherence ω f N M < 1) (x : X) :
    ‖x‖ ≤ (1 / (1 - banachCrossCoherence ω f N M)) *
      max (banachSubsetNorm f Mᶜ x) (banachSubsetNorm g Nᶜ x) := by
  simpa only [max_comm] using nonarchimedeanGhobberJaming_uncertainty hgω hfτ hMN x

/-- Support uniqueness corollary of the swapped uncertainty principle: if
`banachCrossCoherence ω f N M < 1` (equivalently `max_{j∈M, k∈N} ‖f j (ω k)‖ < 1`), and `x` is
supported on `M` in `(f, τ)` and on `N` in `(g, ω)`, then `x = 0`. -/
theorem nonarchimedeanGhobberJaming_swapped_support_uniqueness {K X ι : Type*}
    [NontriviallyNormedField K] [NormedAddCommGroup X] [NormedSpace K X]
    [IsUltrametricDist X] [Finite ι]
    {f g : ι → StrongDual K X} {τ ω : ι → X}
    (hfτ : IsDualOrthonormalBasis K f τ) (hgω : IsDualOrthonormalBasis K g ω)
    {M N : Finset ι} (hMN : banachCrossCoherence ω f N M < 1) {x : X}
    (hxM : ∀ j ∉ M, f j x = 0) (hxN : ∀ k ∉ N, g k x = 0) :
    x = 0 := by
  let _ := Fintype.ofFinite ι
  classical
  have hle := nonarchimedeanGhobberJaming_swapped hfτ hgω hMN x
  have hf0 : banachSubsetNorm f Mᶜ x = 0 :=
    banachSubsetNorm_eq_zero_of_forall fun j hj ↦ hxM j (Finset.mem_compl.1 hj)
  have hg0 : banachSubsetNorm g Nᶜ x = 0 :=
    banachSubsetNorm_eq_zero_of_forall fun k hk ↦ hxN k (Finset.mem_compl.1 hk)
  rw [hf0, hg0, max_self, mul_zero] at hle
  exact norm_eq_zero.1 (le_antisymm hle (norm_nonneg x))

end SwappedTheorem

/-! ### Non-vacuity and inner-product separation witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2 → ℚ_[3]`: using the standard basis `(f, τ)` and the sheared
orthonormal basis `ω₀ = ![1, 0]`, `ω₁ = ![3, 1]` (`g₀ = proj₀ - 3 • proj₁`, `g₁ = proj₁`) with
`M = {1}` and `N = {0}`, the cross-coherence equals `1 / 3 ∈ (0, 1)` and the uncertainty inequality
holds for every `x : Fin 2 → ℚ_[3]`. -/
theorem nonarchimedeanGhobberJaming_witness_padicThree :
    ∃ (f : Fin 2 → StrongDual ℚ_[3] (Fin 2 → ℚ_[3])) (τ : Fin 2 → (Fin 2 → ℚ_[3]))
      (g : Fin 2 → StrongDual ℚ_[3] (Fin 2 → ℚ_[3])) (ω : Fin 2 → (Fin 2 → ℚ_[3]))
      (M N : Finset (Fin 2)),
      IsDualOrthonormalBasis ℚ_[3] f τ ∧ IsDualOrthonormalBasis ℚ_[3] g ω ∧
        0 < banachCrossCoherence τ g M N ∧
        banachCrossCoherence τ g M N = 1 / 3 ∧
        banachCrossCoherence τ g M N < 1 ∧
        ∀ x : Fin 2 → ℚ_[3],
          ‖x‖ ≤ (1 / (1 - banachCrossCoherence τ g M N)) *
            max (banachSubsetNorm f Mᶜ x) (banachSubsetNorm g Nᶜ x) := by
  let f : Fin 2 → StrongDual ℚ_[3] (Fin 2 → ℚ_[3]) := fun j ↦ ContinuousLinearMap.proj j
  let τ : Fin 2 → (Fin 2 → ℚ_[3]) := fun j ↦ Pi.single j (1 : ℚ_[3])
  have hfτ : IsDualOrthonormalBasis ℚ_[3] f τ := isDualOrthonormalBasis_padicPi 3 2
  have hnorm3 : ‖(3 : ℚ_[3])‖ = 1 / 3 := by
    simpa [one_div] using Padic.norm_p (p := 3)
  let Vfun : (Fin 2 → ℚ_[3]) →ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) :=
    { toFun := fun x ↦ ![x 0 + 3 * x 1, x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [smul_eq_mul]; ring }
  let Vinv : (Fin 2 → ℚ_[3]) →ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) :=
    { toFun := fun x ↦ ![x 0 - 3 * x 1, x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [smul_eq_mul]; ring }
  let Ve : (Fin 2 → ℚ_[3]) ≃ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) :=
    LinearEquiv.ofLinearMap Vfun Vinv
      (LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp [Vfun, Vinv])
      (LinearMap.ext fun x ↦ by ext i; fin_cases i <;> simp [Vfun, Vinv])
  have hViso : ∀ x : Fin 2 → ℚ_[3], ‖Ve x‖ = ‖x‖ := fun x ↦ by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i ↦ ?_
      fin_cases i
      · change ‖x 0 + 3 * x 1‖ ≤ ‖x‖
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_le_pi_norm x 0) ?_)
        rw [norm_mul, hnorm3]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (norm_le_pi_norm x 1)
      · exact norm_le_pi_norm x 1
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (Ve x))).2 fun i ↦ ?_
      fin_cases i
      · change ‖x 0‖ ≤ ‖Ve x‖
        have hx0 : x 0 = Ve x 0 + -(3 * Ve x 1) := by simp [Ve, Vfun]
        rw [hx0]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_le_pi_norm _ 0) ?_)
        rw [norm_neg, norm_mul, hnorm3]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
          (norm_le_pi_norm (Ve x) 1)
      · exact norm_le_pi_norm (Ve x) 1
  let V : (Fin 2 → ℚ_[3]) ≃ₗᵢ[ℚ_[3]] (Fin 2 → ℚ_[3]) := { Ve with norm_map' := hViso }
  let g : Fin 2 → StrongDual ℚ_[3] (Fin 2 → ℚ_[3]) :=
    ![f 0 - (3 : ℚ_[3]) • f 1, f 1]
  let ω : Fin 2 → (Fin 2 → ℚ_[3]) := ![![1, 0], ![3, 1]]
  have hgω : IsDualOrthonormalBasis ℚ_[3] g ω := by
    rw [hfτ.isDualOrthonormalBasis_iff_exists_linearIsometryEquiv]
    refine ⟨V, fun j ↦ ?_, fun j ↦ ?_⟩
    · ext x
      fin_cases j
      · change (f 0 - (3 : ℚ_[3]) • f 1) x = f 0 (Vinv x)
        simp [f, Vinv, smul_eq_mul, sub_eq_add_neg]
      · change f 1 x = f 1 (Vinv x)
        simp [f, Vinv]
    · ext i
      fin_cases j <;> fin_cases i <;> simp [ω, τ, V, Ve, Vfun]
  let M : Finset (Fin 2) := {1}
  let N : Finset (Fin 2) := {0}
  have hcoh : banachCrossCoherence τ g M N = 1 / 3 := by
    have hne : (M ×ˢ N).Nonempty := ⟨(1, 0), Finset.mk_mem_product (by simp [M]) (by simp [N])⟩
    rw [banachCrossCoherence_eq_sup' τ g hne]
    have hsup : ((M ×ˢ N).sup' hne fun p : Fin 2 × Fin 2 ↦ ‖g p.2 (τ p.1)‖) = ‖g 0 (τ 1)‖ := by
      refine le_antisymm (Finset.sup'_le hne _ fun p hp ↦ ?_) ?_
      · rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
        simp only [M, N, Finset.mem_singleton] at hp1 hp2
        rw [hp1, hp2]
      · exact Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦ ‖g p.2 (τ p.1)‖)
          (Finset.mk_mem_product (by simp [M]) (by simp [N]))
    rw [hsup]
    have hval : g 0 (τ 1) = -(3 : ℚ_[3]) := by
      simp [g, f, τ]
    rw [hval, norm_neg, hnorm3]
  have hcoh_lt : banachCrossCoherence τ g M N < 1 := by
    rw [hcoh]; norm_num
  refine ⟨f, τ, g, ω, M, N, hfτ, hgω, ?_, hcoh, hcoh_lt, ?_⟩
  · rw [hcoh]; norm_num
  · exact nonarchimedeanGhobberJaming_uncertainty hfτ hgω hcoh_lt

local instance instFactPrimeFiveNGJ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- On `Fin 2 → ℚ_[5]`, the vector `x = ![1, 2]` satisfies
`‖NormedSpace.padicInner ℚ_[5] x x‖ = 1 / 5 < 1 = ‖x‖ ^ 2`, showing that the $p$-adic norm is
not induced by the $p$-adic inner product. -/
theorem padicNorm_strictly_gt_inner_sq_witness :
    ∃ x : Fin 2 → ℚ_[5],
      ‖NormedSpace.padicInner ℚ_[5] x x‖ = 1 / 5 ∧
      ‖x‖ ^ 2 = 1 ∧
      ‖NormedSpace.padicInner ℚ_[5] x x‖ < ‖x‖ ^ 2 := by
  let x : Fin 2 → ℚ_[5] := ![1, 2]
  have hinner : NormedSpace.padicInner ℚ_[5] x x = (5 : ℚ_[5]) := by
    rw [show NormedSpace.padicInner ℚ_[5] x x = NormedSpace.piPadicInner x x from
      NormedSpace.padicInner_pi_apply x x, NormedSpace.piPadicInner_def, Fin.sum_univ_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hnorm5 : ‖NormedSpace.padicInner ℚ_[5] x x‖ = 1 / 5 := by
    rw [hinner]
    simpa [one_div] using Padic.norm_p (p := 5)
  have hnorm2 : ‖(2 : ℚ_[5])‖ = 1 := by
    change ‖((2 : ℕ) : ℚ_[5])‖ = 1
    rw [Padic.norm_natCast_eq_one_iff]
    decide
  have hnormx : ‖x‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
      fin_cases i
      · simp [x]
      · simp [x, hnorm2]
    · simpa [x] using norm_le_pi_norm x 0
  have hsq : ‖x‖ ^ 2 = 1 := by rw [hnormx, one_pow]
  refine ⟨x, hnorm5, hsq, ?_⟩
  rw [hnorm5, hsq]
  norm_num

end Witnesses

end Papers.arxiv_2506_18913
