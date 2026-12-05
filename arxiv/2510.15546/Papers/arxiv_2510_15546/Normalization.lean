module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Papers.arxiv_2510_15546.ClosableForms
public import Papers.arxiv_2510_15546.Forms

import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Normalized Hodge Blocks, Pullback Forms, Friedrichs Realizations, and Horak–Jost Degrees

Formalizes the parallel normalization conventions, unconditional unitary conjugation, and raw and
scaled down/up degree families of Section 4.3 (`sec:normalization`) of Ennaceur and Jadlaoui
(`arXiv:2510.15546`).

## Main declarations

* `Papers.arxiv_2510_15546`: `compactUnweightedSkewCore`, `dense_compactUnweightedSkewCore`,
  `unweightedL2OfCompact`, `normalizedSkewDownFun`, `normalizedSkewUpFun`,
  `normalizedSkewHodgeFun`, `normDownBlockPMap`, `normUpBlockPMap`, `normHodgeBlockPMap`,
  `normDownBlockForm`, `normUpBlockForm`, `normHodgeBlockForm`, `normDownBlockForm_succ_self`,
  `normUpBlockForm_lt_self`, `normDownBlockForm_eq_tsum_normalizedSkewDownFun`,
  `normUpBlockForm_eq_tsum_normalizedSkewUpFun`,
  `normHodgeBlockForm_eq_tsum_normalizedSkewHodgeFun`, `weightedDownBlockOpF`,
  `weightedUpBlockOpF`, `weightedHodgeBlockOpF`, `normDownBlockOpF`, `normUpBlockOpF`,
  `normHodgeBlockOpF`, `weightedHodgeBlockSemigroup`, `normHodgeBlockSemigroup`,
  `unitaryConj_weightedDownBlockOpF`, `unitaryConj_weightedUpBlockOpF`,
  `unitaryConj_weightedHodgeBlockOpF`, `resolventSet_normHodgeBlockOpF`,
  `resolvent_normHodgeBlockOpF`, `spectrum_normHodgeBlockOpF`, `realSpectralPVM_normHodgeBlockOpF`,
  `normHodgeBlockSemigroup_eq_conj`, `rawUpDegreeAt`, `simplexRawUpRatio`, `HasBoundedRawUpDeg`,
  `HasBoundedRawDownDeg`, `rawUpDegENNReal`, `rawDownDegENNReal`, `rawUpDeg`, `rawDownDeg`,
  `upDeg`, `downDeg`, `rawDownDeg_succ_eq_rawUpDeg`, `downDeg_succ_eq_upDeg`.

## Source correspondence

Corresponds to `0712_v26.tex`:
* `\label{eq:norm-blocks}`: `normalizedSkewDownFun`, `normalizedSkewUpFun`,
  `normalizedSkewHodgeFun`, `normDownBlockPMap`, `normUpBlockPMap`, `normHodgeBlockPMap`,
  `normDownBlockOpF`, `normUpBlockOpF`, `normHodgeBlockOpF`, `unitaryConj_weightedDownBlockOpF`,
  `unitaryConj_weightedUpBlockOpF`, `unitaryConj_weightedHodgeBlockOpF`,
  `resolventSet_normHodgeBlockOpF`, `resolvent_normHodgeBlockOpF`, `spectrum_normHodgeBlockOpF`,
  `realSpectralPVM_normHodgeBlockOpF`, `normHodgeBlockSemigroup_eq_conj`.
* `\label{eq:Lminus-norm-id}`: `normDownBlockForm_succ_self`, `normUpBlockForm_lt_self`.
* `\label{eq:deg-du}`, `\label{eq:Dk-conv}`:
  `rawUpDegreeAt`, `simplexRawUpRatio`, `HasBoundedRawUpDeg`, `HasBoundedRawDownDeg`,
  `rawUpDegENNReal`, `rawDownDegENNReal`, `rawUpDeg`, `rawDownDeg`, `upDeg`, `downDeg`.
* `\label{rem:degrees-coincide}`: `rawDownDeg_succ_eq_rawUpDeg`, `downDeg_succ_eq_upDeg`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2510_15546

/-! ### 1. Unweighted compact skew core, normalized blocks, forms, and Friedrichs operators -/

section NormalizedBlocks

variable {V : Type*} {n : ℕ}

/-- Compactly supported unweighted skew core `\mathcal{C}^k_c(V) ⊂ skewL2Subspace`, defined as the
preimage of `compactSkewCore` under the unitary `unweightedToWeightedEquiv`. -/
def compactUnweightedSkewCore (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) :
    Submodule ℂ (skewL2Subspace S.graph.toSimpleGraph k) :=
  (compactSkewCore S k hk).comap (unweightedToWeightedEquiv S k hk).toLinearMap

theorem compactUnweightedSkewCore_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) :
    compactUnweightedSkewCore S k hk =
      (compactSkewCore S k hk).comap (unweightedToWeightedEquiv S k hk).toLinearMap := by rfl

theorem mem_compactUnweightedSkewCore_iff_weighted {S : WeightedFlagComplex V n} {k : ℕ}
    {hk : k ≤ n} {u : skewL2Subspace S.graph.toSimpleGraph k} :
    u ∈ compactUnweightedSkewCore S k hk ↔
      unweightedToWeightedEquiv S k hk u ∈ compactSkewCore S k hk := by rfl

@[simp] theorem mem_compactUnweightedSkewCore_iff {S : WeightedFlagComplex V n} {k : ℕ}
    {hk : k ≤ n} {u : skewL2Subspace S.graph.toSimpleGraph k} :
    u ∈ compactUnweightedSkewCore S k hk ↔ (Function.support (unweightedToCochain u)).Finite := by
  rw [mem_compactUnweightedSkewCore_iff_weighted, mem_compactSkewCore_iff]
  have hsupp : Function.support (unweightedToWeightedEquiv S k hk u).toCochain =
      Function.support (unweightedToCochain u) := by
    ext x
    simp only [Function.mem_support, unweightedToWeightedEquiv_toCochain, ne_eq, div_eq_zero_iff,
      Complex.ofReal_eq_zero, (Real.sqrt_pos.mpr (S.weightOnClique_pos hk x)).ne', or_false]
  rw [hsupp]

/-- Density of `compactUnweightedSkewCore S k hk` in unweighted `skewL2Subspace`. -/
theorem dense_compactUnweightedSkewCore (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) :
    Dense (compactUnweightedSkewCore S k hk : Set (skewL2Subspace S.graph.toSimpleGraph k)) := by
  let U := unweightedToWeightedEquiv S k hk
  have hset : (compactUnweightedSkewCore S k hk : Set (skewL2Subspace S.graph.toSimpleGraph k)) =
      U.symm '' (compactSkewCore S k hk : Set (WeightedL2Cochain S k hk)) := by
    ext u; constructor
    · intro hu; exact ⟨U u, hu, U.symm_apply_apply u⟩
    · rintro ⟨f, hf, rfl⟩; change U (U.symm f) ∈ compactSkewCore S k hk; rwa [U.apply_symm_apply]
  rw [hset]
  exact U.symm.surjective.denseRange.dense_image U.symm.continuous (dense_compactSkewCore S k hk)

/-- Unweighted `ℓ²` skew cochain associated with a finitely supported skew cochain `φ`. -/
def unweightedL2OfCompact (S : WeightedFlagComplex V n) {k : ℕ} (hk : k ≤ n)
    (φ : OrderedClique S.graph.toSimpleGraph k → ℂ)
    (hφ : IsSkewCochain S.graph.toSimpleGraph k φ)
    (hsupp : (Function.support φ).Finite) : skewL2Subspace S.graph.toSimpleGraph k :=
  (unweightedToWeightedEquiv S k hk).symm <|
    weightedL2OfCompact S hk (fun x ↦ φ x / (Real.sqrt (S.weightOnClique x) : ℂ))
      (fun x π ↦ by simp only [S.weightOnClique_permute, hφ x π, mul_div_assoc])
      (hsupp.subset fun x hx h0 ↦ hx (by simp [h0]))

@[simp] theorem unweightedToCochain_unweightedL2OfCompact (S : WeightedFlagComplex V n) {k : ℕ}
    (hk : k ≤ n) (φ : OrderedClique S.graph.toSimpleGraph k → ℂ)
    (hφ : IsSkewCochain S.graph.toSimpleGraph k φ) (hsupp : (Function.support φ).Finite) :
    unweightedToCochain (unweightedL2OfCompact S hk φ hφ hsupp) = φ := by
  ext x
  have hsqrt : (Real.sqrt (S.weightOnClique x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (S.weightOnClique_pos hk x)).ne'
  have h1 := unweightedToWeightedEquiv_toCochain (S := S) (k := k) (hk := hk)
    (unweightedL2OfCompact S hk φ hφ hsupp) x
  have h2 : (unweightedToWeightedEquiv S k hk
      (unweightedL2OfCompact S hk φ hφ hsupp)).toCochain x =
      φ x / (Real.sqrt (S.weightOnClique x) : ℂ) := by
    change (unweightedToWeightedEquiv S k hk
      ((unweightedToWeightedEquiv S k hk).symm _)).toCochain x = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact congr_fun (toCochain_weightedL2OfCompact S hk _ _ _) x
  rw [h2] at h1
  exact (div_left_inj₀ hsqrt).mp h1.symm

/-- Every `unweightedL2OfCompact` vector belongs to `compactUnweightedSkewCore`. -/
theorem unweightedL2OfCompact_mem_compactUnweightedSkewCore (S : WeightedFlagComplex V n) {k : ℕ}
    (hk : k ≤ n) (φ : OrderedClique S.graph.toSimpleGraph k → ℂ)
    (hφ : IsSkewCochain S.graph.toSimpleGraph k φ) (hsupp : (Function.support φ).Finite) :
    unweightedL2OfCompact S hk φ hφ hsupp ∈ compactUnweightedSkewCore S k hk := by
  rw [mem_compactUnweightedSkewCore_iff, unweightedToCochain_unweightedL2OfCompact]
  exact hsupp

/-- Normalized pointwise down-Laplacian action `\mathbb{L}_k^- = M_k^{1/2} \mathbf{L}_k^-
M_k^{-1/2}` on cochains. -/
def normalizedSkewDownFun (S : WeightedFlagComplex V n) (k : ℕ)
    (φ : OrderedClique S.graph.toSimpleGraph k → ℂ)
    (x : OrderedClique S.graph.toSimpleGraph k) : ℂ :=
  (Real.sqrt (S.weightOnClique x) : ℂ) *
    downBlockFun S k (fun y ↦ φ y / (Real.sqrt (S.weightOnClique y) : ℂ)) x

theorem normalizedSkewDownFun_def (S : WeightedFlagComplex V n) (k : ℕ)
    (φ : OrderedClique S.graph.toSimpleGraph k → ℂ)
    (x : OrderedClique S.graph.toSimpleGraph k) :
    normalizedSkewDownFun S k φ x = (Real.sqrt (S.weightOnClique x) : ℂ) *
      downBlockFun S k (fun y ↦ φ y / (Real.sqrt (S.weightOnClique y) : ℂ)) x := by rfl

@[simp] theorem normalizedSkewDownFun_zero (S : WeightedFlagComplex V n)
    (φ : OrderedClique S.graph.toSimpleGraph 0 → ℂ)
    (x : OrderedClique S.graph.toSimpleGraph 0) :
    normalizedSkewDownFun S 0 φ x = 0 := by
  simp [normalizedSkewDownFun_def, downBlockFun_def]

/-- Normalized pointwise up-Laplacian action `\mathbb{L}_k^+ = M_k^{1/2} \mathbf{L}_k^+
M_k^{-1/2}` on cochains. -/
def normalizedSkewUpFun (S : WeightedFlagComplex V n) (k : ℕ)
    (φ : OrderedClique S.graph.toSimpleGraph k → ℂ)
    (x : OrderedClique S.graph.toSimpleGraph k) : ℂ :=
  (Real.sqrt (S.weightOnClique x) : ℂ) *
    upBlockFun S k (fun y ↦ φ y / (Real.sqrt (S.weightOnClique y) : ℂ)) x

theorem normalizedSkewUpFun_def (S : WeightedFlagComplex V n) (k : ℕ)
    (φ : OrderedClique S.graph.toSimpleGraph k → ℂ)
    (x : OrderedClique S.graph.toSimpleGraph k) :
    normalizedSkewUpFun S k φ x = (Real.sqrt (S.weightOnClique x) : ℂ) *
      upBlockFun S k (fun y ↦ φ y / (Real.sqrt (S.weightOnClique y) : ℂ)) x := by rfl

@[simp] theorem normalizedSkewUpFun_top (S : WeightedFlagComplex V n)
    (φ : OrderedClique S.graph.toSimpleGraph n → ℂ)
    (x : OrderedClique S.graph.toSimpleGraph n) :
    normalizedSkewUpFun S n φ x = 0 := by
  simp [normalizedSkewUpFun_def]

/-- Normalized pointwise Hodge block `\widetilde{\Delta}_k = \mathbb{L}_k^- + \mathbb{L}_k^+`. -/
def normalizedSkewHodgeFun (S : WeightedFlagComplex V n) (k : ℕ)
    (φ : OrderedClique S.graph.toSimpleGraph k → ℂ)
    (x : OrderedClique S.graph.toSimpleGraph k) : ℂ :=
  normalizedSkewDownFun S k φ x + normalizedSkewUpFun S k φ x

theorem normalizedSkewHodgeFun_def (S : WeightedFlagComplex V n) (k : ℕ)
    (φ : OrderedClique S.graph.toSimpleGraph k → ℂ)
    (x : OrderedClique S.graph.toSimpleGraph k) :
    normalizedSkewHodgeFun S k φ x =
      normalizedSkewDownFun S k φ x + normalizedSkewUpFun S k φ x := by rfl

/-- Pointwise conjugation formula `\widetilde{\Delta}_k = M_k^{1/2} \Delta_k M_k^{-1/2}`. -/
theorem normalizedSkewHodgeFun_eq_sqrt_mul_hodgeBlockFun (S : WeightedFlagComplex V n) (k : ℕ)
    (φ : OrderedClique S.graph.toSimpleGraph k → ℂ)
    (x : OrderedClique S.graph.toSimpleGraph k) :
    normalizedSkewHodgeFun S k φ x = (Real.sqrt (S.weightOnClique x) : ℂ) *
      hodgeBlockFun S k (fun y ↦ φ y / (Real.sqrt (S.weightOnClique y) : ℂ)) x := by
  rw [normalizedSkewHodgeFun_def, normalizedSkewDownFun_def, normalizedSkewUpFun_def,
    hodgeBlockFun_def, Pi.add_apply, mul_add]

/-- `normalizedSkewDownFun` preserves alternating skew-symmetry. -/
theorem isSkewCochain_normalizedSkewDownFun (S : WeightedFlagComplex V n) (k : ℕ)
    {φ : OrderedClique S.graph.toSimpleGraph k → ℂ}
    (hφ : IsSkewCochain S.graph.toSimpleGraph k φ) :
    IsSkewCochain S.graph.toSimpleGraph k (normalizedSkewDownFun S k φ) := by
  have hdiv : IsSkewCochain S.graph.toSimpleGraph k
      (fun y ↦ φ y / (Real.sqrt (S.weightOnClique y) : ℂ)) := fun y π ↦ by
    dsimp only; rw [S.weightOnClique_permute, hφ y π, mul_div_assoc]
  cases k with
  | zero => intro x π; simp
  | succ k' =>
    intro x π
    rw [normalizedSkewDownFun_def, normalizedSkewDownFun_def, S.weightOnClique_permute,
      downBlockFun_def]
    dsimp only
    rw [isSkewCochain_coboundary (isSkewCochain_codifferential hdiv) x π]
    ring

/-- `normalizedSkewUpFun` preserves alternating skew-symmetry. -/
theorem isSkewCochain_normalizedSkewUpFun (S : WeightedFlagComplex V n) (k : ℕ)
    {φ : OrderedClique S.graph.toSimpleGraph k → ℂ}
    (hφ : IsSkewCochain S.graph.toSimpleGraph k φ) :
    IsSkewCochain S.graph.toSimpleGraph k (normalizedSkewUpFun S k φ) := by
  have hdiv : IsSkewCochain S.graph.toSimpleGraph k
      (fun y ↦ φ y / (Real.sqrt (S.weightOnClique y) : ℂ)) := fun y π ↦ by
    dsimp only; rw [S.weightOnClique_permute, hφ y π, mul_div_assoc]
  intro x π
  rw [normalizedSkewUpFun_def, normalizedSkewUpFun_def, S.weightOnClique_permute]
  by_cases hlt : k < n
  · simp only [upBlockFun_def, hlt, ↓reduceIte]
    rw [isSkewCochain_codifferential (isSkewCochain_coboundary hdiv) x π]; ring
  · simp [upBlockFun_def, hlt]

/-- `normalizedSkewHodgeFun` preserves alternating skew-symmetry. -/
theorem isSkewCochain_normalizedSkewHodgeFun (S : WeightedFlagComplex V n) (k : ℕ)
    {φ : OrderedClique S.graph.toSimpleGraph k → ℂ}
    (hφ : IsSkewCochain S.graph.toSimpleGraph k φ) :
    IsSkewCochain S.graph.toSimpleGraph k (normalizedSkewHodgeFun S k φ) := fun x π ↦ by
  rw [normalizedSkewHodgeFun_def, normalizedSkewHodgeFun_def,
    isSkewCochain_normalizedSkewDownFun S k hφ x π,
    isSkewCochain_normalizedSkewUpFun S k hφ x π, mul_add]

/-- Core linear map restricting `unweightedToWeightedEquiv` to `compactUnweightedSkewCore`. -/
def coreUnweightedToWeightedLM (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) :
    compactUnweightedSkewCore S k hk →ₗ[ℂ] compactSkewCore S k hk where
  toFun u := ⟨unweightedToWeightedEquiv S k hk u.1, u.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

@[simp] theorem coreUnweightedToWeightedLM_coe (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (u : compactUnweightedSkewCore S k hk) :
    (coreUnweightedToWeightedLM S k hk u : WeightedL2Cochain S k hk) =
      unweightedToWeightedEquiv S k hk u.1 := by rfl

/-- Locally finite normalized down-Laplacian `\mathbb{L}_k^-` on `compactUnweightedSkewCore`. -/
def normDownBlockPMap (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    skewL2Subspace S.graph.toSimpleGraph k →ₗ.[ℂ] skewL2Subspace S.graph.toSimpleGraph k :=
  LinearPMap.unitaryConj (unweightedToWeightedEquiv S k hk).symm (downBlockOp S k hk hlf)

/-- Locally finite normalized up-Laplacian `\mathbb{L}_k^+` on `compactUnweightedSkewCore`. -/
def normUpBlockPMap (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    skewL2Subspace S.graph.toSimpleGraph k →ₗ.[ℂ] skewL2Subspace S.graph.toSimpleGraph k :=
  LinearPMap.unitaryConj (unweightedToWeightedEquiv S k hk).symm (upBlockOp S k hk hlf)

/-- Locally finite normalized Hodge block `\widetilde{\Delta}_k` on `compactUnweightedSkewCore`. -/
def normHodgeBlockPMap (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    skewL2Subspace S.graph.toSimpleGraph k →ₗ.[ℂ] skewL2Subspace S.graph.toSimpleGraph k :=
  LinearPMap.unitaryConj (unweightedToWeightedEquiv S k hk).symm (hodgeBlockOp S k hk hlf)

theorem normDownBlockPMap_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    normDownBlockPMap S k hk hlf =
      LinearPMap.unitaryConj (unweightedToWeightedEquiv S k hk).symm (downBlockOp S k hk hlf) := by
  rfl

theorem normUpBlockPMap_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    normUpBlockPMap S k hk hlf =
      LinearPMap.unitaryConj (unweightedToWeightedEquiv S k hk).symm (upBlockOp S k hk hlf) := by
  rfl

theorem normHodgeBlockPMap_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    normHodgeBlockPMap S k hk hlf =
      LinearPMap.unitaryConj (unweightedToWeightedEquiv S k hk).symm (hodgeBlockOp S k hk hlf) := by
  rfl

@[simp] theorem normDownBlockPMap_domain (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    (normDownBlockPMap S k hk hlf).domain = compactUnweightedSkewCore S k hk := by
  ext u
  rw [normDownBlockPMap_def, LinearPMap.mem_unitaryConj_domain_iff, downBlockOp_domain,
    LinearIsometryEquiv.symm_symm, mem_compactUnweightedSkewCore_iff_weighted]

@[simp] theorem normUpBlockPMap_domain (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    (normUpBlockPMap S k hk hlf).domain = compactUnweightedSkewCore S k hk := by
  ext u
  rw [normUpBlockPMap_def, LinearPMap.mem_unitaryConj_domain_iff, upBlockOp_domain,
    LinearIsometryEquiv.symm_symm, mem_compactUnweightedSkewCore_iff_weighted]

@[simp] theorem normHodgeBlockPMap_domain (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    (normHodgeBlockPMap S k hk hlf).domain = compactUnweightedSkewCore S k hk := by
  ext u
  rw [normHodgeBlockPMap_def, LinearPMap.mem_unitaryConj_domain_iff, hodgeBlockOp_domain,
    LinearIsometryEquiv.symm_symm, mem_compactUnweightedSkewCore_iff_weighted]

private lemma unweightedToCochain_symm_eq {S : WeightedFlagComplex V n} {k : ℕ} {hk : k ≤ n}
    (f : WeightedL2Cochain S k hk) (x : OrderedClique S.graph.toSimpleGraph k) :
    unweightedToCochain ((unweightedToWeightedEquiv S k hk).symm f) x =
      (Real.sqrt (S.weightOnClique x) : ℂ) * f.toCochain x := by
  have h1 := unweightedToWeightedEquiv_toCochain (S := S) (k := k) (hk := hk)
    ((unweightedToWeightedEquiv S k hk).symm f) x
  rw [LinearIsometryEquiv.apply_symm_apply] at h1
  have hsqrt : (Real.sqrt (S.weightOnClique x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (S.weightOnClique_pos hk x)).ne'
  rw [h1, mul_div_cancel₀ _ hsqrt]

@[simp] theorem unweightedToCochain_normDownBlockPMap (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) (hlf : S.graph.IsLocallyFinite) (u : (normDownBlockPMap S k hk hlf).domain) :
    unweightedToCochain (normDownBlockPMap S k hk hlf u) =
      normalizedSkewDownFun S k (unweightedToCochain u.1) := by
  dsimp only [normDownBlockPMap] at u ⊢
  ext x
  rw [LinearPMap.unitaryConj_apply, unweightedToCochain_symm_eq, toCochain_downBlockOp,
    normalizedSkewDownFun_def]
  congr 1; exact congr_fun (congr_arg (downBlockFun S k) (funext fun y ↦
    unweightedToWeightedEquiv_toCochain u.1 y)) x

@[simp] theorem unweightedToCochain_normUpBlockPMap (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) (hlf : S.graph.IsLocallyFinite) (u : (normUpBlockPMap S k hk hlf).domain) :
    unweightedToCochain (normUpBlockPMap S k hk hlf u) =
      normalizedSkewUpFun S k (unweightedToCochain u.1) := by
  dsimp only [normUpBlockPMap] at u ⊢
  ext x
  rw [LinearPMap.unitaryConj_apply, unweightedToCochain_symm_eq, toCochain_upBlockOp,
    normalizedSkewUpFun_def]
  congr 1; exact congr_fun (congr_arg (upBlockFun S k) (funext fun y ↦
    unweightedToWeightedEquiv_toCochain u.1 y)) x

@[simp] theorem unweightedToCochain_normHodgeBlockPMap (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) (hlf : S.graph.IsLocallyFinite) (u : (normHodgeBlockPMap S k hk hlf).domain) :
    unweightedToCochain (normHodgeBlockPMap S k hk hlf u) =
      normalizedSkewHodgeFun S k (unweightedToCochain u.1) := by
  dsimp only [normHodgeBlockPMap] at u ⊢
  ext x
  rw [LinearPMap.unitaryConj_apply, unweightedToCochain_symm_eq, toCochain_hodgeBlockOp,
    normalizedSkewHodgeFun_eq_sqrt_mul_hodgeBlockFun]
  congr 1; exact congr_fun (congr_arg (hodgeBlockFun S k) (funext fun y ↦
    unweightedToWeightedEquiv_toCochain u.1 y)) x

/-- Decomposition `\widetilde{\Delta}_k = \mathbb{L}_k^- + \mathbb{L}_k^+` on the compact core. -/
theorem normHodgeBlockPMap_eq_add (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    normHodgeBlockPMap S k hk hlf =
      normDownBlockPMap S k hk hlf + normUpBlockPMap S k hk hlf := by
  refine LinearPMap.ext (by simp [LinearPMap.add_domain]) fun u hu1 hu2 ↦ ?_
  rw [LinearPMap.add_apply]
  dsimp only [normHodgeBlockPMap, normDownBlockPMap, normUpBlockPMap] at hu1 hu2 ⊢
  rw [LinearPMap.unitaryConj_apply, LinearPMap.unitaryConj_apply, LinearPMap.unitaryConj_apply,
    ← map_add]
  congr 1

/-- Symmetry of `normDownBlockPMap` on `compactUnweightedSkewCore`. -/
theorem normDownBlockPMap_isFormalAdjoint (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    (normDownBlockPMap S k hk hlf).IsFormalAdjoint (normDownBlockPMap S k hk hlf) :=
  (downBlockOp_isFormalAdjoint S k hk hlf).unitaryConj

/-- Symmetry of `normUpBlockPMap` on `compactUnweightedSkewCore`. -/
theorem normUpBlockPMap_isFormalAdjoint (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    (normUpBlockPMap S k hk hlf).IsFormalAdjoint (normUpBlockPMap S k hk hlf) :=
  (upBlockOp_isFormalAdjoint S k hk hlf).unitaryConj

/-- Symmetry of `normHodgeBlockPMap` on `compactUnweightedSkewCore`. -/
theorem normHodgeBlockPMap_isFormalAdjoint (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    (normHodgeBlockPMap S k hk hlf).IsFormalAdjoint (normHodgeBlockPMap S k hk hlf) :=
  (hodgeBlockOp_isFormalAdjoint S k hk hlf).unitaryConj

private def pullbackSesqForm {D₁ D₂ : Type*} [AddCommGroup D₁] [Module ℂ D₁]
    [AddCommGroup D₂] [Module ℂ D₂] (f : D₁ →ₗ[ℂ] D₂) (q : D₂ →ₗ⋆[ℂ] D₂ →ₗ[ℂ] ℂ) :
    D₁ →ₗ⋆[ℂ] D₁ →ₗ[ℂ] ℂ where
  toFun u := (q (f u)).comp f
  map_add' u v := by ext w; simp [map_add]
  map_smul' c u := by ext w; simp [map_smul]

/-- Normalized down-Laplacian sesquilinear form on `compactUnweightedSkewCore S k hk`. -/
def normDownBlockForm (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) :
    compactUnweightedSkewCore S k hk →ₗ⋆[ℂ] compactUnweightedSkewCore S k hk →ₗ[ℂ] ℂ :=
  pullbackSesqForm (coreUnweightedToWeightedLM S k hk) (downBlockForm S k hk)

/-- Normalized up-Laplacian sesquilinear form on `compactUnweightedSkewCore S k hk`. -/
def normUpBlockForm (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    compactUnweightedSkewCore S k hk →ₗ⋆[ℂ] compactUnweightedSkewCore S k hk →ₗ[ℂ] ℂ :=
  pullbackSesqForm (coreUnweightedToWeightedLM S k hk) (upBlockForm S k hk hdeg)

/-- Normalized Hodge sesquilinear form `\widetilde{\mathfrak{q}}_k` on
`compactUnweightedSkewCore S k hk`. -/
def normHodgeBlockForm (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    compactUnweightedSkewCore S k hk →ₗ⋆[ℂ] compactUnweightedSkewCore S k hk →ₗ[ℂ] ℂ :=
  pullbackSesqForm (coreUnweightedToWeightedLM S k hk) (hodgeBlockForm S k hk hdeg)

@[simp] theorem normDownBlockForm_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (u v : compactUnweightedSkewCore S k hk) :
    normDownBlockForm S k hk u v =
      downBlockForm S k hk (coreUnweightedToWeightedLM S k hk u)
        (coreUnweightedToWeightedLM S k hk v) := by rfl

@[simp] theorem normUpBlockForm_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (u v : compactUnweightedSkewCore S k hk) :
    normUpBlockForm S k hk hdeg u v =
      upBlockForm S k hk hdeg (coreUnweightedToWeightedLM S k hk u)
        (coreUnweightedToWeightedLM S k hk v) := by rfl

@[simp] theorem normHodgeBlockForm_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (u v : compactUnweightedSkewCore S k hk) :
    normHodgeBlockForm S k hk hdeg u v =
      hodgeBlockForm S k hk hdeg (coreUnweightedToWeightedLM S k hk u)
        (coreUnweightedToWeightedLM S k hk v) := by rfl

theorem normDownBlockForm_zero (S : WeightedFlagComplex V n) (hk : 0 ≤ n)
    (u v : compactUnweightedSkewCore S 0 hk) :
    normDownBlockForm S 0 hk u v = 0 := by rfl

/-- Evaluation of `normDownBlockForm` in positive degree `k + 1`. -/
theorem normDownBlockForm_succ_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k + 1 ≤ n)
    (w u : compactUnweightedSkewCore S (k + 1) hk) :
    normDownBlockForm S (k + 1) hk w u =
      ⟪codifferentialWeighted S k (Nat.le_of_succ_le hk)
          (unweightedToWeightedEquiv S (k + 1) hk w.1)
          (mem_compactUnweightedSkewCore_iff_weighted.mp w.2),
        codifferentialWeighted S k (Nat.le_of_succ_le hk)
          (unweightedToWeightedEquiv S (k + 1) hk u.1)
          (mem_compactUnweightedSkewCore_iff_weighted.mp u.2)⟫_ℂ := by rfl

/-- Evaluation of `normUpBlockForm` below top degree `k < n`. -/
theorem normUpBlockForm_apply_lt (S : WeightedFlagComplex V n) {k : ℕ} (hk : k ≤ n) (hlt : k < n)
    (hdeg : S.HasFiniteUpDegrees) (w u : compactUnweightedSkewCore S k hk) :
    normUpBlockForm S k hk hdeg w u =
      ⟪coboundaryWeighted S k hlt hdeg (unweightedToWeightedEquiv S k hk w.1)
          (mem_compactUnweightedSkewCore_iff_weighted.mp w.2),
        coboundaryWeighted S k hlt hdeg (unweightedToWeightedEquiv S k hk u.1)
          (mem_compactUnweightedSkewCore_iff_weighted.mp u.2)⟫_ℂ := by
  rw [normUpBlockForm_apply, upBlockForm_apply]; split_ifs; rfl

/-- Vanishing of `normUpBlockForm` when `¬ k < n` (in particular at top degree `k = n`). -/
theorem normUpBlockForm_apply_of_ge (S : WeightedFlagComplex V n) {k : ℕ} (hk : k ≤ n)
    (hge : ¬ k < n) (hdeg : S.HasFiniteUpDegrees) (w u : compactUnweightedSkewCore S k hk) :
    normUpBlockForm S k hk hdeg w u = 0 := by
  rw [normUpBlockForm_apply, upBlockForm_apply]; split_ifs; rfl

theorem normUpBlockForm_top (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (w u : compactUnweightedSkewCore S n le_rfl) :
    normUpBlockForm S n le_rfl hdeg w u = 0 :=
  normUpBlockForm_apply_of_ge S le_rfl (lt_irrefl n) hdeg w u

/-- Decomposition of `normHodgeBlockForm` into up and down form blocks. -/
theorem normHodgeBlockForm_eq_add (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (u v : compactUnweightedSkewCore S k hk) :
    normHodgeBlockForm S k hk hdeg u v =
      normUpBlockForm S k hk hdeg u v + normDownBlockForm S k hk u v := by
  rw [normHodgeBlockForm_apply, hodgeBlockForm_apply]; rfl

theorem normDownBlockForm_conj_symm (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (u v : compactUnweightedSkewCore S k hk) :
    conj (normDownBlockForm S k hk u v) = normDownBlockForm S k hk v u :=
  downBlockForm_conj_symm S k hk _ _

theorem normDownBlockForm_nonneg (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (u : compactUnweightedSkewCore S k hk) : 0 ≤ (normDownBlockForm S k hk u u).re :=
  (downBlockForm_nonneg S k hk _).1

theorem normUpBlockForm_conj_symm (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (u v : compactUnweightedSkewCore S k hk) :
    conj (normUpBlockForm S k hk hdeg u v) = normUpBlockForm S k hk hdeg v u :=
  upBlockForm_conj_symm S k hk hdeg _ _

theorem normUpBlockForm_nonneg (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (u : compactUnweightedSkewCore S k hk) :
    0 ≤ (normUpBlockForm S k hk hdeg u u).re :=
  (upBlockForm_nonneg S k hk hdeg _).1

theorem normHodgeBlockForm_conj_symm (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (u v : compactUnweightedSkewCore S k hk) :
    conj (normHodgeBlockForm S k hk hdeg u v) = normHodgeBlockForm S k hk hdeg v u :=
  hodgeBlockForm_conj_symm S k hk hdeg _ _

theorem normHodgeBlockForm_nonneg (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (u : compactUnweightedSkewCore S k hk) :
    0 ≤ (normHodgeBlockForm S k hk hdeg u u).re :=
  (hodgeBlockForm_nonneg S k hk hdeg _).1

/-- Diagonal energy identity `\langle \mathbb{L}_{k+1}^- u, u \rangle_{\ell^2} =
\|\delta^{k+1}(M_{k+1}^{-1/2} u)\|_{\ell^2(m_k)}^2` for the normalized down form. -/
theorem normDownBlockForm_succ_self (S : WeightedFlagComplex V n) (k : ℕ) (hk : k + 1 ≤ n)
    (u : compactUnweightedSkewCore S (k + 1) hk) :
    (normDownBlockForm S (k + 1) hk u u).re =
      ‖codifferentialWeighted S k (Nat.le_of_succ_le hk)
        (unweightedToWeightedEquiv S (k + 1) hk u.1)
        (mem_compactUnweightedSkewCore_iff_weighted.mp u.2)‖ ^ 2 := by
  rw [normDownBlockForm_succ_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Diagonal energy identity `\langle \mathbb{L}_k^+ u, u \rangle_{\ell^2} =
\|d^{k+1}(M_k^{-1/2} u)\|_{\ell^2(m_{k+1})}^2` for the normalized up form when `k < n`. -/
theorem normUpBlockForm_lt_self (S : WeightedFlagComplex V n) (k : ℕ) (hk : k < n)
    (hdeg : S.HasFiniteUpDegrees) (u : compactUnweightedSkewCore S k (Nat.le_of_lt hk)) :
    (normUpBlockForm S k (Nat.le_of_lt hk) hdeg u u).re =
      ‖coboundaryWeighted S k hk hdeg (unweightedToWeightedEquiv S k (Nat.le_of_lt hk) u.1)
        (mem_compactUnweightedSkewCore_iff_weighted.mp u.2)‖ ^ 2 := by
  rw [normUpBlockForm_apply_lt S (Nat.le_of_lt hk) hk hdeg u u, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Pairing identity for `normDownBlockForm` against the cochain `normalizedSkewDownFun` on
`compactUnweightedSkewCore`, without any local-finiteness assumption. -/
theorem normDownBlockForm_eq_tsum_normalizedSkewDownFun (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) (w u : compactUnweightedSkewCore S k hk) :
    normDownBlockForm S k hk w u = (((k + 1).factorial : ℝ)⁻¹ : ℂ) *
      ∑' x : OrderedClique S.graph.toSimpleGraph k,
        star (unweightedToCochain w.1 x) *
          normalizedSkewDownFun S k (unweightedToCochain u.1) x := by
  cases k with
  | zero =>
    rw [normDownBlockForm_zero]
    simp
  | succ k' =>
    rw [normDownBlockForm_succ_apply, weightedL2_inner_eq_tsum, toCochain_codifferentialWeighted,
      toCochain_codifferentialWeighted]
    have hgre := tsum_inner_coboundary_eq_codifferential (S := S) (Nat.le_of_succ_le hk)
      (codifferential S k' (unweightedToWeightedEquiv S (k' + 1) hk u.1).toCochain)
      (isSkewCochain_toCochain (unweightedToWeightedEquiv S (k' + 1) hk w.1)) w.2
    have hconj := congr_arg star hgre
    rw [star_mul', star_mul', tsum_star, tsum_star] at hconj
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal] at hconj
    have hl : (∑' x, (starRingEnd ℂ) ((S.weightOnClique x : ℂ) *
        star (coboundary S.graph.toSimpleGraph k' (codifferential S k'
          (unweightedToWeightedEquiv S (k' + 1) hk u.1).toCochain) x) *
        (unweightedToWeightedEquiv S (k' + 1) hk w.1).toCochain x)) =
        ∑' x, star (unweightedToCochain w.1 x) *
          normalizedSkewDownFun S (k' + 1) (unweightedToCochain u.1) x := by
      refine tsum_congr fun x ↦ ?_
      have hsqrt : (Real.sqrt (S.weightOnClique x) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (S.weightOnClique_pos hk x)).ne'
      have hsq : (Real.sqrt (S.weightOnClique x) : ℂ) * (Real.sqrt (S.weightOnClique x) : ℂ) =
          (S.weightOnClique x : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (S.weightOnClique_nonneg x)]
      have hco : (unweightedToWeightedEquiv S (k' + 1) hk u.1).toCochain =
          fun y ↦ unweightedToCochain u.1 y / (Real.sqrt (S.weightOnClique y) : ℂ) :=
        funext fun y ↦ unweightedToWeightedEquiv_toCochain u.1 y
      rw [unweightedToWeightedEquiv_toCochain w.1 x, normalizedSkewDownFun_def, downBlockFun_def,
        hco]
      simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.star_def,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      field_simp [hsqrt]
      linear_combination
        (starRingEnd ℂ) (unweightedToCochain w.1 x) *
          coboundary S.graph.toSimpleGraph k' (codifferential S k'
            (fun y ↦ unweightedToCochain u.1 y / (Real.sqrt (S.weightOnClique y) : ℂ))) x *
          hsq.symm
    have hr : (∑' y, (starRingEnd ℂ) ((S.weightOnClique y : ℂ) *
        star (codifferential S k' (unweightedToWeightedEquiv S (k' + 1) hk u.1).toCochain y) *
        codifferential S k' (unweightedToWeightedEquiv S (k' + 1) hk w.1).toCochain y)) =
        ∑' y, (S.weightOnClique y : ℂ) *
          star (codifferential S k' (unweightedToWeightedEquiv S (k' + 1) hk w.1).toCochain y) *
          codifferential S k' (unweightedToWeightedEquiv S (k' + 1) hk u.1).toCochain y := by
      refine tsum_congr fun y ↦ ?_
      simp only [map_mul, Complex.conj_ofReal, Complex.star_def, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      ring
    simp only [Complex.star_def] at hl hr
    rw [hl, hr] at hconj
    exact hconj.symm

/-- Pairing identity for `normUpBlockForm` against the cochain `normalizedSkewUpFun` on
`compactUnweightedSkewCore`, without any local-finiteness assumption. -/
theorem normUpBlockForm_eq_tsum_normalizedSkewUpFun (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) (w u : compactUnweightedSkewCore S k hk) :
    normUpBlockForm S k hk hdeg w u = (((k + 1).factorial : ℝ)⁻¹ : ℂ) *
      ∑' x : OrderedClique S.graph.toSimpleGraph k,
        star (unweightedToCochain w.1 x) *
          normalizedSkewUpFun S k (unweightedToCochain u.1) x := by
  by_cases hlt : k < n
  · rw [normUpBlockForm_apply_lt S hk hlt hdeg w u, weightedL2_inner_eq_tsum,
      toCochain_coboundaryWeighted, toCochain_coboundaryWeighted]
    set f_u := (unweightedToWeightedEquiv S k hk u.1).toCochain
    set f_w := (unweightedToWeightedEquiv S k hk w.1).toCochain
    have hfw_supp : (Function.support f_w).Finite := w.2
    have hfu_supp : (Function.support f_u).Finite := u.2
    let H : Fin (k + 2) → OrderedClique S.graph.toSimpleGraph (k + 1) → ℂ := fun i y ↦
      (S.weightOnClique y : ℂ) * (((-1 : ℂ) ^ (i : ℕ)) * star (f_w (y.face i))) *
        coboundary S.graph.toSimpleGraph k f_u y
    have hH_sum : ∀ i : Fin (k + 2), Summable (H i) := fun i ↦ by
      rw [← (cliqueExtensionEquiv S.graph.toSimpleGraph k i).summable_iff]
      refine summable_norm_iff.mp <| (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr
        ⟨fun x ↦ ?_, ?_⟩
      · have heq : (fun z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } ↦
            ‖H i (cliqueExtensionEquiv S.graph.toSimpleGraph k i ⟨x, z⟩)‖) =
            fun z ↦ ‖f_w x‖ * ‖(S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) *
              (f_u x + ∑ j : Fin (k + 1), ((-1 : ℂ) ^ ((j : ℕ) + 1)) *
                f_u ((x.insertAt 0 z.1 z.2).face j.succ))‖ := by
          ext z
          simp only [H, cliqueExtensionEquiv_apply, x.face_insertAt_self,
            S.weightOnClique_insertAt_eq]
          have hcb : coboundary S.graph.toSimpleGraph k f_u (x.insertAt i z.1 z.2) =
              ((-1 : ℂ) ^ (i : ℕ)) * coboundary S.graph.toSimpleGraph k f_u
                (x.insertAt 0 z.1 z.2) := by
            rw [x.insertAt_eq_insertAt_zero_permute_cycleRange i z.1 z.2,
              isSkewCochain_coboundary (isSkewCochain_toCochain _) _ i.cycleRange,
              Fin.sign_cycleRange]
            push_cast; rfl
          have hcb0 : coboundary S.graph.toSimpleGraph k f_u (x.insertAt 0 z.1 z.2) =
              f_u x + ∑ j : Fin (k + 1), ((-1 : ℂ) ^ ((j : ℕ) + 1)) *
                f_u ((x.insertAt 0 z.1 z.2).face j.succ) := by
            rw [coboundary_def, Fin.sum_univ_succ]; simp [OrderedClique.face_insertAt_self]
          rw [hcb, hcb0]
          simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_star]
          ring
        dsimp only [Function.comp_apply]; rw [heq]
        have hhead : Summable fun z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } ↦
            S.weightOnClique (x.insertAt 0 z.1 z.2) * ‖f_u x‖ :=
          (hdeg hlt x).mul_right ‖f_u x‖
        have htail : ∀ j : Fin (k + 1),
            Summable fun z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } ↦
              S.weightOnClique (x.insertAt 0 z.1 z.2) *
                ‖f_u ((x.insertAt 0 z.1 z.2).face j.succ)‖ := fun j ↦ by
          have hinj : Function.Injective
              (fun z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } ↦
                (x.insertAt 0 z.1 z.2).face j.succ) := fun _ _ h ↦ Subtype.ext <| by
            simpa only [OrderedClique.face_apply, Fin.succ_succAbove_zero,
              OrderedClique.insertAt_apply_same] using congr_arg (fun y ↦ y.1 0) h
          have hfin : (Function.support
              fun z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } ↦
                S.weightOnClique (x.insertAt 0 z.1 z.2) *
                  ‖f_u ((x.insertAt 0 z.1 z.2).face j.succ)‖).Finite :=
            (hfu_supp.preimage hinj.injOn).subset fun _ hz ↦
              norm_ne_zero_iff.mp (right_ne_zero_of_mul hz)
          exact summable_of_ne_finset_zero (s := hfin.toFinset) fun _ hz ↦ by
            by_contra hne; exact hz (hfin.mem_toFinset.mpr hne)
        refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun z ↦ ?_)
          (hhead.add (summable_sum (s := Finset.univ) fun j _ ↦ htail j))).mul_left ‖f_w x‖
        rw [norm_mul, Complex.norm_of_nonneg (S.weightOnClique_nonneg _), ← Finset.mul_sum,
          ← mul_add]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
          (S.weightOnClique_nonneg _)
        exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by simp)
      · refine summable_of_ne_finset_zero (s := hfw_supp.toFinset) fun x hx ↦ ?_
        have hfx : f_w x = 0 := by by_contra hne; exact hx (hfw_supp.mem_toFinset.mpr hne)
        simp [H, cliqueExtensionEquiv_apply, x.face_insertAt_self, hfx]
    have hlhs : ∀ y : OrderedClique S.graph.toSimpleGraph (k + 1),
        (S.weightOnClique y : ℂ) * star (coboundary S.graph.toSimpleGraph k f_w y) *
          coboundary S.graph.toSimpleGraph k f_u y = ∑ i, H i y := fun y ↦ by
      rw [coboundary_def, Complex.star_def, map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [H, map_mul, map_pow, map_neg, map_one, Complex.star_def]
    rw [tsum_congr hlhs, Summable.tsum_finsetSum fun i _ ↦ hH_sum i]
    let K : (Σ x : OrderedClique S.graph.toSimpleGraph k,
        { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x }) → ℂ := fun p ↦
      star (f_w p.1) * ((S.weightOnClique (p.1.insertAt 0 p.2.1 p.2.2) : ℂ) *
        coboundary S.graph.toSimpleGraph k f_u (p.1.insertAt 0 p.2.1 p.2.2))
    have h_each : ∀ i : Fin (k + 2), (∑' y, H i y) = ∑' p, K p := fun i ↦ by
      rw [← (cliqueExtensionEquiv S.graph.toSimpleGraph k i).tsum_eq]
      refine tsum_congr fun ⟨x, z, hz⟩ ↦ ?_
      have hsign_i : ((Equiv.Perm.sign i.cycleRange : ℤ) : ℂ) = (-1 : ℂ) ^ (i : ℕ) := by
        rw [Fin.sign_cycleRange]; push_cast; rfl
      have hpow : ((-1 : ℂ) ^ (i : ℕ)) * ((-1 : ℂ) ^ (i : ℕ)) = 1 := by rw [← mul_pow]; norm_num
      simp only [H, K, cliqueExtensionEquiv_apply, x.face_insertAt_self i z hz,
        S.weightOnClique_insertAt_eq x i z hz]
      rw [x.insertAt_eq_insertAt_zero_permute_cycleRange i z hz,
        isSkewCochain_coboundary (isSkewCochain_toCochain _) _ i.cycleRange, hsign_i]
      linear_combination (star (f_w x) * ((S.weightOnClique (x.insertAt 0 z hz) : ℂ) *
        coboundary S.graph.toSimpleGraph k f_u (x.insertAt 0 z hz))) * hpow
    simp_rw [h_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hK_eq : K = H 0 ∘ cliqueExtensionEquiv S.graph.toSimpleGraph k 0 := by
      ext ⟨x, z, hz⟩; simp only [K, H, Function.comp_apply, cliqueExtensionEquiv_apply,
        x.face_insertAt_self 0 z hz, Fin.val_zero, pow_zero, one_mul]; ring
    have hK_sum : Summable K :=
      hK_eq ▸ (cliqueExtensionEquiv S.graph.toSimpleGraph k 0).summable_iff.mpr (hH_sum 0)
    rw [hK_sum.tsum_sigma]
    have hrhs_x : ∀ x : OrderedClique S.graph.toSimpleGraph k,
        (∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x }, K ⟨x, z⟩) =
          star (unweightedToCochain w.1 x) *
            normalizedSkewUpFun S k (unweightedToCochain u.1) x := fun x ↦ by
      have hsqrt : (Real.sqrt (S.weightOnClique x) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (S.weightOnClique_pos hk x)).ne'
      have hsq : (Real.sqrt (S.weightOnClique x) : ℂ) * (Real.sqrt (S.weightOnClique x) : ℂ) =
          (S.weightOnClique x : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (S.weightOnClique_nonneg x)]
      have hco_u : f_u = fun y ↦ unweightedToCochain u.1 y / (Real.sqrt (S.weightOnClique y) : ℂ) :=
        funext fun y ↦ unweightedToWeightedEquiv_toCochain u.1 y
      have hco_w : f_w x = unweightedToCochain w.1 x / (Real.sqrt (S.weightOnClique x) : ℂ) :=
        unweightedToWeightedEquiv_toCochain w.1 x
      simp only [K, tsum_mul_left, normalizedSkewUpFun_def, upBlockFun_def, hlt, ↓reduceIte,
        codifferential_def, hco_w, ← hco_u, Complex.star_def, map_div₀, Complex.conj_ofReal]
      have hinv : (S.weightOnClique x : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (S.weightOnClique_ne_zero hk x)
      field_simp [hsqrt, hinv]
      linear_combination (starRingEnd ℂ) (unweightedToCochain w.1 x) *
        (∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
          (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) *
            coboundary S.graph.toSimpleGraph k f_u (x.insertAt 0 z.1 z.2)) * hsq.symm
    simp_rw [hrhs_x]
    have hfac : (((k + 2).factorial : ℝ)⁻¹ : ℂ) * ((k + 2 : ℕ) : ℂ) =
        (((k + 1).factorial : ℝ)⁻¹ : ℂ) := by
      have h1 : (((k + 1).factorial : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
      have h2 : ((k + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.factorial_succ (k + 1)]; push_cast at h2 ⊢; field_simp; ring
    rw [← mul_assoc, hfac]
  · rw [normUpBlockForm_apply_of_ge S hk hlt hdeg w u]
    simp [normalizedSkewUpFun_def, upBlockFun_def, hlt]

/-- Pairing identity for `normHodgeBlockForm` against `normalizedSkewHodgeFun` on
`compactUnweightedSkewCore`, without any local-finiteness assumption. -/
theorem normHodgeBlockForm_eq_tsum_normalizedSkewHodgeFun (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) (w u : compactUnweightedSkewCore S k hk) :
    normHodgeBlockForm S k hk hdeg w u = (((k + 1).factorial : ℝ)⁻¹ : ℂ) *
      ∑' x : OrderedClique S.graph.toSimpleGraph k,
        star (unweightedToCochain w.1 x) *
          normalizedSkewHodgeFun S k (unweightedToCochain u.1) x := by
  have hw_fin : (Function.support (unweightedToCochain w.1)).Finite :=
    mem_compactUnweightedSkewCore_iff.mp w.2
  have hsum_d : Summable fun x : OrderedClique S.graph.toSimpleGraph k ↦
      star (unweightedToCochain w.1 x) * normalizedSkewDownFun S k (unweightedToCochain u.1) x :=
    summable_of_ne_finset_zero (s := hw_fin.toFinset) fun x hx ↦ by
      have hwx : unweightedToCochain w.1 x = 0 := by
        by_contra hne; exact hx (hw_fin.mem_toFinset.mpr hne)
      simp [hwx]
  have hsum_u : Summable fun x : OrderedClique S.graph.toSimpleGraph k ↦
      star (unweightedToCochain w.1 x) * normalizedSkewUpFun S k (unweightedToCochain u.1) x :=
    summable_of_ne_finset_zero (s := hw_fin.toFinset) fun x hx ↦ by
      have hwx : unweightedToCochain w.1 x = 0 := by
        by_contra hne; exact hx (hw_fin.mem_toFinset.mpr hne)
      simp [hwx]
  rw [normHodgeBlockForm_eq_add, normUpBlockForm_eq_tsum_normalizedSkewUpFun S k hk hdeg w u,
    normDownBlockForm_eq_tsum_normalizedSkewDownFun S k hk w u, ← mul_add,
    ← hsum_u.tsum_add hsum_d]
  congr 1; exact tsum_congr fun x ↦ by rw [normalizedSkewHodgeFun_def, mul_add, add_comm]

/-- Closability of `normDownBlockForm` on unweighted `skewL2Subspace`. -/
theorem normDownBlockForm_closable (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) {f : ℕ → compactUnweightedSkewCore S k hk}
    (hf0 : Tendsto (fun j ↦ (f j : skewL2Subspace S.graph.toSimpleGraph k)) atTop (nhds 0))
    (hfq : Tendsto (fun p : ℕ × ℕ ↦ normDownBlockForm S k hk (f p.1 - f p.2) (f p.1 - f p.2))
      (atTop ×ˢ atTop) (nhds 0)) :
    Tendsto (fun j ↦ normDownBlockForm S k hk (f j) (f j)) atTop (nhds 0) := by
  let U := unweightedToWeightedEquiv S k hk
  refine downBlockForm_closable S k hk hdeg (f := fun j ↦ coreUnweightedToWeightedLM S k hk (f j))
    ?_ hfq
  have ht := U.continuous.continuousAt.tendsto.comp hf0
  rw [map_zero] at ht
  exact ht

/-- Closability of `normUpBlockForm` on unweighted `skewL2Subspace`. -/
theorem normUpBlockForm_closable (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) {f : ℕ → compactUnweightedSkewCore S k hk}
    (hf0 : Tendsto (fun j ↦ (f j : skewL2Subspace S.graph.toSimpleGraph k)) atTop (nhds 0))
    (hfq : Tendsto (fun p : ℕ × ℕ ↦ normUpBlockForm S k hk hdeg (f p.1 - f p.2) (f p.1 - f p.2))
      (atTop ×ˢ atTop) (nhds 0)) :
    Tendsto (fun j ↦ normUpBlockForm S k hk hdeg (f j) (f j)) atTop (nhds 0) := by
  let U := unweightedToWeightedEquiv S k hk
  refine upBlockForm_closable S k hk hdeg (f := fun j ↦ coreUnweightedToWeightedLM S k hk (f j))
    ?_ hfq
  have ht := U.continuous.continuousAt.tendsto.comp hf0
  rw [map_zero] at ht
  exact ht

/-- Closability of `normHodgeBlockForm` on unweighted `skewL2Subspace`. -/
theorem normHodgeBlockForm_closable (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) {f : ℕ → compactUnweightedSkewCore S k hk}
    (hf0 : Tendsto (fun j ↦ (f j : skewL2Subspace S.graph.toSimpleGraph k)) atTop (nhds 0))
    (hfq : Tendsto (fun p : ℕ × ℕ ↦ normHodgeBlockForm S k hk hdeg (f p.1 - f p.2) (f p.1 - f p.2))
      (atTop ×ˢ atTop) (nhds 0)) :
    Tendsto (fun j ↦ normHodgeBlockForm S k hk hdeg (f j) (f j)) atTop (nhds 0) := by
  let U := unweightedToWeightedEquiv S k hk
  refine hodgeBlockForm_closable S k hk hdeg (f := fun j ↦ coreUnweightedToWeightedLM S k hk (f j))
    ?_ hfq
  have ht := U.continuous.continuousAt.tendsto.comp hf0
  rw [map_zero] at ht
  exact ht

/-- Weighted Friedrichs down-Laplacian `(\mathbf{L}_k^-)^{\mathrm{F}}` via `closableFormOp`. -/
def weightedDownBlockOpF (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    WeightedL2Cochain S k hk →ₗ.[ℂ] WeightedL2Cochain S k hk :=
  closableFormOp (downBlockForm S k hk) (downBlockForm_conj_symm S k hk)
    (fun u ↦ (downBlockForm_nonneg S k hk u).1) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ downBlockForm_closable S k hk hdeg hf0 hfq)

/-- Weighted Friedrichs up-Laplacian `(\mathbf{L}_k^+)^{\mathrm{F}}` via `closableFormOp`. -/
def weightedUpBlockOpF (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    WeightedL2Cochain S k hk →ₗ.[ℂ] WeightedL2Cochain S k hk :=
  closableFormOp (upBlockForm S k hk hdeg) (upBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (upBlockForm_nonneg S k hk hdeg u).1) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ upBlockForm_closable S k hk hdeg hf0 hfq)

/-- Weighted Friedrichs Hodge operator `\Delta_k^{\mathrm{F}}` via `closableFormOp`. -/
def weightedHodgeBlockOpF (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    WeightedL2Cochain S k hk →ₗ.[ℂ] WeightedL2Cochain S k hk :=
  closableFormOp (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq)

/-- Normalized Friedrichs down-Laplacian `\mathbb{L}_k^-` via `closableFormOp`. -/
def normDownBlockOpF (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    skewL2Subspace S.graph.toSimpleGraph k →ₗ.[ℂ] skewL2Subspace S.graph.toSimpleGraph k :=
  closableFormOp (normDownBlockForm S k hk) (normDownBlockForm_conj_symm S k hk)
    (normDownBlockForm_nonneg S k hk) (dense_compactUnweightedSkewCore S k hk)
    (fun _ hf0 hfq ↦ normDownBlockForm_closable S k hk hdeg hf0 hfq)

/-- Normalized Friedrichs up-Laplacian `\mathbb{L}_k^+` via `closableFormOp`. -/
def normUpBlockOpF (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    skewL2Subspace S.graph.toSimpleGraph k →ₗ.[ℂ] skewL2Subspace S.graph.toSimpleGraph k :=
  closableFormOp (normUpBlockForm S k hk hdeg) (normUpBlockForm_conj_symm S k hk hdeg)
    (normUpBlockForm_nonneg S k hk hdeg) (dense_compactUnweightedSkewCore S k hk)
    (fun _ hf0 hfq ↦ normUpBlockForm_closable S k hk hdeg hf0 hfq)

/-- Normalized Friedrichs Hodge block `\widetilde{\Delta}_k` via `closableFormOp`. -/
def normHodgeBlockOpF (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    skewL2Subspace S.graph.toSimpleGraph k →ₗ.[ℂ] skewL2Subspace S.graph.toSimpleGraph k :=
  closableFormOp (normHodgeBlockForm S k hk hdeg) (normHodgeBlockForm_conj_symm S k hk hdeg)
    (normHodgeBlockForm_nonneg S k hk hdeg) (dense_compactUnweightedSkewCore S k hk)
    (fun _ hf0 hfq ↦ normHodgeBlockForm_closable S k hk hdeg hf0 hfq)

theorem weightedDownBlockOpF_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    weightedDownBlockOpF S k hk hdeg =
      closableFormOp (downBlockForm S k hk) (downBlockForm_conj_symm S k hk)
        (fun u ↦ (downBlockForm_nonneg S k hk u).1) (dense_compactSkewCore S k hk)
        (fun _ hf0 hfq ↦ downBlockForm_closable S k hk hdeg hf0 hfq) := by rfl

theorem weightedUpBlockOpF_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    weightedUpBlockOpF S k hk hdeg =
      closableFormOp (upBlockForm S k hk hdeg) (upBlockForm_conj_symm S k hk hdeg)
        (fun u ↦ (upBlockForm_nonneg S k hk hdeg u).1) (dense_compactSkewCore S k hk)
        (fun _ hf0 hfq ↦ upBlockForm_closable S k hk hdeg hf0 hfq) := by rfl

theorem weightedHodgeBlockOpF_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    weightedHodgeBlockOpF S k hk hdeg =
      closableFormOp (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
        (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1) (dense_compactSkewCore S k hk)
        (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq) := by rfl

theorem normDownBlockOpF_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    normDownBlockOpF S k hk hdeg =
      closableFormOp (normDownBlockForm S k hk) (normDownBlockForm_conj_symm S k hk)
        (normDownBlockForm_nonneg S k hk) (dense_compactUnweightedSkewCore S k hk)
        (fun _ hf0 hfq ↦ normDownBlockForm_closable S k hk hdeg hf0 hfq) := by rfl

theorem normUpBlockOpF_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    normUpBlockOpF S k hk hdeg =
      closableFormOp (normUpBlockForm S k hk hdeg) (normUpBlockForm_conj_symm S k hk hdeg)
        (normUpBlockForm_nonneg S k hk hdeg) (dense_compactUnweightedSkewCore S k hk)
        (fun _ hf0 hfq ↦ normUpBlockForm_closable S k hk hdeg hf0 hfq) := by rfl

theorem normHodgeBlockOpF_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    normHodgeBlockOpF S k hk hdeg =
      closableFormOp (normHodgeBlockForm S k hk hdeg) (normHodgeBlockForm_conj_symm S k hk hdeg)
        (normHodgeBlockForm_nonneg S k hk hdeg) (dense_compactUnweightedSkewCore S k hk)
        (fun _ hf0 hfq ↦ normHodgeBlockForm_closable S k hk hdeg hf0 hfq) := by rfl

/-- Contraction semigroup `e^{-t \Delta_k^{\mathrm{F}}}` on `WeightedL2Cochain S k hk`. -/
def weightedHodgeBlockSemigroup (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (t : ℝ≥0) :
    WeightedL2Cochain S k hk →L[ℂ] WeightedL2Cochain S k hk :=
  closableFormSemigroup (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq) t

/-- Contraction semigroup `e^{-t \widetilde{\Delta}_k}` on unweighted `skewL2Subspace`. -/
def normHodgeBlockSemigroup (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (t : ℝ≥0) :
    skewL2Subspace S.graph.toSimpleGraph k →L[ℂ] skewL2Subspace S.graph.toSimpleGraph k :=
  closableFormSemigroup (normHodgeBlockForm S k hk hdeg) (normHodgeBlockForm_conj_symm S k hk hdeg)
    (normHodgeBlockForm_nonneg S k hk hdeg) (dense_compactUnweightedSkewCore S k hk)
    (fun _ hf0 hfq ↦ normHodgeBlockForm_closable S k hk hdeg hf0 hfq) t

theorem isSelfAdjoint_normHodgeBlockOpF (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) : IsSelfAdjoint (normHodgeBlockOpF S k hk hdeg) :=
  isSelfAdjoint_closableFormOp _ _ _ _ _

theorem isNonnegative_normHodgeBlockOpF (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) : (normHodgeBlockOpF S k hk hdeg).IsNonnegative :=
  isNonnegative_closableFormOp _ _ _ _ _

theorem isSelfAdjoint_weightedHodgeBlockOpF (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) : IsSelfAdjoint (weightedHodgeBlockOpF S k hk hdeg) :=
  isSelfAdjoint_closableFormOp _ _ _ _ _

theorem isNonnegative_weightedHodgeBlockOpF (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) : (weightedHodgeBlockOpF S k hk hdeg).IsNonnegative :=
  isNonnegative_closableFormOp _ _ _ _ _

/-- Unconditional unitary conjugation `M_k^{1/2} (\mathbf{L}_k^-)^{\mathrm{F}} M_k^{-1/2} =
\mathbb{L}_k^-` without any ellipticity assumption on the weights. -/
theorem unitaryConj_weightedDownBlockOpF (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    LinearPMap.unitaryConj (unweightedToWeightedEquiv S k hk).symm
        (weightedDownBlockOpF S k hk hdeg) = normDownBlockOpF S k hk hdeg :=
  unitaryConj_closableFormOp (unweightedToWeightedEquiv S k hk).symm
    (downBlockForm S k hk) (downBlockForm_conj_symm S k hk)
    (fun u ↦ (downBlockForm_nonneg S k hk u).1)
    (normDownBlockForm S k hk) (normDownBlockForm_conj_symm S k hk)
    (normDownBlockForm_nonneg S k hk)
    (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
    (dense_compactSkewCore S k hk) (fun _ hf0 hfq ↦ downBlockForm_closable S k hk hdeg hf0 hfq)
    (dense_compactUnweightedSkewCore S k hk)
    (fun _ hf0 hfq ↦ normDownBlockForm_closable S k hk hdeg hf0 hfq)

/-- Unconditional unitary conjugation `M_k^{1/2} (\mathbf{L}_k^+)^{\mathrm{F}} M_k^{-1/2} =
\mathbb{L}_k^+` without any ellipticity assumption on the weights. -/
theorem unitaryConj_weightedUpBlockOpF (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    LinearPMap.unitaryConj (unweightedToWeightedEquiv S k hk).symm
        (weightedUpBlockOpF S k hk hdeg) = normUpBlockOpF S k hk hdeg :=
  unitaryConj_closableFormOp (unweightedToWeightedEquiv S k hk).symm
    (upBlockForm S k hk hdeg) (upBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (upBlockForm_nonneg S k hk hdeg u).1)
    (normUpBlockForm S k hk hdeg) (normUpBlockForm_conj_symm S k hk hdeg)
    (normUpBlockForm_nonneg S k hk hdeg)
    (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
    (dense_compactSkewCore S k hk) (fun _ hf0 hfq ↦ upBlockForm_closable S k hk hdeg hf0 hfq)
    (dense_compactUnweightedSkewCore S k hk)
    (fun _ hf0 hfq ↦ normUpBlockForm_closable S k hk hdeg hf0 hfq)

/-- Unconditional unitary conjugation `M_k^{1/2} \Delta_k^{\mathrm{F}} M_k^{-1/2} =
\widetilde{\Delta}_k` without any ellipticity assumption on the weights. -/
theorem unitaryConj_weightedHodgeBlockOpF (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    LinearPMap.unitaryConj (unweightedToWeightedEquiv S k hk).symm
        (weightedHodgeBlockOpF S k hk hdeg) = normHodgeBlockOpF S k hk hdeg :=
  unitaryConj_closableFormOp (unweightedToWeightedEquiv S k hk).symm
    (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1)
    (normHodgeBlockForm S k hk hdeg) (normHodgeBlockForm_conj_symm S k hk hdeg)
    (normHodgeBlockForm_nonneg S k hk hdeg)
    (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
    (dense_compactSkewCore S k hk) (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq)
    (dense_compactUnweightedSkewCore S k hk)
    (fun _ hf0 hfq ↦ normHodgeBlockForm_closable S k hk hdeg hf0 hfq)

/-- Unconditional resolvent-set equality between `\widetilde{\Delta}_k` and
`\Delta_k^{\mathrm{F}}`. -/
theorem resolventSet_normHodgeBlockOpF (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    (normHodgeBlockOpF S k hk hdeg).resolventSet =
      (weightedHodgeBlockOpF S k hk hdeg).resolventSet := by
  ext z
  rw [← unitaryConj_weightedHodgeBlockOpF S k hk hdeg]
  exact LinearPMap.mem_resolventSet_unitaryConj_iff _ _ z

/-- Unconditional resolvent intertwining between `\widetilde{\Delta}_k` and
`\Delta_k^{\mathrm{F}}`. -/
theorem resolvent_normHodgeBlockOpF (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) {z : ℂ}
    (hz : z ∈ (weightedHodgeBlockOpF S k hk hdeg).resolventSet) :
    (normHodgeBlockOpF S k hk hdeg).resolvent z =
      ((unweightedToWeightedEquiv S k hk).symm : _ →L[ℂ] _) ∘L
        (weightedHodgeBlockOpF S k hk hdeg).resolvent z ∘L
        (unweightedToWeightedEquiv S k hk : _ →L[ℂ] _) := by
  rw [← unitaryConj_weightedHodgeBlockOpF S k hk hdeg]
  exact LinearPMap.resolvent_unitaryConj (unweightedToWeightedEquiv S k hk).symm hz

/-- Unconditional isospectrality `\mathrm{spec}(\widetilde{\Delta}_k) =
\mathrm{spec}(\Delta_k^{\mathrm{F}})` without any ellipticity assumption. -/
theorem spectrum_normHodgeBlockOpF (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    (normHodgeBlockOpF S k hk hdeg).spectrum = (weightedHodgeBlockOpF S k hk hdeg).spectrum := by
  ext z; simp only [LinearPMap.mem_spectrum_iff, resolventSet_normHodgeBlockOpF]

/-- Unconditional spectral projection-valued measure conjugation between `\widetilde{\Delta}_k` and
`\Delta_k^{\mathrm{F}}`. -/
theorem realSpectralPVM_normHodgeBlockOpF (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    (normHodgeBlockOpF S k hk hdeg).realSpectralPVM (isSelfAdjoint_normHodgeBlockOpF S k hk hdeg) =
      ((weightedHodgeBlockOpF S k hk hdeg).realSpectralPVM
        (isSelfAdjoint_weightedHodgeBlockOpF S k hk hdeg)).unitaryConj
        (unweightedToWeightedEquiv S k hk).symm := by
  have heq := unitaryConj_weightedHodgeBlockOpF S k hk hdeg
  have h0 := LinearPMap.realSpectralPVM_unitaryConj (unweightedToWeightedEquiv S k hk).symm
    (isSelfAdjoint_weightedHodgeBlockOpF S k hk hdeg)
  simpa only [heq] using h0

/-- Unconditional contraction semigroup intertwining
`e^{-t \widetilde{\Delta}_k} = M_k^{1/2} e^{-t \Delta_k^{\mathrm{F}}} M_k^{-1/2}`. -/
theorem normHodgeBlockSemigroup_eq_conj (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (t : ℝ≥0) (u : skewL2Subspace S.graph.toSimpleGraph k) :
    normHodgeBlockSemigroup S k hk hdeg t u =
      (unweightedToWeightedEquiv S k hk).symm
        (weightedHodgeBlockSemigroup S k hk hdeg t (unweightedToWeightedEquiv S k hk u)) :=
  (closableFormSemigroup_unitaryConj (unweightedToWeightedEquiv S k hk).symm
    (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1)
    (normHodgeBlockForm S k hk hdeg) (normHodgeBlockForm_conj_symm S k hk hdeg)
    (normHodgeBlockForm_nonneg S k hk hdeg)
    (fun _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
    (dense_compactSkewCore S k hk) (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq)
    (dense_compactUnweightedSkewCore S k hk)
    (fun _ hf0 hfq ↦ normHodgeBlockForm_closable S k hk hdeg hf0 hfq) t u).symm

end NormalizedBlocks

/-! ### 2. Down/up degrees, Horak–Jost raw degrees, and degree coincidence -/

section Degrees

variable {V : Type*} {n : ℕ}

/-- Pointwise raw up-degree `m_m(x)⁻¹ ∑_{z ∈ F_x} m_{m+1}(z, x)` on an ordered `m`-clique `x`. -/
def rawUpDegreeAt (S : WeightedFlagComplex V n) {m : ℕ}
    (x : OrderedClique S.graph.toSimpleGraph m) : ℝ :=
  S.faceDegree x

theorem rawUpDegreeAt_def (S : WeightedFlagComplex V n) {m : ℕ}
    (x : OrderedClique S.graph.toSimpleGraph m) : rawUpDegreeAt S x = S.faceDegree x := by rfl

theorem rawUpDegreeAt_nonneg (S : WeightedFlagComplex V n) {m : ℕ}
    (x : OrderedClique S.graph.toSimpleGraph m) : 0 ≤ rawUpDegreeAt S x :=
  mul_nonneg (inv_nonneg.mpr (S.weightOnClique_nonneg x))
    (tsum_nonneg fun _ ↦ S.weightOnClique_nonneg _)

/-- `rawUpDegreeAt` is permutation-invariant, so it depends only on the unoriented simplex `|x|`. -/
@[simp] theorem rawUpDegreeAt_permute (S : WeightedFlagComplex V n) {m : ℕ}
    (x : OrderedClique S.graph.toSimpleGraph m) (π : Equiv.Perm (Fin (m + 1))) :
    rawUpDegreeAt S (x.permute π) = rawUpDegreeAt S x := by
  let G := S.graph.toSimpleGraph
  have hcn := commonNeighbors_permute G x π
  let e : { z : V // z ∈ commonNeighbors G (x.permute π) } ≃
      { z : V // z ∈ commonNeighbors G x } :=
    ⟨fun z ↦ ⟨z.1, hcn ▸ z.2⟩, fun z ↦ ⟨z.1, hcn.symm ▸ z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let π' : Equiv.Perm (Fin (m + 2)) := Equiv.Perm.decomposeFin.symm (0, π)
  rw [rawUpDegreeAt_def, rawUpDegreeAt_def, S.faceDegree_def, S.faceDegree_def,
    S.weightOnClique_permute, ← e.tsum_eq]
  congr 1; refine tsum_congr fun z ↦ ?_
  have hins : (x.permute π).insertAt 0 z.1 z.2 = (x.insertAt 0 (e z).1 (e z).2).permute π' := by
    ext p; refine Fin.cases (by simp [π', e]) (fun a ↦ ?_) p
    rw [← Fin.succAbove_zero, OrderedClique.insertAt_apply_succAbove,
      OrderedClique.permute_apply, OrderedClique.permute_apply]
    change x.1 (π a) = (x.insertAt 0 (e z).1 (e z).2).1 (π' a.succ)
    have hπ' : π' a.succ = (0 : Fin (m + 2)).succAbove (π a) := by
      simp [π', Equiv.Perm.decomposeFin_symm_apply_succ]
    rw [hπ', OrderedClique.insertAt_apply_succAbove]
  rw [hins, S.weightOnClique_permute]

/-- Unoriented-simplex raw up-degree ratio `m_m(|σ|)⁻¹ ∑_{z ∈ F_{|σ|}} m_{m+1}(|σ|, z)`. -/
def simplexRawUpRatio (S : WeightedFlagComplex V n) (m : ℕ)
    (s : UnorientedSimplex S.graph.toSimpleGraph m) : ℝ :=
  rawUpDegreeAt S (OrderedClique.toUnoriented_surjective S.graph.toSimpleGraph m s).choose

@[simp] theorem simplexRawUpRatio_toUnoriented (S : WeightedFlagComplex V n) {m : ℕ}
    (x : OrderedClique S.graph.toSimpleGraph m) :
    simplexRawUpRatio S m x.toUnoriented = rawUpDegreeAt S x := by
  have hx :=
    (OrderedClique.toUnoriented_surjective S.graph.toSimpleGraph m x.toUnoriented).choose_spec
  rcases OrderedClique.toUnoriented_eq_iff_exists_perm.mp hx with ⟨π, hπ⟩
  rw [simplexRawUpRatio, hπ, rawUpDegreeAt_permute]

/-- Range identity between `simplexRawUpRatio` on unoriented simplices and `rawUpDegreeAt`. -/
theorem range_simplexRawUpRatio_eq (S : WeightedFlagComplex V n) (m : ℕ) :
    Set.range (simplexRawUpRatio S m) = Set.range (rawUpDegreeAt S (m := m)) := by
  ext r; constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨x, rfl⟩ := OrderedClique.toUnoriented_surjective S.graph.toSimpleGraph m s
    exact ⟨x, (simplexRawUpRatio_toUnoriented S x).symm⟩
  · rintro ⟨x, rfl⟩; exact ⟨x.toUnoriented, simplexRawUpRatio_toUnoriented S x⟩

/-- Explicit boundedness guard for the raw up-degree `D_k^{\uparrow,\mathrm{HJ}}`. -/
def HasBoundedRawUpDeg (S : WeightedFlagComplex V n) (k : ℕ) : Prop :=
  k < n → BddAbove (Set.range (rawUpDegreeAt S (m := k)))

/-- Explicit boundedness guard for the raw down-degree `D_k^{\downarrow,\mathrm{HJ}}`. -/
def HasBoundedRawDownDeg (S : WeightedFlagComplex V n) (k : ℕ) : Prop :=
  1 ≤ k → k ≤ n → BddAbove (Set.range (rawUpDegreeAt S (m := k - 1)))

theorem hasBoundedRawUpDeg_def (S : WeightedFlagComplex V n) (k : ℕ) :
    HasBoundedRawUpDeg S k ↔ (k < n → BddAbove (Set.range (rawUpDegreeAt S (m := k)))) := by rfl

theorem hasBoundedRawDownDeg_def (S : WeightedFlagComplex V n) (k : ℕ) :
    HasBoundedRawDownDeg S k ↔
      (1 ≤ k → k ≤ n → BddAbove (Set.range (rawUpDegreeAt S (m := k - 1)))) := by rfl

theorem hasBoundedRawDownDeg_zero (S : WeightedFlagComplex V n) : HasBoundedRawDownDeg S 0 :=
  fun h _ ↦ absurd h (by omega)

theorem hasBoundedRawUpDeg_of_ge (S : WeightedFlagComplex V n) {k : ℕ} (hk : n ≤ k) :
    HasBoundedRawUpDeg S k := fun hlt ↦ absurd hlt (not_lt.mpr hk)

theorem hasBoundedRawDownDeg_succ_iff (S : WeightedFlagComplex V n) {k : ℕ} (hk : k + 1 ≤ n) :
    HasBoundedRawDownDeg S (k + 1) ↔ HasBoundedRawUpDeg S k := by
  rw [hasBoundedRawDownDeg_def, hasBoundedRawUpDeg_def]
  have hlt : k < n := Nat.lt_of_succ_le hk
  simp [hlt, hk]

/-- Extended-real Horak–Jost raw up-degree `D_k^{\uparrow,\mathrm{HJ}} ∈ [0, ∞]`. -/
def rawUpDegENNReal (S : WeightedFlagComplex V n) (k : ℕ) : ℝ≥0∞ :=
  if k < n then ⨆ x : OrderedClique S.graph.toSimpleGraph k, ENNReal.ofReal (rawUpDegreeAt S x)
  else 0

/-- Extended-real Horak–Jost raw down-degree `D_k^{\downarrow,\mathrm{HJ}} ∈ [0, ∞]`. -/
def rawDownDegENNReal (S : WeightedFlagComplex V n) (k : ℕ) : ℝ≥0∞ :=
  if 1 ≤ k ∧ k ≤ n then rawUpDegENNReal S (k - 1) else 0

theorem rawUpDegENNReal_def (S : WeightedFlagComplex V n) (k : ℕ) :
    rawUpDegENNReal S k =
      if k < n then
        ⨆ x : OrderedClique S.graph.toSimpleGraph k, ENNReal.ofReal (rawUpDegreeAt S x)
      else 0 := by rfl

theorem rawDownDegENNReal_def (S : WeightedFlagComplex V n) (k : ℕ) :
    rawDownDegENNReal S k = if 1 ≤ k ∧ k ≤ n then rawUpDegENNReal S (k - 1) else 0 := by rfl

/-- Coincidence `D_{k+1}^{\downarrow,\mathrm{HJ}} = D_k^{\uparrow,\mathrm{HJ}}` in `[0, ∞]`. -/
theorem rawDownDegENNReal_succ_eq (S : WeightedFlagComplex V n) {k : ℕ} (hk : k + 1 ≤ n) :
    rawDownDegENNReal S (k + 1) = rawUpDegENNReal S k := by
  simp [rawDownDegENNReal_def, hk]

/-- Real-valued Horak–Jost raw up-degree `D_k^{\uparrow,\mathrm{HJ}}` (guarded by
`HasBoundedRawUpDeg S k`). -/
def rawUpDeg (S : WeightedFlagComplex V n) (k : ℕ) : ℝ :=
  if k < n then sSup (Set.range (rawUpDegreeAt S (m := k))) else 0

/-- Real-valued Horak–Jost raw down-degree `D_k^{\downarrow,\mathrm{HJ}}` (guarded by
`HasBoundedRawDownDeg S k`). -/
def rawDownDeg (S : WeightedFlagComplex V n) (k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ n then sSup (Set.range (rawUpDegreeAt S (m := k - 1))) else 0

theorem rawUpDeg_def (S : WeightedFlagComplex V n) (k : ℕ) :
    rawUpDeg S k = if k < n then sSup (Set.range (rawUpDegreeAt S (m := k))) else 0 := by rfl

theorem rawDownDeg_def (S : WeightedFlagComplex V n) (k : ℕ) :
    rawDownDeg S k =
      if 1 ≤ k ∧ k ≤ n then sSup (Set.range (rawUpDegreeAt S (m := k - 1))) else 0 := by rfl

/-- Supremum formula for `rawUpDeg` indexed directly by unoriented `k`-simplices. -/
theorem rawUpDeg_eq_sSup_simplex (S : WeightedFlagComplex V n) {k : ℕ} (hk : k < n) :
    rawUpDeg S k = sSup (Set.range (simplexRawUpRatio S k)) := by
  rw [rawUpDeg_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h, range_simplexRawUpRatio_eq]

@[simp] theorem rawDownDeg_zero (S : WeightedFlagComplex V n) : rawDownDeg S 0 = 0 := by
  simp [rawDownDeg_def]

theorem rawUpDeg_of_ge (S : WeightedFlagComplex V n) {k : ℕ} (hk : n ≤ k) : rawUpDeg S k = 0 := by
  simp [rawUpDeg_def, not_lt.mpr hk]

@[simp] theorem rawUpDeg_top (S : WeightedFlagComplex V n) : rawUpDeg S n = 0 :=
  rawUpDeg_of_ge S le_rfl

/-- Coincidence `D_{k+1}^{\downarrow,\mathrm{HJ}} = D_k^{\uparrow,\mathrm{HJ}}` of the real-valued
Horak–Jost raw degree families for `k + 1 ≤ n`. -/
theorem rawDownDeg_succ_eq_rawUpDeg (S : WeightedFlagComplex V n) {k : ℕ} (hk : k + 1 ≤ n) :
    rawDownDeg S (k + 1) = rawUpDeg S k := by
  have hlt : k < n := Nat.lt_of_succ_le hk
  simp [rawDownDeg_def, rawUpDeg_def, hk, hlt]

theorem rawUpDeg_nonneg (S : WeightedFlagComplex V n) {k : ℕ} (hbdd : HasBoundedRawUpDeg S k) :
    0 ≤ rawUpDeg S k := by
  rw [rawUpDeg_def]; split_ifs with hlt
  · rcases isEmpty_or_nonempty (OrderedClique S.graph.toSimpleGraph k) with hE | ⟨⟨x₀⟩⟩
    · rw [Set.range_eq_empty, Real.sSup_empty]
    · exact (rawUpDegreeAt_nonneg S x₀).trans (le_csSup (hbdd hlt) (Set.mem_range_self x₀))
  · exact le_rfl

theorem rawDownDeg_nonneg (S : WeightedFlagComplex V n) {k : ℕ} (hbdd : HasBoundedRawDownDeg S k) :
    0 ≤ rawDownDeg S k := by
  rw [rawDownDeg_def]; split_ifs with h
  · rcases isEmpty_or_nonempty (OrderedClique S.graph.toSimpleGraph (k - 1)) with hE | ⟨⟨x₀⟩⟩
    · rw [Set.range_eq_empty, Real.sSup_empty]
    · exact (rawUpDegreeAt_nonneg S x₀).trans (le_csSup (hbdd h.1 h.2) (Set.mem_range_self x₀))
  · exact le_rfl

theorem rawUpDegreeAt_le_rawUpDeg (S : WeightedFlagComplex V n) {k : ℕ} (hk : k < n)
    (hbdd : HasBoundedRawUpDeg S k) (x : OrderedClique S.graph.toSimpleGraph k) :
    rawUpDegreeAt S x ≤ rawUpDeg S k := by
  rw [rawUpDeg_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
  exact le_csSup (hbdd hk) (Set.mem_range_self x)

theorem rawUpDegreeAt_le_rawDownDeg (S : WeightedFlagComplex V n) {k : ℕ} (hk : k + 1 ≤ n)
    (hbdd : HasBoundedRawDownDeg S (k + 1)) (x : OrderedClique S.graph.toSimpleGraph k) :
    rawUpDegreeAt S x ≤ rawDownDeg S (k + 1) := by
  rw [rawDownDeg_succ_eq_rawUpDeg S hk]
  exact rawUpDegreeAt_le_rawUpDeg S (Nat.lt_of_succ_le hk)
    ((hasBoundedRawDownDeg_succ_iff S hk).mp hbdd) x

/-- Multiplicity-scaled up-degree `D_k^\uparrow = (k + 2) D_k^{\uparrow,\mathrm{HJ}}`. -/
def upDeg (S : WeightedFlagComplex V n) (k : ℕ) : ℝ :=
  ((k + 2 : ℕ) : ℝ) * rawUpDeg S k

/-- Multiplicity-scaled down-degree `D_k^\downarrow = (k + 1) D_k^{\downarrow,\mathrm{HJ}}`. -/
def downDeg (S : WeightedFlagComplex V n) (k : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) * rawDownDeg S k

theorem upDeg_def (S : WeightedFlagComplex V n) (k : ℕ) :
    upDeg S k = ((k + 2 : ℕ) : ℝ) * rawUpDeg S k := by rfl

theorem downDeg_def (S : WeightedFlagComplex V n) (k : ℕ) :
    downDeg S k = ((k + 1 : ℕ) : ℝ) * rawDownDeg S k := by rfl

@[simp] theorem downDeg_zero (S : WeightedFlagComplex V n) : downDeg S 0 = 0 := by
  simp [downDeg_def]

@[simp] theorem upDeg_top (S : WeightedFlagComplex V n) : upDeg S n = 0 := by
  simp [upDeg_def]

theorem upDeg_nonneg (S : WeightedFlagComplex V n) {k : ℕ} (hbdd : HasBoundedRawUpDeg S k) :
    0 ≤ upDeg S k := mul_nonneg (Nat.cast_nonneg _) (rawUpDeg_nonneg S hbdd)

theorem downDeg_nonneg (S : WeightedFlagComplex V n) {k : ℕ} (hbdd : HasBoundedRawDownDeg S k) :
    0 ≤ downDeg S k := mul_nonneg (Nat.cast_nonneg _) (rawDownDeg_nonneg S hbdd)

/-- Coincidence `D_{k+1}^\downarrow = D_k^\uparrow` of the multiplicity-scaled down- and up-degree
families for all `k + 1 ≤ n`. -/
theorem downDeg_succ_eq_upDeg (S : WeightedFlagComplex V n) {k : ℕ} (hk : k + 1 ≤ n) :
    downDeg S (k + 1) = upDeg S k := by
  rw [downDeg_def, upDeg_def, rawDownDeg_succ_eq_rawUpDeg S hk]

/-- Compatibility `rawUpDegENNReal S k = ENNReal.ofReal (rawUpDeg S k)` under
`HasBoundedRawUpDeg`. -/
theorem rawUpDegENNReal_eq_ofReal (S : WeightedFlagComplex V n) {k : ℕ}
    (hbdd : HasBoundedRawUpDeg S k) : rawUpDegENNReal S k = ENNReal.ofReal (rawUpDeg S k) := by
  rw [rawUpDegENNReal_def, rawUpDeg_def]
  split_ifs with hlt
  · refine le_antisymm ?_ ?_
    · exact iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (le_csSup (hbdd hlt) (Set.mem_range_self x))
    · rcases isEmpty_or_nonempty (OrderedClique S.graph.toSimpleGraph k) with hE | hne
      · simp [Set.range_eq_empty]
      · rw [ENNReal.ofReal_le_iff_le_toReal]
        · refine csSup_le (Set.range_nonempty _) ?_
          rintro _ ⟨x, rfl⟩
          have htop : (⨆ y : OrderedClique S.graph.toSimpleGraph k,
              ENNReal.ofReal (rawUpDegreeAt S y)) ≠ ⊤ :=
            ne_of_lt <| lt_of_le_of_lt (iSup_le fun y ↦
              ENNReal.ofReal_le_ofReal (le_csSup (hbdd hlt) (Set.mem_range_self y)))
              ENNReal.ofReal_lt_top
          exact (ENNReal.ofReal_le_iff_le_toReal htop).mp
            (le_iSup (fun y ↦ ENNReal.ofReal (rawUpDegreeAt S y)) x)
        · exact ne_of_lt <| lt_of_le_of_lt (iSup_le fun y ↦
            ENNReal.ofReal_le_ofReal (le_csSup (hbdd hlt) (Set.mem_range_self y)))
            ENNReal.ofReal_lt_top
  · simp

end Degrees

end Papers.arxiv_2510_15546

end
