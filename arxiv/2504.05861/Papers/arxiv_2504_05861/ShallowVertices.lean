module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.Defs
public import Papers.arxiv_2504_05861.HalfspacePerturb

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.4 Infrastructure: Upper Bound Theorem & Clarkson–Shor Shallow Vertices

This module establishes arrangement vertices, generic linear directions, our elementary
linear-algebra Upper Bound Theorem (`card_polyVertices_le`), and the Clarkson–Shor bound on
`≤ k'`-level vertices (`card_shallowVertices_le`) via a finite Bernoulli random-subsample sum
and exact factorial moments.

## Main results

* `card_polyVertices_le`: `|polyVertices H hGP F| ≤ 2 * ∑_{j ≤ ⌊D/2⌋} |F|.choose j`.
* `card_shallowVertices_le`: Clarkson–Shor bound on `≤ k'`-level arrangement vertices.
-/

public section

namespace Papers.arxiv_2504_05861

/-! ### 1. Arrangement Vertices, Sign Flips, and Generic Directions -/

/-- Dot product of a halfspace normal with a point `x ∈ ℝ^D`. -/
@[expose] def hDot {D : ℕ} (h : Halfspace D) (x : Fin D → ℝ) : ℝ :=
  ∑ r : Fin D, h.normal r * x r

lemma hDot_eq_sum {D : ℕ} (h : Halfspace D) (x : Fin D → ℝ) :
    hDot h x = ∑ r : Fin D, h.normal r * x r := rfl

/-- Reversed halfspace `⟨-a, -b⟩`, so `hDot h.neg x ≤ h.neg.offset ↔ h.offset ≤ hDot h x`. -/
@[expose] def halfspaceNeg {D : ℕ} (h : Halfspace D) : Halfspace D :=
  ⟨fun r ↦ -h.normal r, -h.offset, fun h0 ↦ h.normal_ne_zero (funext fun r ↦
    neg_eq_zero.mp (congrFun h0 r))⟩

@[simp] lemma halfspaceNeg_normal {D : ℕ} (h : Halfspace D) (r : Fin D) :
    (halfspaceNeg h).normal r = -h.normal r := rfl

@[simp] lemma halfspaceNeg_offset {D : ℕ} (h : Halfspace D) :
    (halfspaceNeg h).offset = -h.offset := rfl

lemma hDot_neg {D : ℕ} (h : Halfspace D) (x : Fin D → ℝ) :
    hDot (halfspaceNeg h) x = -hDot h x := by
  simp [hDot, halfspaceNeg, Finset.sum_neg_distrib]

/-- Negating an arbitrary subset of halfspaces preserves `GeneralPositionHalfspaces`. -/
lemma generalPosition_signFlip {D M : ℕ} {H : Fin M → Halfspace D}
    (hGP : GeneralPositionHalfspaces H) (flip : Fin M → Bool) :
    GeneralPositionHalfspaces (fun j ↦ if flip j then halfspaceNeg (H j) else H j) := by
  let u : Fin M → ℝˣ := fun j ↦ if flip j then -1 else 1
  constructor
  · intro k hk ι
    have hlin := (hGP.1 k hk ι).units_smul (fun r ↦ u (ι r))
    have heq : ((fun r : Fin k ↦ u (ι r)) • fun r : Fin k ↦ (H (ι r)).normal) =
        (fun r : Fin k ↦ (if flip (ι r) then halfspaceNeg (H (ι r)) else H (ι r)).normal) := by
      ext r s
      by_cases hf : flip (ι r) = true <;> simp [u, hf, halfspaceNeg]
    rwa [heq] at hlin
  · intro k hk ι
    have hlin := (hGP.2 k hk ι).units_smul (fun r ↦ u (ι r))
    have heq : ((fun r : Fin k ↦ u (ι r)) •
          fun r : Fin k ↦ Fin.snoc (α := fun _ ↦ ℝ) (H (ι r)).normal (-(H (ι r)).offset)) =
        (fun r : Fin k ↦
          Fin.snoc (α := fun _ ↦ ℝ)
            (if flip (ι r) then halfspaceNeg (H (ι r)) else H (ι r)).normal
            (-(if flip (ι r) then halfspaceNeg (H (ι r)) else H (ι r)).offset)) := by
      ext r s
      cases s using Fin.lastCases with
      | last => by_cases hf : flip (ι r) = true <;> simp [u, hf, halfspaceNeg]
      | cast s => by_cases hf : flip (ι r) = true <;> simp [u, hf, halfspaceNeg]
    rwa [heq] at hlin

/-- The `D × D` normal matrix of a `D`-element subset `I` of `H` is invertible under general
position: its linear map `x ↦ (hDot (H (e r)) x)_r` is a linear equivalence. -/
private lemma exists_unique_arrVertex {D M : ℕ} {H : Fin M → Halfspace D}
    (hGP : GeneralPositionHalfspaces H) (I : Finset (Fin M)) (hI : I.card = D) :
    ∃! v : Fin D → ℝ, ∀ j ∈ I, hDot (H j) v = (H j).offset := by
  let e : Fin D ≃ I := (I.equivFin.trans (finCongr hI)).symm
  let A : Matrix (Fin D) (Fin D) ℝ := fun r c ↦ (H (e r).1).normal c
  let emb : Fin D ↪ Fin M := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hrows : LinearIndependent ℝ (fun r : Fin D ↦ (H (emb r)).normal) :=
    hGP.1 D le_rfl emb
  -- `Aᵀ.mulVecLin` is injective because the rows of `A` are linearly independent.
  have hAT_inj : Function.Injective A.transpose.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hcomb : ∑ r : Fin D, c r • (H (emb r)).normal = 0 := by
      ext s
      have hcs := congrFun hc s
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hcs
      simp_rw [Matrix.transpose_apply] at hcs
      simp only [A, emb, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Function.Embedding.coe_subtype, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hcs ⊢
      simpa only [mul_comm] using hcs
    rw [Fintype.linearIndependent_iff] at hrows
    ext r
    exact hrows c hcomb r
  have hAT_bij : Function.Bijective A.transpose.mulVecLin :=
    ⟨hAT_inj, LinearMap.injective_iff_surjective.mp hAT_inj⟩
  -- Therefore `A.mulVecLin` is also bijective (via `det ≠ 0` or dual injectivity).
  have hA_inj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    ext s
    obtain ⟨c, hc⟩ := hAT_bij.2 (Pi.single s (1 : ℝ))
    have hdot : ∑ r : Fin D, c r * (A.mulVecLin x r) = 0 := by
      simp [hx]
    have hswap : ∑ r : Fin D, c r * (A.mulVecLin x r) =
        ∑ t : Fin D, (A.transpose.mulVecLin c t) * x t := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
        Finset.sum_mul, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hswap, hc] at hdot
    simpa [Pi.single_apply] using hdot
  have hA_bij : Function.Bijective A.mulVecLin :=
    ⟨hA_inj, LinearMap.injective_iff_surjective.mp hA_inj⟩
  let b : Fin D → ℝ := fun r ↦ (H (e r).1).offset
  obtain ⟨v, hv⟩ := hA_bij.2 b
  refine ⟨v, ?_, ?_⟩
  · intro j hj
    have h1 := congrFun hv (e.symm ⟨j, hj⟩)
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at h1
    simp only [A, b, Equiv.apply_symm_apply] at h1
    exact h1
  · intro w hw
    apply hA_inj
    ext r
    have h1 := hw (e r).1 (e r).2
    have h2 := congrFun hv r
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at h2 ⊢
    simp only [A, b] at h2 ⊢
    exact h1.trans h2.symm

/-- The unique vertex determined by a `D`-element subset `I` of a general-position arrangement. -/
noncomputable def arrVertex {D M : ℕ} (H : Fin M → Halfspace D)
    (hGP : GeneralPositionHalfspaces H) (I : Finset (Fin M)) (hI : I.card = D) : Fin D → ℝ :=
  Classical.choose (exists_unique_arrVertex hGP I hI)

lemma arrVertex_eq {D M : ℕ} {H : Fin M → Halfspace D}
    (hGP : GeneralPositionHalfspaces H) {I : Finset (Fin M)} (hI : I.card = D)
    {j : Fin M} (hj : j ∈ I) :
    hDot (H j) (arrVertex H hGP I hI) = (H j).offset :=
  (Classical.choose_spec (exists_unique_arrVertex hGP I hI)).1 j hj

lemma eq_arrVertex {D M : ℕ} {H : Fin M → Halfspace D}
    (hGP : GeneralPositionHalfspaces H) {I : Finset (Fin M)} (hI : I.card = D)
    {w : Fin D → ℝ} (hw : ∀ j ∈ I, hDot (H j) w = (H j).offset) :
    w = arrVertex H hGP I hI :=
  (Classical.choose_spec (exists_unique_arrVertex hGP I hI)).2 w hw

/-- Under general position, no hyperplane `j ∉ I` passes through `arrVertex H hGP I`. -/
lemma arrVertex_not_on_other {D M : ℕ} {H : Fin M → Halfspace D}
    (hGP : GeneralPositionHalfspaces H) {I : Finset (Fin M)} (hI : I.card = D)
    {j : Fin M} (hj : j ∉ I) :
    hDot (H j) (arrVertex H hGP I hI) ≠ (H j).offset := by
  classical
  intro heq
  let v := arrVertex H hGP I hI
  let J : Finset (Fin M) := insert j I
  have hJ : J.card = D + 1 := by rw [Finset.card_insert_of_notMem hj, hI]
  let e : Fin (D + 1) ≃ J := (J.equivFin.trans (finCongr hJ)).symm
  let emb : Fin (D + 1) ↪ Fin M := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hlin : LinearIndependent ℝ
      (fun r : Fin (D + 1) ↦ Fin.snoc (α := fun _ ↦ ℝ) (H (emb r)).normal (-(H (emb r)).offset)) :=
    hGP.2 (D + 1) le_rfl emb
  -- The `D + 1` linearly independent augmented vectors span `ℝ^{D+1}`, so they cannot all be
  -- orthogonal to the nonzero vector `Fin.snoc v 1`.
  let aug : Fin (D + 1) → (Fin (D + 1) → ℝ) :=
    fun r ↦ Fin.snoc (α := fun _ ↦ ℝ) (H (emb r)).normal (-(H (emb r)).offset)
  have hspan : Submodule.span ℝ (Set.range aug) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hlin, Fintype.card_fin, Module.finrank_fin_fun]
  have horth : ∀ r : Fin (D + 1),
      ∑ s : Fin (D + 1), aug r s * (Fin.snoc (α := fun _ ↦ ℝ) v (1 : ℝ)) s = 0 := by
    intro r
    rw [Fin.sum_univ_castSucc]
    simp only [aug, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
    have hmem : emb r ∈ J := (e r).2
    rw [Finset.mem_insert] at hmem
    rcases hmem with hjeq | hImem
    · rw [hjeq]; exact sub_eq_zero.mpr heq
    · exact sub_eq_zero.mpr (arrVertex_eq hGP hI hImem)
  let L : (Fin (D + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∑ s : Fin (D + 1), u s * (Fin.snoc (α := fun _ ↦ ℝ) v (1 : ℝ)) s
      map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [mul_assoc, Finset.mul_sum] }
  have hsub : Submodule.span ℝ (Set.range aug) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact horth r
  have hlast_mem : Pi.single (Fin.last D) (1 : ℝ) ∈ LinearMap.ker L :=
    hsub (by rw [hspan]; trivial)
  have h0 : L (Pi.single (Fin.last D) 1) = 0 := hlast_mem
  simp [L, Pi.single_apply] at h0

/-- Distinct `D`-subsets determine distinct vertices under general position. -/
lemma arrVertex_injective {D M : ℕ} {H : Fin M → Halfspace D}
    (hGP : GeneralPositionHalfspaces H) {I₁ I₂ : Finset (Fin M)}
    (hI₁ : I₁.card = D) (hI₂ : I₂.card = D)
    (heq : arrVertex H hGP I₁ hI₁ = arrVertex H hGP I₂ hI₂) :
    I₁ = I₂ := by
  apply Finset.eq_of_subset_of_card_le _ (by omega)
  intro j hj
  by_contra hnot
  have h1 := arrVertex_eq hGP hI₁ hj
  rw [heq] at h1
  exact arrVertex_not_on_other hGP hI₂ hnot h1

/-- Basis expansion of any vector `c ∈ ℝ^D` in the `D` normals of `I` (`|I| = D`). -/
private lemma exists_normal_basis_expansion {D M : ℕ} {H : Fin M → Halfspace D}
    (hGP : GeneralPositionHalfspaces H) {I : Finset (Fin M)} (hI : I.card = D)
    (c : Fin D → ℝ) :
    ∃ α : Fin M → ℝ,
      (∀ r : Fin D, c r = ∑ j ∈ I, α j * (H j).normal r) ∧
      (∀ x : Fin D → ℝ,
        ∑ r : Fin D, c r * (x r - arrVertex H hGP I hI r) =
          ∑ j ∈ I, α j * (hDot (H j) x - (H j).offset)) := by
  classical
  let e : Fin D ≃ I := (I.equivFin.trans (finCongr hI)).symm
  let emb : Fin D ↪ Fin M := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hlin : LinearIndependent ℝ (fun r : Fin D ↦ (H (emb r)).normal) := hGP.1 D le_rfl emb
  have hspan : Submodule.span ℝ (Set.range fun r : Fin D ↦ (H (emb r)).normal) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hlin, Fintype.card_fin, Module.finrank_fin_fun]
  have hmem : c ∈ Submodule.span ℝ (Set.range fun r : Fin D ↦ (H (emb r)).normal) := by
    rw [hspan]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨β, hβ⟩ := hmem
  let α : Fin M → ℝ := fun j ↦ if hj : j ∈ I then β (e.symm ⟨j, hj⟩) else 0
  have hc_eq : ∀ r : Fin D, c r = ∑ j ∈ I, α j * (H j).normal r := by
    intro r
    have h1 := congrFun hβ.symm r
    rw [Finset.sum_apply] at h1
    rw [h1]
    refine (Finset.sum_bij (fun k _ ↦ (e k).1) (fun k _ ↦ (e k).2)
      (fun k₁ _ k₂ _ heq ↦ e.injective (Subtype.ext heq))
      (fun j hj ↦ ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩) ?_)
    intro k _
    have hmemk : (e k).1 ∈ I := (e k).2
    simp [α, hmemk, emb, Pi.smul_apply, smul_eq_mul]
  refine ⟨α, hc_eq, fun x ↦ ?_⟩
  have hv : ∀ j ∈ I, hDot (H j) (arrVertex H hGP I hI) = (H j).offset :=
    fun j hj ↦ arrVertex_eq hGP hI hj
  calc ∑ r : Fin D, c r * (x r - arrVertex H hGP I hI r)
      = ∑ r : Fin D, (∑ j ∈ I, α j * (H j).normal r) * (x r - arrVertex H hGP I hI r) := by
        refine Finset.sum_congr rfl fun r _ ↦ by rw [hc_eq r]
    _ = ∑ j ∈ I, α j * (∑ r : Fin D, (H j).normal r * (x r - arrVertex H hGP I hI r)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ j ∈ I, α j * (hDot (H j) x - (H j).offset) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        congr 1
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [← hDot, ← hDot, hv j hj]

/-- A nonzero linear functional vanishing on any proper subspace of `ℝ^D`. -/
private lemma exists_nonzero_func_of_card_lt {D M : ℕ} (H : Fin M → Halfspace D)
    (J : Finset (Fin M)) (hJ : J.card < D) :
    ∃ L : (Fin D → ℝ) →ₗ[ℝ] ℝ, L ≠ 0 ∧
      ∀ j ∈ J, L (H j).normal = 0 := by
  let W : Submodule ℝ (Fin D → ℝ) :=
    Submodule.span ℝ ((fun j ↦ (H j).normal) '' (J : Set (Fin M)))
  have hfin : Module.finrank ℝ W < D := by
    have h1 : Module.finrank ℝ W ≤ (J.image fun j ↦ (H j).normal).card := by
      have hset : ((fun j ↦ (H j).normal) '' (J : Set (Fin M))) =
          ((J.image fun j ↦ (H j).normal) : Set (Fin D → ℝ)) := by simp
      rw [show W = Submodule.span ℝ ((J.image fun j ↦ (H j).normal) : Set (Fin D → ℝ)) by
        rw [← hset]]
      exact finrank_span_finset_le_card _
    exact (h1.trans Finset.card_image_le).trans_lt hJ
  have hne_top : W ≠ ⊤ := by
    intro htop
    have : Module.finrank ℝ W = D := by rw [htop, finrank_top, Module.finrank_fin_fun]
    omega
  obtain ⟨v, hv⟩ : ∃ v : Fin D → ℝ, v ∉ W := by
    by_contra hall; push Not at hall
    exact hne_top (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨L, hLv, hWker⟩ := Submodule.exists_le_ker_of_notMem hv
  refine ⟨L, fun h0 ↦ hLv (by rw [h0]; rfl), fun j hj ↦ ?_⟩
  exact hWker (Submodule.subset_span ⟨j, hj, rfl⟩)

/-- Existence of a single generic direction `c ∈ ℝ^D` avoiding all `(D - 1)`-normal spans and
distinguishing all pairs of distinct arrangement vertices of `H`. -/
lemma exists_generic_direction {D M : ℕ} (H : Fin M → Halfspace D)
    (hGP : GeneralPositionHalfspaces H) :
    ∃ c : Fin D → ℝ,
      (∀ J : Finset (Fin M), J.card < D →
        c ∉ Submodule.span ℝ ((fun j ↦ (H j).normal) '' (J : Set (Fin M)))) ∧
      (∀ I₁ I₂ : Finset (Fin M), (hI₁ : I₁.card = D) → (hI₂ : I₂.card = D) →
        I₁ ≠ I₂ →
        ∑ r : Fin D, c r * arrVertex H hGP I₁ hI₁ r ≠
          ∑ r : Fin D, c r * arrVertex H hGP I₂ hI₂ r) := by
  classical
  let S_sub : Finset (Finset (Fin M)) :=
    Finset.univ.filter fun J : Finset (Fin M) ↦ J.card < D
  have hLsub : ∀ J ∈ S_sub, ∃ L : (Fin D → ℝ) →ₗ[ℝ] ℝ, L ≠ 0 ∧
      ∀ j ∈ J, L (H j).normal = 0 :=
    fun J hJ ↦ exists_nonzero_func_of_card_lt H J (Finset.mem_filter.mp hJ).2
  let P_D : Finset (Finset (Fin M)) := Finset.univ.powersetCard D
  let S_pair : Finset (Finset (Fin M) × Finset (Fin M)) :=
    (P_D ×ˢ P_D).filter fun q ↦ q.1 ≠ q.2
  let L_all : (S_sub ⊕ S_pair) → ((Fin D → ℝ) →ₗ[ℝ] ℝ) := fun idx ↦
    match idx with
    | Sum.inl ⟨J, hJ⟩ => Classical.choose (hLsub J hJ)
    | Sum.inr ⟨⟨I₁, I₂⟩, hq⟩ =>
        have hmem := (Finset.mem_filter.mp hq).1
        have h1 : I₁.card = D := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem).1).2
        have h2 : I₂.card = D := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem).2).2
        { toFun := fun c ↦
            ∑ r : Fin D, c r * (arrVertex H hGP I₁ h1 r - arrVertex H hGP I₂ h2 r)
          map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun a x ↦ by simp [mul_assoc, Finset.mul_sum] }
  have hL_ne : ∀ idx ∈ (Finset.univ : Finset (S_sub ⊕ S_pair)), L_all idx ≠ 0 := by
    rintro (⟨J, hJ⟩ | ⟨⟨I₁, I₂⟩, hq⟩) _
    · exact (Classical.choose_spec (hLsub J hJ)).1
    · intro h0
      have hne_I : I₁ ≠ I₂ := (Finset.mem_filter.mp hq).2
      have hmem := (Finset.mem_filter.mp hq).1
      have h1 : I₁.card = D := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem).1).2
      have h2 : I₂.card = D := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem).2).2
      have hveq : arrVertex H hGP I₁ h1 = arrVertex H hGP I₂ h2 := by
        ext s
        have hs : L_all (Sum.inr ⟨⟨I₁, I₂⟩, hq⟩) (Pi.single s 1) = 0 := by rw [h0]; rfl
        have hs' : arrVertex H hGP I₁ h1 s - arrVertex H hGP I₂ h2 s = 0 := by
          simpa [L_all, Pi.single_apply] using hs
        linarith
      exact hne_I (arrVertex_injective hGP h1 h2 hveq)
  obtain ⟨c, hc⟩ := exists_forall_linear_ne_zero Finset.univ L_all hL_ne
  refine ⟨c, ?_, ?_⟩
  · intro J hJ hc_mem
    have hJS : J ∈ S_sub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩
    let L := Classical.choose (hLsub J hJS)
    have hLker : Submodule.span ℝ ((fun j ↦ (H j).normal) '' (J : Set (Fin M))) ≤
        LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact (Classical.choose_spec (hLsub J hJS)).2 j hj
    exact hc (Sum.inl ⟨J, hJS⟩) (Finset.mem_univ _) (hLker hc_mem)
  · intro I₁ I₂ h1 h2 hne heq
    have hq : (I₁, I₂) ∈ S_pair := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h1⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩⟩, hne⟩
    have hzero : L_all (Sum.inr ⟨⟨I₁, I₂⟩, hq⟩) c = 0 := by
      simp only [L_all, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr heq
    exact hc (Sum.inr ⟨⟨I₁, I₂⟩, hq⟩) (Finset.mem_univ _) hzero

/-! ### 2. Linear-Algebra Upper Bound Theorem & Clarkson–Shor Shallow Vertices -/

/-- The set of 0-level vertices (`I ⊆ F`, `|I| = D`, all inequalities of `F` satisfied at `v_I`). -/
@[expose] noncomputable def polyVertices {D M : ℕ} (H : Fin M → Halfspace D)
    (hGP : GeneralPositionHalfspaces H) (F : Finset (Fin M)) : Finset (Finset (Fin M)) := by
  classical
  exact (F.powersetCard D).filter fun I ↦
    if hI : I.card = D then
      ∀ j ∈ F, hDot (H j) (arrVertex H hGP I hI) ≤ (H j).offset
    else False

lemma mem_polyVertices_iff {D M : ℕ} (H : Fin M → Halfspace D)
    (hGP : GeneralPositionHalfspaces H) (F I : Finset (Fin M)) :
    I ∈ polyVertices H hGP F ↔
      I ⊆ F ∧ ∃ hI : I.card = D, ∀ j ∈ F, hDot (H j) (arrVertex H hGP I hI) ≤ (H j).offset := by
  classical
  simp only [polyVertices, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hIF, hI⟩, hsat⟩
    simp only [hI, ↓reduceDIte] at hsat
    exact ⟨hIF, hI, hsat⟩
  · rintro ⟨hIF, hI, hsat⟩
    exact ⟨⟨hIF, hI⟩, by simp only [hI, ↓reduceDIte]; exact hsat⟩

/-- **Linear-Algebra Upper Bound Theorem**: for any subset `F` of a general-position arrangement
`H` in `ℝ^D`, the number of 0-level vertices of `{x | ∀ j ∈ F, ⟨a_j, x⟩ ≤ b_j}` is at most
`2 * ∑_{j = 0}^{⌊D/2⌋} |F|.choose j`. -/
lemma card_polyVertices_le {D M : ℕ} (H : Fin M → Halfspace D)
    (hGP : GeneralPositionHalfspaces H) (F : Finset (Fin M)) :
    (polyVertices H hGP F).card ≤ 2 * ∑ j ∈ Finset.range (D / 2 + 1), F.card.choose j := by
  classical
  obtain ⟨c, hc_span, hc_dist⟩ := exists_generic_direction H hGP
  -- For each `I ∈ polyVertices`, expand `c` in `I` and split into negative/positive coefficients.
  have hexp : ∀ I ∈ polyVertices H hGP F,
      ∃ (Ineg Ipos : Finset (Fin M)) (α : Fin M → ℝ) (hI : I.card = D),
        Ineg ⊆ I ∧ Ipos ⊆ I ∧ Disjoint Ineg Ipos ∧ Ineg ∪ Ipos = I ∧
        (∀ j ∈ Ineg, α j < 0) ∧ (∀ j ∈ Ipos, 0 < α j) ∧
        (∀ x : Fin D → ℝ,
          ∑ r : Fin D, c r * (x r - arrVertex H hGP I hI r) =
            ∑ j ∈ I, α j * (hDot (H j) x - (H j).offset)) := by
    intro I hI_mem
    have hIcard : I.card = D := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI_mem).1).2
    obtain ⟨α, hα_c, hα_dot⟩ := exists_normal_basis_expansion hGP hIcard c
    have hα_nz : ∀ j ∈ I, α j ≠ 0 := by
      intro j hj h0
      have hmem : c ∈ Submodule.span ℝ ((fun k ↦ (H k).normal) '' ((I.erase j : Finset _) : Set _))
        := by
        have hceq : c = ∑ k ∈ I.erase j, α k • (H k).normal := by
          ext r
          rw [hα_c r, Finset.sum_apply, ← Finset.add_sum_erase I _ hj, h0, zero_mul, zero_add]
          simp [Pi.smul_apply, smul_eq_mul]
        rw [hceq]
        refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨k, hk, rfl⟩
      have hpos : 0 < I.card := Finset.card_pos.mpr ⟨j, hj⟩
      have hlt : (I.erase j).card < D := by rw [Finset.card_erase_of_mem hj, hIcard]; omega
      exact hc_span (I.erase j) hlt hmem
    let Ineg := I.filter fun j ↦ α j < 0
    let Ipos := I.filter fun j ↦ 0 < α j
    refine ⟨Ineg, Ipos, α, hIcard, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_,
      fun j hj ↦ (Finset.mem_filter.mp hj).2, fun j hj ↦ (Finset.mem_filter.mp hj).2,
      hα_dot⟩
    · rw [Finset.disjoint_left]
      intro j h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    · ext j
      simp only [Ineg, Ipos, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hj
        rcases lt_or_gt_of_ne (hα_nz j hj) with h | h
        · exact Or.inl ⟨hj, h⟩
        · exact Or.inr ⟨hj, h⟩
  let negFace : Finset (Fin M) → Finset (Fin M) := fun I ↦
    if h : I ∈ polyVertices H hGP F then Classical.choose (hexp I h) else ∅
  let posFace : Finset (Fin M) → Finset (Fin M) := fun I ↦
    if h : I ∈ polyVertices H hGP F then Classical.choose (Classical.choose_spec (hexp I h)) else ∅
  let Vmax := (polyVertices H hGP F).filter fun I ↦ (negFace I).card ≤ D / 2
  let Vmin := (polyVertices H hGP F).filter fun I ↦ (posFace I).card ≤ D / 2
  have hcover : polyVertices H hGP F ⊆ Vmax ∪ Vmin := by
    intro I hI
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have hcard : (negFace I).card + (posFace I).card = D := by
      have hspec := Classical.choose_spec (Classical.choose_spec (hexp I hI))
      obtain ⟨_, hIcard, _, _, hdisj, hun, _, _, _⟩ := hspec
      have hn : negFace I = Classical.choose (hexp I hI) := by simp [negFace, hI]
      have hp : posFace I = Classical.choose (Classical.choose_spec (hexp I hI)) := by
        simp [posFace, hI]
      rw [hn, hp, ← Finset.card_union_of_disjoint hdisj, hun, hIcard]
    by_cases h : (negFace I).card ≤ D / 2
    · exact Or.inl ⟨hI, h⟩
    · exact Or.inr ⟨hI, by omega⟩
  let Small : Finset (Finset (Fin M)) := F.powerset.filter fun J ↦ J.card ≤ D / 2
  have hSmall_card : Small.card = ∑ j ∈ Finset.range (D / 2 + 1), F.card.choose j := by
    have hbi : Small = (Finset.range (D / 2 + 1)).biUnion fun j ↦ F.powersetCard j := by
      ext J
      simp only [Small, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub, hle⟩; exact ⟨J.card, by omega, hsub, rfl⟩
      · rintro ⟨j, hj, hsub, rfl⟩; exact ⟨hsub, by omega⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.card_powersetCard j F
    · intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro J h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  -- `negFace` is injective on `Vmax` (each `I` is the unique `c`-maximizer on its `negFace`!).
  have hVmax_le : Vmax.card ≤ Small.card := by
    refine Finset.card_le_card_of_injOn negFace (fun I hI ↦ ?_) (fun I₁ h1 I₂ h2 heq ↦ ?_)
    · have hImem := (Finset.mem_filter.mp hI).1
      have hspec := Classical.choose_spec (Classical.choose_spec (hexp I hImem))
      obtain ⟨_, _, hsub_neg, _, _, _, _, _, _⟩ := hspec
      have hIF : I ⊆ F := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hImem).1).1
      have hn : negFace I = Classical.choose (hexp I hImem) := by simp [negFace, hImem]
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hn.symm ▸ hsub_neg.trans hIF),
        (Finset.mem_filter.mp hI).2⟩
    · by_contra hne
      have h1m := (Finset.mem_filter.mp h1).1
      have h2m := (Finset.mem_filter.mp h2).1
      have hspec1 := Classical.choose_spec (Classical.choose_spec (hexp I₁ h1m))
      have hspec2 := Classical.choose_spec (Classical.choose_spec (hexp I₂ h2m))
      obtain ⟨α₁, hcard1, hsub1n, _, hdisj1, hun1, _, hpos1, hdot1⟩ := hspec1
      obtain ⟨α₂, hcard2, hsub2n, _, hdisj2, hun2, _, hpos2, hdot2⟩ := hspec2
      have hv1_feas : ∀ j ∈ F, hDot (H j) (arrVertex H hGP I₁ hcard1) ≤ (H j).offset := by
        have h := (Finset.mem_filter.mp h1m).2; simp only [hcard1, ↓reduceDIte] at h; exact h
      have hv2_feas : ∀ j ∈ F, hDot (H j) (arrVertex H hGP I₂ hcard2) ≤ (H j).offset := by
        have h := (Finset.mem_filter.mp h2m).2; simp only [hcard2, ↓reduceDIte] at h; exact h
      have hI1F : I₁ ⊆ F := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1m).1).1
      have hI2F : I₂ ⊆ F := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2m).1).1
      have hn1 : negFace I₁ = Classical.choose (hexp I₁ h1m) := by simp [negFace, h1m]
      have hn2 : negFace I₂ = Classical.choose (hexp I₂ h2m) := by simp [negFace, h2m]
      have hle21 : ∑ r : Fin D, c r * arrVertex H hGP I₂ hcard2 r ≤
          ∑ r : Fin D, c r * arrVertex H hGP I₁ hcard1 r := by
        have hd := hdot1 (arrVertex H hGP I₂ hcard2)
        have hnonpos : ∑ j ∈ I₁, α₁ j * (hDot (H j) (arrVertex H hGP I₂ hcard2) - (H j).offset) ≤
            0 := by
          rw [← hun1, Finset.sum_union hdisj1]
          have hzero : ∑ j ∈ Classical.choose (hexp I₁ h1m),
              α₁ j * (hDot (H j) (arrVertex H hGP I₂ hcard2) - (H j).offset) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj2 : j ∈ I₂ := hsub2n (hn2 ▸ heq ▸ hn1.symm ▸ hj)
            rw [arrVertex_eq hGP hcard2 hj2, sub_self, mul_zero]
          have hpos_le : ∑ j ∈ Classical.choose (Classical.choose_spec (hexp I₁ h1m)),
              α₁ j * (hDot (H j) (arrVertex H hGP I₂ hcard2) - (H j).offset) ≤ 0 := by
            refine Finset.sum_nonpos fun j hj ↦ ?_
            have hj1 : j ∈ I₁ := hun1 ▸ Finset.mem_union_right _ hj
            exact mul_nonpos_of_nonneg_of_nonpos (hpos1 j hj).le
              (sub_nonpos.mpr (hv2_feas j (hI1F hj1)))
          linarith
        have hsub_sum : ∑ r : Fin D, c r * (arrVertex H hGP I₂ hcard2 r -
            arrVertex H hGP I₁ hcard1 r) =
            (∑ r : Fin D, c r * arrVertex H hGP I₂ hcard2 r) -
            (∑ r : Fin D, c r * arrVertex H hGP I₁ hcard1 r) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith
      have hle12 : ∑ r : Fin D, c r * arrVertex H hGP I₁ hcard1 r ≤
          ∑ r : Fin D, c r * arrVertex H hGP I₂ hcard2 r := by
        have hd := hdot2 (arrVertex H hGP I₁ hcard1)
        have hnonpos : ∑ j ∈ I₂, α₂ j * (hDot (H j) (arrVertex H hGP I₁ hcard1) - (H j).offset) ≤
            0 := by
          rw [← hun2, Finset.sum_union hdisj2]
          have hzero : ∑ j ∈ Classical.choose (hexp I₂ h2m),
              α₂ j * (hDot (H j) (arrVertex H hGP I₁ hcard1) - (H j).offset) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj1 : j ∈ I₁ := hsub1n (hn1 ▸ heq.symm ▸ hn2.symm ▸ hj)
            rw [arrVertex_eq hGP hcard1 hj1, sub_self, mul_zero]
          have hpos_le : ∑ j ∈ Classical.choose (Classical.choose_spec (hexp I₂ h2m)),
              α₂ j * (hDot (H j) (arrVertex H hGP I₁ hcard1) - (H j).offset) ≤ 0 := by
            refine Finset.sum_nonpos fun j hj ↦ ?_
            have hj2 : j ∈ I₂ := hun2 ▸ Finset.mem_union_right _ hj
            exact mul_nonpos_of_nonneg_of_nonpos (hpos2 j hj).le
              (sub_nonpos.mpr (hv1_feas j (hI2F hj2)))
          linarith
        have hsub_sum : ∑ r : Fin D, c r * (arrVertex H hGP I₁ hcard1 r -
            arrVertex H hGP I₂ hcard2 r) =
            (∑ r : Fin D, c r * arrVertex H hGP I₁ hcard1 r) -
            (∑ r : Fin D, c r * arrVertex H hGP I₂ hcard2 r) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith
      exact hc_dist I₁ I₂ hcard1 hcard2 hne (le_antisymm hle12 hle21)
  -- `posFace` is injective on `Vmin` (each `I` is the unique `c`-minimizer on its `posFace`!).
  have hVmin_le : Vmin.card ≤ Small.card := by
    refine Finset.card_le_card_of_injOn posFace (fun I hI ↦ ?_) (fun I₁ h1 I₂ h2 heq ↦ ?_)
    · have hImem := (Finset.mem_filter.mp hI).1
      have hspec := Classical.choose_spec (Classical.choose_spec (hexp I hImem))
      obtain ⟨_, _, _, hsub_pos, _, _, _, _, _⟩ := hspec
      have hIF : I ⊆ F := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hImem).1).1
      have hp : posFace I = Classical.choose (Classical.choose_spec (hexp I hImem)) := by
        simp [posFace, hImem]
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hp.symm ▸ hsub_pos.trans hIF),
        (Finset.mem_filter.mp hI).2⟩
    · by_contra hne
      have h1m := (Finset.mem_filter.mp h1).1
      have h2m := (Finset.mem_filter.mp h2).1
      have hspec1 := Classical.choose_spec (Classical.choose_spec (hexp I₁ h1m))
      have hspec2 := Classical.choose_spec (Classical.choose_spec (hexp I₂ h2m))
      obtain ⟨α₁, hcard1, _, hsub1p, hdisj1, hun1, hneg1, _, hdot1⟩ := hspec1
      obtain ⟨α₂, hcard2, _, hsub2p, hdisj2, hun2, hneg2, _, hdot2⟩ := hspec2
      have hv1_feas : ∀ j ∈ F, hDot (H j) (arrVertex H hGP I₁ hcard1) ≤ (H j).offset := by
        have h := (Finset.mem_filter.mp h1m).2; simp only [hcard1, ↓reduceDIte] at h; exact h
      have hv2_feas : ∀ j ∈ F, hDot (H j) (arrVertex H hGP I₂ hcard2) ≤ (H j).offset := by
        have h := (Finset.mem_filter.mp h2m).2; simp only [hcard2, ↓reduceDIte] at h; exact h
      have hI1F : I₁ ⊆ F := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1m).1).1
      have hI2F : I₂ ⊆ F := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2m).1).1
      have hp1 : posFace I₁ = Classical.choose (Classical.choose_spec (hexp I₁ h1m)) := by
        simp [posFace, h1m]
      have hp2 : posFace I₂ = Classical.choose (Classical.choose_spec (hexp I₂ h2m)) := by
        simp [posFace, h2m]
      have hle12 : ∑ r : Fin D, c r * arrVertex H hGP I₁ hcard1 r ≤
          ∑ r : Fin D, c r * arrVertex H hGP I₂ hcard2 r := by
        have hd := hdot1 (arrVertex H hGP I₂ hcard2)
        have hnonneg : 0 ≤ ∑ j ∈ I₁,
            α₁ j * (hDot (H j) (arrVertex H hGP I₂ hcard2) - (H j).offset) := by
          rw [← hun1, Finset.sum_union hdisj1]
          have hzero : ∑ j ∈ Classical.choose (Classical.choose_spec (hexp I₁ h1m)),
              α₁ j * (hDot (H j) (arrVertex H hGP I₂ hcard2) - (H j).offset) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj2 : j ∈ I₂ := hsub2p (hp2 ▸ heq ▸ hp1.symm ▸ hj)
            rw [arrVertex_eq hGP hcard2 hj2, sub_self, mul_zero]
          have hneg_ge : 0 ≤ ∑ j ∈ Classical.choose (hexp I₁ h1m),
              α₁ j * (hDot (H j) (arrVertex H hGP I₂ hcard2) - (H j).offset) := by
            refine Finset.sum_nonneg fun j hj ↦ ?_
            have hj1 : j ∈ I₁ := hun1 ▸ Finset.mem_union_left _ hj
            exact mul_nonneg_of_nonpos_of_nonpos (hneg1 j hj).le
              (sub_nonpos.mpr (hv2_feas j (hI1F hj1)))
          linarith
        have hsub_sum : ∑ r : Fin D, c r * (arrVertex H hGP I₂ hcard2 r -
            arrVertex H hGP I₁ hcard1 r) =
            (∑ r : Fin D, c r * arrVertex H hGP I₂ hcard2 r) -
            (∑ r : Fin D, c r * arrVertex H hGP I₁ hcard1 r) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith
      have hle21 : ∑ r : Fin D, c r * arrVertex H hGP I₂ hcard2 r ≤
          ∑ r : Fin D, c r * arrVertex H hGP I₁ hcard1 r := by
        have hd := hdot2 (arrVertex H hGP I₁ hcard1)
        have hnonneg : 0 ≤ ∑ j ∈ I₂,
            α₂ j * (hDot (H j) (arrVertex H hGP I₁ hcard1) - (H j).offset) := by
          rw [← hun2, Finset.sum_union hdisj2]
          have hzero : ∑ j ∈ Classical.choose (Classical.choose_spec (hexp I₂ h2m)),
              α₂ j * (hDot (H j) (arrVertex H hGP I₁ hcard1) - (H j).offset) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj1 : j ∈ I₁ := hsub1p (hp1 ▸ heq.symm ▸ hp2.symm ▸ hj)
            rw [arrVertex_eq hGP hcard1 hj1, sub_self, mul_zero]
          have hneg_ge : 0 ≤ ∑ j ∈ Classical.choose (hexp I₂ h2m),
              α₂ j * (hDot (H j) (arrVertex H hGP I₁ hcard1) - (H j).offset) := by
            refine Finset.sum_nonneg fun j hj ↦ ?_
            have hj2 : j ∈ I₂ := hun2 ▸ Finset.mem_union_left _ hj
            exact mul_nonneg_of_nonpos_of_nonpos (hneg2 j hj).le
              (sub_nonpos.mpr (hv1_feas j (hI2F hj2)))
          linarith
        have hsub_sum : ∑ r : Fin D, c r * (arrVertex H hGP I₁ hcard1 r -
            arrVertex H hGP I₂ hcard2 r) =
            (∑ r : Fin D, c r * arrVertex H hGP I₁ hcard1 r) -
            (∑ r : Fin D, c r * arrVertex H hGP I₂ hcard2 r) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith
      exact hc_dist I₁ I₂ hcard1 hcard2 hne (le_antisymm hle12 hle21)
  calc (polyVertices H hGP F).card
      ≤ (Vmax ∪ Vmin).card := Finset.card_le_card hcover
    _ ≤ Vmax.card + Vmin.card := Finset.card_union_le _ _
    _ ≤ Small.card + Small.card := add_le_add hVmax_le hVmin_le
    _ = 2 * ∑ j ∈ Finset.range (D / 2 + 1), F.card.choose j := by rw [hSmall_card]; ring

/-- Bernoulli total weight over `W.powerset` equals `1`. -/
private lemma bernoulli_powerset_sum {α : Type*} (W : Finset α) (p : ℝ) :
    ∑ A ∈ W.powerset, p ^ A.card * (1 - p) ^ (W.card - A.card) = 1 := by
  classical
  induction W using Finset.induction with
  | empty => simp
  | @insert a W ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun A hA B hB heq ↦ by
        have hA' : a ∉ A := fun h ↦ ha (Finset.mem_powerset.mp hA h)
        have hB' : a ∉ B := fun h ↦ ha (Finset.mem_powerset.mp hB h)
        ext x; by_cases hx : x = a
        · subst hx; exact ⟨fun h ↦ (hA' h).elim, fun h ↦ (hB' h).elim⟩
        · have := Finset.ext_iff.mp heq x; simpa [hx] using this)]
      have h1 : ∑ A ∈ W.powerset,
          p ^ A.card * (1 - p) ^ ((insert a W).card - A.card) = (1 - p) * 1 := by
        calc ∑ A ∈ W.powerset, p ^ A.card * (1 - p) ^ ((insert a W).card - A.card)
            = ∑ A ∈ W.powerset, (1 - p) * (p ^ A.card * (1 - p) ^ (W.card - A.card)) := by
              refine Finset.sum_congr rfl fun A hA ↦ ?_
              have hle : A.card ≤ W.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
              rw [Finset.card_insert_of_notMem ha,
                show W.card + 1 - A.card = (W.card - A.card) + 1 by omega, pow_succ]
              ring
          _ = (1 - p) * ∑ A ∈ W.powerset, p ^ A.card * (1 - p) ^ (W.card - A.card) :=
              (Finset.mul_sum ..).symm
          _ = (1 - p) * 1 := by rw [ih]
      have h2 : ∑ A ∈ W.powerset,
          p ^ (insert a A).card * (1 - p) ^ ((insert a W).card - (insert a A).card) = p * 1 := by
        calc ∑ A ∈ W.powerset,
              p ^ (insert a A).card * (1 - p) ^ ((insert a W).card - (insert a A).card)
            = ∑ A ∈ W.powerset, p * (p ^ A.card * (1 - p) ^ (W.card - A.card)) := by
              refine Finset.sum_congr rfl fun A hA ↦ ?_
              have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.mp hA h)
              rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haA,
                show W.card + 1 - (A.card + 1) = W.card - A.card by omega, pow_succ]
              ring
          _ = p * ∑ A ∈ W.powerset, p ^ A.card * (1 - p) ^ (W.card - A.card) :=
              (Finset.mul_sum ..).symm
          _ = p * 1 := by rw [ih]
      linarith
    · rw [Finset.disjoint_left]
      intro X h1 h2
      obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp h2
      exact ha (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a Y))

/-- Bernoulli weight of `{F ⊆ U | A ⊆ F ∧ Disjoint F B}` when `A ⊆ U`, `B ⊆ U`, `Disjoint A B`. -/
private lemma bernoulli_event_sum {α : Type*} [DecidableEq α] (U A B : Finset α)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hAB : Disjoint A B) (p : ℝ) :
    ∑ F ∈ U.powerset.filter (fun F ↦ A ⊆ F ∧ Disjoint F B),
        p ^ F.card * (1 - p) ^ (U.card - F.card) =
      p ^ A.card * (1 - p) ^ B.card := by
  let W := U \ (A ∪ B)
  have hW_card : W.card + A.card + B.card = U.card := by
    have hsub : A ∪ B ⊆ U := Finset.union_subset hAU hBU
    have h1 : W.card + (A ∪ B).card = U.card := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint hAB] at h1
    omega
  have hbij : ∑ F ∈ U.powerset.filter (fun F ↦ A ⊆ F ∧ Disjoint F B),
        p ^ F.card * (1 - p) ^ (U.card - F.card) =
      ∑ X ∈ W.powerset, (p ^ A.card * (1 - p) ^ B.card) *
        (p ^ X.card * (1 - p) ^ (W.card - X.card)) := by
    refine Finset.sum_bij (fun F _ ↦ F \ A) ?_ ?_ ?_ ?_
    · intro F hF
      obtain ⟨hFU, _, hFB⟩ := Finset.mem_filter.mp hF
      rw [Finset.mem_powerset] at hFU ⊢
      intro x hx
      obtain ⟨hxF, hxA⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨hFU hxF, ?_⟩
      rw [Finset.mem_union]; push Not
      exact ⟨hxA, Finset.disjoint_left.mp hFB hxF⟩
    · intro F₁ h1 F₂ h2 heq
      have hA1 := (Finset.mem_filter.mp h1).2.1
      have hA2 := (Finset.mem_filter.mp h2).2.1
      rw [← Finset.sdiff_union_of_subset hA1, ← Finset.sdiff_union_of_subset hA2, heq]
    · intro X hX
      have hXW : X ⊆ W := Finset.mem_powerset.mp hX
      have hXA : Disjoint X A := Finset.disjoint_left.mpr fun x hx hA ↦
        (Finset.mem_sdiff.mp (hXW hx)).2 (Finset.mem_union_left _ hA)
      have hXB : Disjoint X B := Finset.disjoint_left.mpr fun x hx hB ↦
        (Finset.mem_sdiff.mp (hXW hx)).2 (Finset.mem_union_right _ hB)
      refine ⟨X ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset (hXW.trans Finset.sdiff_subset) hAU),
        Finset.subset_union_right, Finset.disjoint_union_left.mpr ⟨hXB, hAB⟩⟩, ?_⟩
      exact Finset.union_sdiff_cancel_right hXA
    · intro F hF
      have hA := (Finset.mem_filter.mp hF).2.1
      have hFU := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
      have hFB := (Finset.mem_filter.mp hF).2.2
      have hFc : F.card = (F \ A).card + A.card := (Finset.card_sdiff_add_card_eq_card hA).symm
      have hXle : (F \ A).card ≤ W.card := by
        refine Finset.card_le_card fun x hx ↦ ?_
        obtain ⟨hxF, hxA⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨hFU hxF, by
          rw [Finset.mem_union]; push Not; exact ⟨hxA, Finset.disjoint_left.mp hFB hxF⟩⟩
      have hexp : U.card - F.card = B.card + (W.card - (F \ A).card) := by omega
      rw [hexp, hFc, pow_add, pow_add]
      ring
  rw [hbij, ← Finset.mul_sum, bernoulli_powerset_sum, mul_one]

/-- The set of `≤ k'`-level vertices of `U`: `I ⊆ U` (`|I| = D`) violating at most `k'` halfspaces
of `U`. -/
@[expose] noncomputable def shallowVertices {D M : ℕ} (H : Fin M → Halfspace D)
    (hGP : GeneralPositionHalfspaces H) (U : Finset (Fin M)) (k' : ℕ) :
    Finset (Finset (Fin M)) := by
  classical
  exact (U.powersetCard D).filter fun I ↦
    if hI : I.card = D then
      (U.filter fun j ↦ (H j).offset < hDot (H j) (arrVertex H hGP I hI)).card ≤ k'
    else False

/-- **Clarkson–Shor Shallow-Vertex Bound**: for any `U ⊆ Fin M` and any `k' : ℕ`,
`|shallowVertices H hGP U k'| ≤ 6 * ∑_{j = 0}^{⌊D/2⌋} |U|.choose j * (k' + 1)^{D - j}`. -/
lemma card_shallowVertices_le {D M : ℕ} (H : Fin M → Halfspace D)
    (hGP : GeneralPositionHalfspaces H) (U : Finset (Fin M)) (k' : ℕ) :
    ((shallowVertices H hGP U k').card : ℝ) ≤
      6 * ∑ j ∈ Finset.range (D / 2 + 1), (U.card.choose j : ℝ) * ((k' : ℝ) + 1) ^ (D - j) := by
  classical
  let p : ℝ := 1 / ((k' : ℝ) + 1)
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_le1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one (by positivity)]; linarith
  -- Lower bound `(1 - p)^{k'} ≥ 1 / 3` via `(1 + 1/k')^{k'} ≤ exp 1 < 3`.
  have h1mp_ge : (1 / 3 : ℝ) ≤ (1 - p) ^ k' := by
    rcases eq_or_ne k' 0 with rfl | hk0
    · norm_num
    · have hk_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have h1mp_eq : 1 - p = (k' : ℝ) / ((k' : ℝ) + 1) := by
        dsimp only [p]; field_simp [show (k' : ℝ) + 1 ≠ 0 by positivity]; ring
      have hinv : ((k' : ℝ) + 1) / (k' : ℝ) = 1 + 1 / (k' : ℝ) := by
        field_simp [hk_pos.ne']
      have hexp_le : (1 + 1 / (k' : ℝ)) ^ k' ≤ Real.exp 1 := by
        calc (1 + 1 / (k' : ℝ)) ^ k'
            ≤ (Real.exp (1 / (k' : ℝ))) ^ k' := by
              refine pow_le_pow_left₀ (by positivity) ?_ k'
              linarith [Real.add_one_le_exp (1 / (k' : ℝ))]
          _ = Real.exp ((k' : ℝ) * (1 / (k' : ℝ))) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp 1 := by congr 1; field_simp [hk_pos.ne']
      have hlt3 : (1 + 1 / (k' : ℝ)) ^ k' ≤ 3 := hexp_le.trans (by linarith [Real.exp_one_lt_d9])
      rw [h1mp_eq, div_pow]
      rw [div_le_div_iff₀ (by norm_num) (pow_pos (by positivity) k')]
      have hmul : (1 + 1 / (k' : ℝ)) ^ k' * (k' : ℝ) ^ k' = ((k' : ℝ) + 1) ^ k' := by
        rw [← hinv, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hk_pos.ne')]
      nlinarith [pow_pos hk_pos k']
  -- Lower bound the Bernoulli expectation of `(polyVertices F).card`.
  let E : ℝ := ∑ F ∈ U.powerset,
    p ^ F.card * (1 - p) ^ (U.card - F.card) * ((polyVertices H hGP F).card : ℝ)
  have hE_ge : (1 / 3 : ℝ) * p ^ D * ((shallowVertices H hGP U k').card : ℝ) ≤ E := by
    have hswap : E = ∑ I ∈ U.powersetCard D,
        ∑ F ∈ U.powerset.filter (fun F ↦ I ∈ polyVertices H hGP F),
          p ^ F.card * (1 - p) ^ (U.card - F.card) := by
      dsimp only [E]
      have hcard_eq : ∀ F ∈ U.powerset,
          p ^ F.card * (1 - p) ^ (U.card - F.card) * ((polyVertices H hGP F).card : ℝ) =
            ∑ I ∈ U.powersetCard D,
              if I ∈ polyVertices H hGP F then p ^ F.card * (1 - p) ^ (U.card - F.card) else 0 := by
        intro F hF
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hfeq : (U.powersetCard D).filter (fun I ↦ I ∈ polyVertices H hGP F) =
            polyVertices H hGP F := by
          ext I
          simp only [Finset.mem_filter, Finset.mem_powersetCard, polyVertices]
          constructor
          · rintro ⟨_, ⟨hsub, hcard⟩, hfeas⟩
            exact ⟨⟨hsub, hcard⟩, hfeas⟩
          · rintro ⟨⟨hsub, hcard⟩, hfeas⟩
            exact ⟨⟨hsub.trans (Finset.mem_powerset.mp hF), hcard⟩, ⟨hsub, hcard⟩, hfeas⟩
        rw [hfeq]
      calc ∑ F ∈ U.powerset,
              p ^ F.card * (1 - p) ^ (U.card - F.card) * ((polyVertices H hGP F).card : ℝ)
          = ∑ F ∈ U.powerset, ∑ I ∈ U.powersetCard D,
              if I ∈ polyVertices H hGP F then p ^ F.card * (1 - p) ^ (U.card - F.card) else 0 :=
            Finset.sum_congr rfl hcard_eq
        _ = ∑ I ∈ U.powersetCard D, ∑ F ∈ U.powerset,
              if I ∈ polyVertices H hGP F then p ^ F.card * (1 - p) ^ (U.card - F.card) else 0 :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun I _ ↦ (Finset.sum_filter _ _).symm
    rw [hswap]
    have hterm : ∀ I ∈ shallowVertices H hGP U k',
        (1 / 3 : ℝ) * p ^ D ≤
          ∑ F ∈ U.powerset.filter (fun F ↦ I ∈ polyVertices H hGP F),
            p ^ F.card * (1 - p) ^ (U.card - F.card) := by
      intro I hI
      have hIU : I ⊆ U := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).1
      have hIcard : I.card = D := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
      have hlev : (U.filter fun j ↦ (H j).offset < hDot (H j) (arrVertex H hGP I hIcard)).card ≤
          k' := by
        have h := (Finset.mem_filter.mp hI).2; simp only [hIcard, ↓reduceDIte] at h; exact h
      let C := U.filter fun j ↦ (H j).offset < hDot (H j) (arrVertex H hGP I hIcard)
      have hdisj : Disjoint I C := by
        rw [Finset.disjoint_left]
        intro j hjI hjC
        have hlt := (Finset.mem_filter.mp hjC).2
        linarith [arrVertex_eq hGP hIcard hjI]
      have hfilt_eq : U.powerset.filter (fun F ↦ I ∈ polyVertices H hGP F) =
          U.powerset.filter (fun F ↦ I ⊆ F ∧ Disjoint F C) := by
        ext F
        simp only [Finset.mem_filter, Finset.mem_powerset, polyVertices, Finset.mem_powersetCard,
          hIcard, ↓reduceDIte, Finset.disjoint_left, C]
        constructor
        · rintro ⟨hFU, ⟨hIF, _⟩, hfeas⟩
          exact ⟨hFU, hIF, fun j hjF ⟨_, hgt⟩ ↦ not_le.mpr hgt (hfeas j hjF)⟩
        · rintro ⟨hFU, hIF, hdisjF⟩
          refine ⟨hFU, ⟨hIF, trivial⟩, fun j hjF ↦ ?_⟩
          by_contra hnot
          exact hdisjF hjF ⟨hFU hjF, not_le.mp hnot⟩
      rw [hfilt_eq, bernoulli_event_sum U I C hIU (Finset.filter_subset _ _) hdisj p, hIcard]
      have hpow : (1 - p) ^ k' ≤ (1 - p) ^ C.card :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hlev
      nlinarith [pow_pos hp_pos D]
    have hsub_sv : shallowVertices H hGP U k' ⊆ U.powersetCard D := Finset.filter_subset _ _
    calc (1 / 3 : ℝ) * p ^ D * ((shallowVertices H hGP U k').card : ℝ)
        = ∑ _I ∈ shallowVertices H hGP U k', (1 / 3 : ℝ) * p ^ D := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ I ∈ shallowVertices H hGP U k',
            ∑ F ∈ U.powerset.filter (fun F ↦ I ∈ polyVertices H hGP F),
              p ^ F.card * (1 - p) ^ (U.card - F.card) := Finset.sum_le_sum hterm
      _ ≤ ∑ I ∈ U.powersetCard D,
            ∑ F ∈ U.powerset.filter (fun F ↦ I ∈ polyVertices H hGP F),
              p ^ F.card * (1 - p) ^ (U.card - F.card) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_sv fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hp_pos.le _)
              (pow_nonneg (by linarith) _)
  -- Upper bound `E` via the Upper Bound Theorem and exact factorial moments `E[|F|.choose j]`.
  have hE_le : E ≤ 2 * ∑ j ∈ Finset.range (D / 2 + 1), (U.card.choose j : ℝ) * p ^ j := by
    have hstep1 : E ≤ ∑ F ∈ U.powerset, p ^ F.card * (1 - p) ^ (U.card - F.card) *
        (2 * ∑ j ∈ Finset.range (D / 2 + 1), (F.card.choose j : ℝ)) := by
      refine Finset.sum_le_sum fun F _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hp_pos.le _)
        (pow_nonneg (by linarith) _))
      exact_mod_cast card_polyVertices_le H hGP F
    have hmom : ∀ j : ℕ,
        ∑ F ∈ U.powerset, p ^ F.card * (1 - p) ^ (U.card - F.card) * (F.card.choose j : ℝ) =
          (U.card.choose j : ℝ) * p ^ j := by
      intro j
      have hcard : ∀ F ∈ U.powerset,
          p ^ F.card * (1 - p) ^ (U.card - F.card) * (F.card.choose j : ℝ) =
            ∑ J ∈ U.powersetCard j,
              if J ⊆ F then p ^ F.card * (1 - p) ^ (U.card - F.card) else 0 := by
        intro F hF
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hfeq : (U.powersetCard j).filter (fun J ↦ J ⊆ F) = F.powersetCard j := by
          ext J
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨_, hc⟩, hsub⟩ ↦ ⟨hsub, hc⟩,
            fun ⟨hsub, hc⟩ ↦ ⟨⟨hsub.trans (Finset.mem_powerset.mp hF), hc⟩, hsub⟩⟩
        rw [hfeq, Finset.card_powersetCard]
      calc ∑ F ∈ U.powerset, p ^ F.card * (1 - p) ^ (U.card - F.card) * (F.card.choose j : ℝ)
          = ∑ F ∈ U.powerset, ∑ J ∈ U.powersetCard j,
              if J ⊆ F then p ^ F.card * (1 - p) ^ (U.card - F.card) else 0 :=
            Finset.sum_congr rfl hcard
        _ = ∑ J ∈ U.powersetCard j, ∑ F ∈ U.powerset,
              if J ⊆ F then p ^ F.card * (1 - p) ^ (U.card - F.card) else 0 := Finset.sum_comm
        _ = ∑ J ∈ U.powersetCard j, p ^ j := by
            refine Finset.sum_congr rfl fun J hJ ↦ ?_
            rw [← Finset.sum_filter]
            have hfilt : U.powerset.filter (fun F ↦ J ⊆ F) =
                U.powerset.filter (fun F ↦ J ⊆ F ∧ Disjoint F ∅) := by simp
            rw [hfilt, bernoulli_event_sum U J ∅ (Finset.mem_powersetCard.mp hJ).1
              (Finset.empty_subset _) (Finset.disjoint_empty_right J) p,
              (Finset.mem_powersetCard.mp hJ).2, Finset.card_empty, pow_zero, mul_one]
        _ = (U.card.choose j : ℝ) * p ^ j := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    calc E ≤ ∑ F ∈ U.powerset, p ^ F.card * (1 - p) ^ (U.card - F.card) *
              (2 * ∑ j ∈ Finset.range (D / 2 + 1), (F.card.choose j : ℝ)) := hstep1
      _ = 2 * ∑ j ∈ Finset.range (D / 2 + 1),
            ∑ F ∈ U.powerset, p ^ F.card * (1 - p) ^ (U.card - F.card) * (F.card.choose j : ℝ) := by
          rw [Finset.mul_sum]
          calc ∑ F ∈ U.powerset, p ^ F.card * (1 - p) ^ (U.card - F.card) *
                  (2 * ∑ j ∈ Finset.range (D / 2 + 1), (F.card.choose j : ℝ))
              = ∑ F ∈ U.powerset, ∑ j ∈ Finset.range (D / 2 + 1),
                  2 * (p ^ F.card * (1 - p) ^ (U.card - F.card) * (F.card.choose j : ℝ)) := by
                refine Finset.sum_congr rfl fun F _ ↦ ?_
                rw [← mul_assoc, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
            _ = ∑ j ∈ Finset.range (D / 2 + 1), ∑ F ∈ U.powerset,
                  2 * (p ^ F.card * (1 - p) ^ (U.card - F.card) * (F.card.choose j : ℝ)) :=
                Finset.sum_comm
            _ = ∑ j ∈ Finset.range (D / 2 + 1),
                  2 * ∑ F ∈ U.powerset,
                    p ^ F.card * (1 - p) ^ (U.card - F.card) * (F.card.choose j : ℝ) :=
                Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum ..).symm
      _ = 2 * ∑ j ∈ Finset.range (D / 2 + 1), (U.card.choose j : ℝ) * p ^ j := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ hmom j
  -- Divide `hE_ge.trans hE_le` by `(1 / 3) * p ^ D`.
  have hcomb := hE_ge.trans hE_le
  have hscale : ((k' : ℝ) + 1) ^ D * ((1 / 3 : ℝ) * p ^ D) = 1 / 3 := by
    rw [show p = ((k' : ℝ) + 1)⁻¹ from one_div _, inv_pow, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero D (by positivity)), mul_one]
  have hmul_rhs : ((k' : ℝ) + 1) ^ D *
      (2 * ∑ j ∈ Finset.range (D / 2 + 1), (U.card.choose j : ℝ) * p ^ j) =
      2 * ∑ j ∈ Finset.range (D / 2 + 1), (U.card.choose j : ℝ) * ((k' : ℝ) + 1) ^ (D - j) := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjD : j ≤ D := by have := Finset.mem_range.mp hj; omega
    rw [show p = ((k' : ℝ) + 1)⁻¹ from one_div _, inv_pow]
    have hpow : ((k' : ℝ) + 1) ^ D * (((k' : ℝ) + 1) ^ j)⁻¹ = ((k' : ℝ) + 1) ^ (D - j) := by
      calc ((k' : ℝ) + 1) ^ D * (((k' : ℝ) + 1) ^ j)⁻¹
          = ((k' : ℝ) + 1) ^ ((D - j) + j) * (((k' : ℝ) + 1) ^ j)⁻¹ := by
            rw [Nat.sub_add_cancel hjD]
        _ = ((k' : ℝ) + 1) ^ (D - j) * (((k' : ℝ) + 1) ^ j * (((k' : ℝ) + 1) ^ j)⁻¹) := by
            rw [pow_add, mul_assoc]
        _ = ((k' : ℝ) + 1) ^ (D - j) := by
            rw [mul_inv_cancel₀ (pow_ne_zero j (by positivity)), mul_one]
    calc ((k' : ℝ) + 1) ^ D * ((U.card.choose j : ℝ) * (((k' : ℝ) + 1) ^ j)⁻¹)
        = (U.card.choose j : ℝ) * (((k' : ℝ) + 1) ^ D * (((k' : ℝ) + 1) ^ j)⁻¹) := by ring
      _ = (U.card.choose j : ℝ) * ((k' : ℝ) + 1) ^ (D - j) := by rw [hpow]
  have hscaled := mul_le_mul_of_nonneg_left hcomb (pow_nonneg (by positivity : (0 : ℝ) ≤ k' + 1) D)
  rw [← mul_assoc, hscale, hmul_rhs] at hscaled
  linarith


end Papers.arxiv_2504_05861
