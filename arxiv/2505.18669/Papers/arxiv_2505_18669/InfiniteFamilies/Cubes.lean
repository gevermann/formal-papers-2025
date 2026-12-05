module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoffer Tarmet, "The Optimal Ratio of a
   Generalized Chaos Game in Regular Polytopes", arXiv:2505.18669,
   https://arxiv.org/abs/2505.18669. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Hyperrectangle
public import Papers.arxiv_2505_18669.OptimalRatio

import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2505_18669.InfiniteFamilies.Helpers
import TauCeti.Analysis.Convex.Exposed

/-!
# Regular $n$-Cubes ($n \ge 1$) and Tables 2–4 Optimal GCG Ratios

Formalization of the symmetric unit $n$-cube `Convex.symmUnitCube n = [-1, 1]^n` in
`EuclideanSpace ℝ (Fin n)`: identification with `Convex.euclideanBox`, extreme-point
characterization, regularity (`Convex.IsRegularPolytope`), edge classification, edge length
$\ell = 2$, parallel diameter $\delta_\parallel = 2$, unique optimal ratio
$r_{\mathrm{opt}} = 1/2$ for all $n \ge 1$ via hyperplane separation, and Tables 2–4
specializations (3-cube, 4-cube / 8-cell, 5-cube).

## Main declarations

- `symmUnitCube_eq_euclideanBox`, `extremePoints_symmUnitCube`, `isRegularPolytope_symmUnitCube`,
  `isEdge_symmUnitCube_iff`, `edgeLength_symmUnitCube`, `deltaParallel_symmUnitCube`,
  `isOptimalRatio_symmUnitCube`.
- **Tables 2–4 specializations**: `isOptimalRatio_cube`, `isOptimalRatio_eightCell`,
  `isOptimalRatio_fiveCube`.

## Source correspondence

Corresponds to `main.tex`, Section 5, Tables 2–4 (lines 482, 500,
517).
-/

public section

open Set TopologicalSpace Metric
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2505_18669

section RegularCube

/-- The symmetric unit `n`-cube `Convex.symmUnitCube n` coincides with the axis-aligned
hyperrectangle `Convex.euclideanBox (fun _ ↦ -1) (fun _ ↦ 1)`. -/
theorem symmUnitCube_eq_euclideanBox (n : ℕ) :
    Convex.symmUnitCube n = Convex.euclideanBox (fun _ ↦ -1) (fun _ ↦ 1) := by
  ext x
  simp only [Convex.mem_symmUnitCube_iff, Convex.mem_euclideanBox_iff, abs_le]

/-- The extreme points of `Convex.symmUnitCube n` are the `2 ^ n` sign vectors with coordinates
in `{-1, 1}`. -/
theorem extremePoints_symmUnitCube (n : ℕ) :
    (Convex.symmUnitCube n).extremePoints ℝ = {x | ∀ i, x i = -1 ∨ x i = 1} := by
  rw [symmUnitCube_eq_euclideanBox,
    Convex.extremePoints_euclideanBox (fun _ ↦ by norm_num : ∀ _ : Fin n, (-1 : ℝ) ≤ 1)]

private lemma subset_of_euclideanBoxFace_subset {n : ℕ} {A₀ A₁ B₀ B₁ : Finset (Fin n)}
    (hA : Disjoint A₀ A₁)
    (hAB : Convex.euclideanBoxFace (fun _ ↦ -1) (fun _ ↦ 1) A₀ A₁ ⊆
      Convex.euclideanBoxFace (fun _ ↦ -1) (fun _ ↦ 1) B₀ B₁) :
    B₀ ⊆ A₀ ∧ B₁ ⊆ A₁ := by
  classical
  let p : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i ↦ if i ∈ A₀ then (-1 : ℝ) else if i ∈ A₁ then 1 else 0)
  have hpA : p ∈ Convex.euclideanBoxFace (fun _ ↦ -1) (fun _ ↦ 1) A₀ A₁ := by
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · dsimp only [p]; split_ifs <;> norm_num
    · change (if i ∈ A₀ then (-1 : ℝ) else if i ∈ A₁ then 1 else 0) = -1; simp [hi]
    · change (if i ∈ A₀ then (-1 : ℝ) else if i ∈ A₁ then 1 else 0) = 1
      simp [Finset.disjoint_right.mp hA hi, hi]
  have hpB := hAB hpA
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hpi := hpB.2.1 i hi
    change (if i ∈ A₀ then (-1 : ℝ) else if i ∈ A₁ then 1 else 0) = -1 at hpi
    by_contra hnot; by_cases hi₁ : i ∈ A₁ <;> simp [hnot, hi₁] at hpi
    norm_num at hpi
  · have hpi := hpB.2.2 i hi
    change (if i ∈ A₀ then (-1 : ℝ) else if i ∈ A₁ then 1 else 0) = 1 at hpi
    by_contra hnot; by_cases hi₀ : i ∈ A₀ <;> simp [hi₀, hnot] at hpi
    norm_num at hpi

private noncomputable def cubePermLinIso {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

private lemma cubePermLinIso_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((cubePermLinIso σ).symm y).ofLp i = y.ofLp (σ i) := by
  rw [cubePermLinIso, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

private lemma cubePermLinIso_image_boxFace {n : ℕ} (σ : Equiv.Perm (Fin n)) (K : Finset (Fin n)) :
    (cubePermLinIso σ).toAffineIsometryEquiv ''
        Convex.euclideanBoxFace (fun _ ↦ -1) (fun _ ↦ 1) ∅ K =
      Convex.euclideanBoxFace (fun _ ↦ -1) (fun _ ↦ 1) ∅ (K.image σ) := by
  ext y
  have himg : y ∈ (cubePermLinIso σ).toAffineIsometryEquiv ''
        Convex.euclideanBoxFace (fun _ ↦ -1) (fun _ ↦ 1) ∅ K ↔
      (cubePermLinIso σ).symm y ∈ Convex.euclideanBoxFace (fun _ ↦ -1) (fun _ ↦ 1) ∅ K := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      change (cubePermLinIso σ).symm ((cubePermLinIso σ) x) ∈ _
      rwa [LinearIsometryEquiv.symm_apply_apply]
    · intro hy
      exact ⟨(cubePermLinIso σ).symm y, hy, (cubePermLinIso σ).apply_symm_apply y⟩
  rw [himg]
  simp only [Convex.mem_euclideanBoxFace_iff, Convex.mem_euclideanBox_iff, Finset.notMem_empty,
    IsEmpty.forall_iff, implies_true, true_and, cubePermLinIso_symm_apply, Finset.mem_image]
  constructor
  · rintro ⟨hbound, hfix⟩
    refine ⟨fun j ↦ ?_, fun j ⟨i, hiK, hij⟩ ↦ hij ▸ hfix i hiK⟩
    simpa [Equiv.apply_symm_apply] using hbound (σ.symm j)
  · rintro ⟨hbound, hfix⟩
    exact ⟨fun i ↦ hbound (σ i), fun i hiK ↦ hfix (σ i) ⟨i, hiK, rfl⟩⟩

private noncomputable def cubeSignLinIso {n : ℕ} (I : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i ↦ (if i ∈ I then (-1 : ℝ) else 1) * x i)
  invFun x := WithLp.toLp 2 (fun i ↦ (if i ∈ I then (-1 : ℝ) else 1) * x i)
  left_inv x := by ext i; dsimp; split_ifs <;> ring
  right_inv x := by ext i; dsimp; split_ifs <;> ring
  map_add' x y := by ext i; dsimp; ring
  map_smul' c x := by ext i; dsimp; ring
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((if i ∈ I then (-1 : ℝ) else 1) * x.ofLp i) ^ 2 = x.ofLp i ^ 2
    split_ifs <;> ring

private lemma cubeSignLinIso_image_boxFace {n : ℕ} (I K : Finset (Fin n)) :
    (cubeSignLinIso I).toAffineIsometryEquiv ''
        Convex.euclideanBoxFace (fun _ ↦ -1) (fun _ ↦ 1) ∅ K =
      Convex.euclideanBoxFace (fun _ ↦ -1) (fun _ ↦ 1) (K ∩ I) (K \ I) := by
  classical
  ext y
  have himg : y ∈ (cubeSignLinIso I).toAffineIsometryEquiv ''
        Convex.euclideanBoxFace (fun _ ↦ -1) (fun _ ↦ 1) ∅ K ↔
      cubeSignLinIso I y ∈ Convex.euclideanBoxFace (fun _ ↦ -1) (fun _ ↦ 1) ∅ K := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hinv : cubeSignLinIso I (cubeSignLinIso I x) = x := (cubeSignLinIso I).left_inv x
      change cubeSignLinIso I (cubeSignLinIso I x) ∈ _
      rwa [hinv]
    · intro hy
      exact ⟨cubeSignLinIso I y, hy, (cubeSignLinIso I).right_inv y⟩
  rw [himg]
  simp only [Convex.mem_euclideanBoxFace_iff, Convex.mem_euclideanBox_iff, Finset.notMem_empty,
    IsEmpty.forall_iff, implies_true, true_and, Finset.mem_inter, Finset.mem_sdiff]
  have hval (i : Fin n) :
      (cubeSignLinIso I y).ofLp i = (if i ∈ I then (-1 : ℝ) else 1) * y.ofLp i := rfl
  simp_rw [hval]
  constructor
  · rintro ⟨hbound, hfix⟩
    refine ⟨fun i ↦ ?_, fun i ⟨hiK, hiI⟩ ↦ ?_, fun i ⟨hiK, hiI⟩ ↦ ?_⟩
    · have hi := hbound i
      by_cases h : i ∈ I
      · simp only [h, ite_true, neg_one_mul] at hi; exact ⟨by linarith, by linarith⟩
      · simp only [h, ite_false, one_mul] at hi; exact hi
    · have hi := hfix i hiK
      simp only [hiI, ite_true, neg_one_mul] at hi; linarith
    · have hi := hfix i hiK
      simpa only [hiI, ite_false, one_mul] using hi
  · rintro ⟨hbound, hI₀, hI₁⟩
    refine ⟨fun i ↦ ?_, fun i hiK ↦ ?_⟩
    · have hi := hbound i
      by_cases h : i ∈ I
      · simp only [h, ite_true, neg_one_mul]; exact ⟨by linarith, by linarith⟩
      · simp only [h, ite_false, one_mul]; exact hi
    · by_cases h : i ∈ I
      · simp only [h, ite_true, neg_one_mul, hI₀ i ⟨hiK, h⟩, neg_neg]
      · simp only [h, ite_false, one_mul, hI₁ i ⟨hiK, h⟩]

/-- For every `n : ℕ`, the symmetric unit `n`-cube `Convex.symmUnitCube n` is a regular polytope.
-/
theorem isRegularPolytope_symmUnitCube (n : ℕ) :
    Convex.IsRegularPolytope (Convex.symmUnitCube n) := by
  classical
  let K₀ : Fin (n + 1) → Finset (Fin n) :=
    fun k ↦ Finset.univ.filter fun i : Fin n ↦ k.val ≤ i.val
  let F₀ : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ Convex.euclideanBoxFace (fun _ ↦ -1) (fun _ ↦ 1) ∅ (K₀ k)
  refine isRegularPolytope_of_gradedFlag_transitive (Convex.isPolytope_symmUnitCube n)
    (Convex.isFullDimensional_symmUnitCube n) finrank_euclideanSpace_fin (F₀ := F₀) fun F hF ↦ ?_
  have hI_ex : ∀ k : Fin (n + 1), ∃ I₀ I₁ : Finset (Fin n),
      Disjoint I₀ I₁ ∧ I₀.card + I₁.card = n - k.val ∧
      F k = Convex.euclideanBoxFace (fun _ ↦ -1) (fun _ ↦ 1) I₀ I₁ := by
    intro k
    have hk_le : n - k.val ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    have hk_face : Convex.IsKFace (Convex.euclideanBox (fun _ ↦ -1) (fun _ ↦ 1))
        (Fintype.card (Fin n) - (n - k.val)) (F k) := by
      have hfk := hF.isKFace k
      rw [symmUnitCube_eq_euclideanBox n] at hfk
      have heq : Fintype.card (Fin n) - (n - k.val) = k.val := by
        rw [Fintype.card_fin]; have := k.isLt; omega
      rwa [heq]
    exact Convex.exists_euclideanBoxFace_of_isKFace
      (fun _ ↦ by norm_num : ∀ _ : Fin n, (-1 : ℝ) < 1) hk_le hk_face
  choose I₀ I₁ hdisj hcard hFeq using hI_ex
  let J : Fin (n + 1) → Finset (Fin n) := fun k ↦ I₀ k ∪ I₁ k
  have hJ_card (k : Fin (n + 1)) : (J k).card = n - k.val := by
    rw [Finset.card_union_of_disjoint (hdisj k), hcard k]
  have hI_sub : ∀ {a b : Fin (n + 1)}, a ≤ b → I₀ b ⊆ I₀ a ∧ I₁ b ⊆ I₁ a := fun {a b} hab ↦ by
    have hsub := hF.monotone hab
    rw [hFeq a, hFeq b] at hsub
    exact subset_of_euclideanBoxFace_subset (hdisj a) hsub
  have hJ_anti : ∀ {a b : Fin (n + 1)}, a ≤ b → J b ⊆ J a := fun {a b} hab ↦
    Finset.union_subset_union (hI_sub hab).1 (hI_sub hab).2
  have hI₀_eq (k : Fin (n + 1)) : I₀ k = J k ∩ I₀ 0 := by
    ext i; simp only [J, Finset.mem_inter, Finset.mem_union]
    have h0k := hI_sub (Fin.zero_le k)
    refine ⟨fun hi ↦ ⟨Or.inl hi, h0k.1 hi⟩, ?_⟩
    rintro ⟨hi₀ | hi₁, hi_base⟩
    · exact hi₀
    · exact False.elim (Finset.disjoint_left.mp (hdisj 0) hi_base (h0k.2 hi₁))
  have hI₁_eq (k : Fin (n + 1)) : I₁ k = J k \ I₀ 0 := by
    ext i; simp only [J, Finset.mem_sdiff, Finset.mem_union]
    have h0k := hI_sub (Fin.zero_le k)
    refine ⟨fun hi ↦ ⟨Or.inr hi, Finset.disjoint_right.mp (hdisj 0) (h0k.2 hi)⟩, ?_⟩
    rintro ⟨hi₀ | hi₁, hi_not⟩
    · exact False.elim (hi_not (h0k.1 hi₀))
    · exact hi₁
  have hstep : ∀ j : Fin n, ∃ x : Fin n, J j.castSucc \ J j.succ = {x} := fun j ↦ by
    have hsub : J j.succ ⊆ J j.castSucc := hJ_anti (Fin.castSucc_le_succ j)
    refine Finset.card_eq_one.mp ?_
    rw [Finset.card_sdiff_of_subset hsub, hJ_card j.castSucc, hJ_card j.succ,
      Fin.val_castSucc, Fin.val_succ]
    have hj := j.isLt
    omega
  choose f hf using hstep
  have hfinj : Function.Injective f := fun a b hab ↦ by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hsub : J b.castSucc ⊆ J a.succ := hJ_anti (Fin.succ_le_castSucc_iff.mpr hlt)
      have hfb : f b ∈ J b.castSucc :=
        (Finset.mem_sdiff.mp (hf b ▸ Finset.mem_singleton_self (f b))).1
      have hfa : f a ∉ J a.succ :=
        (Finset.mem_sdiff.mp (hf a ▸ Finset.mem_singleton_self (f a))).2
      exact False.elim (hfa (hab ▸ hsub hfb))
    · rfl
    · have hsub : J a.castSucc ⊆ J b.succ := hJ_anti (Fin.succ_le_castSucc_iff.mpr hgt)
      have hfa : f a ∈ J a.castSucc :=
        (Finset.mem_sdiff.mp (hf a ▸ Finset.mem_singleton_self (f a))).1
      have hfb : f b ∉ J b.succ :=
        (Finset.mem_sdiff.mp (hf b ▸ Finset.mem_singleton_self (f b))).2
      exact False.elim (hfb (hab.symm ▸ hsub hfa))
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  have hσ_img (k : Fin (n + 1)) : (K₀ k).image σ = J k := by
    ext y; simp only [Finset.mem_image, K₀, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hkj, rfl⟩
      have hsub : J j.castSucc ⊆ J k := hJ_anti (Fin.mk_le_mk.mpr hkj)
      exact hsub (Finset.mem_sdiff.mp (hf j ▸ Finset.mem_singleton_self (f j))).1
    · intro hy
      refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
      by_contra hlt; push Not at hlt
      have hsub : J k ⊆ J (σ.symm y).succ := hJ_anti (Fin.mk_le_mk.mpr hlt)
      have hnot := (Finset.mem_sdiff.mp (hf (σ.symm y) ▸
        Finset.mem_singleton_self (f (σ.symm y)))).2
      have hmem : σ (σ.symm y) ∈ J (σ.symm y).succ := (σ.apply_symm_apply y).symm ▸ hsub hy
      exact hnot hmem
  let g : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((cubePermLinIso σ).trans (cubeSignLinIso (I₀ 0))).toAffineIsometryEquiv
  have hg_comp : (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      (cubeSignLinIso (I₀ 0)).toAffineIsometryEquiv ∘
        (cubePermLinIso σ).toAffineIsometryEquiv := funext fun _ ↦ rfl
  have hgF (k : Fin (n + 1)) : g '' F₀ k = F k := by
    rw [hg_comp, Set.image_comp]
    dsimp only [F₀]
    rw [cubePermLinIso_image_boxFace σ (K₀ k), hσ_img k,
      cubeSignLinIso_image_boxFace (I₀ 0) (J k), ← hI₀_eq k, ← hI₁_eq k, ← hFeq k]
  refine ⟨g, ?_, hgF⟩
  have hlast0 : F₀ (Fin.last n) = Convex.symmUnitCube n := by
    have hKlast : K₀ (Fin.last n) = ∅ := by
      ext i; simp only [K₀, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last,
        Finset.notMem_empty, iff_false, not_le]
      exact i.isLt
    dsimp only [F₀]
    rw [hKlast, Convex.euclideanBoxFace_empty_empty, symmUnitCube_eq_euclideanBox]
  conv_lhs => rw [← hlast0]
  nth_rw 1 [← hF.last_eq]
  exact hgF (Fin.last n)

/-- Edge classification for `Convex.symmUnitCube n`: for extreme points `u` and `v`, the segment
`segment ℝ u v` is an edge of `Convex.symmUnitCube n` if and only if `u` and `v` differ in
precisely one coordinate. -/
theorem isEdge_symmUnitCube_iff {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ (Convex.symmUnitCube n).extremePoints ℝ)
    (hv : v ∈ (Convex.symmUnitCube n).extremePoints ℝ) :
    Convex.IsEdge (Convex.symmUnitCube n) (segment ℝ u v) ↔ ∃! j : Fin n, u j ≠ v j := by
  rw [extremePoints_symmUnitCube] at hu hv
  constructor
  · intro hedge
    have huv : u ≠ v := ne_of_isEdge_segment hedge
    have hex : ∃ j : Fin n, u j ≠ v j := by
      by_contra hnone; push Not at hnone
      exact huv (PiLp.ext fun i ↦ hnone i)
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, hj, fun k hk ↦ by_contra fun hkj ↦ ?_⟩
    let m : EuclideanSpace ℝ (Fin n) := midpoint ℝ u v
    have hm_zero : ∀ i : Fin n, u i ≠ v i → m i = 0 := fun i hi ↦ by
      have hmid : m = (1 / 2 : ℝ) • (u + v) := by
        dsimp only [m]; rw [midpoint_eq_smul_add, invOf_eq_inv, one_div]
      rw [hmid]; change (1 / 2 : ℝ) * (u i + v i) = 0
      rcases hu i with hui | hui <;> rcases hv i with hvi | hvi
      · exact False.elim (hi (hui.trans hvi.symm))
      · rw [hui, hvi]; ring
      · rw [hui, hvi]; ring
      · exact False.elim (hi (hui.trans hvi.symm))
    have hm_cube : m ∈ Convex.symmUnitCube n :=
      (Convex.isConvexBody_symmUnitCube n).convex.midpoint_mem
        (Convex.mem_symmUnitCube_iff.mpr fun i ↦ by rcases hu i with h | h <;> simp [h])
        (Convex.mem_symmUnitCube_iff.mpr fun i ↦ by rcases hv i with h | h <;> simp [h])
    let w₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update m.ofLp k 1)
    let w₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update m.ofLp k (-1))
    have hw₁_cube : w₁ ∈ Convex.symmUnitCube n := Convex.mem_symmUnitCube_iff.mpr fun i ↦ by
      dsimp only [w₁, PiLp.toLp_apply]
      rcases eq_or_ne i k with rfl | hik
      · simp
      · rw [Function.update_of_ne hik]; exact Convex.mem_symmUnitCube_iff.mp hm_cube i
    have hw₂_cube : w₂ ∈ Convex.symmUnitCube n := Convex.mem_symmUnitCube_iff.mpr fun i ↦ by
      dsimp only [w₂, PiLp.toLp_apply]
      rcases eq_or_ne i k with rfl | hik
      · simp
      · rw [Function.update_of_ne hik]; exact Convex.mem_symmUnitCube_iff.mp hm_cube i
    have hm_seg : m ∈ openSegment ℝ w₁ w₂ := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; dsimp only [w₁, w₂, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
      rcases eq_or_ne i k with rfl | hik
      · simp [hm_zero i hk]
      · rw [Function.update_of_ne hik, Function.update_of_ne hik]; ring
    have hext :=
      ((Convex.isPolytope_symmUnitCube n).isFace_iff_convex_and_isExtreme.mp hedge.1).2
    have hw₁_seg : w₁ ∈ segment ℝ u v :=
      hext.2 hw₁_cube hw₂_cube (midpoint_mem_segment u v) hm_seg
    obtain ⟨a, b, ha, hb, hab, hw₁_eq⟩ := hw₁_seg
    have hk_eq : a * u k + b * v k = 1 := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) hw₁_eq
      simpa [w₁] using h
    have hj_eq : a * u j + b * v j = 0 := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) hw₁_eq
      change a * u j + b * v j = Function.update m.ofLp k 1 j at h
      rwa [Function.update_of_ne (Ne.symm hkj), show m.ofLp j = m j from rfl,
        hm_zero j hj] at h
    rcases hu k with huk | huk <;> rcases hv k with hvk | hvk
    · exact hk (huk.trans hvk.symm)
    · rw [huk, hvk] at hk_eq
      have ha0 : a = 0 := by linarith
      have hb1 : b = 1 := by linarith
      rw [ha0, hb1, zero_mul, one_mul, zero_add] at hj_eq
      rcases hv j with h | h <;> linarith
    · rw [huk, hvk] at hk_eq
      have ha1 : a = 1 := by linarith
      have hb0 : b = 0 := by linarith
      rw [ha1, hb0, one_mul, zero_mul, add_zero] at hj_eq
      rcases hu j with h | h <;> linarith
    · exact hk (huk.trans hvk.symm)
  · rintro ⟨j, hj_ne, hj_uniq⟩
    have huv_eq : ∀ i : Fin n, i ≠ j → u i = v i := fun i hij ↦
      by_contra fun hne ↦ hij (hj_uniq i hne)
    let I₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ i ≠ j ∧ u i = -1
    let I₁ : Finset (Fin n) := Finset.univ.filter fun i ↦ i ≠ j ∧ u i = 1
    have hseg_eq : segment ℝ u v =
        Convex.euclideanBoxFace (fun _ ↦ -1) (fun _ ↦ 1) I₀ I₁ := by
      ext x; constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨fun i ↦ ?_, fun i hi₀ ↦ ?_, fun i hi₁ ↦ ?_⟩
        · change -1 ≤ a * u i + b * v i ∧ a * u i + b * v i ≤ 1
          have hui : -1 ≤ u i ∧ u i ≤ 1 := by
            rcases hu i with h | h <;> rw [h] <;> norm_num
          have hvi : -1 ≤ v i ∧ v i ≤ 1 := by
            rcases hv i with h | h <;> rw [h] <;> norm_num
          exact ⟨by nlinarith, by nlinarith⟩
        · obtain ⟨hij, hui⟩ := (Finset.mem_filter.mp hi₀).2
          have hvi : v i = -1 := (huv_eq i hij).symm.trans hui
          change a * u i + b * v i = -1
          rw [hui, hvi]; linarith
        · obtain ⟨hij, hui⟩ := (Finset.mem_filter.mp hi₁).2
          have hvi : v i = 1 := (huv_eq i hij).symm.trans hui
          change a * u i + b * v i = 1
          rw [hui, hvi]; linarith
      · rintro ⟨hxbox, hx₀, hx₁⟩
        have hx_coord (i : Fin n) (hij : i ≠ j) : x i = u i := by
          rcases hu i with hui | hui
          · exact (hx₀ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij, hui⟩)).trans hui.symm
          · exact (hx₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij, hui⟩)).trans hui.symm
        have hxj : -1 ≤ x j ∧ x j ≤ 1 := hxbox j
        rcases hu j with huj | huj <;> rcases hv j with hvj | hvj
        · exact False.elim (hj_ne (huj.trans hvj.symm))
        · refine ⟨(1 - x j) / 2, (x j + 1) / 2,
            by linarith, by linarith, by ring, ?_⟩
          ext i
          rcases eq_or_ne i j with rfl | hij
          · change (1 - x i) / 2 * u i + (x i + 1) / 2 * v i = x i
            rw [huj, hvj]; ring
          · change (1 - x j) / 2 * u i + (x j + 1) / 2 * v i = x i
            rw [← huv_eq i hij, hx_coord i hij]; ring
        · refine ⟨(x j + 1) / 2, (1 - x j) / 2,
            by linarith, by linarith, by ring, ?_⟩
          ext i
          rcases eq_or_ne i j with rfl | hij
          · change (x i + 1) / 2 * u i + (1 - x i) / 2 * v i = x i
            rw [huj, hvj]; ring
          · change (x j + 1) / 2 * u i + (1 - x j) / 2 * v i = x i
            rw [← huv_eq i hij, hx_coord i hij]; ring
        · exact False.elim (hj_ne (huj.trans hvj.symm))
    have hface : Convex.IsFace (Convex.symmUnitCube n) (segment ℝ u v) := by
      rw [symmUnitCube_eq_euclideanBox, hseg_eq]
      exact Convex.isFace_euclideanBoxFace _ _ _ _
    have hne_vu : v - u ≠ 0 := fun h ↦
      hj_ne (sub_eq_zero.mp (congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) h)).symm
    rw [Convex.isEdge_iff, Convex.isKFace_iff]
    exact ⟨hface, ⟨u, left_mem_segment ℝ u v⟩, by
      rw [Convex.affineDim_def, ifVectorSpan_segment_eq_span_singleton,
        finrank_span_singleton hne_vu]⟩

private noncomputable def cubeBaseVertex (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))

private noncomputable def cubeAdjVertex {n : ℕ} (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i = ⟨0, hn⟩ then (1 : ℝ) else -1)

private lemma cubeBaseVertex_mem_extremePoints (n : ℕ) :
    cubeBaseVertex n ∈ (Convex.symmUnitCube n).extremePoints ℝ := by
  rw [extremePoints_symmUnitCube]; intro _; left; rfl

private lemma cubeAdjVertex_mem_extremePoints {n : ℕ} (hn : 1 ≤ n) :
    cubeAdjVertex hn ∈ (Convex.symmUnitCube n).extremePoints ℝ := by
  rw [extremePoints_symmUnitCube]
  intro i; dsimp [cubeAdjVertex]; split_ifs <;> [right; left] <;> rfl

private lemma isEdge_cubeBase_cubeAdj {n : ℕ} (hn : 1 ≤ n) :
    Convex.IsEdge (Convex.symmUnitCube n)
      (segment ℝ (cubeBaseVertex n) (cubeAdjVertex hn)) := by
  refine (isEdge_symmUnitCube_iff (cubeBaseVertex_mem_extremePoints n)
    (cubeAdjVertex_mem_extremePoints hn)).mpr ⟨⟨0, hn⟩, ?_, ?_⟩
  · change (-1 : ℝ) ≠ if (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ then (1 : ℝ) else -1
    simp only [ite_true]; norm_num
  · intro j hj
    change (-1 : ℝ) ≠ if j = ⟨0, hn⟩ then (1 : ℝ) else -1 at hj
    by_contra hne; simp [hne] at hj

private lemma dist_cubeBase_cubeAdj {n : ℕ} (hn : 1 ≤ n) :
    dist (cubeBaseVertex n) (cubeAdjVertex hn) = 2 := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  have hsum : (∑ i : Fin n, ‖(cubeBaseVertex n - cubeAdjVertex hn) i‖ ^ 2) = 4 := by
    have hterm (i : Fin n) :
        ‖(cubeBaseVertex n - cubeAdjVertex hn) i‖ ^ 2 =
          if i = ⟨0, hn⟩ then (4 : ℝ) else 0 := by
      change ‖(-1 : ℝ) - (if i = ⟨0, hn⟩ then (1 : ℝ) else -1)‖ ^ 2 = _
      split_ifs <;> norm_num
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change Real.sqrt (∑ i : Fin n, ‖(cubeBaseVertex n - cubeAdjVertex hn) i‖ ^ 2) = 2
  rw [hsum, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Edge length of `Convex.symmUnitCube n` (`1 ≤ n`): $\ell = 2$. -/
theorem edgeLength_symmUnitCube {n : ℕ} (hn : 1 ≤ n) :
    edgeLength (Convex.symmUnitCube n) = 2 := by
  rw [← dist_eq_edgeLength_of_isRegularPolytope (isRegularPolytope_symmUnitCube n)
    (Convex.isFullDimensional_symmUnitCube n) (by rw [finrank_euclideanSpace_fin]; exact hn)
    (cubeBaseVertex_mem_extremePoints n) (cubeAdjVertex_mem_extremePoints hn)
    (isEdge_cubeBase_cubeAdj hn)]
  exact dist_cubeBase_cubeAdj hn

/-- Parallel diameter of `Convex.symmUnitCube n` (`1 ≤ n`): $\delta_\parallel = 2$. -/
theorem deltaParallel_symmUnitCube {n : ℕ} (hn : 1 ≤ n) :
    deltaParallel (Convex.symmUnitCube n) = 2 := by
  rw [deltaParallel_eq_directionalWidth_of_isRegularPolytope (isRegularPolytope_symmUnitCube n)
      (Convex.isFullDimensional_symmUnitCube n) (by rw [finrank_euclideanSpace_fin]; exact hn)
      (cubeBaseVertex_mem_extremePoints n) (cubeAdjVertex_mem_extremePoints hn)
      (isEdge_cubeBase_cubeAdj hn),
    directionalWidth_eq_extremePoints (Convex.isPolytope_symmUnitCube n),
    directionalWidth_def]
  have hdist : ‖cubeAdjVertex hn - cubeBaseVertex n‖ = 2 := by
    rw [← dist_eq_norm, dist_comm]; exact dist_cubeBase_cubeAdj hn
  let dir : EuclideanSpace ℝ (Fin n) :=
    ‖cubeAdjVertex hn - cubeBaseVertex n‖⁻¹ • (cubeAdjVertex hn - cubeBaseVertex n)
  have hdir_coord (i : Fin n) : dir i = if i = ⟨0, hn⟩ then (1 : ℝ) else 0 := by
    change (‖cubeAdjVertex hn - cubeBaseVertex n‖⁻¹) *
      ((if i = ⟨0, hn⟩ then (1 : ℝ) else -1) - (-1 : ℝ)) = _
    rw [hdist]
    split_ifs <;> norm_num
  have hinner (x : EuclideanSpace ℝ (Fin n)) : ⟪x, dir⟫ = x ⟨0, hn⟩ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hdir_coord,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have himg : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, dir⟫) ''
      (Convex.symmUnitCube n).extremePoints ℝ = ({-1, 1} : Set ℝ) := by
    ext r; simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hinner x]
      rw [extremePoints_symmUnitCube] at hx
      exact hx ⟨0, hn⟩
    · rintro (rfl | rfl)
      · exact ⟨cubeBaseVertex n, cubeBaseVertex_mem_extremePoints n,
          by rw [hinner]; rfl⟩
      · exact ⟨cubeAdjVertex hn, cubeAdjVertex_mem_extremePoints hn,
          by rw [hinner]; change (if (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ then (1 : ℝ) else -1) = 1
             simp only [ite_true]⟩
  change sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, dir⟫) ''
      (Convex.symmUnitCube n).extremePoints ℝ) -
    sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, dir⟫) ''
      (Convex.symmUnitCube n).extremePoints ℝ) = 2
  rw [himg, csSup_pair, csInf_pair, max_eq_right (by norm_num), min_eq_left (by norm_num)]
  norm_num

/-- Optimal ratio of the symmetric unit `n`-cube `Convex.symmUnitCube n` (`1 ≤ n`):
$\delta_\parallel = \ell = 2$ and $r_{\mathrm{opt}} = 1/2$ (unique), proved via hyperplane
separation along a differing coordinate of each distinct vertex pair. -/
theorem isOptimalRatio_symmUnitCube {n : ℕ} (hn : 1 ≤ n) :
    deltaParallel (Convex.symmUnitCube n) = edgeLength (Convex.symmUnitCube n) ∧
      optimalRatioFormula (Convex.symmUnitCube n) = 1 / 2 ∧
      IsOptimalRatio (Convex.symmUnitCube n) (1 / 2) ∧
      ∀ r : ℝ, IsOptimalRatio (Convex.symmUnitCube n) r ↔ r = 1 / 2 := by
  have hℓ := edgeLength_symmUnitCube hn
  have hδ := deltaParallel_symmUnitCube hn
  have hopt : optimalRatioFormula (Convex.symmUnitCube n) = 1 / 2 := by
    rw [optimalRatioFormula_def, hδ, hℓ]; norm_num
  have hno :
      NoInteriorOverlap (Convex.symmUnitCube n) (optimalRatioFormula (Convex.symmUnitCube n)) := by
    rw [hopt, noInteriorOverlap_iff_interior (Convex.isFullDimensional_symmUnitCube n)
      (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    intro u hu v hv huv
    rw [extremePoints_symmUnitCube] at hu hv
    have hex : ∃ j : Fin n, u j ≠ v j := by
      by_contra hnone; push Not at hnone
      exact huv (PiLp.ext fun i ↦ hnone i)
    obtain ⟨j, hj⟩ := hex
    let f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hf_ne : f ≠ 0 := fun h ↦ by
      have h1 := congrArg (fun g : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
        g (EuclideanSpace.single j (1 : ℝ))) h
      simp [f] at h1
    have hm : ∀ x ∈ Convex.symmUnitCube n, (-1 : ℝ) ≤ f x := fun x hx ↦
      (abs_le.mp (Convex.mem_symmUnitCube_iff.mp hx j)).1
    have hM : ∀ x ∈ Convex.symmUnitCube n, f x ≤ 1 := fun x hx ↦
      (abs_le.mp (Convex.mem_symmUnitCube_iff.mp hx j)).2
    have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rcases hu j with huj | huj <;> rcases hv j with hvj | hvj
    · exact False.elim (hj (huj.trans hvj.symm))
    · refine disjoint_interior_gcgStep_of_hyperplane_separation f hf_ne hm hM hr ?_
      change (1 - 1 / 2 : ℝ) * (1 - (-1)) ≤ 1 / 2 * (v j - u j)
      rw [huj, hvj]; norm_num
    · refine (disjoint_interior_gcgStep_of_hyperplane_separation f hf_ne hm hM hr ?_).symm
      change (1 - 1 / 2 : ℝ) * (1 - (-1)) ≤ 1 / 2 * (u j - v j)
      rw [huj, hvj]; norm_num
    · exact False.elim (hj (huj.trans hvj.symm))
  have hreg := isRegularPolytope_symmUnitCube n
  have hfull := Convex.isFullDimensional_symmUnitCube n
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hn
  have hmain := isOptimalRatio_of_noInteriorOverlap_optimalRatioFormula hreg hfull hdim hno
  have huniq := isOptimalRatio_iff_eq_of_noInteriorOverlap_optimalRatioFormula hreg hfull hdim hno
  rw [hopt] at hmain huniq
  exact ⟨hδ.trans hℓ.symm, hopt, hmain, huniq⟩

/-- Regular 3-cube (cube): $\ell = 2$, $\delta_\parallel = 2 = \ell$, and unique optimal ratio
$r_{\mathrm{opt}} = 1/2$. -/
theorem isOptimalRatio_cube :
    edgeLength (Convex.symmUnitCube 3) = 2 ∧
      deltaParallel (Convex.symmUnitCube 3) = 2 ∧
      deltaParallel (Convex.symmUnitCube 3) = edgeLength (Convex.symmUnitCube 3) ∧
      optimalRatioFormula (Convex.symmUnitCube 3) = 1 / 2 ∧
      IsOptimalRatio (Convex.symmUnitCube 3) (1 / 2) ∧
      ∀ r : ℝ, IsOptimalRatio (Convex.symmUnitCube 3) r ↔ r = 1 / 2 :=
  ⟨edgeLength_symmUnitCube (by omega), deltaParallel_symmUnitCube (by omega),
    isOptimalRatio_symmUnitCube (by omega)⟩

/-- Regular 4-cube (8-cell): $\ell = 2$, $\delta_\parallel = 2 = \ell$, and unique optimal ratio
$r_{\mathrm{opt}} = 1/2$. -/
theorem isOptimalRatio_eightCell :
    edgeLength (Convex.symmUnitCube 4) = 2 ∧
      deltaParallel (Convex.symmUnitCube 4) = 2 ∧
      deltaParallel (Convex.symmUnitCube 4) = edgeLength (Convex.symmUnitCube 4) ∧
      optimalRatioFormula (Convex.symmUnitCube 4) = 1 / 2 ∧
      IsOptimalRatio (Convex.symmUnitCube 4) (1 / 2) ∧
      ∀ r : ℝ, IsOptimalRatio (Convex.symmUnitCube 4) r ↔ r = 1 / 2 :=
  ⟨edgeLength_symmUnitCube (by omega), deltaParallel_symmUnitCube (by omega),
    isOptimalRatio_symmUnitCube (by omega)⟩

/-- Regular 5-cube: $\ell = 2$, $\delta_\parallel = 2 = \ell$, and unique optimal ratio
$r_{\mathrm{opt}} = 1/2$. -/
theorem isOptimalRatio_fiveCube :
    edgeLength (Convex.symmUnitCube 5) = 2 ∧
      deltaParallel (Convex.symmUnitCube 5) = 2 ∧
      deltaParallel (Convex.symmUnitCube 5) = edgeLength (Convex.symmUnitCube 5) ∧
      optimalRatioFormula (Convex.symmUnitCube 5) = 1 / 2 ∧
      IsOptimalRatio (Convex.symmUnitCube 5) (1 / 2) ∧
      ∀ r : ℝ, IsOptimalRatio (Convex.symmUnitCube 5) r ↔ r = 1 / 2 :=
  ⟨edgeLength_symmUnitCube (by omega), deltaParallel_symmUnitCube (by omega),
    isOptimalRatio_symmUnitCube (by omega)⟩

end RegularCube

end Papers.arxiv_2505_18669
