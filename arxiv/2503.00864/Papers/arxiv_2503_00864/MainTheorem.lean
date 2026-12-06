module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Foertsch, Alexander Lytchak,
   Elefterios Soultanis, "Hilbert space factor of metric spaces", arXiv:2503.00864,
   https://arxiv.org/abs/2503.00864. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00864.SplittingLines
public import Papers.arxiv_2503_00864.ZornMaximal
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Topology.MetricSpace.Isometry.Group
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Maximal Hilbert Space Factor, Uniqueness, and Isometry Group Splitting

This module completes the formalization of the main decomposition theorem of Foertsch, Lytchak,
and Soultanis for complete metric spaces: every complete metric space admits an essentially unique
$\ell^2$-product decomposition $X \simeq_i Y \times_{\ell^2} H$ where $Y$ contains no splitting
lines and $H$ is a real Hilbert space, the maximal Hilbert factor containing $x \in X$ is
characterized via splitting lines through $x$, and the isometry group decomposes canonically as
$\mathrm{Iso}(X) \simeq_t^* \mathrm{Iso}(Y) \times \mathrm{Iso}(H)$.

## Main declarations

- `Papers.arxiv_2503_00864.HasNoSplittingLines`,
  `Papers.arxiv_2503_00864.hasNoSplittingLines_iff_isometryEquiv`,
  `Papers.arxiv_2503_00864.hasNoSplittingLines_of_bounded`: predicate for metric spaces with
  no splitting lines, invariance under isometric equivalences, and boundedness criterion.
- `Papers.arxiv_2503_00864.maximalHilbertFactor`,
  `Papers.arxiv_2503_00864.lineFreeFactor`,
  `Papers.arxiv_2503_00864.hasNoSplittingLines_lineFreeFactor`,
  `Papers.arxiv_2503_00864.maximalHilbertFactor_eq_insert_sUnion_splittingLines`,
  `Papers.arxiv_2503_00864.maximalHilbertFactor_greatest`: canonical maximal Hilbert factor
  $H_x \in \mathcal{F}_x^0$, its line-free cofactor $Y_x$, splitting-line union
  characterization, and greatest-element property in $\mathcal{F}_x^0$.
- `Papers.arxiv_2503_00864.exists_hilbertFactor_decomposition`,
  `Papers.arxiv_2503_00864.hilbertFactor_unique_fibers`,
  `Papers.arxiv_2503_00864.hilbertFactor_unique_equiv`,
  `Papers.arxiv_2503_00864.hilbertFactor_unique_lineFree_equiv`: existence and uniqueness
  (across arbitrary universes) of the Hilbert-factor decomposition.
- `Papers.arxiv_2503_00864.isometry_splits_of_hasNoSplittingLines`,
  `Papers.arxiv_2503_00864.isometryGroupProdMulEquiv`,
  `Papers.arxiv_2503_00864.isometryGroupProdContinuousMulEquiv`: canonical group isomorphism
  and topological group isomorphism
  $\mathrm{Iso}(X) \simeq_t^* \mathrm{Iso}(Y) \times \mathrm{Iso}(H)$.
- `Papers.arxiv_2503_00864.nonvacuous_hilbertFactor_witness`,
  `Papers.arxiv_2503_00864.zero_dim_splittingLines_union_counterexample`,
  `Papers.arxiv_2503_00864.empty_hilbertFactor_unique_and_isometryGroup_counterexample`: non-vacuity
  witness on $[0, 1] \times_{\ell^2} \mathbb{R}^2$, $0$-dimensional boundary counterexample on
  $[0, 1]$, and empty-space counterexample on $\emptyset$.

## Source correspondence

In `Hilbert.tex`:
- Section 1, Theorem 1.1 (lines 147--158): `HasNoSplittingLines`,
  `exists_hilbertFactor_decomposition`, `hilbertFactor_unique_fibers`,
  `hilbertFactor_unique_equiv`, `hilbertFactor_unique_lineFree_equiv`,
  `isometryGroupProdMulEquiv`, and `isometryGroupProdContinuousMulEquiv`.
- Section 5 (lines 364--379): `maximalHilbertFactor`, `lineFreeFactor`,
  `hasNoSplittingLines_lineFreeFactor`, `maximalHilbertFactor_eq_insert_sUnion_splittingLines`,
  `maximalHilbertFactor_eq_sUnion_splittingLines_of_ne_singleton`,
  `maximalHilbertFactor_eq_sUnion_splittingLines_of_exists`, `maximalHilbertFactor_greatest`.

## Formalization Notes

- In Theorem 1.1 (Section 1, lines 152--153 of `arXiv:2503.00864`), the statement that
  the maximal Hilbert space factor $H_x$ containing $x$ coincides with the union of all splitting
  lines through $x$ requires the $0$-dimensional boundary adjustment
  $H_x = \{x\} \cup \bigcup \{\ell \subseteq X \mid x \in \ell \text{ is a splitting line}\}$
  (the pure union identity holds whenever $\dim H \ge 1$, i.e., $H_x \neq \{x\}$ or at least one
  splitting line passes through $x$). When $H$ is $0$-dimensional, no splitting line contains $x$,
  so the union is $\emptyset$ while $H_x = \{x\}$, as formalized on $X = [0, 1]$ by
  `zero_dim_splittingLines_union_counterexample`.
- In Theorem 1.1 and the isometry-group splitting (Section 1, lines 148--158 of `arXiv:2503.00864`),
  the paper tacitly assumes $X \neq \emptyset$ (explicitly fixing $x \in X$ at line 369). While
  `exists_hilbertFactor_decomposition`, `hilbertFactor_unique_fibers`,
  `hilbertFactor_unique_lineFree_equiv`, and `isometry_splits_of_hasNoSplittingLines` hold without
  `[Nonempty X]`, the Hilbert-factor uniqueness `hilbertFactor_unique_equiv` and the isometry-group
  isomorphisms `isometryGroupProdMulEquiv` and `isometryGroupProdContinuousMulEquiv` require
  `[Nonempty X]`, since $\emptyset \simeq_i \emptyset \times_{\ell^2} H$ holds for every real
  Hilbert space $H$, as witnessed by `empty_hilbertFactor_unique_and_isometryGroup_counterexample`.
-/

public section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2503_00864

/-! ### Private auxiliary helpers -/

section Helpers

private lemma eq_of_withLp_fst_snd {p : ENNReal} {α β : Type*} {u v : WithLp p (α × β)}
    (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v := by
  apply (WithLp.equiv p (α × β)).injective
  exact Prod.ext h1 h2

private lemma dist_sq_withLp_two {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (u v : WithLp 2 (α × β)) :
    dist u v ^ 2 = dist u.fst v.fst ^ 2 + dist u.snd v.snd ^ 2 := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h1 : dist u v =
      (dist u.fst v.fst ^ (2 : ℝ) + dist u.snd v.snd ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    simpa using WithLp.prod_dist_eq_add hpos u v
  rw [h1]
  have hnn : 0 ≤ dist u.fst v.fst ^ (2 : ℝ) + dist u.snd v.snd ^ (2 : ℝ) := by positivity
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  norm_cast

private noncomputable def zFiberEquiv {X : Type*} {Y Z : Type*}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (I : X ≃ᵢ WithLp 2 (Y × Z)) (x : X) :
    ↥{z : X | (I z).snd = (I x).snd} ≃ᵢ Y where
  toFun a := (I a.1).fst
  invFun y := ⟨I.symm (WithLp.toLp 2 (y, (I x).snd)), by simp⟩
  left_inv a := by
    apply Subtype.ext
    have ha : (I a.1).snd = (I x).snd := a.2
    have hlp : WithLp.toLp 2 ((I a.1).fst, (I x).snd) = I a.1 :=
      eq_of_withLp_fst_snd rfl ha.symm
    simp [hlp]
  right_inv y := by simp
  isometry_toFun := Isometry.of_dist_eq fun a₁ a₂ ↦ by
    have ha₁ : (I a₁.1).snd = (I x).snd := a₁.2
    have ha₂ : (I a₂.1).snd = (I x).snd := a₂.2
    have hsq := dist_sq_withLp_two (I a₁.1) (I a₂.1)
    rw [ha₁, ha₂, dist_self, zero_pow two_ne_zero, add_zero, I.dist_eq] at hsq
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq.symm

private noncomputable def zBarFiberEquiv {X : Type*} {Y Z : Type*}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (I : X ≃ᵢ WithLp 2 (Y × Z)) (x : X) :
    ↥{z : X | (I z).fst = (I x).fst} ≃ᵢ Z where
  toFun b := (I b.1).snd
  invFun z := ⟨I.symm (WithLp.toLp 2 ((I x).fst, z)), by simp⟩
  left_inv b := by
    apply Subtype.ext
    have hb : (I b.1).fst = (I x).fst := b.2
    have hlp : WithLp.toLp 2 ((I x).fst, (I b.1).snd) = I b.1 :=
      eq_of_withLp_fst_snd hb.symm rfl
    simp [hlp]
  right_inv z := by simp
  isometry_toFun := Isometry.of_dist_eq fun b₁ b₂ ↦ by
    have hb₁ : (I b₁.1).fst = (I x).fst := b₁.2
    have hb₂ : (I b₂.1).fst = (I x).fst := b₂.2
    have hsq := dist_sq_withLp_two (I b₁.1) (I b₂.1)
    rw [hb₁, hb₂, dist_self, zero_pow two_ne_zero, zero_add, I.dist_eq] at hsq
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq.symm

private def subtypeIsometryEquivCongr {X : Type*} [MetricSpace X] {A B : Set X} (h : A = B) :
    ↥A ≃ᵢ ↥B where
  toFun a := ⟨a.1, h ▸ a.2⟩
  invFun b := ⟨b.1, h.symm ▸ b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

private lemma isSplittingLine_coe_image {X : Type*} [MetricSpace X] {x : X} {A : Set X}
    (hA : IsFactorSubset x A) {ℓA : Set ↥A} (hxA : ⟨x, hA.mem⟩ ∈ ℓA)
    (hℓA : IsSplittingLine ℓA) :
    IsSplittingLine (Subtype.val '' ℓA) := by
  obtain ⟨hline, hfac⟩ := (isSplittingLine_iff_isLine_and_isFactorSubset hxA).mp hℓA
  obtain ⟨γ, hγ, rfl⟩ := isLine_iff_exists_isIsometricLine.mp hline
  have hγ_iso : Isometry (Subtype.val ∘ γ) :=
    isometry_subtype_coe.comp (Metric.isIsometricLine_iff_isometry.mp hγ)
  have hline_X : IsLine (Subtype.val '' Set.range γ) := by
    rw [← Set.range_comp]
    exact isLine_iff_exists_isIsometricLine.mpr
      ⟨Subtype.val ∘ γ, Metric.isIsometricLine_iff_isometry.mpr hγ_iso, rfl⟩
  have hfac_X : IsFactorSubset x (Subtype.val '' Set.range γ) := hA.trans hfac
  have hx_img : x ∈ Subtype.val '' Set.range γ := ⟨⟨x, hA.mem⟩, hxA, rfl⟩
  exact (isSplittingLine_iff_isLine_and_isFactorSubset hx_img).mpr ⟨hline_X, hfac_X⟩

private lemma exists_splittingLine_mem_pair_of_hilbertFactor {X : Type*} [MetricSpace X]
    {x p : X} {A : Set X} (hA_fac : IsFactorSubset x A) (hA_hilb : IsIsometricToHilbert A)
    (hpA : p ∈ A) (hpx : p ≠ x) :
    ∃ ℓ : Set X, x ∈ ℓ ∧ p ∈ ℓ ∧ IsSplittingLine ℓ := by
  obtain ⟨H₀, _, _, _, ⟨eH⟩⟩ := isIsometricToHilbert_iff.mp hA_hilb
  have hne : eH ⟨x, hA_fac.mem⟩ ≠ eH ⟨p, hpA⟩ := by
    intro h
    apply hpx
    exact congrArg Subtype.val (eH.injective h).symm
  obtain ⟨ℓ₀, hx0, hp0, hℓ0⟩ := exists_isSplittingLine_mem_pair_of_hilbert hne.symm
  let ℓA : Set ↥A := eH.symm '' ℓ₀
  have hxA : ⟨x, hA_fac.mem⟩ ∈ ℓA := ⟨eH ⟨x, hA_fac.mem⟩, hx0, eH.symm_apply_apply _⟩
  have hpA' : ⟨p, hpA⟩ ∈ ℓA := ⟨eH ⟨p, hpA⟩, hp0, eH.symm_apply_apply _⟩
  have hℓA : IsSplittingLine ℓA :=
    (isSplittingLine_image_isometryEquiv_iff_univ eH.symm).mpr hℓ0
  refine ⟨Subtype.val '' ℓA, ⟨⟨x, hA_fac.mem⟩, hxA, rfl⟩, ⟨⟨p, hpA⟩, hpA', rfl⟩,
    isSplittingLine_coe_image hA_fac hxA hℓA⟩

end Helpers

/-! ### Spaces without splitting lines -/

section NoSplittingLines

/-- A metric space $Y$ has no splitting lines if no subset $\ell \subseteq Y$ is a splitting
line. -/
def HasNoSplittingLines (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ ℓ : Set Y, ¬ IsSplittingLine ℓ

/-- Definitional unfolding of `HasNoSplittingLines`. -/
theorem hasNoSplittingLines_def (Y : Type*) [MetricSpace Y] :
    HasNoSplittingLines Y = (∀ ℓ : Set Y, ¬ IsSplittingLine ℓ) := (rfl)

/-- Logical characterization of `HasNoSplittingLines`. -/
@[simp, grind =] theorem hasNoSplittingLines_iff {Y : Type*} [MetricSpace Y] :
    HasNoSplittingLines Y ↔ ∀ ℓ : Set Y, ¬ IsSplittingLine ℓ := Iff.rfl

/-- Invariance of `HasNoSplittingLines` under an isometric equivalence across arbitrary
universes. -/
theorem hasNoSplittingLines_iff_isometryEquiv.{u, v} {Y : Type u} {Y' : Type v}
    [MetricSpace Y] [MetricSpace Y'] (Φ : Y ≃ᵢ Y') :
    HasNoSplittingLines Y ↔ HasNoSplittingLines Y' := by
  simp only [hasNoSplittingLines_iff]
  constructor
  · intro hY ℓ' hℓ'
    exact hY (Φ.symm '' ℓ') ((isSplittingLine_image_isometryEquiv_iff_univ Φ.symm).mpr hℓ')
  · intro hY' ℓ hℓ
    exact hY' (Φ '' ℓ) ((isSplittingLine_image_isometryEquiv_iff_univ Φ).mpr hℓ)

/-- Every bounded metric space contains no splitting lines (in fact, no lines). -/
theorem hasNoSplittingLines_of_bounded {Y : Type*} [MetricSpace Y]
    (hbdd : ∃ R : ℝ, ∀ y₁ y₂ : Y, dist y₁ y₂ ≤ R) :
    HasNoSplittingLines Y := by
  obtain ⟨R, hR⟩ := hbdd
  rw [hasNoSplittingLines_iff]
  intro ℓ hℓ
  obtain ⟨γ, hγ, _⟩ := isLine_iff_exists_isIsometricLine.mp hℓ.isLine
  have hdist : dist (γ 0) (γ (|R| + 1)) = |R| + 1 := by
    rw [Metric.isIsometricLine_iff.mp hγ 0 (|R| + 1), zero_sub, abs_neg,
      abs_of_nonneg (by positivity)]
  have hle : dist (γ 0) (γ (|R| + 1)) ≤ R := hR _ _
  linarith [le_abs_self R]

end NoSplittingLines

/-! ### Canonical maximal Hilbert factor and line-free cofactor -/

section MaximalFactors

universe u

variable {X : Type u} [MetricSpace X] [CompleteSpace X]

/-- A canonical maximal Hilbert space factor subset $H_x \in \mathcal{F}_x^0$ containing a
basepoint $x \in X$ in a complete metric space $X$. -/
noncomputable def maximalHilbertFactor (x : X) : Set X :=
  Classical.choose (exists_maximal_hilbertFactorSubset x)

/-- Definitional unfolding of `maximalHilbertFactor`. -/
theorem maximalHilbertFactor_def (x : X) :
    maximalHilbertFactor x = Classical.choose (exists_maximal_hilbertFactorSubset x) := (rfl)

/-- The canonical line-free cofactor $Y_x = \mathrm{cofactor}(x, H_x)$ complementary to
`maximalHilbertFactor x`. -/
noncomputable def lineFreeFactor (x : X) : Set X :=
  cofactor x (maximalHilbertFactor x)

/-- Definitional unfolding of `lineFreeFactor`. -/
theorem lineFreeFactor_def (x : X) :
    lineFreeFactor x = cofactor x (maximalHilbertFactor x) := (rfl)

/-- `maximalHilbertFactor x` belongs to $\mathcal{F}_x^0$. -/
theorem maximalHilbertFactor_mem_hilbertFactorSubsets (x : X) :
    maximalHilbertFactor x ∈ hilbertFactorSubsets x :=
  (Classical.choose_spec (exists_maximal_hilbertFactorSubset x)).1

/-- `maximalHilbertFactor x` is a factor subset of $X$ at $x$. -/
theorem maximalHilbertFactor_isFactorSubset (x : X) :
    IsFactorSubset x (maximalHilbertFactor x) :=
  (mem_hilbertFactorSubsets_iff.mp (maximalHilbertFactor_mem_hilbertFactorSubsets x)).1

/-- `maximalHilbertFactor x` is isometric to a real Hilbert space. -/
theorem maximalHilbertFactor_isIsometricToHilbert (x : X) :
    IsIsometricToHilbert (maximalHilbertFactor x) :=
  (mem_hilbertFactorSubsets_iff.mp (maximalHilbertFactor_mem_hilbertFactorSubsets x)).2

/-- The basepoint $x$ belongs to `maximalHilbertFactor x`. -/
theorem maximalHilbertFactor_mem (x : X) : x ∈ maximalHilbertFactor x :=
  (maximalHilbertFactor_isFactorSubset x).mem

/-- Maximality of `maximalHilbertFactor x` in $\mathcal{F}_x^0$: any $A \in \mathcal{F}_x^0$
containing `maximalHilbertFactor x` coincides with `maximalHilbertFactor x`. -/
theorem maximalHilbertFactor_max (x : X) {A : Set X} (hA : A ∈ hilbertFactorSubsets x)
    (hsub : maximalHilbertFactor x ⊆ A) : A = maximalHilbertFactor x :=
  (Classical.choose_spec (exists_maximal_hilbertFactorSubset x)).2 A hA hsub

/-- `lineFreeFactor x` is a factor subset of $X$ at $x$. -/
theorem lineFreeFactor_isFactorSubset (x : X) :
    IsFactorSubset x (lineFreeFactor x) := by
  rw [lineFreeFactor_def]
  exact (maximalHilbertFactor_isFactorSubset x).cofactor

/-- The basepoint $x$ belongs to `lineFreeFactor x`. -/
theorem lineFreeFactor_mem (x : X) : x ∈ lineFreeFactor x :=
  (lineFreeFactor_isFactorSubset x).mem

/-- Taking the cofactor of `lineFreeFactor x` recovers `maximalHilbertFactor x`. -/
theorem cofactor_lineFreeFactor (x : X) :
    cofactor x (lineFreeFactor x) = maximalHilbertFactor x := by
  rw [lineFreeFactor_def]
  exact (maximalHilbertFactor_isFactorSubset x).cofactor_cofactor

/-- The cofactor `lineFreeFactor x` of the maximal Hilbert factor contains no splitting lines. -/
theorem hasNoSplittingLines_lineFreeFactor (x : X) :
    HasNoSplittingLines ↥(lineFreeFactor x) := by
  rw [hasNoSplittingLines_iff]
  intro ℓY hℓY
  obtain ⟨_, Z, hZ, ΦY', _, _⟩ := isSplittingLine_iff.mp hℓY
  let Hx : Set X := maximalHilbertFactor x
  let Yx : Set X := lineFreeFactor x
  have hHx : IsFactorSubset x Hx := maximalHilbertFactor_isFactorSubset x
  have hYx : IsFactorSubset x Yx := lineFreeFactor_isFactorSubset x
  let ΦY : ↥Yx ≃ᵢ WithLp 2 (Z × ℝ) := ΦY'.trans (IsometryEquiv.withLpProdComm 2 ℝ Z)
  let eSwap : X ≃ᵢ WithLp 2 (↥Yx × ↥Hx) :=
    hHx.factorSplittingEquiv.trans (IsometryEquiv.withLpProdComm 2 ↥Hx ↥Yx)
  let eProd : WithLp 2 (↥Yx × ↥Hx) ≃ᵢ WithLp 2 (WithLp 2 (Z × ℝ) × ↥Hx) :=
    IsometryEquiv.withLpProdCongr 2 ΦY (IsometryEquiv.refl ↥Hx)
  let K : X ≃ᵢ WithLp 2 (Z × WithLp 2 (ℝ × ↥Hx)) :=
    (eSwap.trans eProd).trans (IsometryEquiv.withLpProdAssoc 2 Z ℝ ↥Hx)
  let H' : Set X := zBarFiber K x
  have hK_fst : ∀ p : X, (K p).fst =
      (ΦY ⟨factorProj Yx p, hYx.factorProj_mem p⟩).fst := fun p ↦ by
    change (ΦY (hHx.factorSplittingEquiv p).snd).fst = _
    rw [hHx.factorSplittingEquiv_apply p]
    rfl
  have hH'_fac : IsFactorSubset x H' := isFactorSubset_zBarFiber K x
  obtain ⟨H₀, _, _, _, ⟨eH⟩⟩ :=
    isIsometricToHilbert_iff.mp (maximalHilbertFactor_isIsometricToHilbert x)
  have hH'_hilb : IsIsometricToHilbert H' := by
    let e' : ↥H' ≃ᵢ WithLp 2 (ℝ × ↥Hx) :=
      (subtypeIsometryEquivCongr (zBarFiber_def K x)).trans (zBarFiberEquiv K x)
    let e'' : WithLp 2 (ℝ × ↥Hx) ≃ᵢ WithLp 2 (ℝ × H₀) :=
      IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl ℝ) eH
    exact IsIsometricToHilbert.of_isometryEquiv (e'.trans e'')
  have hH'_mem : H' ∈ hilbertFactorSubsets x :=
    mem_hilbertFactorSubsets_iff.mpr ⟨hH'_fac, hH'_hilb⟩
  have hsub : Hx ⊆ H' := by
    intro a ha
    have hproj_a : factorProj Yx a = x := by
      have hs := hHx.factorSplittingEquiv_symm_base_right ⟨a, ha⟩
      have h2 := congrArg (factorProj (cofactor x Hx)) hs
      rw [hHx.factorProj_cofactor_factorSplittingEquiv_symm] at h2
      simpa [Yx, lineFreeFactor_def] using h2.symm
    have hproj_x : factorProj Yx x = x := hYx.factorProj_self hYx.mem
    rw [mem_zBarFiber_iff, hK_fst a, hK_fst x]
    have hsub_eq : (⟨factorProj Yx a, hYx.factorProj_mem a⟩ : ↥Yx) =
        ⟨factorProj Yx x, hYx.factorProj_mem x⟩ := Subtype.ext (hproj_a.trans hproj_x.symm)
    rw [hsub_eq]
  have hEq : H' = Hx := maximalHilbertFactor_max x hH'_mem hsub
  let xY : ↥Yx := ⟨x, hYx.mem⟩
  let qY : ↥Yx := ΦY.symm (WithLp.toLp 2 ((ΦY xY).fst, (ΦY xY).snd + 1))
  have hqY_fst : (ΦY qY).fst = (ΦY xY).fst := by simp [qY]
  have hqY_ne : qY ≠ xY := by
    intro heq
    have hsnd := congrArg (fun u ↦ (ΦY u).snd) heq
    simp only [qY, ΦY.apply_symm_apply, WithLp.toLp_snd] at hsnd
    linarith
  have hq_mem_H' : qY.1 ∈ H' := by
    rw [mem_zBarFiber_iff, hK_fst qY.1, hK_fst x]
    have hproj_q : factorProj Yx qY.1 = qY.1 := hYx.factorProj_self qY.2
    have hproj_x : factorProj Yx x = x := hYx.factorProj_self hYx.mem
    have h1 : (⟨factorProj Yx qY.1, hYx.factorProj_mem qY.1⟩ : ↥Yx) = qY :=
      Subtype.ext hproj_q
    have h2 : (⟨factorProj Yx x, hYx.factorProj_mem x⟩ : ↥Yx) = xY :=
      Subtype.ext hproj_x
    rw [h1, h2, hqY_fst]
  have hq_mem_Hx : qY.1 ∈ Hx := hEq ▸ hq_mem_H'
  have hq_inter : qY.1 ∈ Hx ∩ cofactor x Hx := ⟨hq_mem_Hx, qY.2⟩
  rw [hHx.inter_cofactor, Set.mem_singleton_iff] at hq_inter
  exact hqY_ne (Subtype.ext hq_inter)

/-- Characterization of the maximal Hilbert factor `maximalHilbertFactor x` as the basepoint $x$
together with the union of all splitting lines passing through $x$. -/
theorem maximalHilbertFactor_eq_insert_sUnion_splittingLines (x : X) :
    maximalHilbertFactor x = insert x (⋃₀ {ℓ : Set X | x ∈ ℓ ∧ IsSplittingLine ℓ}) := by
  apply Subset.antisymm
  · intro p hp
    by_cases hpx : p = x
    · rw [hpx]
      exact Set.mem_insert x _
    · obtain ⟨ℓ, hxℓ, hpℓ, hℓ⟩ := exists_splittingLine_mem_pair_of_hilbertFactor
        (maximalHilbertFactor_isFactorSubset x) (maximalHilbertFactor_isIsometricToHilbert x)
        hp hpx
      exact Set.mem_insert_of_mem x (Set.mem_sUnion.mpr ⟨ℓ, ⟨hxℓ, hℓ⟩, hpℓ⟩)
  · intro p hp
    rcases Set.mem_insert_iff.mp hp with hpx | hpU
    · rw [hpx]
      exact maximalHilbertFactor_mem x
    · obtain ⟨ℓ, ⟨hxℓ, hℓ⟩, hpℓ⟩ := Set.mem_sUnion.mp hpU
      have hYx := lineFreeFactor_isFactorSubset x
      rcases hYx.proj_isSplittingLine_or_singleton hxℓ hℓ with hpt | hline
      · have hp_img : factorProj (lineFreeFactor x) p ∈ ({x} : Set X) := by
          rw [← hpt]
          exact ⟨p, hpℓ, rfl⟩
        have hp_proj : factorProj (lineFreeFactor x) p = x := Set.mem_singleton_iff.mp hp_img
        rw [← cofactor_lineFreeFactor x, mem_cofactor_iff]
        exact hp_proj
      · exfalso
        exact hasNoSplittingLines_lineFreeFactor x _ hline

/-- When `maximalHilbertFactor x` is not a singleton (i.e., has positive dimension), it coincides
with the union of all splitting lines through $x$. -/
theorem maximalHilbertFactor_eq_sUnion_splittingLines_of_ne_singleton (x : X)
    (hne : maximalHilbertFactor x ≠ {x}) :
    maximalHilbertFactor x = ⋃₀ {ℓ : Set X | x ∈ ℓ ∧ IsSplittingLine ℓ} := by
  have hex : (⋃₀ {ℓ : Set X | x ∈ ℓ ∧ IsSplittingLine ℓ}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have heq := maximalHilbertFactor_eq_insert_sUnion_splittingLines x
    rw [hemp] at heq
    exact hne (by simpa using heq)
  obtain ⟨y, ℓ₀, ⟨hxℓ₀, hℓ₀⟩, _⟩ := hex
  have hx_mem : x ∈ ⋃₀ {ℓ : Set X | x ∈ ℓ ∧ IsSplittingLine ℓ} :=
    Set.mem_sUnion.mpr ⟨ℓ₀, ⟨hxℓ₀, hℓ₀⟩, hxℓ₀⟩
  rw [maximalHilbertFactor_eq_insert_sUnion_splittingLines x, Set.insert_eq_of_mem hx_mem]

/-- Whenever at least one splitting line passes through $x$, `maximalHilbertFactor x` coincides
with the union of all splitting lines through $x$. -/
theorem maximalHilbertFactor_eq_sUnion_splittingLines_of_exists (x : X)
    (hex : ∃ ℓ : Set X, x ∈ ℓ ∧ IsSplittingLine ℓ) :
    maximalHilbertFactor x = ⋃₀ {ℓ : Set X | x ∈ ℓ ∧ IsSplittingLine ℓ} := by
  obtain ⟨ℓ₀, hxℓ₀, hℓ₀⟩ := hex
  have hx_mem : x ∈ ⋃₀ {ℓ : Set X | x ∈ ℓ ∧ IsSplittingLine ℓ} :=
    Set.mem_sUnion.mpr ⟨ℓ₀, ⟨hxℓ₀, hℓ₀⟩, hxℓ₀⟩
  rw [maximalHilbertFactor_eq_insert_sUnion_splittingLines x, Set.insert_eq_of_mem hx_mem]

/-- `maximalHilbertFactor x` is the greatest element of $\mathcal{F}_x^0$ with respect to
inclusion: every pointed Hilbert factor subset at $x$ is contained in `maximalHilbertFactor x`. -/
theorem maximalHilbertFactor_greatest (x : X) {A : Set X} (hA : A ∈ hilbertFactorSubsets x) :
    A ⊆ maximalHilbertFactor x := by
  intro p hp
  by_cases hpx : p = x
  · rw [hpx]
    exact maximalHilbertFactor_mem x
  · obtain ⟨hA_fac, hA_hilb⟩ := mem_hilbertFactorSubsets_iff.mp hA
    obtain ⟨ℓ, hxℓ, hpℓ, hℓ⟩ :=
      exists_splittingLine_mem_pair_of_hilbertFactor hA_fac hA_hilb hp hpx
    rw [maximalHilbertFactor_eq_insert_sUnion_splittingLines x]
    exact Set.mem_insert_of_mem x (Set.mem_sUnion.mpr ⟨ℓ, ⟨hxℓ, hℓ⟩, hpℓ⟩)

end MaximalFactors

/-! ### Existence and uniqueness of the Hilbert factor decomposition -/

section MainTheorem

universe u v w v₁ w₁ v₂ w₂

/-- Existence of the Hilbert-factor decomposition: any complete metric space $X$ is
isometrically equivalent to $Y \times_{\ell^2} H$ where $Y$ has no splitting lines and $H$ is a
real Hilbert space. -/
theorem exists_hilbertFactor_decomposition {X : Type u} [MetricSpace X] [CompleteSpace X] :
    ∃ (Y H : Type u) (_ : MetricSpace Y) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      HasNoSplittingLines Y ∧ Nonempty (X ≃ᵢ WithLp 2 (Y × H)) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · refine ⟨X, PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, inferInstance, ?_,
        ⟨(IsometryEquiv.withLpProdUnique 2 X PUnit.{u + 1}).symm⟩⟩
    rw [hasNoSplittingLines_iff]
    intro ℓ hℓ
    obtain ⟨y, _⟩ := hℓ.isLine.nonempty
    exact hEmpty.false y
  · obtain ⟨x⟩ := hNe
    obtain ⟨H, hNorm, hInner, hCompl, ⟨eH⟩⟩ :=
      isIsometricToHilbert_iff.mp (maximalHilbertFactor_isIsometricToHilbert x)
    let eSwap : X ≃ᵢ WithLp 2 (↥(lineFreeFactor x) × ↥(maximalHilbertFactor x)) :=
      (maximalHilbertFactor_isFactorSubset x).factorSplittingEquiv.trans
        (IsometryEquiv.withLpProdComm 2 ↥(maximalHilbertFactor x) ↥(lineFreeFactor x))
    let eXH : X ≃ᵢ WithLp 2 (↥(lineFreeFactor x) × H) :=
      eSwap.trans (IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl ↥(lineFreeFactor x)) eH)
    exact ⟨↥(lineFreeFactor x), H, inferInstance, hNorm, hInner, hCompl,
      hasNoSplittingLines_lineFreeFactor x, ⟨eXH⟩⟩

/-- Uniqueness of the fibers across arbitrary factor universes: for any decomposition
$I' : X \simeq_i Y' \times_{\ell^2} H'$ with $Y'$ line-free and $H'$ a real Hilbert space, the
$H'$-fiber through $x$ equals `maximalHilbertFactor x` and the $Y'$-fiber through $x$ equals
`lineFreeFactor x`. -/
theorem hilbertFactor_unique_fibers {X : Type u} [MetricSpace X] [CompleteSpace X]
    {Y' : Type v} {H' : Type w} [MetricSpace Y'] [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] [CompleteSpace H']
    (hY' : HasNoSplittingLines Y') (I' : X ≃ᵢ WithLp 2 (Y' × H')) (x : X) :
    {z : X | (I' z).fst = (I' x).fst} = maximalHilbertFactor x ∧
      {z : X | (I' z).snd = (I' x).snd} = lineFreeFactor x := by
  let A : Set X := {z : X | (I' z).fst = (I' x).fst}
  let B : Set X := {z : X | (I' z).snd = (I' x).snd}
  have hB_fac : IsFactorSubset x B := IsFactorSubset.of_exists_prod_univ I' x
  let J' : X ≃ᵢ WithLp 2 (H' × Y') := I'.trans (IsometryEquiv.withLpProdComm 2 Y' H')
  have hA_eq : A = {z : X | (J' z).snd = (J' x).snd} := rfl
  have hA_fac : IsFactorSubset x A := by
    rw [hA_eq]
    exact IsFactorSubset.of_exists_prod_univ J' x
  have hA_hilb : IsIsometricToHilbert A :=
    IsIsometricToHilbert.of_isometryEquiv (zBarFiberEquiv I' x)
  have hA_sub : A ⊆ maximalHilbertFactor x :=
    maximalHilbertFactor_greatest x (mem_hilbertFactorSubsets_iff.mpr ⟨hA_fac, hA_hilb⟩)
  have hA_cof : cofactor x B = A :=
    IsFactorSubset.cofactor_eq_of_isometryEquiv I' (x := x) (A := B) rfl
  have hB_cof : cofactor x A = B := by
    rw [← hA_cof, hB_fac.cofactor_cofactor]
  have hmax_sub : maximalHilbertFactor x ⊆ A := by
    rw [maximalHilbertFactor_eq_insert_sUnion_splittingLines x]
    intro p hp
    rcases Set.mem_insert_iff.mp hp with hpx | hpU
    · rw [hpx]
      exact Set.mem_ofPred_eq.mpr rfl
    · obtain ⟨ℓ, ⟨hxℓ, hℓ⟩, hpℓ⟩ := Set.mem_sUnion.mp hpU
      rcases hB_fac.proj_isSplittingLine_or_singleton hxℓ hℓ with hpt | hline
      · have hp_img : factorProj B p ∈ ({x} : Set X) := by
          rw [← hpt]
          exact ⟨p, hpℓ, rfl⟩
        have hp_proj : factorProj B p = x := Set.mem_singleton_iff.mp hp_img
        rw [← hA_cof, mem_cofactor_iff]
        exact hp_proj
      · exfalso
        have hlineY' : IsSplittingLine
            ((zFiberEquiv I' x) '' (Subtype.val ⁻¹' (factorProj B '' ℓ))) :=
          (isSplittingLine_image_isometryEquiv_iff_univ (zFiberEquiv I' x)).mpr hline
        exact (hasNoSplittingLines_iff.mp hY') _ hlineY'
  have hA_fin : A = maximalHilbertFactor x := Subset.antisymm hA_sub hmax_sub
  have hB_fin : B = lineFreeFactor x := by
    rw [← hB_cof, hA_fin, lineFreeFactor_def]
  exact ⟨hA_fin, hB_fin⟩

/-- Same-universe specialization of `hilbertFactor_unique_fibers` in terms of `zBarFiber` and
`zFiber`. -/
theorem hilbertFactor_unique_fibers_sameUniv {X Y' H' : Type u} [MetricSpace X]
    [CompleteSpace X] [MetricSpace Y'] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] (hY' : HasNoSplittingLines Y') (I' : X ≃ᵢ WithLp 2 (Y' × H')) (x : X) :
    zBarFiber I' x = maximalHilbertFactor x ∧ zFiber I' x = lineFreeFactor x := by
  rw [zBarFiber_def, zFiber_def]
  exact hilbertFactor_unique_fibers hY' I' x

/-- Uniqueness of the Hilbert-factor decomposition up to isometric equivalence of the line-free
factors and linear isometric equivalence of the Hilbert space factors across arbitrary
universes. -/
theorem hilbertFactor_unique_equiv {X : Type u} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {Y₁ : Type v₁} {H₁ : Type w₁} {Y₂ : Type v₂} {H₂ : Type w₂}
    [MetricSpace Y₁] [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [MetricSpace Y₂] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (hY₁ : HasNoSplittingLines Y₁) (hY₂ : HasNoSplittingLines Y₂)
    (I₁ : X ≃ᵢ WithLp 2 (Y₁ × H₁)) (I₂ : X ≃ᵢ WithLp 2 (Y₂ × H₂)) :
    Nonempty (Y₁ ≃ᵢ Y₂) ∧ Nonempty (H₁ ≃ᵢ H₂) ∧ Nonempty (H₁ ≃ₗᵢ[ℝ] H₂) := by
  let x : X := Classical.arbitrary X
  obtain ⟨hA₁, hB₁⟩ := hilbertFactor_unique_fibers hY₁ I₁ x
  obtain ⟨hA₂, hB₂⟩ := hilbertFactor_unique_fibers hY₂ I₂ x
  let eY : Y₁ ≃ᵢ Y₂ :=
    ((zFiberEquiv I₁ x).symm.trans (subtypeIsometryEquivCongr (hB₁.trans hB₂.symm))).trans
      (zFiberEquiv I₂ x)
  let eH : H₁ ≃ᵢ H₂ :=
    ((zBarFiberEquiv I₁ x).symm.trans (subtypeIsometryEquivCongr (hA₁.trans hA₂.symm))).trans
      (zBarFiberEquiv I₂ x)
  let f : H₁ → H₂ := fun v ↦ eH v - eH 0
  have hf_iso : Isometry f := Isometry.of_dist_eq fun u v ↦ by
    change dist (eH u - eH 0) (eH v - eH 0) = dist u v
    rw [dist_sub_right, eH.dist_eq]
  have hf0 : f 0 = 0 := sub_self (eH 0)
  obtain ⟨_, hadd, hsmul⟩ := isometry_realLinear_of_map_zero hf_iso hf0
  let eHlin : H₁ ≃ₗᵢ[ℝ] H₂ :=
    { toFun := f
      invFun := fun w ↦ eH.symm (w + eH 0)
      left_inv := fun v ↦ by simp [f]
      right_inv := fun w ↦ by simp [f]
      map_add' := hadd
      map_smul' := hsmul
      norm_map' := fun v ↦ by
        change ‖f v‖ = ‖v‖
        rw [← dist_zero_right (f v), ← hf0, hf_iso.dist_eq, dist_zero_right] }
  exact ⟨⟨eY⟩, ⟨eH⟩, ⟨eHlin⟩⟩

/-- Uniqueness of the line-free factor up to isometric equivalence across arbitrary universes,
without requiring `[Nonempty X]`. -/
theorem hilbertFactor_unique_lineFree_equiv {X : Type u} [MetricSpace X] [CompleteSpace X]
    {Y₁ : Type v₁} {H₁ : Type w₁} {Y₂ : Type v₂} {H₂ : Type w₂}
    [MetricSpace Y₁] [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [MetricSpace Y₂] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (hY₁ : HasNoSplittingLines Y₁) (hY₂ : HasNoSplittingLines Y₂)
    (I₁ : X ≃ᵢ WithLp 2 (Y₁ × H₁)) (I₂ : X ≃ᵢ WithLp 2 (Y₂ × H₂)) :
    Nonempty (Y₁ ≃ᵢ Y₂) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · have hEmptyY₁ : IsEmpty Y₁ :=
      ⟨fun y ↦ hEmpty.false (I₁.symm (WithLp.toLp 2 (y, (0 : H₁))))⟩
    have hEmptyY₂ : IsEmpty Y₂ :=
      ⟨fun y ↦ hEmpty.false (I₂.symm (WithLp.toLp 2 (y, (0 : H₂))))⟩
    exact ⟨{
      toFun := fun y ↦ hEmptyY₁.elim y
      invFun := fun y ↦ hEmptyY₂.elim y
      left_inv := fun y ↦ hEmptyY₁.elim y
      right_inv := fun y ↦ hEmptyY₂.elim y
      isometry_toFun := Isometry.of_dist_eq fun y _ ↦ hEmptyY₁.elim y }⟩
  · exact (hilbertFactor_unique_equiv hY₁ hY₂ I₁ I₂).1

end MainTheorem

/-! ### Canonical isomorphism of the isometry group -/

section IsometryGroup

universe u v w

variable {X : Type u} [MetricSpace X] [CompleteSpace X]
variable {Y : Type v} {H : Type w} [MetricSpace Y] [NormedAddCommGroup H]
variable [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every self-isometry of a complete metric space $X \simeq_i Y \times_{\ell^2} H$ with $Y$
line-free and $H$ Hilbert splits diagonally across the two factors. -/
theorem isometry_splits_of_hasNoSplittingLines
    (hY : HasNoSplittingLines Y) (I : X ≃ᵢ WithLp 2 (Y × H)) (φ : X ≃ᵢ X) :
    ∃ (φY : Y ≃ᵢ Y) (φH : H ≃ᵢ H),
      ∀ (y : Y) (h : H),
        I (φ (I.symm (WithLp.toLp 2 (y, h)))) = WithLp.toLp 2 (φY y, φH h) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · refine ⟨IsometryEquiv.refl Y, IsometryEquiv.refl H, fun y h ↦ ?_⟩
    exact False.elim (hEmpty.false (I.symm (WithLp.toLp 2 (y, h))))
  have hfst_indep : ∀ (y : Y) (h h' : H),
      (I (φ (I.symm (WithLp.toLp 2 (y, h))))).fst =
        (I (φ (I.symm (WithLp.toLp 2 (y, h'))))).fst := by
    intro y h h'
    let x := I.symm (WithLp.toLp 2 (y, h'))
    let z := I.symm (WithLp.toLp 2 (y, h))
    have h1 := (hilbertFactor_unique_fibers hY I x).1
    have h2 := (hilbertFactor_unique_fibers hY (φ.trans I) x).1
    have hEq : {w : X | (I (φ w)).fst = (I (φ x)).fst} = {w : X | (I w).fst = (I x).fst} := by
      exact h2.trans h1.symm
    have hz_rhs : z ∈ {w : X | (I w).fst = (I x).fst} := by
      simp [z, x]
    have hz_lhs : z ∈ {w : X | (I (φ w)).fst = (I (φ x)).fst} := hEq ▸ hz_rhs
    exact hz_lhs
  have hsnd_indep : ∀ (y y' : Y) (h : H),
      (I (φ (I.symm (WithLp.toLp 2 (y, h))))).snd =
        (I (φ (I.symm (WithLp.toLp 2 (y', h))))).snd := by
    intro y y' h
    let x := I.symm (WithLp.toLp 2 (y', h))
    let z := I.symm (WithLp.toLp 2 (y, h))
    have h1 := (hilbertFactor_unique_fibers hY I x).2
    have h2 := (hilbertFactor_unique_fibers hY (φ.trans I) x).2
    have hEq : {w : X | (I (φ w)).snd = (I (φ x)).snd} = {w : X | (I w).snd = (I x).snd} := by
      exact h2.trans h1.symm
    have hz_rhs : z ∈ {w : X | (I w).snd = (I x).snd} := by
      simp [z, x]
    have hz_lhs : z ∈ {w : X | (I (φ w)).snd = (I (φ x)).snd} := hEq ▸ hz_rhs
    exact hz_lhs
  have hinv_fst : ∀ (y : Y) (h h' : H),
      (I (φ.symm (I.symm (WithLp.toLp 2 (y, h))))).fst =
        (I (φ.symm (I.symm (WithLp.toLp 2 (y, h'))))).fst := by
    intro y h h'
    let x := I.symm (WithLp.toLp 2 (y, h'))
    let z := I.symm (WithLp.toLp 2 (y, h))
    have h1 := (hilbertFactor_unique_fibers hY I x).1
    have h2 := (hilbertFactor_unique_fibers hY (φ.symm.trans I) x).1
    have hEq : {w : X | (I (φ.symm w)).fst = (I (φ.symm x)).fst} =
        {w : X | (I w).fst = (I x).fst} := h2.trans h1.symm
    have hz_rhs : z ∈ {w : X | (I w).fst = (I x).fst} := by
      simp [z, x]
    have hz_lhs : z ∈ {w : X | (I (φ.symm w)).fst = (I (φ.symm x)).fst} := hEq ▸ hz_rhs
    exact hz_lhs
  have hinv_snd : ∀ (y y' : Y) (h : H),
      (I (φ.symm (I.symm (WithLp.toLp 2 (y, h))))).snd =
        (I (φ.symm (I.symm (WithLp.toLp 2 (y', h))))).snd := by
    intro y y' h
    let x := I.symm (WithLp.toLp 2 (y', h))
    let z := I.symm (WithLp.toLp 2 (y, h))
    have h1 := (hilbertFactor_unique_fibers hY I x).2
    have h2 := (hilbertFactor_unique_fibers hY (φ.symm.trans I) x).2
    have hEq : {w : X | (I (φ.symm w)).snd = (I (φ.symm x)).snd} =
        {w : X | (I w).snd = (I x).snd} := h2.trans h1.symm
    have hz_rhs : z ∈ {w : X | (I w).snd = (I x).snd} := by
      simp [z, x]
    have hz_lhs : z ∈ {w : X | (I (φ.symm w)).snd = (I (φ.symm x)).snd} := hEq ▸ hz_rhs
    exact hz_lhs
  let y₀ : Y := (I hNe.some).fst
  let fY : Y → Y := fun y ↦ (I (φ (I.symm (WithLp.toLp 2 (y, (0 : H)))))).fst
  let gY : Y → Y := fun y ↦ (I (φ.symm (I.symm (WithLp.toLp 2 (y, (0 : H)))))).fst
  let fH : H → H := fun h ↦ (I (φ (I.symm (WithLp.toLp 2 (y₀, h))))).snd
  let gH : H → H := fun h ↦ (I (φ.symm (I.symm (WithLp.toLp 2 (y₀, h))))).snd
  have hsplit : ∀ (y : Y) (h : H),
      I (φ (I.symm (WithLp.toLp 2 (y, h)))) = WithLp.toLp 2 (fY y, fH h) := fun y h ↦
    eq_of_withLp_fst_snd (hfst_indep y h 0) (hsnd_indep y y₀ h)
  have hsplit_inv : ∀ (y : Y) (h : H),
      I (φ.symm (I.symm (WithLp.toLp 2 (y, h)))) = WithLp.toLp 2 (gY y, gH h) := fun y h ↦
    eq_of_withLp_fst_snd (hinv_fst y h 0) (hinv_snd y y₀ h)
  have hfY_iso : Isometry fY := Isometry.of_dist_eq fun y₁ y₂ ↦ by
    have hsq : dist (fY y₁) (fY y₂) ^ 2 = dist y₁ y₂ ^ 2 := by
      have h1 := dist_sq_withLp_two
        (I (φ (I.symm (WithLp.toLp 2 (y₁, (0 : H))))))
        (I (φ (I.symm (WithLp.toLp 2 (y₂, (0 : H))))))
      rw [I.dist_eq, φ.dist_eq, I.symm.dist_eq, dist_sq_withLp_two] at h1
      simp only [hsplit, WithLp.toLp_fst, WithLp.toLp_snd, dist_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1
      exact h1.symm
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hfH_iso : Isometry fH := Isometry.of_dist_eq fun h₁ h₂ ↦ by
    have hsq : dist (fH h₁) (fH h₂) ^ 2 = dist h₁ h₂ ^ 2 := by
      have h1 := dist_sq_withLp_two
        (I (φ (I.symm (WithLp.toLp 2 (y₀, h₁)))))
        (I (φ (I.symm (WithLp.toLp 2 (y₀, h₂)))))
      rw [I.dist_eq, φ.dist_eq, I.symm.dist_eq, dist_sq_withLp_two] at h1
      simp only [hsplit, WithLp.toLp_fst, WithLp.toLp_snd, dist_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h1
      exact h1.symm
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hgfY : ∀ y : Y, gY (fY y) = y := fun y ↦ by
    have h := hsplit_inv (fY y) (fH 0)
    rw [← hsplit y 0, I.symm_apply_apply, φ.symm_apply_apply, I.apply_symm_apply] at h
    exact congrArg WithLp.fst h.symm
  have hfgY : ∀ y : Y, fY (gY y) = y := fun y ↦ by
    have h := hsplit (gY y) (gH 0)
    rw [← hsplit_inv y 0, I.symm_apply_apply, φ.apply_symm_apply, I.apply_symm_apply] at h
    exact congrArg WithLp.fst h.symm
  have hgfH : ∀ h : H, gH (fH h) = h := fun h ↦ by
    have h' := hsplit_inv (fY y₀) (fH h)
    rw [← hsplit y₀ h, I.symm_apply_apply, φ.symm_apply_apply, I.apply_symm_apply] at h'
    exact congrArg WithLp.snd h'.symm
  have hfgH : ∀ h : H, fH (gH h) = h := fun h ↦ by
    have h' := hsplit (gY y₀) (gH h)
    rw [← hsplit_inv y₀ h, I.symm_apply_apply, φ.apply_symm_apply, I.apply_symm_apply] at h'
    exact congrArg WithLp.snd h'.symm
  exact ⟨⟨⟨fY, gY, hgfY, hfgY⟩, hfY_iso⟩, ⟨⟨fH, gH, hgfH, hfgH⟩, hfH_iso⟩, hsplit⟩

private noncomputable def splitIsometryFst (hY : HasNoSplittingLines Y)
    (I : X ≃ᵢ WithLp 2 (Y × H)) (φ : X ≃ᵢ X) : Y ≃ᵢ Y :=
  Classical.choose (isometry_splits_of_hasNoSplittingLines hY I φ)

private noncomputable def splitIsometrySnd (hY : HasNoSplittingLines Y)
    (I : X ≃ᵢ WithLp 2 (Y × H)) (φ : X ≃ᵢ X) : H ≃ᵢ H :=
  Classical.choose (Classical.choose_spec (isometry_splits_of_hasNoSplittingLines hY I φ))

private lemma splitIsometry_spec (hY : HasNoSplittingLines Y)
    (I : X ≃ᵢ WithLp 2 (Y × H)) (φ : X ≃ᵢ X) (y : Y) (h : H) :
    I (φ (I.symm (WithLp.toLp 2 (y, h)))) =
      WithLp.toLp 2 (splitIsometryFst hY I φ y, splitIsometrySnd hY I φ h) :=
  Classical.choose_spec
    (Classical.choose_spec (isometry_splits_of_hasNoSplittingLines hY I φ)) y h

variable [Nonempty X]

private lemma splitIsometry_unique (hY : HasNoSplittingLines Y)
    (I : X ≃ᵢ WithLp 2 (Y × H)) (φ : X ≃ᵢ X) {eY : Y ≃ᵢ Y} {eH : H ≃ᵢ H}
    (he : ∀ (y : Y) (h : H),
      I (φ (I.symm (WithLp.toLp 2 (y, h)))) = WithLp.toLp 2 (eY y, eH h)) :
    eY = splitIsometryFst hY I φ ∧ eH = splitIsometrySnd hY I φ := by
  have hy₀ : Y := (I (Classical.arbitrary X)).fst
  constructor
  · ext y
    have h1 := he y 0
    rw [splitIsometry_spec hY I φ y 0] at h1
    exact (congrArg WithLp.fst h1).symm
  · ext h
    have h1 := he hy₀ h
    rw [splitIsometry_spec hY I φ hy₀ h] at h1
    exact (congrArg WithLp.snd h1).symm

/-- Canonical group isomorphism $\mathrm{Iso}(X) \simeq^* \mathrm{Iso}(Y) \times \mathrm{Iso}(H)$
induced by an isometric product decomposition $I : X \simeq_i Y \times_{\ell^2} H$ where $Y$ has no
splitting lines and $H$ is a real Hilbert space. -/
noncomputable def isometryGroupProdMulEquiv (hY : HasNoSplittingLines Y)
    (I : X ≃ᵢ WithLp 2 (Y × H)) : (X ≃ᵢ X) ≃* (Y ≃ᵢ Y) × (H ≃ᵢ H) where
  toFun φ := (splitIsometryFst hY I φ, splitIsometrySnd hY I φ)
  invFun e := I.trans ((IsometryEquiv.withLpProdCongr 2 e.1 e.2).trans I.symm)
  left_inv φ := by
    ext p
    have hsp := splitIsometry_spec hY I φ (I p).fst (I p).snd
    have hIp : WithLp.toLp 2 ((I p).fst, (I p).snd) = I p := eq_of_withLp_fst_snd rfl rfl
    rw [hIp, I.symm_apply_apply] at hsp
    change I.symm (WithLp.toLp 2
      (splitIsometryFst hY I φ (I p).fst, splitIsometrySnd hY I φ (I p).snd)) = φ p
    rw [← hsp, I.symm_apply_apply]
  right_inv e := by
    have he : ∀ (y : Y) (h : H),
        I ((I.trans ((IsometryEquiv.withLpProdCongr 2 e.1 e.2).trans I.symm))
          (I.symm (WithLp.toLp 2 (y, h)))) = WithLp.toLp 2 (e.1 y, e.2 h) := fun y h ↦ by
      simp
    obtain ⟨h1, h2⟩ := splitIsometry_unique hY I _ he
    exact Prod.ext h1.symm h2.symm
  map_mul' φ₁ φ₂ := by
    have he : ∀ (y : Y) (h : H),
        I ((φ₁ * φ₂) (I.symm (WithLp.toLp 2 (y, h)))) =
          WithLp.toLp 2 ((splitIsometryFst hY I φ₁ * splitIsometryFst hY I φ₂) y,
            (splitIsometrySnd hY I φ₁ * splitIsometrySnd hY I φ₂) h) := fun y h ↦ by
      rw [IsometryEquiv.mul_apply]
      calc
        I (φ₁ (φ₂ (I.symm (WithLp.toLp 2 (y, h)))))
            = I (φ₁ (I.symm (I (φ₂ (I.symm (WithLp.toLp 2 (y, h))))))) := by
          rw [I.symm_apply_apply]
        _ = I (φ₁ (I.symm (WithLp.toLp 2
              (splitIsometryFst hY I φ₂ y, splitIsometrySnd hY I φ₂ h)))) := by
          rw [splitIsometry_spec hY I φ₂ y h]
        _ = WithLp.toLp 2
              (splitIsometryFst hY I φ₁ (splitIsometryFst hY I φ₂ y),
                splitIsometrySnd hY I φ₁ (splitIsometrySnd hY I φ₂ h)) :=
          splitIsometry_spec hY I φ₁ _ _
        _ = WithLp.toLp 2
              ((splitIsometryFst hY I φ₁ * splitIsometryFst hY I φ₂) y,
                (splitIsometrySnd hY I φ₁ * splitIsometrySnd hY I φ₂) h) := rfl
    obtain ⟨h1, h2⟩ := splitIsometry_unique hY I (φ₁ * φ₂) he
    exact Prod.ext h1.symm h2.symm

/-- Componentwise characterization of `isometryGroupProdMulEquiv`: evaluating the split pair on
$(y, h) \in Y \times H$ recovers the conjugated action of $\varphi$ under $I$. -/
@[simp] theorem isometryGroupProdMulEquiv_apply (hY : HasNoSplittingLines Y)
    (I : X ≃ᵢ WithLp 2 (Y × H)) (φ : X ≃ᵢ X) (y : Y) (h : H) :
    WithLp.toLp 2 ((isometryGroupProdMulEquiv hY I φ).1 y,
        (isometryGroupProdMulEquiv hY I φ).2 h) =
      I (φ (I.symm (WithLp.toLp 2 (y, h)))) :=
  (splitIsometry_spec hY I φ y h).symm

/-- First coordinate action of `isometryGroupProdMulEquiv hY I φ` on $Y$. -/
theorem isometryGroupProdMulEquiv_apply_fst (hY : HasNoSplittingLines Y)
    (I : X ≃ᵢ WithLp 2 (Y × H)) (φ : X ≃ᵢ X) (y : Y) (h : H) :
    (isometryGroupProdMulEquiv hY I φ).1 y =
      (I (φ (I.symm (WithLp.toLp 2 (y, h))))).fst :=
  congrArg WithLp.fst (isometryGroupProdMulEquiv_apply hY I φ y h)

/-- Second coordinate action of `isometryGroupProdMulEquiv hY I φ` on $H$. -/
theorem isometryGroupProdMulEquiv_apply_snd (hY : HasNoSplittingLines Y)
    (I : X ≃ᵢ WithLp 2 (Y × H)) (φ : X ≃ᵢ X) (y : Y) (h : H) :
    (isometryGroupProdMulEquiv hY I φ).2 h =
      (I (φ (I.symm (WithLp.toLp 2 (y, h))))).snd :=
  congrArg WithLp.snd (isometryGroupProdMulEquiv_apply hY I φ y h)

/-- Action of `I (φ p)` in terms of `isometryGroupProdMulEquiv hY I φ`. -/
theorem isometryGroupProdMulEquiv_apply_eval (hY : HasNoSplittingLines Y)
    (I : X ≃ᵢ WithLp 2 (Y × H)) (φ : X ≃ᵢ X) (p : X) :
    I (φ p) = WithLp.toLp 2
      ((isometryGroupProdMulEquiv hY I φ).1 (I p).fst,
        (isometryGroupProdMulEquiv hY I φ).2 (I p).snd) := by
  have h := (isometryGroupProdMulEquiv_apply hY I φ (I p).fst (I p).snd).symm
  have hIp : WithLp.toLp 2 ((I p).fst, (I p).snd) = I p := eq_of_withLp_fst_snd rfl rfl
  rwa [hIp, I.symm_apply_apply] at h

/-- Evaluation of the inverse `(isometryGroupProdMulEquiv hY I).symm` at $p \in X$. -/
@[simp] theorem isometryGroupProdMulEquiv_symm_apply (hY : HasNoSplittingLines Y)
    (I : X ≃ᵢ WithLp 2 (Y × H)) (e : (Y ≃ᵢ Y) × (H ≃ᵢ H)) (p : X) :
    (isometryGroupProdMulEquiv hY I).symm e p =
      I.symm (WithLp.toLp 2 (e.1 (I p).fst, e.2 (I p).snd)) := by rfl

/-- Conjugation formula for `(isometryGroupProdMulEquiv hY I).symm e`. -/
theorem isometryGroupProdMulEquiv_symm_eq (hY : HasNoSplittingLines Y)
    (I : X ≃ᵢ WithLp 2 (Y × H)) (e : (Y ≃ᵢ Y) × (H ≃ᵢ H)) :
    (isometryGroupProdMulEquiv hY I).symm e =
      I.trans ((IsometryEquiv.withLpProdCongr 2 e.1 e.2).trans I.symm) := by rfl

/-- Canonical topological group isomorphism
$\mathrm{Iso}(X) \simeq_t^* \mathrm{Iso}(Y) \times \mathrm{Iso}(H)$ for the compact-open
(pointwise-convergence) topology on isometry groups. -/
noncomputable def isometryGroupProdContinuousMulEquiv (hY : HasNoSplittingLines Y)
    (I : X ≃ᵢ WithLp 2 (Y × H)) : (X ≃ᵢ X) ≃ₜ* (Y ≃ᵢ Y) × (H ≃ᵢ H) where
  toMulEquiv := isometryGroupProdMulEquiv hY I
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · rw [IsometryEquiv.continuous_iff]
      intro y
      let p₀ : X := I.symm (WithLp.toLp 2 (y, (0 : H)))
      have heq : (fun φ : X ≃ᵢ X ↦ (isometryGroupProdMulEquiv hY I φ).1 y) =
          (fun φ : X ≃ᵢ X ↦ (I (φ p₀)).fst) := funext fun φ ↦
        isometryGroupProdMulEquiv_apply_fst hY I φ y 0
      change Continuous (fun φ : X ≃ᵢ X ↦ (isometryGroupProdMulEquiv hY I φ).1 y)
      rw [heq]
      exact (WithLp.continuous_fst 2 Y H).comp
        (I.continuous.comp ((IsometryEquiv.continuous_iff.mp continuous_id) p₀))
    · rw [IsometryEquiv.continuous_iff]
      intro h
      let y₀ : Y := (I (Classical.arbitrary X)).fst
      let q₀ : X := I.symm (WithLp.toLp 2 (y₀, h))
      have heq : (fun φ : X ≃ᵢ X ↦ (isometryGroupProdMulEquiv hY I φ).2 h) =
          (fun φ : X ≃ᵢ X ↦ (I (φ q₀)).snd) := funext fun φ ↦
        isometryGroupProdMulEquiv_apply_snd hY I φ y₀ h
      change Continuous (fun φ : X ≃ᵢ X ↦ (isometryGroupProdMulEquiv hY I φ).2 h)
      rw [heq]
      exact (WithLp.continuous_snd 2 Y H).comp
        (I.continuous.comp ((IsometryEquiv.continuous_iff.mp continuous_id) q₀))
  continuous_invFun := by
    rw [IsometryEquiv.continuous_iff]
    intro p
    change Continuous (fun e : (Y ≃ᵢ Y) × (H ≃ᵢ H) ↦
      I.symm (WithLp.toLp 2 (e.1 (I p).fst, e.2 (I p).snd)))
    have h1 : Continuous (fun e : (Y ≃ᵢ Y) × (H ≃ᵢ H) ↦ e.1 (I p).fst) :=
      (IsometryEquiv.continuous_iff.mp continuous_fst) (I p).fst
    have h2 : Continuous (fun e : (Y ≃ᵢ Y) × (H ≃ᵢ H) ↦ e.2 (I p).snd) :=
      (IsometryEquiv.continuous_iff.mp continuous_snd) (I p).snd
    exact I.symm.continuous.comp ((WithLp.prod_continuous_toLp 2 Y H).comp (h1.prodMk h2))

/-- The underlying group isomorphism of `isometryGroupProdContinuousMulEquiv hY I` is
`isometryGroupProdMulEquiv hY I`. -/
theorem toMulEquiv_isometryGroupProdContinuousMulEquiv (hY : HasNoSplittingLines Y)
    (I : X ≃ᵢ WithLp 2 (Y × H)) :
    (isometryGroupProdContinuousMulEquiv hY I).toMulEquiv = isometryGroupProdMulEquiv hY I := by
  rfl

/-- Coercion of `isometryGroupProdContinuousMulEquiv hY I` to a `MulEquiv` agrees with
`isometryGroupProdMulEquiv hY I`. -/
@[simp] theorem coe_isometryGroupProdContinuousMulEquiv (hY : HasNoSplittingLines Y)
    (I : X ≃ᵢ WithLp 2 (Y × H)) :
    ((isometryGroupProdContinuousMulEquiv hY I : (X ≃ᵢ X) ≃* (Y ≃ᵢ Y) × (H ≃ᵢ H))) =
      isometryGroupProdMulEquiv hY I := by
  rfl

/-- Evaluation of `isometryGroupProdContinuousMulEquiv hY I` agrees with
`isometryGroupProdMulEquiv hY I`. -/
@[simp] theorem isometryGroupProdContinuousMulEquiv_apply (hY : HasNoSplittingLines Y)
    (I : X ≃ᵢ WithLp 2 (Y × H)) (φ : X ≃ᵢ X) :
    isometryGroupProdContinuousMulEquiv hY I φ = isometryGroupProdMulEquiv hY I φ := by
  rfl

/-- Inverse evaluation of `isometryGroupProdContinuousMulEquiv hY I` agrees with
`(isometryGroupProdMulEquiv hY I).symm`. -/
@[simp] theorem isometryGroupProdContinuousMulEquiv_symm_apply (hY : HasNoSplittingLines Y)
    (I : X ≃ᵢ WithLp 2 (Y × H)) (e : (Y ≃ᵢ Y) × (H ≃ᵢ H)) :
    (isometryGroupProdContinuousMulEquiv hY I).symm e =
      (isometryGroupProdMulEquiv hY I).symm e := by
  rfl

end IsometryGroup

/-! ### Non-vacuity witness and 0-dimensional boundary counterexample -/

section Examples

/-- The closed unit interval $[0, 1] \subseteq \mathbb{R}$ contains no splitting lines. -/
theorem hasNoSplittingLines_unitInterval : HasNoSplittingLines ↥(Set.Icc (0 : ℝ) 1) := by
  refine hasNoSplittingLines_of_bounded ⟨1, fun y₁ y₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq]
  have hy₁0 : 0 ≤ y₁.1 := y₁.2.1
  have hy₁1 : y₁.1 ≤ 1 := y₁.2.2
  have hy₂0 : 0 ≤ y₂.1 := y₂.2.1
  have hy₂1 : y₂.1 ≤ 1 := y₂.2.2
  rw [abs_le]
  constructor <;> linarith

/-- Non-vacuity witness on $X = [0, 1] \times_{\ell^2} \mathbb{R}^2$: $X$ is complete and
nonempty, $[0, 1]$ has no splitting lines, both factors `maximalHilbertFactor x` and
`lineFreeFactor x` are non-singleton, and `maximalHilbertFactor x` equals the union of all
splitting lines through $x$. -/
theorem nonvacuous_hilbertFactor_witness :
    let X := WithLp 2 (↥(Set.Icc (0 : ℝ) 1) × EuclideanSpace ℝ (Fin 2))
    let x : X := WithLp.toLp 2 (⟨0, by norm_num⟩, 0)
    CompleteSpace X ∧ Nonempty X ∧ HasNoSplittingLines ↥(Set.Icc (0 : ℝ) 1) ∧
      maximalHilbertFactor x ≠ {x} ∧ lineFreeFactor x ≠ {x} ∧
      maximalHilbertFactor x = ⋃₀ {ℓ : Set X | x ∈ ℓ ∧ IsSplittingLine ℓ} := by
  intro X x
  have hCompl : CompleteSpace X := inferInstance
  have hNe : Nonempty X := ⟨x⟩
  have hNoLines : HasNoSplittingLines ↥(Set.Icc (0 : ℝ) 1) := hasNoSplittingLines_unitInterval
  obtain ⟨hH, hY⟩ := hilbertFactor_unique_fibers hNoLines (IsometryEquiv.refl X) x
  have hH_ne : maximalHilbertFactor x ≠ {x} := by
    intro hsing
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let p : X := WithLp.toLp 2 (⟨0, by norm_num⟩, v)
    have hp_mem : p ∈ maximalHilbertFactor x := by
      rw [← hH]
      rfl
    rw [hsing, Set.mem_singleton_iff] at hp_mem
    have hv0 : v 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := by
      have hsnd := congrArg (fun z : X ↦ z.snd 0) hp_mem
      exact hsnd
    simp [v] at hv0
  have hY_ne : lineFreeFactor x ≠ {x} := by
    intro hsing
    let q : X := WithLp.toLp 2 (⟨1, by norm_num⟩, (0 : EuclideanSpace ℝ (Fin 2)))
    have hq_mem : q ∈ lineFreeFactor x := by
      rw [← hY]
      rfl
    rw [hsing, Set.mem_singleton_iff] at hq_mem
    have hq0 : (1 : ℝ) = 0 := by
      have hfst := congrArg (fun z : X ↦ z.fst.1) hq_mem
      exact hfst
    norm_num at hq0
  have hUnion : maximalHilbertFactor x = ⋃₀ {ℓ : Set X | x ∈ ℓ ∧ IsSplittingLine ℓ} :=
    maximalHilbertFactor_eq_sUnion_splittingLines_of_ne_singleton x hH_ne
  exact ⟨hCompl, hNe, hNoLines, hH_ne, hY_ne, hUnion⟩

/-- Zero-dimensional boundary counterexample on $X = [0, 1]$: although $X$ is complete, nonempty,
and nontrivial with no splitting lines, `maximalHilbertFactor x = {x}` while the union of all
splitting lines through $x$ is $\emptyset$, so the unadjusted union identity fails when the
Hilbert factor is $0$-dimensional. -/
theorem zero_dim_splittingLines_union_counterexample :
    let X := ↥(Set.Icc (0 : ℝ) 1)
    let x : X := ⟨0, by norm_num⟩
    CompleteSpace X ∧ Nonempty X ∧ Nontrivial X ∧ HasNoSplittingLines X ∧
      maximalHilbertFactor x = {x} ∧
      ⋃₀ {ℓ : Set X | x ∈ ℓ ∧ IsSplittingLine ℓ} = ∅ ∧
      maximalHilbertFactor x ≠ ⋃₀ {ℓ : Set X | x ∈ ℓ ∧ IsSplittingLine ℓ} := by
  intro X x
  have hCompl : CompleteSpace X := inferInstance
  have hNe : Nonempty X := ⟨x⟩
  have hNontriv : Nontrivial X := ⟨⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by simp⟩⟩
  have hNoLines : HasNoSplittingLines X := hasNoSplittingLines_unitInterval
  have hEmptySet : {ℓ : Set X | x ∈ ℓ ∧ IsSplittingLine ℓ} = ∅ := by
    ext ℓ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _
    exact hasNoSplittingLines_iff.mp hNoLines ℓ
  have hUnionEmpty : ⋃₀ {ℓ : Set X | x ∈ ℓ ∧ IsSplittingLine ℓ} = ∅ := by
    rw [hEmptySet, Set.sUnion_empty]
  have hMaxSing : maximalHilbertFactor x = {x} := by
    rw [maximalHilbertFactor_eq_insert_sUnion_splittingLines x, hUnionEmpty]
    simp
  have hNeq : maximalHilbertFactor x ≠ ⋃₀ {ℓ : Set X | x ∈ ℓ ∧ IsSplittingLine ℓ} := by
    rw [hMaxSing, hUnionEmpty]
    exact Set.singleton_ne_empty x
  exact ⟨hCompl, hNe, hNontriv, hNoLines, hMaxSing, hUnionEmpty, hNeq⟩

/-- Empty-space boundary counterexample on $X = \emptyset$: `Empty` is a complete metric space with
no splitting lines and decomposes isometrically as $\emptyset \times_{\ell^2} H$ for every real
Hilbert space $H$. Consequently, uniqueness of the Hilbert factor up to isometric equivalence and
the isometry-group splitting $(X \simeq_i X) \simeq^* (Y \simeq_i Y) \times (H \simeq_i H)$ both
fail when $X = \emptyset$, witnessing the mathematical necessity of the `[Nonempty X]`
assumption. -/
theorem empty_hilbertFactor_unique_and_isometryGroup_counterexample :
    CompleteSpace Empty ∧ HasNoSplittingLines Empty ∧
      Nonempty (Empty ≃ᵢ WithLp 2 (Empty × PUnit.{1})) ∧
      Nonempty (Empty ≃ᵢ WithLp 2 (Empty × ℝ)) ∧
      ¬ Nonempty (PUnit.{1} ≃ᵢ ℝ) ∧ ¬ Nonempty (PUnit.{1} ≃ₗᵢ[ℝ] ℝ) ∧
      ¬ Nonempty ((Empty ≃ᵢ Empty) ≃* (Empty ≃ᵢ Empty) × (ℝ ≃ᵢ ℝ)) ∧
      ¬ Nonempty ((Empty ≃ᵢ Empty) ≃ₜ* (Empty ≃ᵢ Empty) × (ℝ ≃ᵢ ℝ)) := by
  have hCompl : CompleteSpace Empty := inferInstance
  have hNoLines : HasNoSplittingLines Empty := by
    rw [hasNoSplittingLines_iff]
    intro ℓ hℓ
    obtain ⟨x, _⟩ := hℓ.isLine.nonempty
    exact Empty.elim x
  have hI₁ : Nonempty (Empty ≃ᵢ WithLp 2 (Empty × PUnit.{1})) :=
    ⟨{ toFun := Empty.elim
       invFun := fun p ↦ Empty.elim p.fst
       left_inv := fun x ↦ Empty.elim x
       right_inv := fun p ↦ Empty.elim p.fst
       isometry_toFun := Isometry.of_dist_eq fun x _ ↦ Empty.elim x }⟩
  have hI₂ : Nonempty (Empty ≃ᵢ WithLp 2 (Empty × ℝ)) :=
    ⟨{ toFun := Empty.elim
       invFun := fun p ↦ Empty.elim p.fst
       left_inv := fun x ↦ Empty.elim x
       right_inv := fun p ↦ Empty.elim p.fst
       isometry_toFun := Isometry.of_dist_eq fun x _ ↦ Empty.elim x }⟩
  have hnotIso : ¬ Nonempty (PUnit.{1} ≃ᵢ ℝ) := by
    rintro ⟨e⟩
    have h01 : e.symm (0 : ℝ) = e.symm (1 : ℝ) := Subsingleton.elim _ _
    have : (0 : ℝ) = 1 := e.symm.injective h01
    norm_num at this
  have hnotLin : ¬ Nonempty (PUnit.{1} ≃ₗᵢ[ℝ] ℝ) := by
    rintro ⟨e⟩
    exact hnotIso ⟨e.toIsometryEquiv⟩
  have hnotMul : ¬ Nonempty ((Empty ≃ᵢ Empty) ≃* (Empty ≃ᵢ Empty) × (ℝ ≃ᵢ ℝ)) := by
    rintro ⟨e⟩
    let t₁ : ℝ ≃ᵢ ℝ :=
      { toFun := fun r ↦ r + 1
        invFun := fun r ↦ r - 1
        left_inv := fun r ↦ add_sub_cancel_right r 1
        right_inv := fun r ↦ sub_add_cancel r 1
        isometry_toFun := Isometry.of_dist_eq fun r₁ r₂ ↦ by
          simp [Real.dist_eq] }
    have hsub : e.symm (IsometryEquiv.refl Empty, t₁) =
        e.symm (IsometryEquiv.refl Empty, IsometryEquiv.refl ℝ) := by
      ext x
      exact Empty.elim x
    have heq := congrArg (fun φ ↦ (e φ).2 (0 : ℝ)) hsub
    simp only [e.apply_symm_apply] at heq
    change (0 : ℝ) + 1 = (0 : ℝ) at heq
    norm_num at heq
  have hnotCont : ¬ Nonempty ((Empty ≃ᵢ Empty) ≃ₜ* (Empty ≃ᵢ Empty) × (ℝ ≃ᵢ ℝ)) := by
    rintro ⟨e⟩
    exact hnotMul ⟨e.toMulEquiv⟩
  exact ⟨hCompl, hNoLines, hI₁, hI₂, hnotIso, hnotLin, hnotMul, hnotCont⟩

end Examples

end Papers.arxiv_2503_00864
