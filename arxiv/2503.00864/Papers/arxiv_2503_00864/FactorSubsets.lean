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

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import PaperLib.Geometry.Metric.Busemann

/-!
# Factor Subsets, Cofactors, and Splitting Lines in Metric Spaces

This module formalizes metric lines, splitting lines, factor subsets, closest-point projections
onto factor subsets, cofactors, and the intersection-projection decomposition criterion for
factor subsets in arbitrary metric spaces.

## Main declarations

- `Papers.arxiv_2503_00864.IsLine`,
  `Papers.arxiv_2503_00864.isLine_iff_exists_isIsometricLine`: lines in a metric space as
  subsets isometric to $\mathbb{R}$ and equivalence with ranges of isometric lines.
- `Papers.arxiv_2503_00864.IsSplittingLine`,
  `Papers.arxiv_2503_00864.IsSplittingLine.eq_preimage_snd`,
  `Papers.arxiv_2503_00864.IsSplittingLine.of_isometryEquiv`,
  `Papers.arxiv_2503_00864.isSplittingLine_iff_isometryEquiv`: splitting lines in $X$ and
  invariance under isometric equivalences.
- `Papers.arxiv_2503_00864.IsFactorSubset`,
  `Papers.arxiv_2503_00864.isFactorSubset_singleton`,
  `Papers.arxiv_2503_00864.isFactorSubset_univ`,
  `Papers.arxiv_2503_00864.IsFactorSubset.isClosed`,
  `Papers.arxiv_2503_00864.IsFactorSubset.trans`,
  `Papers.arxiv_2503_00864.isSplittingLine_iff_isLine_and_isFactorSubset`: pointed factor subsets,
  closedness, transitivity of factor subsets, and equivalence with splitting lines.
- `Papers.arxiv_2503_00864.factorProj`,
  `Papers.arxiv_2503_00864.IsFactorSubset.existsUnique_closestPoint`,
  `Papers.arxiv_2503_00864.IsFactorSubset.lipschitzWith_one_factorProj`,
  `Papers.arxiv_2503_00864.IsFactorSubset.dist_sq_eq_dist_factorProj_sq_add`: closest-point
  projection $\pi_A : X \to X$ onto a factor subset $A$, $1$-Lipschitz continuity, and the
  Pythagorean distance identity.
- `Papers.arxiv_2503_00864.cofactor`,
  `Papers.arxiv_2503_00864.IsFactorSubset.cofactor`,
  `Papers.arxiv_2503_00864.IsFactorSubset.factorSplittingEquiv`,
  `Papers.arxiv_2503_00864.IsFactorSubset.cofactor_cofactor`,
  `Papers.arxiv_2503_00864.IsFactorSubset.cofactor_anti`: cofactor subset $B = \pi_A^{-1}(x)$,
  canonical isometric splitting $X \simeq_i A \times_{\ell^2} B$, and order-reversing involution
  properties on $\mathcal{F}_x$.
- `Papers.arxiv_2503_00864.zFiber`, `Papers.arxiv_2503_00864.zBarFiber`,
  `Papers.arxiv_2503_00864.projZBarFiber`, `Papers.arxiv_2503_00864.interZFiber`,
  `Papers.arxiv_2503_00864.factorSubsetProdEquiv`,
  `Papers.arxiv_2503_00864.factorSubset_prod_of_disjoint_proj`: direct-product decomposition
  $Y \simeq_i F_x \times_{\ell^2} G_x$ of a factor subset $Y$ under disjoint fiber projections.

## Source correspondence

In `Hilbert.tex`:
- Section 1 (lines 141--145): `IsLine`, `isLine_iff_exists_isIsometricLine`, `IsSplittingLine`,
  `IsSplittingLine.eq_preimage_snd`, `isSplittingLine_iff_isometryEquiv`.
- Section 2 & Subsection 3.1 (lines 190--220): `IsFactorSubset`, `factorProj`, `cofactor`,
  `IsFactorSubset.isClosed`, `IsFactorSubset.existsUnique_closestPoint`,
  `IsFactorSubset.factorSplittingEquiv`, `IsFactorSubset.cofactor_cofactor`,
  `IsFactorSubset.cofactor_anti`, `IsFactorSubset.trans`.
- Subsection 3.2, `\label{lem: factorsubset}` (lines 222--260): `zFiber`, `zBarFiber`,
  `projZBarFiber`, `interZFiber`, `factorSubsetProdEquiv`, `factorSubset_prod_of_disjoint_proj`.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2503_00864

/-! ### Auxiliary lemmas on $\ell^2$ metric products and real isometries -/

section Helpers

private lemma dist_sq_withLp_two {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (u v : WithLp 2 (α × β)) :
    dist u v ^ 2 = dist u.fst v.fst ^ 2 + dist u.snd v.snd ^ 2 := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h1 : dist u v = (dist u.fst v.fst ^ (2 : ℝ) + dist u.snd v.snd ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    simpa using WithLp.prod_dist_eq_add hpos u v
  rw [h1]
  have hnn : 0 ≤ dist u.fst v.fst ^ (2 : ℝ) + dist u.snd v.snd ^ (2 : ℝ) := by positivity
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  norm_cast

private lemma dist_withLp_two {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (u v : WithLp 2 (α × β)) :
    dist u v = √(dist u.fst v.fst ^ 2 + dist u.snd v.snd ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_withLp_two]

private lemma eq_of_withLp_fst_snd {p : ENNReal} {α β : Type*} {u v : WithLp p (α × β)}
    (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v := by
  apply (WithLp.equiv p (α × β)).injective
  exact Prod.ext h1 h2

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

private def uliftIsometryEquiv.{u, v} (α : Type v) [PseudoEMetricSpace α] :
    α ≃ᵢ ULift.{u, v} α where
  toEquiv := Equiv.ulift.symm
  isometry_toFun _ _ := rfl

private lemma surjective_of_isometry_real {f : ℝ → ℝ} (hf : Isometry f) :
    Function.Surjective f := by
  have h1 : |f 1 - f 0| = 1 := by
    simpa [Real.dist_eq] using hf.dist_eq 1 0
  have hsq1 : (f 1 - f 0) ^ 2 = 1 := by
    rw [← sq_abs, h1, one_pow]
  have hform : ∀ t : ℝ, f t = f 0 + (f 1 - f 0) * t := by
    intro t
    have ht0 : (f t - f 0) ^ 2 = t ^ 2 := by
      have hd : |f t - f 0| = |t - 0| := by simpa [Real.dist_eq] using hf.dist_eq t 0
      rw [sub_zero] at hd
      rw [← sq_abs, ← sq_abs t, hd]
    have ht1 : (f t - f 1) ^ 2 = (t - 1) ^ 2 := by
      have hd : |f t - f 1| = |t - 1| := by simpa [Real.dist_eq] using hf.dist_eq t 1
      rw [← sq_abs, ← sq_abs (t - 1), hd]
    have hlin : (f t - f 0) * (f 1 - f 0) = t := by
      linarith [ht0, ht1, hsq1]
    calc
      f t = f 0 + ((f t - f 0) * (f 1 - f 0)) * (f 1 - f 0) := by
        linear_combination -(f t - f 0) * hsq1
      _ = f 0 + (f 1 - f 0) * t := by rw [hlin, mul_comm]
  rcases eq_or_eq_neg_of_abs_eq h1 with hpos | hneg
  · intro y
    refine ⟨y - f 0, ?_⟩
    rw [hform, hpos]
    ring
  · intro y
    refine ⟨f 0 - y, ?_⟩
    rw [hform, hneg]
    ring

end Helpers

/-! ### Metric lines and splitting lines -/

section Lines

universe u

variable {X : Type u} [MetricSpace X]

/-- A subset $\ell \subseteq X$ of a metric space is a line if $\ell$ is isometric to
$\mathbb{R}$. -/
def IsLine (ℓ : Set X) : Prop := Nonempty (↥ℓ ≃ᵢ ℝ)

/-- Definitional unfolding of `IsLine`. -/
theorem isLine_def (ℓ : Set X) : IsLine ℓ = Nonempty (↥ℓ ≃ᵢ ℝ) := (rfl)

/-- Logical characterization of `IsLine`. -/
@[grind =] theorem isLine_iff {ℓ : Set X} : IsLine ℓ ↔ Nonempty (↥ℓ ≃ᵢ ℝ) := Iff.rfl

/-- A subset $\ell \subseteq X$ is a line if and only if it is the range of an isometric
embedding $\gamma : \mathbb{R} \to X$. -/
@[grind =] theorem isLine_iff_exists_isIsometricLine {ℓ : Set X} :
    IsLine ℓ ↔ ∃ γ : ℝ → X, Metric.IsIsometricLine γ ∧ Set.range γ = ℓ := by
  constructor
  · rintro ⟨e⟩
    refine ⟨fun t ↦ (e.symm t : X), ?_, ?_⟩
    · rw [Metric.isIsometricLine_iff_isometry]
      exact isometry_subtype_coe.comp e.symm.isometry
    · ext p
      constructor
      · rintro ⟨t, rfl⟩
        exact (e.symm t).2
      · intro hp
        exact ⟨e ⟨p, hp⟩, congrArg Subtype.val (e.symm_apply_apply ⟨p, hp⟩)⟩
  · rintro ⟨γ, hγ, rfl⟩
    have hiso : Isometry γ := Metric.isIsometricLine_iff_isometry.mp hγ
    exact ⟨hiso.isometryEquivOnRange.symm⟩

/-- Every line in a metric space is nonempty. -/
theorem IsLine.nonempty {ℓ : Set X} (hℓ : IsLine ℓ) : ℓ.Nonempty := by
  obtain ⟨γ, _, rfl⟩ := isLine_iff_exists_isIsometricLine.mp hℓ
  exact ⟨γ 0, 0, rfl⟩

/-- Every line in a metric space is closed (since $\mathbb{R}$ is complete). -/
theorem IsLine.isClosed {ℓ : Set X} (hℓ : IsLine ℓ) : IsClosed ℓ := by
  obtain ⟨γ, hγ, rfl⟩ := isLine_iff_exists_isIsometricLine.mp hℓ
  have hiso : Isometry γ := Metric.isIsometricLine_iff_isometry.mp hγ
  exact hiso.isUniformInducing.isComplete_range.isClosed

/-- Image of a line under an isometric equivalence is a line. -/
theorem IsLine.image_isometryEquiv {X' : Type*} [MetricSpace X'] (Φ : X ≃ᵢ X') {ℓ : Set X}
    (hℓ : IsLine ℓ) : IsLine (Φ '' ℓ) := by
  obtain ⟨γ, hγ, rfl⟩ := isLine_iff_exists_isIsometricLine.mp hℓ
  rw [isLine_iff_exists_isIsometricLine]
  refine ⟨Φ ∘ γ, ?_, Set.range_comp Φ γ⟩
  rw [Metric.isIsometricLine_iff_isometry] at hγ ⊢
  exact Φ.isometry.comp hγ

/-- Preimage of a line under an isometric equivalence is a line. -/
theorem IsLine.preimage_isometryEquiv {X' : Type*} [MetricSpace X'] (Φ : X ≃ᵢ X') {ℓ' : Set X'}
    (hℓ' : IsLine ℓ') : IsLine (Φ ⁻¹' ℓ') := by
  have h := hℓ'.image_isometryEquiv Φ.symm
  rwa [IsometryEquiv.image_symm] at h

/-- Equivalence of `IsLine` across an isometric equivalence. -/
@[simp, grind =] theorem isLine_image_isometryEquiv_iff {X' : Type*} [MetricSpace X']
    (Φ : X ≃ᵢ X') {ℓ : Set X} : IsLine (Φ '' ℓ) ↔ IsLine ℓ :=
  ⟨fun h ↦ by simpa [Set.preimage_image_eq _ Φ.injective] using h.preimage_isometryEquiv Φ,
    fun h ↦ h.image_isometryEquiv Φ⟩

/-- A line $\ell \subseteq X$ is a splitting line if there exist a metric space $Y$, an
isometric equivalence $\Phi : X \simeq_i \mathbb{R} \times_{\ell^2} Y$, and a point $y_0 \in Y$
such that the $Y$-projection of $\Phi(\ell)$ is $\{y_0\}$. -/
def IsSplittingLine (ℓ : Set X) : Prop :=
  IsLine ℓ ∧ ∃ (Y : Type u) (_ : MetricSpace Y) (Φ : X ≃ᵢ WithLp 2 (ℝ × Y)) (y₀ : Y),
    ∀ p ∈ ℓ, (Φ p).snd = y₀

/-- Definitional unfolding of `IsSplittingLine`. -/
theorem isSplittingLine_def (ℓ : Set X) :
    IsSplittingLine ℓ = (IsLine ℓ ∧ ∃ (Y : Type u) (_ : MetricSpace Y)
      (Φ : X ≃ᵢ WithLp 2 (ℝ × Y)) (y₀ : Y), ∀ p ∈ ℓ, (Φ p).snd = y₀) := (rfl)

/-- Logical characterization of `IsSplittingLine`. -/
@[grind =] theorem isSplittingLine_iff {ℓ : Set X} :
    IsSplittingLine ℓ ↔ IsLine ℓ ∧ ∃ (Y : Type u) (_ : MetricSpace Y)
      (Φ : X ≃ᵢ WithLp 2 (ℝ × Y)) (y₀ : Y), ∀ p ∈ ℓ, (Φ p).snd = y₀ := Iff.rfl

/-- Every splitting line is a line. -/
theorem IsSplittingLine.isLine {ℓ : Set X} (hℓ : IsSplittingLine ℓ) : IsLine ℓ := hℓ.1

/-- If $\ell \subseteq X$ is a line whose second coordinate under an isometric equivalence
$\Phi : X \simeq_i \mathbb{R} \times_{\ell^2} Y$ is constant equal to $y_0$, then $\ell$ is the
entire fiber $\{p \in X \mid (\Phi(p))_2 = y_0\}$. -/
theorem IsSplittingLine.eq_preimage_snd {ℓ : Set X} (hℓ : IsLine ℓ)
    {Y : Type*} [MetricSpace Y] (Φ : X ≃ᵢ WithLp 2 (ℝ × Y)) (y₀ : Y)
    (hconst : ∀ p ∈ ℓ, (Φ p).snd = y₀) :
    ℓ = {p : X | (Φ p).snd = y₀} := by
  obtain ⟨γ, hγ, rfl⟩ := isLine_iff_exists_isIsometricLine.mp hℓ
  have hf_iso : Isometry (fun t : ℝ ↦ (Φ (γ t)).fst) := by
    rw [isometry_iff_dist_eq]
    intro s t
    have hd : dist (Φ (γ s)) (Φ (γ t)) ^ 2 =
        dist (Φ (γ s)).fst (Φ (γ t)).fst ^ 2 + dist (Φ (γ s)).snd (Φ (γ t)).snd ^ 2 :=
      dist_sq_withLp_two _ _
    have hγst : dist (γ s) (γ t) = |s - t| := Metric.isIsometricLine_iff.mp hγ s t
    rw [hconst (γ s) ⟨s, rfl⟩, hconst (γ t) ⟨t, rfl⟩, dist_self, zero_pow two_ne_zero,
      add_zero, Φ.dist_eq, hγst, ← Real.dist_eq] at hd
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hd.symm
  have hsurj := surjective_of_isometry_real hf_iso
  ext p
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    exact hconst (γ t) ⟨t, rfl⟩
  · intro hp
    obtain ⟨t, ht⟩ := hsurj (Φ p).fst
    refine ⟨t, Φ.injective ?_⟩
    exact eq_of_withLp_fst_snd ht (by rw [hconst (γ t) ⟨t, rfl⟩, hp])

/-- Transporting a splitting line along an isometric equivalence in the same universe. -/
theorem IsSplittingLine.of_isometryEquiv {X' : Type u} [MetricSpace X'] (Ψ : X ≃ᵢ X')
    {ℓ : Set X} (hℓ : IsSplittingLine ℓ) : IsSplittingLine (Ψ '' ℓ) := by
  obtain ⟨hline, Y, hY, Φ, y₀, hconst⟩ := hℓ
  refine ⟨hline.image_isometryEquiv Ψ, Y, hY, Ψ.symm.trans Φ, y₀, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  simpa using hconst p hp

/-- Invariance of `IsSplittingLine` under an isometric equivalence in the same universe. -/
@[simp, grind =] theorem isSplittingLine_iff_isometryEquiv {X' : Type u} [MetricSpace X']
    (Ψ : X ≃ᵢ X') {ℓ : Set X} : IsSplittingLine (Ψ '' ℓ) ↔ IsSplittingLine ℓ := by
  constructor
  · intro h
    have h' := h.of_isometryEquiv Ψ.symm
    rwa [← Set.image_comp, IsometryEquiv.symm_comp_self, Set.image_id] at h'
  · exact fun h ↦ h.of_isometryEquiv Ψ

end Lines

/-! ### Pointed factor subsets, closest-point projections, and cofactors -/

section FactorSubsets

universe u

variable {X : Type u} [MetricSpace X]

/-- A subset $A \subseteq X$ containing a basepoint $x \in X$ is a factor subset
($A \in \mathcal{F}_x$) if there exist metric spaces $Y, Y'$ and an isometric equivalence
$I : X \simeq_i Y \times_{\ell^2} Y'$ under which $A$ is the fiber
$Y_x = \{z \in X \mid (I z)_2 = (I x)_2\}$. -/
def IsFactorSubset (x : X) (A : Set X) : Prop :=
  x ∈ A ∧ ∃ (Y Y' : Type u) (_ : MetricSpace Y) (_ : MetricSpace Y')
    (I : X ≃ᵢ WithLp 2 (Y × Y')), A = {z : X | (I z).snd = (I x).snd}

/-- Definitional unfolding of `IsFactorSubset`. -/
theorem isFactorSubset_def (x : X) (A : Set X) :
    IsFactorSubset x A = (x ∈ A ∧ ∃ (Y Y' : Type u) (_ : MetricSpace Y) (_ : MetricSpace Y')
      (I : X ≃ᵢ WithLp 2 (Y × Y')), A = {z : X | (I z).snd = (I x).snd}) := (rfl)

/-- Logical characterization of `IsFactorSubset`. -/
@[grind =] theorem isFactorSubset_iff {x : X} {A : Set X} :
    IsFactorSubset x A ↔ x ∈ A ∧ ∃ (Y Y' : Type u) (_ : MetricSpace Y) (_ : MetricSpace Y')
      (I : X ≃ᵢ WithLp 2 (Y × Y')), A = {z : X | (I z).snd = (I x).snd} := Iff.rfl

/-- Basepoint membership $x \in A$ for a factor subset $A \in \mathcal{F}_x$. -/
theorem IsFactorSubset.mem {x : X} {A : Set X} (hA : IsFactorSubset x A) : x ∈ A := hA.1

/-- Every factor subset is nonempty. -/
theorem IsFactorSubset.nonempty {x : X} {A : Set X} (hA : IsFactorSubset x A) : A.Nonempty :=
  ⟨x, hA.mem⟩

/-- Every factor subset is closed in $X$. -/
theorem IsFactorSubset.isClosed {x : X} {A : Set X} (hA : IsFactorSubset x A) : IsClosed A := by
  obtain ⟨_, Y, Y', _, _, I, rfl⟩ := hA
  exact isClosed_eq ((WithLp.continuous_snd 2 Y Y').comp I.continuous) continuous_const

/-- If $A$ is a factor subset containing $x$ and $x' \in A$, then $A$ is also a factor subset
with respect to $x'$. -/
theorem IsFactorSubset.of_mem {x x' : X} {A : Set X} (hA : IsFactorSubset x A) (hx' : x' ∈ A) :
    IsFactorSubset x' A := by
  obtain ⟨_, Y, Y', hY, hY', I, rfl⟩ := hA
  refine ⟨hx', Y, Y', hY, hY', I, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq] at hx' ⊢
  rw [hx']

/-- The singleton $\{x\}$ is a factor subset of $X$ at $x$. -/
@[simp] theorem isFactorSubset_singleton (x : X) : IsFactorSubset x ({x} : Set X) := by
  let I : X ≃ᵢ WithLp 2 (PUnit.{u + 1} × X) :=
    { toFun := fun z ↦ WithLp.toLp 2 (PUnit.unit, z)
      invFun := fun p ↦ p.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ eq_of_withLp_fst_snd (Subsingleton.elim _ _) rfl
      isometry_toFun := Isometry.of_dist_eq fun y z ↦ by
        rw [dist_withLp_two]
        simp [Real.sqrt_sq dist_nonneg] }
  refine ⟨Set.mem_singleton x, PUnit.{u + 1}, X, inferInstance, inferInstance, I, ?_⟩
  ext z
  exact Iff.rfl

/-- The whole space `Set.univ` is a factor subset of $X$ at any point $x \in X$. -/
@[simp] theorem isFactorSubset_univ (x : X) : IsFactorSubset x (Set.univ : Set X) := by
  let I : X ≃ᵢ WithLp 2 (X × PUnit.{u + 1}) :=
    { toFun := fun z ↦ WithLp.toLp 2 (z, PUnit.unit)
      invFun := fun p ↦ p.fst
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ eq_of_withLp_fst_snd rfl (Subsingleton.elim _ _)
      isometry_toFun := Isometry.of_dist_eq fun y z ↦ by
        rw [dist_withLp_two]
        simp [Real.sqrt_sq dist_nonneg] }
  refine ⟨Set.mem_univ x, X, PUnit.{u + 1}, inferInstance, inferInstance, I, ?_⟩
  ext z
  simp [I]

/-- Transporting a factor subset across an isometric equivalence in the same universe. -/
theorem IsFactorSubset.of_isometryEquiv {X' : Type u} [MetricSpace X'] (Φ : X ≃ᵢ X')
    {x : X} {A : Set X} (hA : IsFactorSubset x A) :
    IsFactorSubset (Φ x) (Φ '' A) := by
  obtain ⟨hx, Y, Y', hY, hY', I, rfl⟩ := hA
  refine ⟨⟨x, hx, rfl⟩, Y, Y', hY, hY', Φ.symm.trans I, ?_⟩
  ext z'
  simp only [Set.mem_image, Set.mem_ofPred_eq, IsometryEquiv.trans_apply,
    IsometryEquiv.symm_apply_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro hz'
    exact ⟨Φ.symm z', hz', Φ.apply_symm_apply z'⟩

/-- Invariance of `IsFactorSubset` under an isometric equivalence in the same universe. -/
@[simp, grind =] theorem isFactorSubset_image_isometryEquiv_iff {X' : Type u} [MetricSpace X']
    (Φ : X ≃ᵢ X') {x : X} {A : Set X} :
    IsFactorSubset (Φ x) (Φ '' A) ↔ IsFactorSubset x A := by
  constructor
  · intro h
    have h' := h.of_isometryEquiv Φ.symm
    simpa [← Set.image_comp, IsometryEquiv.symm_comp_self] using h'
  · exact fun h ↦ h.of_isometryEquiv Φ

/-- Associativity isometric equivalence
$(A \times_{\ell^2} B) \times_{\ell^2} C \simeq_i A \times_{\ell^2} (B \times_{\ell^2} C)$. -/
private noncomputable def withLpTwoAssoc {A B C : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] [PseudoMetricSpace C] :
    WithLp 2 (WithLp 2 (A × B) × C) ≃ᵢ WithLp 2 (A × WithLp 2 (B × C)) where
  toFun p := WithLp.toLp 2 (p.fst.fst, WithLp.toLp 2 (p.fst.snd, p.snd))
  invFun q := WithLp.toLp 2 (WithLp.toLp 2 (q.fst, q.snd.fst), q.snd.snd)
  left_inv p := eq_of_withLp_fst_snd (eq_of_withLp_fst_snd rfl rfl) rfl
  right_inv q := eq_of_withLp_fst_snd rfl (eq_of_withLp_fst_snd rfl rfl)
  isometry_toFun := Isometry.of_dist_eq fun p₁ p₂ ↦ by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_withLp_two, dist_sq_withLp_two, dist_sq_withLp_two, dist_sq_withLp_two]
    simp [add_assoc]

/-- Commutativity isometric equivalence
$A \times_{\ell^2} B \simeq_i B \times_{\ell^2} A$. -/
private noncomputable def withLpTwoSwap {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] :
    WithLp 2 (A × B) ≃ᵢ WithLp 2 (B × A) where
  toFun p := WithLp.toLp 2 (p.snd, p.fst)
  invFun q := WithLp.toLp 2 (q.snd, q.fst)
  left_inv _ := eq_of_withLp_fst_snd rfl rfl
  right_inv _ := eq_of_withLp_fst_snd rfl rfl
  isometry_toFun := Isometry.of_dist_eq fun p₁ p₂ ↦ by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_withLp_two, dist_sq_withLp_two]
    simp [add_comm]

/-- Product congruence of isometric equivalences on $\ell^2$ products. -/
private noncomputable def withLpTwoProdCongr {A A' B B' : Type*}
    [PseudoMetricSpace A] [PseudoMetricSpace A'] [PseudoMetricSpace B] [PseudoMetricSpace B']
    (e₁ : A ≃ᵢ A') (e₂ : B ≃ᵢ B') :
    WithLp 2 (A × B) ≃ᵢ WithLp 2 (A' × B') where
  toFun p := WithLp.toLp 2 (e₁ p.fst, e₂ p.snd)
  invFun q := WithLp.toLp 2 (e₁.symm q.fst, e₂.symm q.snd)
  left_inv p := eq_of_withLp_fst_snd (e₁.symm_apply_apply _) (e₂.symm_apply_apply _)
  right_inv q := eq_of_withLp_fst_snd (e₁.apply_symm_apply _) (e₂.apply_symm_apply _)
  isometry_toFun := Isometry.of_dist_eq fun p₁ p₂ ↦ by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_withLp_two, dist_sq_withLp_two]
    simp [e₁.dist_eq, e₂.dist_eq]

/-- Given $I : X \simeq_i Y \times_{\ell^2} Y'$ witnessing $A = \{z \mid (I z)_2 = (I x)_2\}$, the
first coordinate restricts to an isometric equivalence $A \simeq_i Y$. -/
private noncomputable def fiberIsometryEquivFst {x : X} {A : Set X}
    {Y Y' : Type*} [MetricSpace Y] [MetricSpace Y']
    (I : X ≃ᵢ WithLp 2 (Y × Y')) (hA : A = {z : X | (I z).snd = (I x).snd}) :
    ↥A ≃ᵢ Y where
  toFun a := (I a.1).fst
  invFun y := ⟨I.symm (WithLp.toLp 2 (y, (I x).snd)), by
    rw [hA]
    simp⟩
  left_inv a := by
    ext
    have ha : (I a.1).snd = (I x).snd := Set.ext_iff.mp hA a.1 |>.mp a.2
    have hlp : WithLp.toLp 2 ((I a.1).fst, (I x).snd) = I a.1 :=
      eq_of_withLp_fst_snd rfl ha.symm
    simp [hlp]
  right_inv y := by simp
  isometry_toFun := Isometry.of_dist_eq fun a₁ a₂ ↦ by
    have ha₁ : (I a₁.1).snd = (I x).snd := Set.ext_iff.mp hA a₁.1 |>.mp a₁.2
    have ha₂ : (I a₂.1).snd = (I x).snd := Set.ext_iff.mp hA a₂.1 |>.mp a₂.2
    have hsq := dist_sq_withLp_two (I a₁.1) (I a₂.1)
    rw [ha₁, ha₂, dist_self, zero_pow two_ne_zero, add_zero, I.dist_eq] at hsq
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq.symm

/-- Transitivity of factor subsets: if $A$ is a factor subset of $X$ at $x$, and $B \subseteq A$
is a factor subset of `↥A` at $\langle x, \dots\rangle$, then `Subtype.val '' B` is a factor
subset of $X$ at $x$. -/
theorem IsFactorSubset.trans {x : X} {A : Set X} (hA : IsFactorSubset x A)
    {B : Set ↥A} (hB : IsFactorSubset ⟨x, hA.mem⟩ B) :
    IsFactorSubset x (Subtype.val '' B) := by
  obtain ⟨hxA, Y, Y', hY, hY', I, hAI⟩ := hA
  obtain ⟨hxB, Z, Z', hZ, hZ', J, hBJ⟩ := hB
  let eAY : ↥A ≃ᵢ Y := fiberIsometryEquivFst I hAI
  let eY : Y ≃ᵢ WithLp 2 (Z × Z') := eAY.symm.trans J
  let K : X ≃ᵢ WithLp 2 (Z × WithLp 2 (Z' × Y')) :=
    (I.trans (withLpTwoProdCongr eY (IsometryEquiv.refl Y'))).trans withLpTwoAssoc
  refine ⟨⟨⟨x, hxA⟩, hxB, rfl⟩, Z, WithLp 2 (Z' × Y'), hZ, inferInstance, K, ?_⟩
  ext z
  simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hwA, hwB, rfl⟩
    have hw_snd : (I w).snd = (I x).snd := Set.ext_iff.mp hAI w |>.mp hwA
    have hw_z' : (J ⟨w, hwA⟩).snd = (J ⟨x, hxA⟩).snd :=
      Set.ext_iff.mp hBJ ⟨w, hwA⟩ |>.mp hwB
    have heAY_w : eAY.symm (I w).fst = ⟨w, hwA⟩ := eAY.symm_apply_apply ⟨w, hwA⟩
    have heAY_x : eAY.symm (I x).fst = ⟨x, hxA⟩ := eAY.symm_apply_apply ⟨x, hxA⟩
    refine eq_of_withLp_fst_snd ?_ hw_snd
    change (J (eAY.symm (I w).fst)).snd = (J (eAY.symm (I x).fst)).snd
    rw [heAY_w, heAY_x, hw_z']
  · intro hz
    have hz_snd : (I z).snd = (I x).snd := congrArg (fun p ↦ p.snd) hz
    have hzA : z ∈ A := Set.ext_iff.mp hAI z |>.mpr hz_snd
    have hz_fst : (J (eAY.symm (I z).fst)).snd = (J (eAY.symm (I x).fst)).snd :=
      congrArg (fun p ↦ p.fst) hz
    have heAY_z : eAY.symm (I z).fst = ⟨z, hzA⟩ := eAY.symm_apply_apply ⟨z, hzA⟩
    have heAY_x : eAY.symm (I x).fst = ⟨x, hxA⟩ := eAY.symm_apply_apply ⟨x, hxA⟩
    rw [heAY_z, heAY_x] at hz_fst
    have hzB : (⟨z, hzA⟩ : ↥A) ∈ B := Set.ext_iff.mp hBJ ⟨z, hzA⟩ |>.mpr hz_fst
    exact ⟨z, hzA, hzB, rfl⟩

/-- Variant of `IsFactorSubset.trans` for a subset $C \subseteq A$ in $X$: if $C \subseteq A$,
$A \in \mathcal{F}_x$, and `Subtype.val ⁻¹' C` is a factor subset of `↥A` at $x$, then
$C \in \mathcal{F}_x$. -/
theorem IsFactorSubset.trans_subset {x : X} {A C : Set X} (hA : IsFactorSubset x A)
    (hCA : C ⊆ A) (hC : IsFactorSubset ⟨x, hA.mem⟩ (Subtype.val ⁻¹' C)) :
    IsFactorSubset x C := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' C : Set ↥A) = C := by
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hCA]
  rw [← himg]
  exact hA.trans hC

/-- For a subset $\ell \subseteq X$ containing $x$, $\ell$ is a splitting line if and only if
$\ell$ is a line and a factor subset of $X$ at $x$. -/
theorem isSplittingLine_iff_isLine_and_isFactorSubset {x : X} {ℓ : Set X}
    (hx : x ∈ ℓ) : IsSplittingLine ℓ ↔ IsLine ℓ ∧ IsFactorSubset x ℓ := by
  constructor
  · rintro ⟨hline, Y, hY, Φ, y₀, hconst⟩
    have hℓ_eq := IsSplittingLine.eq_preimage_snd hline Φ y₀ hconst
    refine ⟨hline, hx, ULift.{u} ℝ, Y, inferInstance, hY,
      Φ.trans (withLpTwoProdCongr (uliftIsometryEquiv ℝ) (IsometryEquiv.refl Y)), ?_⟩
    rw [hℓ_eq]
    ext z
    simp [withLpTwoProdCongr, hconst x hx]
  · rintro ⟨hline, _, Y, Y', hY, hY', I, hℓI⟩
    obtain ⟨eℓR⟩ := hline
    let eAY : ↥ℓ ≃ᵢ Y := fiberIsometryEquivFst I hℓI
    let eYR : Y ≃ᵢ ℝ := eAY.symm.trans eℓR
    let Φ : X ≃ᵢ WithLp 2 (ℝ × Y') := I.trans (withLpTwoProdCongr eYR (IsometryEquiv.refl Y'))
    refine ⟨⟨eℓR⟩, Y', hY', Φ, (I x).snd, ?_⟩
    intro p hp
    exact Set.ext_iff.mp hℓI p |>.mp hp

/-! ### Closest-point projection onto a factor subset -/

/-- Closest-point projection $\pi_A : X \to X$ onto a subset $A \subseteq X$: selects via
`Classical.epsilon` a point $a \in A$ minimizing $d(p, a)$ (using `⟨p⟩` as the nonemptiness
witness of $X$). -/
noncomputable def factorProj (A : Set X) (p : X) : X :=
  @Classical.epsilon X ⟨p⟩ (fun a ↦ a ∈ A ∧ ∀ b ∈ A, dist p a ≤ dist p b)

/-- Definitional unfolding of `factorProj`. -/
theorem factorProj_def (A : Set X) (p : X) :
    factorProj A p =
      @Classical.epsilon X ⟨p⟩ (fun a ↦ a ∈ A ∧ ∀ b ∈ A, dist p a ≤ dist p b) := (rfl)

/-- Explicit formula for the unique closest point in a fiber of an $\ell^2$ product. -/
private lemma closestPoint_of_isometryEquiv {x : X} {A : Set X}
    {Y Y' : Type*} [MetricSpace Y] [MetricSpace Y']
    (I : X ≃ᵢ WithLp 2 (Y × Y')) (hA : A = {z : X | (I z).snd = (I x).snd}) (p : X) :
    let a₀ := I.symm (WithLp.toLp 2 ((I p).fst, (I x).snd))
    a₀ ∈ A ∧ (∀ b ∈ A, dist p b ^ 2 = dist p a₀ ^ 2 + dist a₀ b ^ 2) ∧
      (∀ a, (a ∈ A ∧ ∀ b ∈ A, dist p a ≤ dist p b) ↔ a = a₀) := by
  intro a₀
  have ha₀_apply : I a₀ = WithLp.toLp 2 ((I p).fst, (I x).snd) := I.apply_symm_apply _
  have ha₀_mem : a₀ ∈ A := by
    rw [hA, Set.mem_ofPred_eq, ha₀_apply]
    rfl
  have hpyth : ∀ b ∈ A, dist p b ^ 2 = dist p a₀ ^ 2 + dist a₀ b ^ 2 := by
    intro b hb
    have hbsnd : (I b).snd = (I x).snd := Set.ext_iff.mp hA b |>.mp hb
    rw [← I.dist_eq p b, ← I.dist_eq p a₀, ← I.dist_eq a₀ b]
    rw [dist_sq_withLp_two, dist_sq_withLp_two, dist_sq_withLp_two, ha₀_apply]
    simp [hbsnd, add_comm]
  refine ⟨ha₀_mem, hpyth, fun a ↦ ?_⟩
  constructor
  · rintro ⟨ha_mem, ha_min⟩
    have hle := ha_min a₀ ha₀_mem
    have hsq : dist p a ^ 2 ≤ dist p a₀ ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hle 2
    have hpy := hpyth a ha_mem
    have hdist0 : dist a₀ a ^ 2 ≤ 0 := by linarith
    have hzero : dist a₀ a = 0 := by nlinarith [sq_nonneg (dist a₀ a), @dist_nonneg _ _ a₀ a]
    exact (dist_eq_zero.mp hzero).symm
  · rintro rfl
    refine ⟨ha₀_mem, fun b hb ↦ ?_⟩
    have hpy := hpyth b hb
    have hsq : dist p a₀ ^ 2 ≤ dist p b ^ 2 := by nlinarith [sq_nonneg (dist a₀ b)]
    exact le_of_sq_le_sq_of_nonneg dist_nonneg hsq

/-- For any factor subset $A \in \mathcal{F}_x$ and any $p \in X$, there exists a unique point
$a \in A$ minimizing distance to $p$. -/
theorem IsFactorSubset.existsUnique_closestPoint {x : X} {A : Set X} (hA : IsFactorSubset x A)
    (p : X) : ∃! a : X, a ∈ A ∧ ∀ b ∈ A, dist p a ≤ dist p b := by
  obtain ⟨_, Y, Y', _, _, I, hAI⟩ := hA
  obtain ⟨_, _, hiff⟩ := closestPoint_of_isometryEquiv I hAI p
  exact ⟨_, (hiff _).mpr rfl, fun a ha ↦ (hiff a).mp ha⟩

/-- Specification of `factorProj A p` for a factor subset $A \in \mathcal{F}_x$. -/
private lemma factorProj_spec {x : X} {A : Set X} (hA : IsFactorSubset x A) (p : X) :
    factorProj A p ∈ A ∧ ∀ b ∈ A, dist p (factorProj A p) ≤ dist p b := by
  obtain ⟨a, ha, _⟩ := hA.existsUnique_closestPoint p
  exact Classical.epsilon_spec_aux ⟨p⟩
    (fun y ↦ y ∈ A ∧ ∀ b ∈ A, dist p y ≤ dist p b) ⟨a, ha⟩

/-- For any witnessing isometric equivalence $I : X \simeq_i Y \times_{\ell^2} Y'$ of a factor
subset $A \in \mathcal{F}_x$, $I(\pi_A(p)) = ((I p)_1, (I x)_2)$. -/
theorem IsFactorSubset.factorProj_eq_of_isometryEquiv {x : X} {A : Set X}
    {Y Y' : Type*} [MetricSpace Y] [MetricSpace Y']
    (I : X ≃ᵢ WithLp 2 (Y × Y')) (hAI : A = {z : X | (I z).snd = (I x).snd}) (p : X) :
    I (factorProj A p) = WithLp.toLp 2 ((I p).fst, (I x).snd) := by
  obtain ⟨_, _, hiff⟩ := closestPoint_of_isometryEquiv I hAI p
  have hex : ∃ a : X, a ∈ A ∧ ∀ b ∈ A, dist p a ≤ dist p b :=
    ⟨_, (hiff _).mpr rfl⟩
  have hspec : factorProj A p ∈ A ∧ ∀ b ∈ A, dist p (factorProj A p) ≤ dist p b :=
    Classical.epsilon_spec_aux ⟨p⟩ (fun y ↦ y ∈ A ∧ ∀ b ∈ A, dist p y ≤ dist p b) hex
  have heq : factorProj A p = I.symm (WithLp.toLp 2 ((I p).fst, (I x).snd)) :=
    (hiff (factorProj A p)).mp hspec
  rw [heq, I.apply_symm_apply]

/-- The closest-point projection $\pi_A(p)$ lies in $A$. -/
theorem IsFactorSubset.factorProj_mem {x : X} {A : Set X}
    (hA : IsFactorSubset x A) (p : X) : factorProj A p ∈ A :=
  (factorProj_spec hA p).1

/-- For every $b \in A$, $d(p, \pi_A(p)) \le d(p, b)$. -/
theorem IsFactorSubset.dist_factorProj_le {x : X} {A : Set X} (hA : IsFactorSubset x A)
    (p : X) {b : X} (hb : b ∈ A) : dist p (factorProj A p) ≤ dist p b :=
  (factorProj_spec hA p).2 b hb

/-- Characterization of $\pi_A(p) = a$ by distance minimization over $A$. -/
theorem IsFactorSubset.factorProj_eq_iff {x : X} {A : Set X}
    (hA : IsFactorSubset x A) {p a : X} :
    factorProj A p = a ↔ a ∈ A ∧ ∀ b ∈ A, dist p a ≤ dist p b := by
  obtain ⟨a₀, ha₀, huniq⟩ := hA.existsUnique_closestPoint p
  have hproj : factorProj A p = a₀ := huniq (factorProj A p) (factorProj_spec hA p)
  rw [hproj]
  exact ⟨fun h ↦ h ▸ ha₀, fun ha ↦ (huniq a ha).symm⟩

/-- Pythagorean identity for the closest-point projection onto a factor subset:
$d(p, a)^2 = d(p, \pi_A(p))^2 + d(\pi_A(p), a)^2$ for all $p \in X$ and $a \in A$. -/
theorem IsFactorSubset.dist_sq_eq_dist_factorProj_sq_add {x : X} {A : Set X}
    (hA : IsFactorSubset x A) (p : X) {a : X} (ha : a ∈ A) :
    dist p a ^ 2 = dist p (factorProj A p) ^ 2 + dist (factorProj A p) a ^ 2 := by
  obtain ⟨_, Y, Y', _, _, I, hAI⟩ := hA
  obtain ⟨_, hpyth, _⟩ := closestPoint_of_isometryEquiv I hAI p
  have heq : factorProj A p = I.symm (WithLp.toLp 2 ((I p).fst, (I x).snd)) := by
    apply I.injective
    rw [IsFactorSubset.factorProj_eq_of_isometryEquiv I hAI p, I.apply_symm_apply]
  rw [heq]
  exact hpyth a ha

/-- The closest-point projection $\pi_A$ fixes every point of $A$. -/
theorem IsFactorSubset.factorProj_self {x : X} {A : Set X}
    (hA : IsFactorSubset x A) {a : X} (ha : a ∈ A) : factorProj A a = a := by
  rw [hA.factorProj_eq_iff]
  exact ⟨ha, fun b _ ↦ by simp⟩

/-- Idempotence of the closest-point projection: $\pi_A(\pi_A(p)) = \pi_A(p)$. -/
theorem IsFactorSubset.factorProj_idem {x : X} {A : Set X}
    (hA : IsFactorSubset x A) (p : X) : factorProj A (factorProj A p) = factorProj A p :=
  hA.factorProj_self (hA.factorProj_mem p)

/-- The closest-point projection $\pi_A$ onto a factor subset is $1$-Lipschitz. -/
theorem IsFactorSubset.lipschitzWith_one_factorProj {x : X} {A : Set X}
    (hA : IsFactorSubset x A) : LipschitzWith 1 (factorProj A) := by
  obtain ⟨_, Y, Y', _, _, I, hAI⟩ := hA
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, ← I.dist_eq (factorProj A p) (factorProj A q),
    IsFactorSubset.factorProj_eq_of_isometryEquiv I hAI p,
    IsFactorSubset.factorProj_eq_of_isometryEquiv I hAI q]
  have hsq := dist_sq_withLp_two
    (WithLp.toLp 2 ((I p).fst, (I x).snd)) (WithLp.toLp 2 ((I q).fst, (I x).snd))
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at hsq
  have hfst : dist (WithLp.toLp 2 ((I p).fst, (I x).snd))
      (WithLp.toLp 2 ((I q).fst, (I x).snd)) = dist (I p).fst (I q).fst :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  rw [hfst, ← I.dist_eq p q]
  exact WithLp.dist_fst_le (I p) (I q)

/-- Continuity of the closest-point projection $\pi_A$ onto a factor subset. -/
theorem IsFactorSubset.continuous_factorProj {x : X} {A : Set X} (hA : IsFactorSubset x A) :
    Continuous (factorProj A) :=
  hA.lipschitzWith_one_factorProj.continuous

/-! ### Cofactor subsets and the involution $\perp : \mathcal{F}_x \to \mathcal{F}_x$ -/

end FactorSubsets

section CofactorBasic

/-- The cofactor $B = \pi_A^{-1}(x)$ of a subset $A \subseteq X$ at basepoint $x \in X$. -/
def cofactor {X : Type*} [MetricSpace X] (x : X) (A : Set X) : Set X :=
  {z : X | factorProj A z = x}

/-- Definitional unfolding of `cofactor`. -/
theorem cofactor_def {X : Type*} [MetricSpace X] (x : X) (A : Set X) :
    cofactor x A = {z : X | factorProj A z = x} := (rfl)

/-- Membership in `cofactor x A` is given by `factorProj A z = x`. -/
@[simp, grind =] theorem mem_cofactor_iff {X : Type*} [MetricSpace X]
    {x : X} {A : Set X} {z : X} :
    z ∈ cofactor x A ↔ factorProj A z = x := Iff.rfl

end CofactorBasic

section CofactorProperties

universe u

variable {X : Type u} [MetricSpace X]

/-- Explicit description of `cofactor x A` under any witnessing isometric equivalence
$I : X \simeq_i Y \times_{\ell^2} Y'$. -/
theorem IsFactorSubset.cofactor_eq_of_isometryEquiv {x : X} {A : Set X}
    {Y Y' : Type*} [MetricSpace Y] [MetricSpace Y']
    (I : X ≃ᵢ WithLp 2 (Y × Y')) (hAI : A = {z : X | (I z).snd = (I x).snd}) :
    cofactor x A = {z : X | (I z).fst = (I x).fst} := by
  ext z
  rw [mem_cofactor_iff, ← I.injective.eq_iff,
    IsFactorSubset.factorProj_eq_of_isometryEquiv I hAI z]
  constructor
  · intro h
    simpa using congrArg WithLp.fst h
  · intro h
    exact eq_of_withLp_fst_snd h rfl

/-- If $A \in \mathcal{F}_x$ is a factor subset, then its cofactor $\pi_A^{-1}(x)$ is also a
factor subset in $\mathcal{F}_x$. -/
theorem IsFactorSubset.cofactor {x : X} {A : Set X} (hA : IsFactorSubset x A) :
    IsFactorSubset x (cofactor x A) := by
  obtain ⟨hx, Y, Y', hY, hY', I, hAI⟩ := hA
  have hself : factorProj A x = x :=
    IsFactorSubset.factorProj_self ⟨hx, Y, Y', hY, hY', I, hAI⟩ hx
  refine ⟨hself, Y', Y, hY', hY, I.trans withLpTwoSwap, ?_⟩
  rw [IsFactorSubset.cofactor_eq_of_isometryEquiv I hAI]
  rfl

/-- Under a witnessing isometric equivalence $I : X \simeq_i Y \times_{\ell^2} Y'$ for $A$,
the closest-point projection onto `cofactor x A` satisfies
$I(\pi_{\mathrm{cofactor}(x, A)}(p)) = ((I x)_1, (I p)_2)$. -/
theorem IsFactorSubset.factorProj_cofactor_eq_of_isometryEquiv {x : X} {A : Set X}
    {Y Y' : Type*} [MetricSpace Y] [MetricSpace Y']
    (I : X ≃ᵢ WithLp 2 (Y × Y')) (hAI : A = {z : X | (I z).snd = (I x).snd}) (p : X) :
    I (factorProj (Papers.arxiv_2503_00864.cofactor x A) p) =
      WithLp.toLp 2 ((I x).fst, (I p).snd) := by
  let J : X ≃ᵢ WithLp 2 (Y' × Y) := I.trans withLpTwoSwap
  have hBJ : Papers.arxiv_2503_00864.cofactor x A = {z : X | (J z).snd = (J x).snd} := by
    rw [IsFactorSubset.cofactor_eq_of_isometryEquiv I hAI]
    rfl
  have h := IsFactorSubset.factorProj_eq_of_isometryEquiv J hBJ p
  exact eq_of_withLp_fst_snd (congrArg WithLp.snd h) (congrArg WithLp.fst h)

/-- Squared-distance decomposition $d(p, q)^2 = d(\pi_A(p), \pi_A(q))^2 + d(\pi_B(p), \pi_B(q))^2$
for a factor subset $A \in \mathcal{F}_x$ and its cofactor $B = \mathrm{cofactor}(x, A)$. -/
theorem IsFactorSubset.dist_sq_eq_factorProj_add_cofactor {x : X} {A : Set X}
    (hA : IsFactorSubset x A) (p q : X) :
    dist p q ^ 2 = dist (factorProj A p) (factorProj A q) ^ 2 +
      dist (factorProj (Papers.arxiv_2503_00864.cofactor x A) p)
        (factorProj (Papers.arxiv_2503_00864.cofactor x A) q) ^ 2 := by
  obtain ⟨_, Y, Y', _, _, I, hAI⟩ := hA
  rw [← I.dist_eq p q,
    ← I.dist_eq (factorProj A p) (factorProj A q),
    ← I.dist_eq (factorProj (Papers.arxiv_2503_00864.cofactor x A) p)
      (factorProj (Papers.arxiv_2503_00864.cofactor x A) q),
    IsFactorSubset.factorProj_eq_of_isometryEquiv I hAI p,
    IsFactorSubset.factorProj_eq_of_isometryEquiv I hAI q,
    IsFactorSubset.factorProj_cofactor_eq_of_isometryEquiv I hAI p,
    IsFactorSubset.factorProj_cofactor_eq_of_isometryEquiv I hAI q,
    dist_sq_withLp_two, dist_sq_withLp_two, dist_sq_withLp_two]
  simp

/-- Surjectivity of the closest-point projection pair $(\pi_A, \pi_{\mathrm{cofactor}(x, A)})$
onto $A \times_{\ell^2} \mathrm{cofactor}(x, A)$. -/
private lemma factorSplitting_surjective {x : X} {A : Set X} (hA : IsFactorSubset x A) :
    Function.Surjective (fun p : X ↦ WithLp.toLp 2
      (⟨factorProj A p, hA.factorProj_mem p⟩,
        ⟨factorProj (Papers.arxiv_2503_00864.cofactor x A) p,
          hA.cofactor.factorProj_mem p⟩) :
      X → WithLp 2 (↥A × ↥(Papers.arxiv_2503_00864.cofactor x A))) := by
  intro w
  obtain ⟨_, Y, Y', _, _, I, hAI⟩ := hA
  let a : ↥A := w.fst
  let b : ↥(Papers.arxiv_2503_00864.cofactor x A) := w.snd
  let p : X := I.symm (WithLp.toLp 2 ((I a.1).fst, (I b.1).snd))
  refine ⟨p, ?_⟩
  have hpI : I p = WithLp.toLp 2 ((I a.1).fst, (I b.1).snd) := I.apply_symm_apply _
  have ha_snd : (I a.1).snd = (I x).snd := Set.ext_iff.mp hAI a.1 |>.mp a.2
  have hb_fst : (I b.1).fst = (I x).fst :=
    Set.ext_iff.mp (IsFactorSubset.cofactor_eq_of_isometryEquiv I hAI) b.1 |>.mp b.2
  have hpa : factorProj A p = a.1 := by
    apply I.injective
    rw [IsFactorSubset.factorProj_eq_of_isometryEquiv I hAI p, hpI]
    exact eq_of_withLp_fst_snd rfl ha_snd.symm
  have hpb : factorProj (Papers.arxiv_2503_00864.cofactor x A) p = b.1 := by
    apply I.injective
    rw [IsFactorSubset.factorProj_cofactor_eq_of_isometryEquiv I hAI p, hpI]
    exact eq_of_withLp_fst_snd hb_fst.symm rfl
  exact eq_of_withLp_fst_snd (Subtype.ext hpa) (Subtype.ext hpb)

/-- Canonical isometric splitting equivalence
$(\pi_A, \pi_{\mathrm{cofactor}(x, A)}) : X \simeq_i A \times_{\ell^2} \mathrm{cofactor}(x, A)$
determined by a factor subset $A \in \mathcal{F}_x$. -/
noncomputable def IsFactorSubset.factorSplittingEquiv {x : X} {A : Set X}
    (hA : IsFactorSubset x A) :
    X ≃ᵢ WithLp 2 (↥A × ↥(Papers.arxiv_2503_00864.cofactor x A)) :=
  let f : X → WithLp 2 (↥A × ↥(Papers.arxiv_2503_00864.cofactor x A)) := fun p ↦
    WithLp.toLp 2
      (⟨factorProj A p, hA.factorProj_mem p⟩,
        ⟨factorProj (Papers.arxiv_2503_00864.cofactor x A) p,
          hA.cofactor.factorProj_mem p⟩)
  have hf_iso : Isometry f := Isometry.of_dist_eq fun p q ↦ by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_withLp_two]
    simp only [f, WithLp.toLp_fst, WithLp.toLp_snd, Subtype.dist_eq]
    exact (hA.dist_sq_eq_factorProj_add_cofactor p q).symm
  { toEquiv := Equiv.ofBijective f ⟨hf_iso.injective, factorSplitting_surjective hA⟩
    isometry_toFun := hf_iso }

/-- Evaluation of `factorSplittingEquiv` on $p \in X$. -/
@[simp, grind =] theorem IsFactorSubset.factorSplittingEquiv_apply {x : X} {A : Set X}
    (hA : IsFactorSubset x A) (p : X) :
    hA.factorSplittingEquiv p = WithLp.toLp 2
      (⟨factorProj A p, hA.factorProj_mem p⟩,
        ⟨factorProj (Papers.arxiv_2503_00864.cofactor x A) p,
          hA.cofactor.factorProj_mem p⟩) := (rfl)

/-- First coordinate of `factorSplittingEquiv p` in $X$ is `factorProj A p`. -/
@[grind =] theorem IsFactorSubset.coe_factorSplittingEquiv_fst {x : X} {A : Set X}
    (hA : IsFactorSubset x A) (p : X) :
    ((hA.factorSplittingEquiv p).fst : X) = factorProj A p := (rfl)

/-- Second coordinate of `factorSplittingEquiv p` in $X$ is `factorProj (cofactor x A) p`. -/
@[grind =] theorem IsFactorSubset.coe_factorSplittingEquiv_snd {x : X} {A : Set X}
    (hA : IsFactorSubset x A) (p : X) :
    ((hA.factorSplittingEquiv p).snd : X) =
      factorProj (Papers.arxiv_2503_00864.cofactor x A) p := (rfl)

/-- Applying `factorProj A` after `factorSplittingEquiv.symm` recovers the first coordinate. -/
@[simp, grind =] theorem IsFactorSubset.factorProj_factorSplittingEquiv_symm {x : X} {A : Set X}
    (hA : IsFactorSubset x A)
    (w : WithLp 2 (↥A × ↥(Papers.arxiv_2503_00864.cofactor x A))) :
    factorProj A (hA.factorSplittingEquiv.symm w) = w.fst.1 :=
  congrArg (fun u ↦ (u.fst : X)) (hA.factorSplittingEquiv.apply_symm_apply w)

/-- Applying `factorProj (cofactor x A)` after `factorSplittingEquiv.symm` recovers the second
coordinate. -/
@[simp, grind =] theorem IsFactorSubset.factorProj_cofactor_factorSplittingEquiv_symm
    {x : X} {A : Set X} (hA : IsFactorSubset x A)
    (w : WithLp 2 (↥A × ↥(Papers.arxiv_2503_00864.cofactor x A))) :
    factorProj (Papers.arxiv_2503_00864.cofactor x A)
      (hA.factorSplittingEquiv.symm w) = w.snd.1 :=
  congrArg (fun u ↦ (u.snd : X)) (hA.factorSplittingEquiv.apply_symm_apply w)

/-- Evaluating `factorSplittingEquiv.symm` at $(a, x)$ yields $a \in A$. -/
@[simp, grind =] theorem IsFactorSubset.factorSplittingEquiv_symm_base_right {x : X} {A : Set X}
    (hA : IsFactorSubset x A) (a : ↥A) :
    hA.factorSplittingEquiv.symm
      (WithLp.toLp 2 (a, ⟨x, hA.cofactor.mem⟩)) = a.1 := by
  apply hA.factorSplittingEquiv.injective
  rw [hA.factorSplittingEquiv.apply_symm_apply]
  refine eq_of_withLp_fst_snd ?_ ?_
  · exact Subtype.ext (hA.factorProj_self a.2).symm
  · apply Subtype.ext
    change x = factorProj (Papers.arxiv_2503_00864.cofactor x A) a.1
    obtain ⟨_, Y, Y', _, _, I, hAI⟩ := hA
    apply I.injective
    rw [IsFactorSubset.factorProj_cofactor_eq_of_isometryEquiv I hAI a.1]
    have ha_snd : (I a.1).snd = (I x).snd := Set.ext_iff.mp hAI a.1 |>.mp a.2
    exact eq_of_withLp_fst_snd rfl ha_snd.symm

/-- Evaluating `factorSplittingEquiv.symm` at $(x, b)$ yields $b \in \mathrm{cofactor}(x, A)$. -/
@[simp, grind =] theorem IsFactorSubset.factorSplittingEquiv_symm_base_left {x : X} {A : Set X}
    (hA : IsFactorSubset x A) (b : ↥(Papers.arxiv_2503_00864.cofactor x A)) :
    hA.factorSplittingEquiv.symm
      (WithLp.toLp 2 (⟨x, hA.mem⟩, b)) = b.1 := by
  apply hA.factorSplittingEquiv.injective
  rw [hA.factorSplittingEquiv.apply_symm_apply]
  refine eq_of_withLp_fst_snd ?_ ?_
  · exact Subtype.ext b.2.symm
  · exact Subtype.ext (hA.cofactor.factorProj_self b.2).symm

/-- The intersection of a factor subset $A \in \mathcal{F}_x$ with its cofactor is $\{x\}$. -/
@[simp, grind =] theorem IsFactorSubset.inter_cofactor {x : X} {A : Set X}
    (hA : IsFactorSubset x A) :
    A ∩ Papers.arxiv_2503_00864.cofactor x A = {x} := by
  ext z
  simp only [Set.mem_inter_iff, mem_cofactor_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hzA, hzx⟩
    rwa [hA.factorProj_self hzA] at hzx
  · rintro rfl
    exact ⟨hA.mem, hA.factorProj_self hA.mem⟩

/-- Taking the cofactor twice is the identity on $\mathcal{F}_x$:
$\mathrm{cofactor}(x, \mathrm{cofactor}(x, A)) = A$. -/
@[simp] theorem IsFactorSubset.cofactor_cofactor {x : X} {A : Set X}
    (hA : IsFactorSubset x A) :
    Papers.arxiv_2503_00864.cofactor x (Papers.arxiv_2503_00864.cofactor x A) = A := by
  obtain ⟨_, Y, Y', _, _, I, hAI⟩ := hA
  ext z
  rw [mem_cofactor_iff, ← I.injective.eq_iff,
    IsFactorSubset.factorProj_cofactor_eq_of_isometryEquiv I hAI z, hAI, Set.mem_ofPred_eq]
  constructor
  · intro h
    simpa using congrArg WithLp.snd h
  · intro h
    exact eq_of_withLp_fst_snd rfl h

/-- Compatibility of closest-point projections onto nested factor subsets: if
$A_1, A_2 \in \mathcal{F}_x$ satisfy $A_1 \subseteq A_2$, then
$\pi_{A_1}(\pi_{A_2}(p)) = \pi_{A_1}(p)$ for all $p \in X$. -/
theorem IsFactorSubset.factorProj_factorProj_of_subset {x : X} {A₁ A₂ : Set X}
    (hA₁ : IsFactorSubset x A₁) (hA₂ : IsFactorSubset x A₂) (hsub : A₁ ⊆ A₂) (p : X) :
    factorProj A₁ (factorProj A₂ p) = factorProj A₁ p := by
  rw [hA₁.factorProj_eq_iff]
  refine ⟨hA₁.factorProj_mem p, fun b hb ↦ ?_⟩
  have h1 : dist p (factorProj A₁ p) ^ 2 =
      dist p (factorProj A₂ p) ^ 2 + dist (factorProj A₂ p) (factorProj A₁ p) ^ 2 :=
    hA₂.dist_sq_eq_dist_factorProj_sq_add p (hsub (hA₁.factorProj_mem p))
  have h2 : dist p b ^ 2 = dist p (factorProj A₂ p) ^ 2 + dist (factorProj A₂ p) b ^ 2 :=
    hA₂.dist_sq_eq_dist_factorProj_sq_add p (hsub hb)
  have hle : dist p (factorProj A₁ p) ≤ dist p b := hA₁.dist_factorProj_le p hb
  have hsq : dist p (factorProj A₁ p) ^ 2 ≤ dist p b ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hle 2
  have hsub_sq : dist (factorProj A₂ p) (factorProj A₁ p) ^ 2 ≤ dist (factorProj A₂ p) b ^ 2 := by
    linarith
  exact le_of_sq_le_sq_of_nonneg dist_nonneg hsub_sq

/-- The cofactor map $\perp : \mathcal{F}_x \to \mathcal{F}_x$ is order-reversing: if
$A_1 \subseteq A_2$ are factor subsets containing $x$, then
$\mathrm{cofactor}(x, A_2) \subseteq \mathrm{cofactor}(x, A_1)$. -/
theorem IsFactorSubset.cofactor_anti {x : X} {A₁ A₂ : Set X}
    (hA₁ : IsFactorSubset x A₁) (hA₂ : IsFactorSubset x A₂) (hsub : A₁ ⊆ A₂) :
    Papers.arxiv_2503_00864.cofactor x A₂ ⊆ Papers.arxiv_2503_00864.cofactor x A₁ := by
  intro z hz
  rw [mem_cofactor_iff] at hz ⊢
  rw [← hA₁.factorProj_factorProj_of_subset hA₂ hsub z, hz, hA₁.factorProj_self hA₁.mem]

/-- Order-reversing involution equivalence: for $A_1, A_2 \in \mathcal{F}_x$,
$\mathrm{cofactor}(x, A_2) \subseteq \mathrm{cofactor}(x, A_1) \iff A_1 \subseteq A_2$. -/
theorem IsFactorSubset.cofactor_subset_cofactor_iff {x : X} {A₁ A₂ : Set X}
    (hA₁ : IsFactorSubset x A₁) (hA₂ : IsFactorSubset x A₂) :
    Papers.arxiv_2503_00864.cofactor x A₂ ⊆ Papers.arxiv_2503_00864.cofactor x A₁ ↔
      A₁ ⊆ A₂ := by
  constructor
  · intro h
    simpa [hA₁.cofactor_cofactor, hA₂.cofactor_cofactor] using
      hA₂.cofactor.cofactor_anti hA₁.cofactor h
  · exact hA₁.cofactor_anti hA₂

end CofactorProperties

/-! ### Intersections and projections of factor subsets -/

section IntersectionsAndProjections

universe u

variable {X Z Z' : Type u} [MetricSpace X] [MetricSpace Z] [MetricSpace Z']

/-- The $Z$-fiber $Z_p = \{q \in X \mid (I q)_2 = (I p)_2\}$ through $p \in X$ under a product
decomposition $I : X \simeq_i Z \times_{\ell^2} Z'$. -/
def zFiber (I : X ≃ᵢ WithLp 2 (Z × Z')) (p : X) : Set X :=
  {q : X | (I q).snd = (I p).snd}

/-- Definitional unfolding of `zFiber`. -/
theorem zFiber_def (I : X ≃ᵢ WithLp 2 (Z × Z')) (p : X) :
    zFiber I p = {q : X | (I q).snd = (I p).snd} := (rfl)

/-- Membership in `zFiber I p`. -/
@[simp, grind =] theorem mem_zFiber_iff {I : X ≃ᵢ WithLp 2 (Z × Z')} {p q : X} :
    q ∈ zFiber I p ↔ (I q).snd = (I p).snd := Iff.rfl

/-- Every $Z$-fiber $Z_p$ is a factor subset of $X$ at $p$. -/
theorem isFactorSubset_zFiber (I : X ≃ᵢ WithLp 2 (Z × Z')) (p : X) :
    IsFactorSubset p (zFiber I p) :=
  ⟨rfl, Z, Z', inferInstance, inferInstance, I, rfl⟩

/-- The $Z'$-fiber $\bar{Z}_p = \{q \in X \mid (I q)_1 = (I p)_1\}$ through $p \in X$ under a
product decomposition $I : X \simeq_i Z \times_{\ell^2} Z'$. -/
def zBarFiber (I : X ≃ᵢ WithLp 2 (Z × Z')) (p : X) : Set X :=
  {q : X | (I q).fst = (I p).fst}

/-- Definitional unfolding of `zBarFiber`. -/
theorem zBarFiber_def (I : X ≃ᵢ WithLp 2 (Z × Z')) (p : X) :
    zBarFiber I p = {q : X | (I q).fst = (I p).fst} := (rfl)

/-- Membership in `zBarFiber I p`. -/
@[simp, grind =] theorem mem_zBarFiber_iff {I : X ≃ᵢ WithLp 2 (Z × Z')} {p q : X} :
    q ∈ zBarFiber I p ↔ (I q).fst = (I p).fst := Iff.rfl

/-- The $Z'$-fiber $\bar{Z}_p$ coincides with the cofactor of $Z_p$ at $p$. -/
theorem zBarFiber_eq_cofactor_zFiber (I : X ≃ᵢ WithLp 2 (Z × Z')) (p : X) :
    zBarFiber I p = cofactor p (zFiber I p) :=
  (IsFactorSubset.cofactor_eq_of_isometryEquiv I (x := p) (A := zFiber I p) rfl).symm

/-- Every $Z'$-fiber $\bar{Z}_p$ is a factor subset of $X$ at $p$. -/
theorem isFactorSubset_zBarFiber (I : X ≃ᵢ WithLp 2 (Z × Z')) (p : X) :
    IsFactorSubset p (zBarFiber I p) := by
  rw [zBarFiber_eq_cofactor_zFiber]
  exact (isFactorSubset_zFiber I p).cofactor

/-- Projection $G_p := \pi_Y(\bar{Z}_p)$ of the $Z'$-fiber $\bar{Z}_p$ onto $Y$. -/
noncomputable def projZBarFiber (I : X ≃ᵢ WithLp 2 (Z × Z')) (Y : Set X) (p : X) : Set X :=
  factorProj Y '' zBarFiber I p

/-- Definitional unfolding of `projZBarFiber`. -/
theorem projZBarFiber_def (I : X ≃ᵢ WithLp 2 (Z × Z')) (Y : Set X) (p : X) :
    projZBarFiber I Y p = factorProj Y '' zBarFiber I p := (rfl)

/-- Membership in `projZBarFiber I Y p`. -/
@[simp, grind =] theorem mem_projZBarFiber_iff {I : X ≃ᵢ WithLp 2 (Z × Z')} {Y : Set X} {p q : X} :
    q ∈ projZBarFiber I Y p ↔ ∃ z ∈ zBarFiber I p, factorProj Y z = q := Iff.rfl

/-- Intersection $F_p := Y \cap Z_p$ of $Y$ with the $Z$-fiber through $p$. -/
def interZFiber (I : X ≃ᵢ WithLp 2 (Z × Z')) (Y : Set X) (p : X) : Set X :=
  Y ∩ zFiber I p

/-- Definitional unfolding of `interZFiber`. -/
theorem interZFiber_def (I : X ≃ᵢ WithLp 2 (Z × Z')) (Y : Set X) (p : X) :
    interZFiber I Y p = Y ∩ zFiber I p := (rfl)

/-- Membership in `interZFiber I Y p`. -/
@[simp, grind =] theorem mem_interZFiber_iff {I : X ≃ᵢ WithLp 2 (Z × Z')} {Y : Set X} {p q : X} :
    q ∈ interZFiber I Y p ↔ q ∈ Y ∧ (I q).snd = (I p).snd := Iff.rfl

/-- For $p \in Y$ with $Y \in \mathcal{F}_x$, $p$ belongs to $G_p = \pi_Y(\bar{Z}_p)$. -/
theorem mem_projZBarFiber_self {x : X} {Y : Set X} (hY : IsFactorSubset x Y)
    (I : X ≃ᵢ WithLp 2 (Z × Z')) {p : X} (hp : p ∈ Y) :
    p ∈ projZBarFiber I Y p :=
  ⟨p, rfl, hY.factorProj_self hp⟩

/-- For $Y \in \mathcal{F}_x$, every projected fiber $G_p$ is contained in $Y$. -/
theorem projZBarFiber_subset {x : X} {Y : Set X} (hY : IsFactorSubset x Y)
    (I : X ≃ᵢ WithLp 2 (Z × Z')) (p : X) :
    projZBarFiber I Y p ⊆ Y := by
  rintro _ ⟨z, _, rfl⟩
  exact hY.factorProj_mem z

/-- Every intersected fiber $F_p = Y \cap Z_p$ is contained in $Y$. -/
theorem interZFiber_subset (I : X ≃ᵢ WithLp 2 (Z × Z')) (Y : Set X) (p : X) :
    interZFiber I Y p ⊆ Y :=
  Set.inter_subset_left

/-- For $p \in Y$, $p$ belongs to $F_p = Y \cap Z_p$. -/
theorem mem_interZFiber_self (I : X ≃ᵢ WithLp 2 (Z × Z')) {Y : Set X} {p : X} (hp : p ∈ Y) :
    p ∈ interZFiber I Y p :=
  ⟨hp, rfl⟩

/-- Canonical transition map $I_{p_1, p_2}(q) \in G_q \cap F_{p_2}$ extracted via
`Classical.epsilon` (using `⟨q⟩` as the nonemptiness witness of $X$). -/
private noncomputable def fiberTrans (I : X ≃ᵢ WithLp 2 (Z × Z')) (Y : Set X) (q p₂ : X) : X :=
  @Classical.epsilon X ⟨q⟩ (fun r ↦ r ∈ projZBarFiber I Y q ∩ interZFiber I Y p₂)

private lemma fiberTrans_mem (I : X ≃ᵢ WithLp 2 (Z × Z')) {Y : Set X}
    (h2 : ∀ p ∈ Y, ∀ q ∈ Y, ∃! r, r ∈ projZBarFiber I Y p ∩ interZFiber I Y q)
    {q p₂ : X} (hq : q ∈ Y) (hp₂ : p₂ ∈ Y) :
    fiberTrans I Y q p₂ ∈ projZBarFiber I Y q ∩ interZFiber I Y p₂ := by
  obtain ⟨r, hr, _⟩ := h2 q hq p₂ hp₂
  exact Classical.epsilon_spec_aux ⟨q⟩
    (fun s ↦ s ∈ projZBarFiber I Y q ∩ interZFiber I Y p₂) ⟨r, hr⟩

private lemma fiberTrans_eq_iff (I : X ≃ᵢ WithLp 2 (Z × Z')) {Y : Set X}
    (h2 : ∀ p ∈ Y, ∀ q ∈ Y, ∃! r, r ∈ projZBarFiber I Y p ∩ interZFiber I Y q)
    {q p₂ r : X} (hq : q ∈ Y) (hp₂ : p₂ ∈ Y) :
    fiberTrans I Y q p₂ = r ↔ r ∈ projZBarFiber I Y q ∩ interZFiber I Y p₂ := by
  obtain ⟨r₀, hr₀, huniq⟩ := h2 q hq p₂ hp₂
  have hm := fiberTrans_mem I h2 hq hp₂
  have heq : fiberTrans I Y q p₂ = r₀ := huniq _ hm
  rw [heq]
  exact ⟨fun h ↦ h ▸ hr₀, fun hr ↦ (huniq r hr).symm⟩

/-- Squared-distance orthogonality along $I_{p_1, p_2}(p_1) \in G_{p_1} \cap F_{p_2}$:
for all $p_1, p_2 \in Y$, with $q = I_{p_1, p_2}(p_1)$, we have
$d(p_1, p_2)^2 = d(p_1, q)^2 + d(q, p_2)^2$. -/
private lemma dist_sq_eq_fiberTrans_sq_add {x : X} {Y : Set X} (hY : IsFactorSubset x Y)
    (I : X ≃ᵢ WithLp 2 (Z × Z'))
    (h1 : ∀ p ∈ Y, ∀ q ∈ Y, q ∈ projZBarFiber I Y p → projZBarFiber I Y q = projZBarFiber I Y p)
    (h2 : ∀ p ∈ Y, ∀ q ∈ Y, ∃! r, r ∈ projZBarFiber I Y p ∩ interZFiber I Y q)
    {p₁ p₂ : X} (hp₁ : p₁ ∈ Y) (hp₂ : p₂ ∈ Y) :
    dist p₁ p₂ ^ 2 =
      dist p₁ (fiberTrans I Y p₁ p₂) ^ 2 + dist (fiberTrans I Y p₁ p₂) p₂ ^ 2 := by
  let q := fiberTrans I Y p₁ p₂
  have hq_mem := fiberTrans_mem I h2 hp₁ hp₂
  have hqG : q ∈ projZBarFiber I Y p₁ := hq_mem.1
  have hqY : q ∈ Y := hq_mem.2.1
  have hqZ : (I q).snd = (I p₂).snd := hq_mem.2.2
  have hGq : projZBarFiber I Y q = projZBarFiber I Y p₁ := h1 p₁ hp₁ q hqY hqG
  have hp₁Gq : p₁ ∈ projZBarFiber I Y q := by
    rw [hGq]
    exact mem_projZBarFiber_self hY I hp₁
  obtain ⟨zbar, hzbar_fst, hzbar_proj⟩ := hp₁Gq
  have horth_Z : dist p₂ zbar ^ 2 - dist q p₂ ^ 2 = dist q zbar ^ 2 := by
    rw [← I.dist_eq p₂ zbar, ← I.dist_eq q p₂, ← I.dist_eq q zbar,
      dist_sq_withLp_two, dist_sq_withLp_two, dist_sq_withLp_two]
    rw [mem_zBarFiber_iff] at hzbar_fst
    rw [hqZ, hzbar_fst, dist_self, dist_self, zero_pow two_ne_zero]
    rw [dist_comm (I p₂).fst (I q).fst, dist_comm (I p₂).snd (I zbar).snd]
    ring
  have hpyth_q : dist zbar q ^ 2 = dist zbar p₁ ^ 2 + dist p₁ q ^ 2 := by
    have h := hY.dist_sq_eq_dist_factorProj_sq_add zbar hqY
    rwa [hzbar_proj] at h
  have hpyth_p₂ : dist zbar p₂ ^ 2 = dist zbar p₁ ^ 2 + dist p₁ p₂ ^ 2 := by
    have h := hY.dist_sq_eq_dist_factorProj_sq_add zbar hp₂
    rwa [hzbar_proj] at h
  rw [dist_comm zbar q] at hpyth_q
  rw [dist_comm zbar p₂] at hpyth_p₂
  change dist p₁ p₂ ^ 2 = dist p₁ q ^ 2 + dist q p₂ ^ 2
  linarith

/-- Rectangle opposite-sides equality: if $u_1, u_2, v_1, v_2 \in Y$ satisfy
$u_2 = I(u_1, v_2)$, $v_1 = I(v_2, u_1)$, $u_1 = I(u_2, v_1)$, and $v_2 = I(v_1, u_2)$, then
$d(u_1, u_2)^2 = d(v_1, v_2)^2$ and $d(u_1, v_1)^2 = d(u_2, v_2)^2$. -/
private lemma dist_sq_rect_eq {x : X} {Y : Set X} (hY : IsFactorSubset x Y)
    (I : X ≃ᵢ WithLp 2 (Z × Z'))
    (h1 : ∀ p ∈ Y, ∀ q ∈ Y, q ∈ projZBarFiber I Y p → projZBarFiber I Y q = projZBarFiber I Y p)
    (h2 : ∀ p ∈ Y, ∀ q ∈ Y, ∃! r, r ∈ projZBarFiber I Y p ∩ interZFiber I Y q)
    {u₁ u₂ v₁ v₂ : X} (hu₁ : u₁ ∈ Y) (hu₂ : u₂ ∈ Y) (hv₁ : v₁ ∈ Y) (hv₂ : v₂ ∈ Y)
    (hu₁v₂ : fiberTrans I Y u₁ v₂ = u₂) (hv₂u₁ : fiberTrans I Y v₂ u₁ = v₁)
    (hu₂v₁ : fiberTrans I Y u₂ v₁ = u₁) (hv₁u₂ : fiberTrans I Y v₁ u₂ = v₂) :
    dist u₁ u₂ ^ 2 = dist v₁ v₂ ^ 2 ∧ dist u₁ v₁ ^ 2 = dist u₂ v₂ ^ 2 := by
  have e1 : dist u₁ v₂ ^ 2 = dist u₁ u₂ ^ 2 + dist u₂ v₂ ^ 2 := by
    simpa [hu₁v₂] using dist_sq_eq_fiberTrans_sq_add hY I h1 h2 hu₁ hv₂
  have e2 : dist v₂ u₁ ^ 2 = dist v₂ v₁ ^ 2 + dist v₁ u₁ ^ 2 := by
    simpa [hv₂u₁] using dist_sq_eq_fiberTrans_sq_add hY I h1 h2 hv₂ hu₁
  have e3 : dist u₂ v₁ ^ 2 = dist u₂ u₁ ^ 2 + dist u₁ v₁ ^ 2 := by
    simpa [hu₂v₁] using dist_sq_eq_fiberTrans_sq_add hY I h1 h2 hu₂ hv₁
  have e4 : dist v₁ u₂ ^ 2 = dist v₁ v₂ ^ 2 + dist v₂ u₂ ^ 2 := by
    simpa [hv₁u₂] using dist_sq_eq_fiberTrans_sq_add hY I h1 h2 hv₁ hu₂
  rw [dist_comm v₂ u₁, dist_comm v₂ v₁, dist_comm v₁ u₁] at e2
  rw [dist_comm u₂ u₁] at e3
  rw [dist_comm v₁ u₂, dist_comm v₂ u₂] at e4
  constructor <;> linarith

/-- The 4-equation rectangle Pythagorean identity: for any $p_1, p_2 \in Y$,
$d(p_1, p_2)^2 = d(I_{p_1, x}(p_1), I_{p_2, x}(p_2))^2 +
d(I_{x, p_1}(x), I_{x, p_2}(x))^2$. -/
private lemma dist_sq_eq_proj_fx_add_proj_gx {x : X} {Y : Set X} (hY : IsFactorSubset x Y)
    (I : X ≃ᵢ WithLp 2 (Z × Z'))
    (h1 : ∀ p ∈ Y, ∀ q ∈ Y, q ∈ projZBarFiber I Y p → projZBarFiber I Y q = projZBarFiber I Y p)
    (h2 : ∀ p ∈ Y, ∀ q ∈ Y, ∃! r, r ∈ projZBarFiber I Y p ∩ interZFiber I Y q)
    {p₁ p₂ : X} (hp₁ : p₁ ∈ Y) (hp₂ : p₂ ∈ Y) :
    dist p₁ p₂ ^ 2 =
      dist (fiberTrans I Y p₁ x) (fiberTrans I Y p₂ x) ^ 2 +
        dist (fiberTrans I Y x p₁) (fiberTrans I Y x p₂) ^ 2 := by
  have hx : x ∈ Y := hY.mem
  let f₁ := fiberTrans I Y p₁ x
  let f₂ := fiberTrans I Y p₂ x
  let g₁ := fiberTrans I Y x p₁
  let g₂ := fiberTrans I Y x p₂
  let r := fiberTrans I Y p₁ p₂
  have hf₁_mem := fiberTrans_mem I h2 hp₁ hx
  have hf₂_mem := fiberTrans_mem I h2 hp₂ hx
  have hg₁_mem := fiberTrans_mem I h2 hx hp₁
  have hg₂_mem := fiberTrans_mem I h2 hx hp₂
  have hr_mem := fiberTrans_mem I h2 hp₁ hp₂
  have hf₁Y : f₁ ∈ Y := hf₁_mem.2.1
  have hf₂Y : f₂ ∈ Y := hf₂_mem.2.1
  have hg₁Y : g₁ ∈ Y := hg₁_mem.2.1
  have hg₂Y : g₂ ∈ Y := hg₂_mem.2.1
  have hrY : r ∈ Y := hr_mem.2.1
  have hGr : projZBarFiber I Y r = projZBarFiber I Y p₁ := h1 p₁ hp₁ r hrY hr_mem.1
  have hGf₁ : projZBarFiber I Y f₁ = projZBarFiber I Y p₁ := h1 p₁ hp₁ f₁ hf₁Y hf₁_mem.1
  have hGf₂ : projZBarFiber I Y f₂ = projZBarFiber I Y p₂ := h1 p₂ hp₂ f₂ hf₂Y hf₂_mem.1
  have hGg₁ : projZBarFiber I Y g₁ = projZBarFiber I Y x := h1 x hx g₁ hg₁Y hg₁_mem.1
  have hGg₂ : projZBarFiber I Y g₂ = projZBarFiber I Y x := h1 x hx g₂ hg₂Y hg₂_mem.1
  have hrect1 := dist_sq_rect_eq hY I h1 h2 hp₁ hrY hg₁Y hg₂Y
    (by
      rw [fiberTrans_eq_iff I h2 hp₁ hg₂Y]
      exact ⟨hr_mem.1, hrY, hr_mem.2.2.trans hg₂_mem.2.2.symm⟩)
    (by
      rw [fiberTrans_eq_iff I h2 hg₂Y hp₁, hGg₂]
      exact hg₁_mem)
    (by
      rw [fiberTrans_eq_iff I h2 hrY hg₁Y, hGr]
      exact ⟨mem_projZBarFiber_self hY I hp₁, hp₁, hg₁_mem.2.2.symm⟩)
    (by
      rw [fiberTrans_eq_iff I h2 hg₁Y hrY, hGg₁]
      exact ⟨hg₂_mem.1, hg₂Y, hg₂_mem.2.2.trans hr_mem.2.2.symm⟩)
  have hrect2 := dist_sq_rect_eq hY I h1 h2 hrY hf₁Y hp₂ hf₂Y
    (by
      rw [fiberTrans_eq_iff I h2 hrY hf₂Y, hGr]
      exact ⟨hf₁_mem.1, hf₁Y, hf₁_mem.2.2.trans hf₂_mem.2.2.symm⟩)
    (by
      rw [fiberTrans_eq_iff I h2 hf₂Y hrY, hGf₂]
      exact ⟨mem_projZBarFiber_self hY I hp₂, hp₂, hr_mem.2.2.symm⟩)
    (by
      rw [fiberTrans_eq_iff I h2 hf₁Y hp₂, hGf₁]
      exact hr_mem)
    (by
      rw [fiberTrans_eq_iff I h2 hp₂ hf₁Y]
      exact ⟨hf₂_mem.1, hf₂Y, hf₂_mem.2.2.trans hf₁_mem.2.2.symm⟩)
  have hmain := dist_sq_eq_fiberTrans_sq_add hY I h1 h2 hp₁ hp₂
  change dist p₁ p₂ ^ 2 = dist f₁ f₂ ^ 2 + dist g₁ g₂ ^ 2
  linarith [hmain, hrect1.1, hrect2.2]

/-- Surjectivity of the decomposition map $Y \to F_x \times_{\ell^2} G_x$. -/
private lemma factorSubsetProd_surjective {x : X} {Y : Set X} (hY : IsFactorSubset x Y)
    (I : X ≃ᵢ WithLp 2 (Z × Z'))
    (h1 : ∀ p ∈ Y, ∀ q ∈ Y, q ∈ projZBarFiber I Y p → projZBarFiber I Y q = projZBarFiber I Y p)
    (h2 : ∀ p ∈ Y, ∀ q ∈ Y, ∃! r, r ∈ projZBarFiber I Y p ∩ interZFiber I Y q) :
    Function.Surjective (fun p : ↥Y ↦ WithLp.toLp 2
      (⟨fiberTrans I Y p.1 x, (fiberTrans_mem I h2 p.2 hY.mem).2⟩,
        ⟨fiberTrans I Y x p.1, (fiberTrans_mem I h2 hY.mem p.2).1⟩) :
      ↥Y → WithLp 2 (↥(interZFiber I Y x) × ↥(projZBarFiber I Y x))) := by
  intro w
  let f : ↥(interZFiber I Y x) := w.fst
  let g : ↥(projZBarFiber I Y x) := w.snd
  have hfY : f.1 ∈ Y := f.2.1
  have hgY : g.1 ∈ Y := projZBarFiber_subset hY I x g.2
  let p := fiberTrans I Y f.1 g.1
  have hp_mem := fiberTrans_mem I h2 hfY hgY
  have hpY : p ∈ Y := hp_mem.2.1
  refine ⟨⟨p, hpY⟩, ?_⟩
  have hGp : projZBarFiber I Y p = projZBarFiber I Y f.1 := h1 f.1 hfY p hpY hp_mem.1
  have hpx_eq_f : fiberTrans I Y p x = f.1 := by
    rw [fiberTrans_eq_iff I h2 hpY hY.mem, hGp]
    exact ⟨mem_projZBarFiber_self hY I hfY, f.2⟩
  have hxp_eq_g : fiberTrans I Y x p = g.1 := by
    rw [fiberTrans_eq_iff I h2 hY.mem hpY]
    exact ⟨g.2, hgY, hp_mem.2.2.symm⟩
  exact eq_of_withLp_fst_snd (Subtype.ext hpx_eq_f) (Subtype.ext hxp_eq_g)

/-- Explicit isometric equivalence $Y \simeq_i F_x \times_{\ell^2} G_x$ under the
disjoint-projection hypotheses for intersections and projections of factor subsets. -/
noncomputable def factorSubsetProdEquiv {x : X} {Y : Set X} (hY : IsFactorSubset x Y)
    (I : X ≃ᵢ WithLp 2 (Z × Z'))
    (h1 : ∀ p ∈ Y, ∀ q ∈ Y, q ∈ projZBarFiber I Y p → projZBarFiber I Y q = projZBarFiber I Y p)
    (h2 : ∀ p ∈ Y, ∀ q ∈ Y, ∃! r, r ∈ projZBarFiber I Y p ∩ interZFiber I Y q) :
    ↥Y ≃ᵢ WithLp 2 (↥(interZFiber I Y x) × ↥(projZBarFiber I Y x)) :=
  let φ : ↥Y → WithLp 2 (↥(interZFiber I Y x) × ↥(projZBarFiber I Y x)) := fun p ↦
    WithLp.toLp 2
      (⟨fiberTrans I Y p.1 x, (fiberTrans_mem I h2 p.2 hY.mem).2⟩,
        ⟨fiberTrans I Y x p.1, (fiberTrans_mem I h2 hY.mem p.2).1⟩)
  have hφ_iso : Isometry φ := Isometry.of_dist_eq fun p₁ p₂ ↦ by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_withLp_two]
    simp only [φ, WithLp.toLp_fst, WithLp.toLp_snd, Subtype.dist_eq]
    exact (dist_sq_eq_proj_fx_add_proj_gx hY I h1 h2 p₁.2 p₂.2).symm
  { toEquiv := Equiv.ofBijective φ
      ⟨hφ_iso.injective, factorSubsetProd_surjective hY I h1 h2⟩
    isometry_toFun := hφ_iso }

/-- First coordinate of `factorSubsetProdEquiv` lies in $G_p \cap F_x$. -/
theorem factorSubsetProdEquiv_fst_mem {x : X} {Y : Set X} (hY : IsFactorSubset x Y)
    (I : X ≃ᵢ WithLp 2 (Z × Z'))
    (h1 : ∀ p ∈ Y, ∀ q ∈ Y, q ∈ projZBarFiber I Y p → projZBarFiber I Y q = projZBarFiber I Y p)
    (h2 : ∀ p ∈ Y, ∀ q ∈ Y, ∃! r, r ∈ projZBarFiber I Y p ∩ interZFiber I Y q)
    (p : ↥Y) :
    ((factorSubsetProdEquiv hY I h1 h2 p).fst : X) ∈
      projZBarFiber I Y p.1 ∩ interZFiber I Y x :=
  fiberTrans_mem I h2 p.2 hY.mem

/-- Second coordinate of `factorSubsetProdEquiv` lies in $G_x \cap F_p$. -/
theorem factorSubsetProdEquiv_snd_mem {x : X} {Y : Set X} (hY : IsFactorSubset x Y)
    (I : X ≃ᵢ WithLp 2 (Z × Z'))
    (h1 : ∀ p ∈ Y, ∀ q ∈ Y, q ∈ projZBarFiber I Y p → projZBarFiber I Y q = projZBarFiber I Y p)
    (h2 : ∀ p ∈ Y, ∀ q ∈ Y, ∃! r, r ∈ projZBarFiber I Y p ∩ interZFiber I Y q)
    (p : ↥Y) :
    ((factorSubsetProdEquiv hY I h1 h2 p).snd : X) ∈
      projZBarFiber I Y x ∩ interZFiber I Y p.1 :=
  fiberTrans_mem I h2 hY.mem p.2

/-- Criterion for a factor subset $Y \in \mathcal{F}_x$ to split along a product decomposition
$I : X \simeq_i Z \times_{\ell^2} Z'$: if (1) $q \in G_p \implies G_q = G_p$ for all
$p, q \in Y$ and (2) $G_p \cap F_q$ is a singleton for all $p, q \in Y$, where
$G_p = \pi_Y(\bar{Z}_p)$ and $F_p = Y \cap Z_p$, then $F_x$ and $G_x$ are factor subsets of
$Y$ (and hence of $X$) and $Y \simeq_i F_x \times_{\ell^2} G_x$. -/
theorem factorSubset_prod_of_disjoint_proj {x : X} {Y : Set X} (hY : IsFactorSubset x Y)
    (I : X ≃ᵢ WithLp 2 (Z × Z'))
    (h1 : ∀ p ∈ Y, ∀ q ∈ Y, q ∈ projZBarFiber I Y p → projZBarFiber I Y q = projZBarFiber I Y p)
    (h2 : ∀ p ∈ Y, ∀ q ∈ Y, ∃! r, r ∈ projZBarFiber I Y p ∩ interZFiber I Y q) :
    IsFactorSubset ⟨x, hY.mem⟩ (Subtype.val ⁻¹' interZFiber I Y x) ∧
      IsFactorSubset ⟨x, hY.mem⟩ (Subtype.val ⁻¹' projZBarFiber I Y x) ∧
      IsFactorSubset x (interZFiber I Y x) ∧
      IsFactorSubset x (projZBarFiber I Y x) ∧
      Nonempty (↥Y ≃ᵢ WithLp 2 (↥(interZFiber I Y x) × ↥(projZBarFiber I Y x))) := by
  have hx : x ∈ Y := hY.mem
  let E := factorSubsetProdEquiv hY I h1 h2
  have hxx : fiberTrans I Y x x = x := by
    rw [fiberTrans_eq_iff I h2 hx hx]
    exact ⟨mem_projZBarFiber_self hY I hx, mem_interZFiber_self I hx⟩
  have hFx_in_Y : IsFactorSubset ⟨x, hx⟩ (Subtype.val ⁻¹' interZFiber I Y x) := by
    refine ⟨mem_interZFiber_self I hx,
      ↥(interZFiber I Y x), ↥(projZBarFiber I Y x), inferInstance, inferInstance, E, ?_⟩
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hEx_snd : (E ⟨x, hx⟩).snd = ⟨x, mem_projZBarFiber_self hY I hx⟩ :=
      Subtype.ext hxx
    rw [hEx_snd, Subtype.ext_iff]
    change p.1 ∈ interZFiber I Y x ↔ fiberTrans I Y x p.1 = x
    constructor
    · intro hpF
      rw [fiberTrans_eq_iff I h2 hx p.2]
      exact ⟨mem_projZBarFiber_self hY I hx, hx, hpF.2.symm⟩
    · intro hxp
      have hm := (fiberTrans_mem I h2 hx p.2).2
      rw [hxp] at hm
      exact ⟨p.2, hm.2.symm⟩
  have hGx_in_Y : IsFactorSubset ⟨x, hx⟩ (Subtype.val ⁻¹' projZBarFiber I Y x) := by
    refine ⟨mem_projZBarFiber_self hY I hx,
      ↥(projZBarFiber I Y x), ↥(interZFiber I Y x), inferInstance, inferInstance,
      E.trans withLpTwoSwap, ?_⟩
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, IsometryEquiv.trans_apply]
    have hEx_fst : (E ⟨x, hx⟩).fst = ⟨x, mem_interZFiber_self I hx⟩ :=
      Subtype.ext hxx
    change p.1 ∈ projZBarFiber I Y x ↔ (E p).fst = (E ⟨x, hx⟩).fst
    rw [hEx_fst, Subtype.ext_iff]
    change p.1 ∈ projZBarFiber I Y x ↔ fiberTrans I Y p.1 x = x
    constructor
    · intro hpG
      have hGp : projZBarFiber I Y p.1 = projZBarFiber I Y x := h1 x hx p.1 p.2 hpG
      rw [fiberTrans_eq_iff I h2 p.2 hx, hGp]
      exact ⟨mem_projZBarFiber_self hY I hx, mem_interZFiber_self I hx⟩
    · intro hpx
      have hm := (fiberTrans_mem I h2 p.2 hx).1
      rw [hpx] at hm
      have hGx : projZBarFiber I Y x = projZBarFiber I Y p.1 := h1 p.1 p.2 x hx hm
      rw [hGx]
      exact mem_projZBarFiber_self hY I p.2
  have hFx_X : IsFactorSubset x (interZFiber I Y x) :=
    hY.trans_subset (interZFiber_subset I Y x) hFx_in_Y
  have hGx_X : IsFactorSubset x (projZBarFiber I Y x) :=
    hY.trans_subset (projZBarFiber_subset hY I x) hGx_in_Y
  exact ⟨hFx_in_Y, hGx_in_Y, hFx_X, hGx_X, ⟨E⟩⟩

end IntersectionsAndProjections

end Papers.arxiv_2503_00864
