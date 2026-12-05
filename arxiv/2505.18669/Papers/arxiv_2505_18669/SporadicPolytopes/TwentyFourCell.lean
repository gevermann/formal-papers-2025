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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_18669.OptimalRatio
public import Papers.arxiv_2505_18669.SporadicPolytopes.Helpers

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme

/-!
# Regular 24-Cell in $\mathbb{R}^4$ (Table 3)

Complete formalization under standard Lean axioms of the regular $24$-cell in
`EuclideanSpace ℝ (Fin 4)` (Tarmet, Section 5, Table 3): vertex set `tfcVerts` of the $24$ vectors
$\pm e_i \pm e_j$ ($0 \le i < j < 4$), half-space description via the $24$ unit dual vertices
`tfcDualVerts` ($\pm e_k$ and $(\pm 1/2, \pm 1/2, \pm 1/2, \pm 1/2)$), polar self-duality up to
scaling, full flag-transitivity (`Convex.IsRegularPolytope`), edge characterization, edge length
$\sqrt{2}$, parallel diameter $2\sqrt{2} = 2\ell$, and unique optimal GCG contraction ratio
$r_{\mathrm{opt}} = 2 / 3$ with Open Set Condition verification.

## Main declarations

- **Vertex sets and polytope**: `tfcVerts`, `tfcVerts_def`, `mem_tfcVerts_iff`, `tfcVerts_card`,
  `twentyFourCell`, `twentyFourCell_def`, `tfcDualVerts`, `tfcDualVerts_def`,
  `mem_tfcDualVerts_iff`, `tfcDualVerts_card`, `norm_mem_tfcVerts`, `norm_mem_tfcDualVerts`.
- **Half-space, regularity, and polarity**: `twentyFourCell_eq_halfspace`,
  `isPolytope_twentyFourCell`, `isFullDimensional_twentyFourCell`,
  `zero_mem_interior_twentyFourCell`, `extremePoints_twentyFourCell`,
  `hasCentroidAtOrigin_twentyFourCell`, `twentyFourCell_polar_tfcDualVerts`,
  `isRegularPolytope_twentyFourCell`.
- **Edges, invariants, and optimal ratio**: `isEdge_twentyFourCell_of_inner_eq`,
  `isEdge_twentyFourCell_iff`, `isEdge_twentyFourCell_base`, `edgeLength_twentyFourCell`,
  `deltaParallel_twentyFourCell`, `optimalRatioFormula_twentyFourCell`,
  `isOptimalRatio_twentyFourCell`, `isOptimalRatio_twentyFourCell_iff`,
  `satisfiesOSC_twentyFourCell`.

## Source correspondence

Corresponds to `main.tex`:
- Section 5, Table 3 (line 502): regular 24-cell invariants $\delta_\parallel = 2\ell$ and
  $r_{\mathrm{opt}} = 2/3$.
-/

@[expose] public section

open Set TopologicalSpace Metric
open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_2505_18669

/-! ### 1. Vertex sets, norms, and symmetries -/

/-- The 24 vertices `±eᵢ ± eⱼ` (`0 ≤ i < j < 4`) of the regular 24-cell in
`EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def tfcVerts : Finset (EuclideanSpace ℝ (Fin 4)) :=
  (Finset.univ.filter fun q : (Fin 4 × Fin 4) × (Bool × Bool) ↦ q.1.1 < q.1.2).image
    fun q ↦ spSgn q.2.1 • EuclideanSpace.single q.1.1 (1 : ℝ) +
      spSgn q.2.2 • EuclideanSpace.single q.1.2 (1 : ℝ)

/-- Definitional unfolding of `tfcVerts`. -/
theorem tfcVerts_def : tfcVerts =
    (Finset.univ.filter fun q : (Fin 4 × Fin 4) × (Bool × Bool) ↦ q.1.1 < q.1.2).image
      fun q ↦ spSgn q.2.1 • EuclideanSpace.single q.1.1 (1 : ℝ) +
        spSgn q.2.2 • EuclideanSpace.single q.1.2 (1 : ℝ) :=
  rfl

/-- Membership characterization for `tfcVerts`. -/
theorem mem_tfcVerts_iff {v : EuclideanSpace ℝ (Fin 4)} :
    v ∈ tfcVerts ↔ ∃ i j : Fin 4, i ≠ j ∧ ∃ b₁ b₂ : Bool,
      v = spSgn b₁ • EuclideanSpace.single i (1 : ℝ) +
        spSgn b₂ • EuclideanSpace.single j (1 : ℝ) := by
  simp only [tfcVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨i, j, b₁, b₂, hij, rfl⟩
    exact ⟨i, j, hij.ne, b₁, b₂, rfl⟩
  · rintro ⟨i, j, hij, b₁, b₂, rfl⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, b₁, b₂, hlt, rfl⟩
    · exact ⟨j, i, b₂, b₁, hgt, add_comm _ _⟩

/-- `tfcVerts` has cardinality `24`. -/
theorem tfcVerts_card : tfcVerts.card = 24 := by
  classical
  let dom : Finset ((Fin 4 × Fin 4) × (Bool × Bool)) :=
    Finset.univ.filter fun q ↦ q.1.1 < q.1.2
  have hdom : dom.card = 24 := by decide
  rw [tfcVerts, ← hdom]
  refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq ↦ ?_
  rcases q₁ with ⟨⟨i₁, j₁⟩, ⟨b₁, c₁⟩⟩
  rcases q₂ with ⟨⟨i₂, j₂⟩, ⟨b₂, c₂⟩⟩
  have hij₁ : i₁ < j₁ := (Finset.mem_filter.mp hq₁).2
  have hij₂ : i₂ < j₂ := (Finset.mem_filter.mp hq₂).2
  have heval (k : Fin 4) :
      (if k = i₁ then spSgn b₁ else 0) + (if k = j₁ then spSgn c₁ else 0) =
      (if k = i₂ then spSgn b₂ else 0) + (if k = j₂ then spSgn c₂ else 0) := by
    have hk := congrArg (· k) heq
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply] using hk
  have hsgn_ne (b : Bool) : spSgn b ≠ 0 := by cases b <;> norm_num
  have hmem₁ : ∀ k : Fin 4, (k = i₁ ∨ k = j₁) → (k = i₂ ∨ k = j₂) := fun k hk ↦ by
    have hv := heval k
    by_contra hnot
    push Not at hnot
    rcases hk with rfl | rfl
    · simp [hij₁.ne, hnot.1, hnot.2, hsgn_ne] at hv
    · simp [hij₁.ne.symm, hnot.1, hnot.2, hsgn_ne] at hv
  have hi_eq : i₁ = i₂ ∧ j₁ = j₂ := by
    rcases hmem₁ i₁ (Or.inl rfl) with rfl | h1
    · rcases hmem₁ j₁ (Or.inr rfl) with h2 | rfl
      · exact absurd h2 hij₁.ne.symm
      · exact ⟨rfl, rfl⟩
    · rcases hmem₁ j₁ (Or.inr rfl) with h2 | h2
      · subst h1; subst h2; exact absurd (hij₁.trans hij₂) (lt_irrefl _)
      · subst h1; subst h2; exact absurd hij₁ (lt_irrefl _)
  rcases hi_eq with ⟨rfl, rfl⟩
  have hb : b₁ = b₂ := by
    have hv := heval i₁
    simp only [ite_true, hij₁.ne, ite_false, add_zero] at hv
    cases b₁ <;> cases b₂ <;> norm_num at hv <;> rfl
  have hc : c₁ = c₂ := by
    have hv := heval j₁
    simp only [hij₁.ne.symm, ite_false, ite_true, zero_add] at hv
    cases c₁ <;> cases c₂ <;> norm_num at hv <;> rfl
  subst hb; subst hc; rfl

/-- The regular 24-cell in `EuclideanSpace ℝ (Fin 4)` as the convex hull of `tfcVerts`. -/
noncomputable def twentyFourCell : Set (EuclideanSpace ℝ (Fin 4)) :=
  convexHull ℝ (tfcVerts : Set _)

/-- Definitional unfolding of `twentyFourCell`. -/
theorem twentyFourCell_def : twentyFourCell = convexHull ℝ (tfcVerts : Set _) := rfl

/-- The 24 vertices `±eₖ` and `(±1/2, ±1/2, ±1/2, ±1/2)` of the dual regular 24-cell in
`EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def tfcDualVerts : Finset (EuclideanSpace ℝ (Fin 4)) :=
  (Finset.univ.image fun p : Fin 4 × Bool ↦
    spSgn p.2 • EuclideanSpace.single p.1 (1 : ℝ)) ∪
  (Finset.univ.image fun s : Fin 4 → Bool ↦
    WithLp.toLp 2 fun k : Fin 4 ↦ spSgn (s k) / 2)

/-- Definitional unfolding of `tfcDualVerts`. -/
theorem tfcDualVerts_def : tfcDualVerts =
    (Finset.univ.image fun p : Fin 4 × Bool ↦
      spSgn p.2 • EuclideanSpace.single p.1 (1 : ℝ)) ∪
    (Finset.univ.image fun s : Fin 4 → Bool ↦
      WithLp.toLp 2 fun k : Fin 4 ↦ spSgn (s k) / 2) :=
  rfl

/-- Membership characterization for `tfcDualVerts`. -/
theorem mem_tfcDualVerts_iff {u : EuclideanSpace ℝ (Fin 4)} :
    u ∈ tfcDualVerts ↔
      (∃ k : Fin 4, ∃ b : Bool, u = spSgn b • EuclideanSpace.single k (1 : ℝ)) ∨
      (∃ s : Fin 4 → Bool, u = WithLp.toLp 2 fun k : Fin 4 ↦ spSgn (s k) / 2) := by
  simp only [tfcDualVerts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro (⟨k, b, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inl ⟨k, b, rfl⟩
    · exact Or.inr ⟨s, rfl⟩
  · rintro (⟨k, b, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inl ⟨k, b, rfl⟩
    · exact Or.inr ⟨s, rfl⟩

/-- `tfcDualVerts` has cardinality `24`. -/
theorem tfcDualVerts_card : tfcDualVerts.card = 24 := by
  classical
  let A : Finset (EuclideanSpace ℝ (Fin 4)) :=
    Finset.univ.image fun p : Fin 4 × Bool ↦ spSgn p.2 • EuclideanSpace.single p.1 (1 : ℝ)
  let B : Finset (EuclideanSpace ℝ (Fin 4)) :=
    Finset.univ.image fun s : Fin 4 → Bool ↦ WithLp.toLp 2 fun k : Fin 4 ↦ spSgn (s k) / 2
  have hA : A.card = 8 := by
    rw [← show (Finset.univ : Finset (Fin 4 × Bool)).card = 8 by decide]
    refine Finset.card_image_of_injective _ fun ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ h ↦ ?_
    have hk : k₁ = k₂ := by
      by_contra hne
      have hk1 := congrArg (· k₁) h
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true, mul_one,
        hne, ite_false, mul_zero] at hk1
      cases b₁ <;> norm_num at hk1
    subst hk
    have hk1 := congrArg (· k₁) h
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true, mul_one] at hk1
    have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> norm_num at hk1 <;> rfl
    subst hb; rfl
  have hB : B.card = 16 := by
    rw [← show (Finset.univ : Finset (Fin 4 → Bool)).card = 16 by simp]
    refine Finset.card_image_of_injective _ fun s₁ s₂ h ↦ funext fun k ↦ ?_
    have hk := congrArg (· k) h
    simp only at hk
    cases h1 : s₁ k <;> cases h2 : s₂ k <;> simp [h1, h2] at hk
    · rfl
    · norm_num at hk
    · norm_num at hk
    · rfl
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro u huA huB
    rcases Finset.mem_image.mp huA with ⟨⟨k, b⟩, -, rfl⟩
    rcases Finset.mem_image.mp huB with ⟨s, -, hs⟩
    have h0 := congrArg (· (k + 1)) hs
    have hne : k + 1 ≠ k := by fin_cases k <;> decide
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, hne, ite_false, mul_zero] at h0
    cases hs' : s (k + 1) <;> simp [hs'] at h0
  change (A ∪ B).card = 24
  rw [Finset.card_union_of_disjoint hdisj, hA, hB]

private lemma inner_basis_left (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = x i := by
  rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]

private lemma inner_basis_right (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x i := by
  rw [real_inner_comm, inner_basis_left]

/-- Every vertex of `tfcVerts` has Euclidean norm `√2`. -/
theorem norm_mem_tfcVerts {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ tfcVerts) :
    ‖v‖ = Real.sqrt 2 := by
  obtain ⟨i, j, hij, b₁, b₂, rfl⟩ := mem_tfcVerts_iff.mp hv
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
    ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_basis_left, PiLp.single_apply, hij, hij.symm, ite_true, ite_false]
  rw [mul_one, mul_one, mul_zero, mul_zero, ← sq, ← sq, spSgn_sq, spSgn_sq]
  norm_num

/-- Every vertex of `tfcDualVerts` has Euclidean norm `1`. -/
theorem norm_mem_tfcDualVerts {u : EuclideanSpace ℝ (Fin 4)} (hu : u ∈ tfcDualVerts) :
    ‖u‖ = 1 := by
  rcases mem_tfcDualVerts_iff.mp hu with ⟨k, b, rfl⟩ | ⟨s, rfl⟩
  · rw [norm_smul, Real.norm_eq_abs, spSgn_abs, one_mul,
      ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
      inner_basis_left, PiLp.single_apply]
    simp
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, spE4NormSq]
    simp only [div_pow, spSgn_sq]
    norm_num

private lemma tfcVerts_neg {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ tfcVerts) :
    -v ∈ tfcVerts := by
  obtain ⟨i, j, hij, b₁, b₂, rfl⟩ := mem_tfcVerts_iff.mp hv
  refine mem_tfcVerts_iff.mpr ⟨i, j, hij, !b₁, !b₂, ?_⟩
  ext k
  cases b₁ <;> cases b₂ <;> simp [PiLp.add_apply] <;> ring

private lemma tfcDualVerts_neg {u : EuclideanSpace ℝ (Fin 4)} (hu : u ∈ tfcDualVerts) :
    -u ∈ tfcDualVerts := by
  rcases mem_tfcDualVerts_iff.mp hu with ⟨k, b, rfl⟩ | ⟨s, rfl⟩
  · refine mem_tfcDualVerts_iff.mpr (Or.inl ⟨k, !b, ?_⟩)
    ext i; cases b <;> simp
  · refine mem_tfcDualVerts_iff.mpr (Or.inr ⟨fun k ↦ !(s k), ?_⟩)
    ext i; cases hs : s i <;> simp [hs] <;> ring

private lemma signFlip_basis (s : Fin 4 → Bool) (i : Fin 4) :
    spSignFlip s (EuclideanSpace.single i (1 : ℝ)) =
      spSgn (s i) • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  simp only [spSignFlip_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases h : k = i <;> simp [h]

private lemma coordPerm_basis (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    spCoordPerm σ (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single (σ.symm i) (1 : ℝ) := by
  ext k
  simp only [spCoordPerm_apply, PiLp.single_apply]
  congr 1
  exact propext (Equiv.eq_symm_apply σ).symm

private lemma signFlip_mem_tfcVerts (s : Fin 4 → Bool) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ tfcVerts) : spSignFlip s v ∈ tfcVerts := by
  obtain ⟨i, j, hij, b₁, b₂, rfl⟩ := mem_tfcVerts_iff.mp hv
  refine mem_tfcVerts_iff.mpr ⟨i, j, hij, s i == b₁, s j == b₂, ?_⟩
  rw [map_add, map_smul, map_smul, signFlip_basis, signFlip_basis, smul_smul, smul_smul,
    spSgn_mul_spSgn, spSgn_mul_spSgn]
  simp only [Bool.beq_comm]

private lemma signFlip_mem_tfcDualVerts (s : Fin 4 → Bool) {u : EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ tfcDualVerts) : spSignFlip s u ∈ tfcDualVerts := by
  rcases mem_tfcDualVerts_iff.mp hu with ⟨k, b, rfl⟩ | ⟨t, rfl⟩
  · refine mem_tfcDualVerts_iff.mpr (Or.inl ⟨k, s k == b, ?_⟩)
    rw [map_smul, signFlip_basis, smul_smul, spSgn_mul_spSgn]
    simp only [Bool.beq_comm]
  · refine mem_tfcDualVerts_iff.mpr (Or.inr ⟨fun k ↦ s k == t k, ?_⟩)
    ext k
    simp only [spSignFlip_apply]
    rw [← spSgn_mul_spSgn, mul_div_assoc]

private lemma coordPerm_mem_tfcVerts (σ : Equiv.Perm (Fin 4)) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ tfcVerts) : spCoordPerm σ v ∈ tfcVerts := by
  obtain ⟨i, j, hij, b₁, b₂, rfl⟩ := mem_tfcVerts_iff.mp hv
  refine mem_tfcVerts_iff.mpr ⟨σ.symm i, σ.symm j, σ.symm.injective.ne hij, b₁, b₂, ?_⟩
  rw [map_add, map_smul, map_smul, coordPerm_basis, coordPerm_basis]

private lemma coordPerm_mem_tfcDualVerts (σ : Equiv.Perm (Fin 4)) {u : EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ tfcDualVerts) : spCoordPerm σ u ∈ tfcDualVerts := by
  rcases mem_tfcDualVerts_iff.mp hu with ⟨k, b, rfl⟩ | ⟨t, rfl⟩
  · refine mem_tfcDualVerts_iff.mpr (Or.inl ⟨σ.symm k, b, ?_⟩)
    rw [map_smul, coordPerm_basis]
  · exact mem_tfcDualVerts_iff.mpr (Or.inr ⟨fun k ↦ t (σ k), rfl⟩)

private noncomputable def tfcHadamardFun (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  spVec4
    ((x 0 + x 1 + x 2 + x 3) / 2)
    ((x 0 + x 1 - x 2 - x 3) / 2)
    ((x 0 - x 1 + x 2 - x 3) / 2)
    ((x 0 - x 1 - x 2 + x 3) / 2)

private noncomputable def tfcHadamard :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun := tfcHadamardFun
  invFun := tfcHadamardFun
  left_inv x := by ext i; fin_cases i <;> simp [tfcHadamardFun] <;> ring
  right_inv x := by ext i; fin_cases i <;> simp [tfcHadamardFun] <;> ring
  map_add' x y := by ext i; fin_cases i <;> simp [tfcHadamardFun] <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp [tfcHadamardFun] <;> ring
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖tfcHadamardFun x‖ ^ 2 = ‖x‖ ^ 2
    simp only [spE4NormSq, tfcHadamardFun, spVec4_0, spVec4_1, spVec4_2, spVec4_3]
    ring

private lemma tfcHadamard_apply (x : EuclideanSpace ℝ (Fin 4)) :
    tfcHadamard x = tfcHadamardFun x := rfl

private lemma tfcHadamard_half_all :
    tfcHadamard (WithLp.toLp 2 fun _ : Fin 4 ↦ (1 : ℝ) / 2) = spVec4 1 0 0 0 := by
  ext i; fin_cases i <;> simp [tfcHadamard_apply, tfcHadamardFun]
  norm_num

private def tfcHadamardImg (i j : Fin 4) (b₂ : Bool) : Fin 4 × Fin 4 × Bool × Bool :=
  match i, j, b₂ with
  | ⟨0, _⟩, ⟨1, _⟩, true  => (0, 1, true, true)
  | ⟨0, _⟩, ⟨1, _⟩, false => (2, 3, true, true)
  | ⟨0, _⟩, ⟨2, _⟩, true  => (0, 2, true, true)
  | ⟨0, _⟩, ⟨2, _⟩, false => (1, 3, true, true)
  | ⟨0, _⟩, ⟨3, _⟩, true  => (0, 3, true, true)
  | ⟨0, _⟩, ⟨3, _⟩, false => (1, 2, true, true)
  | ⟨1, _⟩, ⟨2, _⟩, true  => (0, 3, true, false)
  | ⟨1, _⟩, ⟨2, _⟩, false => (1, 2, true, false)
  | ⟨1, _⟩, ⟨3, _⟩, true  => (0, 2, true, false)
  | ⟨1, _⟩, ⟨3, _⟩, false => (1, 3, true, false)
  | ⟨2, _⟩, ⟨3, _⟩, true  => (0, 1, true, false)
  | ⟨2, _⟩, ⟨3, _⟩, false => (2, 3, true, false)
  | _, _, _ => (0, 1, true, true)

private lemma tfcHadamard_mem_tfcVerts {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ tfcVerts) :
    tfcHadamard v ∈ tfcVerts := by
  have hpos : ∀ i j : Fin 4, i < j → ∀ b₂ : Bool,
      tfcHadamard (EuclideanSpace.single i (1 : ℝ) +
        spSgn b₂ • EuclideanSpace.single j (1 : ℝ)) ∈ tfcVerts := fun i j hij b₂ ↦ by
    let r := tfcHadamardImg i j b₂
    have hne : r.1 ≠ r.2.1 := by fin_cases i <;> fin_cases j <;> cases b₂ <;> decide
    refine mem_tfcVerts_iff.mpr ⟨r.1, r.2.1, hne, r.2.2.1, r.2.2.2, ?_⟩
    fin_cases i <;> fin_cases j <;> cases b₂
    all_goals first
      | exact absurd hij (by decide)
      | (ext k; fin_cases k <;> simp [tfcHadamard_apply, tfcHadamardFun, r, tfcHadamardImg])
    all_goals norm_num
  obtain ⟨i, j, hij, b₁, b₂, rfl⟩ := mem_tfcVerts_iff.mp hv
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · cases b₁
    · have hneg : spSgn false • EuclideanSpace.single i (1 : ℝ) +
          spSgn b₂ • EuclideanSpace.single j (1 : ℝ) =
          -(EuclideanSpace.single i (1 : ℝ) +
            spSgn (!b₂) • EuclideanSpace.single j (1 : ℝ)) := by
        ext k; cases b₂ <;> simp [PiLp.add_apply] <;> ring
      rw [hneg, map_neg]
      exact tfcVerts_neg (hpos i j hlt (!b₂))
    · simpa [spSgn_true, one_smul] using hpos i j hlt b₂
  · cases b₂
    · have hneg : spSgn b₁ • EuclideanSpace.single i (1 : ℝ) +
          spSgn false • EuclideanSpace.single j (1 : ℝ) =
          -(EuclideanSpace.single j (1 : ℝ) +
            spSgn (!b₁) • EuclideanSpace.single i (1 : ℝ)) := by
        ext k; cases b₁ <;> simp [PiLp.add_apply]
      rw [hneg, map_neg]
      exact tfcVerts_neg (hpos j i hgt (!b₁))
    · simpa [add_comm, spSgn_true, one_smul] using hpos j i hgt b₁

/-! ### 2. Half-space characterization, polytope properties, and polar duality -/

private lemma tfc_halfspace_forward {v u : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ tfcVerts) (hu : u ∈ tfcDualVerts) : ⟪v, u⟫ ≤ 1 := by
  obtain ⟨i, j, hij, b₁, b₂, rfl⟩ := mem_tfcVerts_iff.mp hv
  have hsgn_le (a b : Bool) : spSgn a * spSgn b ≤ 1 := by
    cases a <;> cases b <;> norm_num
  rcases mem_tfcDualVerts_iff.mp hu with ⟨k, b, rfl⟩ | ⟨s, rfl⟩
  · simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
      inner_basis_left, PiLp.single_apply]
    split_ifs with hik hjk
    · exact absurd (hik.trans hjk.symm) hij
    · simp only [mul_one, mul_zero, add_zero]
      exact hsgn_le b b₁
    · simp only [mul_one, mul_zero, zero_add]
      exact hsgn_le b b₂
    · simp only [mul_zero, add_zero]; norm_num
  · simp only [inner_add_left, real_inner_smul_left, inner_basis_left]
    have h1 : spSgn b₁ * (spSgn (s i) / 2) ≤ 1 / 2 := by
      have := hsgn_le b₁ (s i); linarith
    have h2 : spSgn b₂ * (spSgn (s j) / 2) ≤ 1 / 2 := by
      have := hsgn_le b₂ (s j); linarith
    linarith

private lemma zero_mem_twentyFourCell :
    (0 : EuclideanSpace ℝ (Fin 4)) ∈ twentyFourCell :=
  spZero_mem_convexHull_of_neg_mem
    ⟨spVec4 1 1 0 0, mem_tfcVerts_iff.mpr ⟨0, 1, by decide, true, true, by
      ext i; fin_cases i <;> simp [PiLp.add_apply]⟩⟩
    fun _ ↦ tfcVerts_neg

private lemma basis_mem_twentyFourCell (i : Fin 4) :
    (1 : ℝ) • EuclideanSpace.single i (1 : ℝ) ∈ twentyFourCell := by
  have hij : i ≠ i + 1 := by fin_cases i <;> decide
  have hv1 : EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single (i + 1) (1 : ℝ) ∈
      twentyFourCell :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_tfcVerts_iff.mpr
      ⟨i, i + 1, hij, true, true, by simp⟩))
  have hv2 : EuclideanSpace.single i (1 : ℝ) +
      spSgn false • EuclideanSpace.single (i + 1) (1 : ℝ) ∈ twentyFourCell :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_tfcVerts_iff.mpr
      ⟨i, i + 1, hij, true, false, by simp⟩))
  have hmid : (1 : ℝ) • EuclideanSpace.single i (1 : ℝ) =
      (1 / 2 : ℝ) • (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single (i + 1) (1 : ℝ)) +
      (1 / 2 : ℝ) • (EuclideanSpace.single i (1 : ℝ) +
        spSgn false • EuclideanSpace.single (i + 1) (1 : ℝ)) := by
    simp only [spSgn_false, neg_smul, one_smul]; module
  rw [hmid]
  exact (convex_convexHull ℝ _) hv1 hv2 (by norm_num) (by norm_num) (by norm_num)

private lemma twentyFourCell_halfspace_sorted {z : EuclideanSpace ℝ (Fin 4)}
    (hz3 : 0 ≤ z 3) (hz32 : z 3 ≤ z 2) (hz21 : z 2 ≤ z 1) (hz10 : z 1 ≤ z 0)
    (hle : ∀ u ∈ tfcDualVerts, ⟪z, u⟫ ≤ 1) : z ∈ twentyFourCell := by
  have he₀ : spVec4 1 0 0 0 ∈ twentyFourCell := by
    have heq : spVec4 1 0 0 0 = (1 : ℝ) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    rw [heq]; exact basis_mem_twentyFourCell 0
  have h01 : spVec4 1 1 0 0 ∈ twentyFourCell := subset_convexHull ℝ _ <| Finset.mem_coe.mpr <|
    mem_tfcVerts_iff.mpr ⟨0, 1, by decide, true, true, by
      ext i; fin_cases i <;> simp [PiLp.add_apply]⟩
  have h02 : spVec4 1 0 1 0 ∈ twentyFourCell := subset_convexHull ℝ _ <| Finset.mem_coe.mpr <|
    mem_tfcVerts_iff.mpr ⟨0, 2, by decide, true, true, by
      ext i; fin_cases i <;> simp [PiLp.add_apply]⟩
  have h03 : spVec4 1 0 0 1 ∈ twentyFourCell := subset_convexHull ℝ _ <| Finset.mem_coe.mpr <|
    mem_tfcVerts_iff.mpr ⟨0, 3, by decide, true, true, by
      ext i; fin_cases i <;> simp [PiLp.add_apply]⟩
  have h12 : spVec4 0 1 1 0 ∈ twentyFourCell := subset_convexHull ℝ _ <| Finset.mem_coe.mpr <|
    mem_tfcVerts_iff.mpr ⟨1, 2, by decide, true, true, by
      ext i; fin_cases i <;> simp [PiLp.add_apply]⟩
  have hz0_le : z 0 ≤ 1 := by
    have hdot := hle (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
      (mem_tfcDualVerts_iff.mpr (Or.inl ⟨0, true, by simp⟩))
    simpa [inner_basis_right] using hdot
  have hsum_le : z 0 + z 1 + z 2 + z 3 ≤ 2 := by
    have hdot := hle (WithLp.toLp 2 fun _ : Fin 4 ↦ (1 : ℝ) / 2)
      (mem_tfcDualVerts_iff.mpr (Or.inr ⟨fun _ ↦ true, by simp⟩))
    rw [spE4Inner] at hdot
    simp only at hdot
    linarith
  have hz2 : 0 ≤ z 2 := hz3.trans hz32
  have hz1 : 0 ≤ z 1 := hz2.trans hz21
  by_cases hcase : z 1 + z 2 + z 3 ≤ z 0
  · have hz_eq : (1 - z 0) • (0 : EuclideanSpace ℝ (Fin 4)) +
        (z 0 - z 1 - z 2 - z 3) • spVec4 1 0 0 0 + z 1 • spVec4 1 1 0 0 +
        z 2 • spVec4 1 0 1 0 + z 3 • spVec4 1 0 0 1 = z := by
      ext i; fin_cases i <;> simp; ring
    rw [← hz_eq]
    exact spConvex_combo5 (convex_convexHull ℝ _) zero_mem_twentyFourCell he₀ h01 h02 h03
      (by linarith) (by linarith) hz1 hz2 hz3 (by ring)
  · push Not at hcase
    let c₀ : ℝ := 1 - (z 0 + z 1 + z 2 + z 3) / 2
    let a : ℝ := (z 0 + z 1 - z 2 - z 3) / 2
    let b : ℝ := (z 0 + z 2 - z 1 - z 3) / 2
    let c : ℝ := z 3
    let d : ℝ := (z 1 + z 2 + z 3 - z 0) / 2
    have hz_eq : c₀ • (0 : EuclideanSpace ℝ (Fin 4)) + a • spVec4 1 1 0 0 +
        b • spVec4 1 0 1 0 + c • spVec4 1 0 0 1 + d • spVec4 0 1 1 0 = z := by
      ext i; fin_cases i <;> (dsimp only [c₀, a, b, c, d]; simp) <;> ring
    rw [← hz_eq]
    exact spConvex_combo5 (convex_convexHull ℝ _) zero_mem_twentyFourCell h01 h02 h03 h12
      (by dsimp [c₀]; linarith) (by dsimp [a]; linarith) (by dsimp [b]; linarith) hz3
      (by dsimp [d]; linarith) (by dsimp [c₀, a, b, c, d]; ring)

/-- Half-space characterization of the regular 24-cell:
`twentyFourCell = {x | ∀ u ∈ tfcDualVerts, ⟪x, u⟫ ≤ 1}`. -/
theorem twentyFourCell_eq_halfspace :
    twentyFourCell = {x : EuclideanSpace ℝ (Fin 4) | ∀ u ∈ tfcDualVerts, ⟪x, u⟫ ≤ 1} := by
  refine Subset.antisymm ?_ ?_
  · have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 4) | ∀ u ∈ tfcDualVerts, ⟪x, u⟫ ≤ 1} := by
      intro x hx y hy a b ha hb hab u hu
      simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hx hy ⊢
      calc a * ⟪x, u⟫ + b * ⟪y, u⟫ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx u hu) ha)
              (mul_le_mul_of_nonneg_left (hy u hu) hb)
        _ = 1 := by rw [← add_mul, hab, one_mul]
    exact convexHull_min (fun v hv u hu ↦ tfc_halfspace_forward (Finset.mem_coe.mp hv) hu) hconv
  · intro x hx
    classical
    let s : Fin 4 → Bool := fun i ↦ decide (0 ≤ x i)
    let gs := spSignFlip s
    let y : EuclideanSpace ℝ (Fin 4) := gs x
    have hy_nn (i : Fin 4) : 0 ≤ y i := by
      change 0 ≤ spSgn (decide (0 ≤ x i)) * x i
      by_cases hi : 0 ≤ x i <;> simp [hi]; linarith
    have hy_le : ∀ u ∈ tfcDualVerts, ⟪y, u⟫ ≤ 1 := fun u hu ↦ by
      have hgu : gs u ∈ tfcDualVerts := signFlip_mem_tfcDualVerts s hu
      have hin : ⟪gs x, u⟫ = ⟪x, gs u⟫ := by
        rw [← gs.inner_map_map x (gs u)]
        congr 1; exact (gs.left_inv u).symm
      exact hin ▸ hx (gs u) hgu
    let σ : Equiv.Perm (Fin 4) := Tuple.sortDesc (fun i : Fin 4 ↦ y i)
    let gσ := spCoordPerm σ
    let z : EuclideanSpace ℝ (Fin 4) := gσ y
    have hanti : Antitone (fun i : Fin 4 ↦ z i) := Tuple.antitone_sortDesc (fun i ↦ y i)
    have hz_le : ∀ u ∈ tfcDualVerts, ⟪z, u⟫ ≤ 1 := fun u hu ↦ by
      have hgu : gσ.symm u ∈ tfcDualVerts := by
        have himg : (gσ : _ → _) '' (tfcDualVerts : Set _) = tfcDualVerts := by
          have hfin : tfcDualVerts.image gσ = tfcDualVerts := Finset.eq_of_subset_of_card_le
            (fun w hw ↦ by
              rcases Finset.mem_image.mp hw with ⟨q, hq, rfl⟩
              exact coordPerm_mem_tfcDualVerts σ hq)
            (by rw [Finset.card_image_of_injective _ gσ.injective])
          rw [← Finset.coe_image, hfin]
        rcases (himg.symm ▸ hu : u ∈ (gσ : _ → _) '' (tfcDualVerts : Set _)) with ⟨w, hw, rfl⟩
        simpa using hw
      have hin : ⟪gσ y, u⟫ = ⟪y, gσ.symm u⟫ := by
        rw [← gσ.inner_map_map y (gσ.symm u), gσ.apply_symm_apply]
      exact hin ▸ hy_le (gσ.symm u) hgu
    have hz_mem : z ∈ twentyFourCell :=
      twentyFourCell_halfspace_sorted (hy_nn (σ 3)) (hanti (by decide : (2 : Fin 4) ≤ 3))
        (hanti (by decide : (1 : Fin 4) ≤ 2)) (hanti (by decide : (0 : Fin 4) ≤ 1)) hz_le
    have hgσ_img : (gσ : _ → _) '' twentyFourCell = twentyFourCell :=
      spLinearIsometryEquiv_image_convexHull gσ tfcVerts (fun _ ↦ coordPerm_mem_tfcVerts σ)
    have hy_mem : y ∈ twentyFourCell := by
      have hz' : gσ y ∈ (gσ : _ → _) '' twentyFourCell := hgσ_img.symm ▸ hz_mem
      obtain ⟨w, hw, hwy⟩ := hz'
      exact (gσ.injective hwy) ▸ hw
    have hgs_img : (gs : _ → _) '' twentyFourCell = twentyFourCell :=
      spLinearIsometryEquiv_image_convexHull gs tfcVerts (fun _ ↦ signFlip_mem_tfcVerts s)
    have hx_mem : gs (gs x) ∈ twentyFourCell := hgs_img ▸ mem_image_of_mem gs hy_mem
    rwa [show gs (gs x) = x from gs.left_inv x] at hx_mem

/-- `twentyFourCell` is a convex polytope. -/
theorem isPolytope_twentyFourCell : Convex.IsPolytope twentyFourCell := ⟨tfcVerts, rfl⟩

/-- `twentyFourCell` is full-dimensional in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isFullDimensional_twentyFourCell : Convex.IsFullDimensional twentyFourCell :=
  spIsFullDimensional_of_basis_mem zero_mem_twentyFourCell one_ne_zero basis_mem_twentyFourCell

/-- The origin lies in the interior of `twentyFourCell`. -/
theorem zero_mem_interior_twentyFourCell :
    (0 : EuclideanSpace ℝ (Fin 4)) ∈ interior twentyFourCell :=
  spZero_mem_interior_of_neg_mem isPolytope_twentyFourCell isFullDimensional_twentyFourCell <| by
    have heq := spLinearIsometryEquiv_image_convexHull (spSignFlip (fun _ ↦ false)) tfcVerts
      (fun _ ↦ signFlip_mem_tfcVerts _)
    have himg : (spSignFlip (fun _ : Fin 4 ↦ false) : _ → _) '' twentyFourCell =
        -twentyFourCell := by
      ext y; simp only [mem_image, mem_neg]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hneg : -(spSignFlip (fun _ : Fin 4 ↦ false) z) = z := by ext i; simp
        rwa [hneg]
      · intro hy; refine ⟨-y, hy, ?_⟩; ext i; simp
    rw [← himg]; exact heq

/-- The extreme points of `twentyFourCell` are precisely `tfcVerts`. -/
theorem extremePoints_twentyFourCell :
    twentyFourCell.extremePoints ℝ = (tfcVerts : Set _) :=
  spExtremePoints_convexHull_of_norm_eq (Real.sqrt_pos.mpr (by norm_num))
    fun _ ↦ norm_mem_tfcVerts

/-- The vertex centroid of `twentyFourCell` lies at the origin. -/
theorem hasCentroidAtOrigin_twentyFourCell : Convex.HasCentroidAtOrigin twentyFourCell :=
  spHasCentroidAtOrigin_of_neg_mem
    ⟨spVec4 1 1 0 0, mem_tfcVerts_iff.mpr ⟨0, 1, by decide, true, true, by
      ext i; fin_cases i <;> simp [PiLp.add_apply]⟩⟩
    extremePoints_twentyFourCell fun _ ↦ tfcVerts_neg

/-- Polar duality relation `twentyFourCell = (convexHull ℝ tfcDualVerts)°` and
`convexHull ℝ tfcDualVerts = twentyFourCell°`. -/
theorem twentyFourCell_polar_tfcDualVerts :
    twentyFourCell = InnerProductSpace.oneSidedPolar (convexHull ℝ (tfcDualVerts : Set _)) ∧
      convexHull ℝ (tfcDualVerts : Set _) = InnerProductSpace.oneSidedPolar twentyFourCell := by
  have h := spPolar_duality_of_halfspace one_pos
    (spZero_mem_convexHull_of_neg_mem
      ⟨EuclideanSpace.single 0 1, mem_tfcDualVerts_iff.mpr (Or.inl ⟨0, true, by simp⟩)⟩
      fun _ ↦ tfcDualVerts_neg)
    twentyFourCell_eq_halfspace
  simpa only [one_smul] using h

/-! ### 3. Flag-transitivity (`Convex.IsRegularPolytope`) -/

private lemma tfc_vert_coord0_eq_one {i j : Fin 4} (hij : i ≠ j) {b₁ b₂ : Bool}
    (hx0 : (spSgn b₁ • EuclideanSpace.single i (1 : ℝ) +
      spSgn b₂ • EuclideanSpace.single j (1 : ℝ)) 0 = 1) :
    ∃ k : Fin 4, k ≠ 0 ∧ ∃ b : Bool,
      spSgn b₁ • EuclideanSpace.single i (1 : ℝ) +
        spSgn b₂ • EuclideanSpace.single j (1 : ℝ) =
      EuclideanSpace.single 0 (1 : ℝ) + spSgn b • EuclideanSpace.single k (1 : ℝ) := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply] at hx0
  by_cases h0i : (0 : Fin 4) = i <;> by_cases h0j : (0 : Fin 4) = j
  · exact absurd (h0i.symm.trans h0j) hij
  · obtain rfl := h0i.symm
    have hb₁ : b₁ = true := Bool.eq_true_of_not_eq_false fun h ↦ by
      have hneg : (-1 : ℝ) = 1 := by simpa [h, h0j, spSgn_false] using hx0
      norm_num at hneg
    subst hb₁; exact ⟨j, hij.symm, b₂, by simp [spSgn_true]⟩
  · obtain rfl := h0j.symm
    have hb₂ : b₂ = true := Bool.eq_true_of_not_eq_false fun h ↦ by
      have hneg : (-1 : ℝ) = 1 := by simpa [h, h0i, spSgn_false] using hx0
      norm_num at hneg
    subst hb₂; exact ⟨i, hij, b₁, by simp [spSgn_true, add_comm]⟩
  · simp only [h0i, h0j, ↓reduceIte, mul_zero, add_zero] at hx0; norm_num at hx0

private lemma tfc_coord_pair_elim {G : Set (EuclideanSpace ℝ (Fin 4))}
    (hG_face : Convex.IsFace twentyFourCell G) (hG_sub : G ⊆ {x ∈ twentyFourCell | x 0 = 1})
    (hG_dim : Convex.affineDim G = 2)
    (hH_dim : Convex.affineDim {x ∈ twentyFourCell | x 0 = 1} = 3)
    (hH_face : Convex.IsFace twentyFourCell {x ∈ twentyFourCell | x 0 = 1})
    (a b : EuclideanSpace ℝ (Fin 4))
    (hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = spVec4 1 0 0 0) :
    ¬ (a ∈ G ∧ b ∈ G) := by
  rintro ⟨haG, hbG⟩
  have he₀G : spVec4 1 0 0 0 ∈ G := by
    rw [← hmid]
    exact (hG_face.convex isPolytope_twentyFourCell.convex) haG hbG (by norm_num) (by norm_num)
      (by norm_num)
  have hmem_pair (p q : EuclideanSpace ℝ (Fin 4)) (hpP : p ∈ twentyFourCell)
      (hqP : q ∈ twentyFourCell)
      (hpq_mid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = spVec4 1 0 0 0) : p ∈ G :=
    hG_face.isExtreme.2 hpP hqP he₀G
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hpq_mid⟩
  have hverts_G : twentyFourCell.extremePoints ℝ ∩ {x ∈ twentyFourCell | x 0 = 1} ⊆ G := by
    rintro v ⟨hv_ext, hvP, hv0⟩
    rw [extremePoints_twentyFourCell] at hv_ext
    obtain ⟨i, j, hij, b₁, b₂, rfl⟩ := mem_tfcVerts_iff.mp hv_ext
    obtain ⟨k, hk0, b, heqv⟩ := tfc_vert_coord0_eq_one hij hv0
    let p := EuclideanSpace.single (0 : Fin 4) (1 : ℝ) + spSgn b • EuclideanSpace.single k (1 : ℝ)
    let q := EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
      spSgn (!b) • EuclideanSpace.single k (1 : ℝ)
    have hpP : p ∈ twentyFourCell := subset_convexHull ℝ _ <| Finset.mem_coe.mpr <|
      mem_tfcVerts_iff.mpr ⟨0, k, hk0.symm, true, b, by simp [p, spSgn_true]⟩
    have hqP : q ∈ twentyFourCell := subset_convexHull ℝ _ <| Finset.mem_coe.mpr <|
      mem_tfcVerts_iff.mpr ⟨0, k, hk0.symm, true, !b, by simp [q, spSgn_true]⟩
    have hpq_mid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = spVec4 1 0 0 0 := by
      ext m; fin_cases m <;>
        (dsimp only [p, q]; cases b <;>
          simp [PiLp.add_apply, PiLp.smul_apply] <;> ring)
    rw [heqv]
    exact hmem_pair p q hpP hqP hpq_mid
  have hH_sub_G : {x ∈ twentyFourCell | x 0 = 1} ⊆ G := by
    rw [Convex.IsFace.eq_convexHull_extremePoints isPolytope_twentyFourCell hH_face]
    exact convexHull_min hverts_G (hG_face.convex isPolytope_twentyFourCell.convex)
  have hG_eq_H : G = {x ∈ twentyFourCell | x 0 = 1} := Subset.antisymm hG_sub hH_sub_G
  rw [hG_eq_H, hH_dim] at hG_dim
  omega

/-- The regular 24-cell is a regular polytope (`Convex.IsRegularPolytope twentyFourCell`). -/
theorem isRegularPolytope_twentyFourCell : Convex.IsRegularPolytope twentyFourCell := by
  classical
  let v₀ := spVec4 1 1 0 0
  let v₁ := spVec4 1 0 1 0
  let v₂ := spVec4 1 0 0 1
  let u₀ := spVec4 1 0 0 0
  let H₀ := {x ∈ twentyFourCell | ⟪x, u₀⟫ = 1}
  let T₀ := convexHull ℝ ({v₀, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 4)))
  let F₀ : Fin 5 → Set (EuclideanSpace ℝ (Fin 4)) :=
    ![{v₀}, segment ℝ v₀ v₁, T₀, H₀, twentyFourCell]
  let C₀ : Set (Set (EuclideanSpace ℝ (Fin 4))) := insert ∅ (Set.range F₀)
  refine spIsRegularPolytope_of_orbit_base_flag isPolytope_twentyFourCell
    isFullDimensional_twentyFourCell C₀ fun C hC ↦ ?_
  let e := Convex.flagEquivGradedFlagOfFinrank isPolytope_twentyFourCell
    isFullDimensional_twentyFourCell (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  let F := (e ⟨C, hC⟩).1
  have hF := (e ⟨C, hC⟩).2
  have hC_eq : C = insert ∅ (Set.range F) := by
    have hsymm := Convex.flagEquivGradedFlagOfFinrank_symm_apply isPolytope_twentyFourCell
      isFullDimensional_twentyFourCell (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) (e ⟨C, hC⟩)
    rw [e.symm_apply_apply] at hsymm
    exact hsymm
  have hdim4 : Convex.affineDim twentyFourCell = 4 := by
    rw [isFullDimensional_twentyFourCell.affineDim_eq, finrank_euclideanSpace_fin]
  have hF3_fac : Convex.IsFacet twentyFourCell (F 3) :=
    (Convex.isFacet_iff_isKFace_sub_one (P := twentyFourCell) (Q := F 3) (by omega)).mpr
      (by simpa [hdim4] using hF.isKFace 3)
  have hdual_ext : (convexHull ℝ (tfcDualVerts : Set (EuclideanSpace ℝ (Fin 4)))).extremePoints ℝ =
      (tfcDualVerts : Set _) :=
    spExtremePoints_convexHull_of_norm_eq one_pos fun _ ↦ norm_mem_tfcDualVerts
  obtain ⟨u, hu_d, hu_eq⟩ := spFacet_eq_inter_dualVert_of_halfspace one_pos
    isPolytope_twentyFourCell zero_mem_interior_twentyFourCell hdual_ext
    (by simpa using twentyFourCell_polar_tfcDualVerts.2) hF3_fac
  let s₁ : Fin 4 → Bool := fun i ↦ decide (0 ≤ u i)
  let gs₁ := spSignFlip s₁
  have hgs₁_nn (i : Fin 4) : 0 ≤ gs₁ u i := by
    change 0 ≤ spSgn (decide (0 ≤ u i)) * u i
    by_cases hi : 0 ≤ u i <;> simp [hi]; linarith
  have hgs₁_mem : gs₁ u ∈ tfcDualVerts := signFlip_mem_tfcDualVerts s₁ hu_d
  have hgs₁_tfc : (gs₁ : _ → _) '' twentyFourCell = twentyFourCell :=
    spLinearIsometryEquiv_image_convexHull gs₁ tfcVerts (fun _ ↦ signFlip_mem_tfcVerts s₁)
  obtain ⟨g₁, hg₁_tfc, hg₁_u⟩ :
      ∃ g₁ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
        (g₁ : _ → _) '' twentyFourCell = twentyFourCell ∧ g₁ u = u₀ := by
    rcases mem_tfcDualVerts_iff.mp hgs₁_mem with ⟨k, b, hk⟩ | ⟨t, ht⟩
    · have hb : b = true := by
        have hpos : 0 ≤ spSgn b := by
          simpa [hk, PiLp.smul_apply, PiLp.single_apply] using hgs₁_nn k
        cases b <;> norm_num at hpos; rfl
      rw [hb, spSgn_true, one_smul] at hk
      let σ := Equiv.swap (0 : Fin 4) k
      let gσ := spCoordPerm σ
      have hgσ_tfc : (gσ : _ → _) '' twentyFourCell = twentyFourCell :=
        spLinearIsometryEquiv_image_convexHull gσ tfcVerts (fun _ ↦ coordPerm_mem_tfcVerts σ)
      refine ⟨gs₁.trans gσ, ?_, ?_⟩
      · calc (⇑(gs₁.trans gσ) '' twentyFourCell)
            = ⇑gσ '' (⇑gs₁ '' twentyFourCell) := by ext y; simp
          _ = twentyFourCell := by rw [hgs₁_tfc, hgσ_tfc]
      · simp only [LinearIsometryEquiv.trans_apply, hk, gσ, coordPerm_basis]
        have hsym : σ.symm k = 0 := by simp [σ]
        rw [hsym]
        ext i; fin_cases i <;> simp [u₀]
    · have ht_true (k : Fin 4) : t k = true := by
        have hpos : 0 ≤ spSgn (t k) / 2 := by simpa [ht] using hgs₁_nn k
        cases htk : t k
        · simp [htk] at hpos; norm_num at hpos
        · rfl
      have hhalf : gs₁ u = WithLp.toLp 2 fun _ : Fin 4 ↦ (1 : ℝ) / 2 := by
        rw [ht]; ext k; simp [ht_true k]
      have hhad_tfc : (tfcHadamard : _ → _) '' twentyFourCell = twentyFourCell :=
        spLinearIsometryEquiv_image_convexHull tfcHadamard tfcVerts
          (fun _ ↦ tfcHadamard_mem_tfcVerts)
      refine ⟨gs₁.trans tfcHadamard, ?_, ?_⟩
      · calc (⇑(gs₁.trans tfcHadamard) '' twentyFourCell)
            = ⇑tfcHadamard '' (⇑gs₁ '' twentyFourCell) := by ext y; simp
          _ = twentyFourCell := by rw [hgs₁_tfc, hhad_tfc]
      · simp only [LinearIsometryEquiv.trans_apply, hhalf, tfcHadamard_half_all]; rfl
  have hg₁_H : (g₁ : _ → _) '' F 3 = H₀ := by
    rw [hu_eq]; ext y; simp only [mem_image, mem_ofPred_eq, H₀]; constructor
    · rintro ⟨x, ⟨hxP, hxu⟩, rfl⟩
      exact ⟨hg₁_tfc ▸ ⟨x, hxP, rfl⟩, by rw [← hg₁_u, g₁.inner_map_map, hxu]⟩
    · rintro ⟨hyP, hyu⟩
      have hxP : g₁.symm y ∈ twentyFourCell := by
        rcases (hg₁_tfc ▸ hyP) with ⟨x, hx, rfl⟩; simpa using hx
      refine ⟨g₁.symm y, ⟨hxP, ?_⟩, g₁.apply_symm_apply y⟩
      rw [← g₁.inner_map_map (g₁.symm y) u, g₁.apply_symm_apply, hg₁_u, hyu]
  have hH₀_eq0 : H₀ = {x ∈ twentyFourCell | x 0 = 1} := by
    ext x; simp only [H₀, mem_ofPred_eq, u₀]
    rw [show spVec4 1 0 0 0 = EuclideanSpace.single (0 : Fin 4) (1 : ℝ) by
      ext i; fin_cases i <;> simp, inner_basis_right]
  have hH₀_K : Convex.IsKFace twentyFourCell 3 H₀ := hg₁_H ▸
    spIsKFace_image_linearIsometryEquiv g₁ hg₁_tfc (hF.isKFace 3)
  let G : Set (EuclideanSpace ℝ (Fin 4)) := (g₁ : _ → _) '' F 2
  have hG_K : Convex.IsKFace twentyFourCell 2 G :=
    spIsKFace_image_linearIsometryEquiv g₁ hg₁_tfc (hF.isKFace 2)
  have hG_face : Convex.IsFace twentyFourCell G := (Convex.isKFace_iff.mp hG_K).1
  have hG_sub_H : G ⊆ H₀ := hg₁_H ▸ Set.image_mono (hF.monotone (by decide : (2 : Fin 5) ≤ 3))
  let S : Set (EuclideanSpace ℝ (Fin 4)) := twentyFourCell.extremePoints ℝ ∩ G
  have hS_hull : G = convexHull ℝ S :=
    Convex.IsFace.eq_convexHull_extremePoints isPolytope_twentyFourCell hG_face
  have hS_fin : S.Finite := isPolytope_twentyFourCell.extremePoints_finite.inter_of_left G
  let Sfin : Finset (EuclideanSpace ℝ (Fin 4)) := hS_fin.toFinset
  have hS_card : 3 ≤ Sfin.card := by
    have hSne : Sfin.Nonempty := by
      rw [← Finset.coe_nonempty, hS_fin.coe_toFinset]
      by_contra hnot
      rw [Set.not_nonempty_iff_eq_empty] at hnot
      rw [hnot, convexHull_empty] at hS_hull
      exact (Convex.isKFace_iff.mp hG_K).2.1.ne_empty hS_hull
    have hspan := finrank_vectorSpan_image_finset_le ℝ (id : _ → _) Sfin
      (Nat.sub_add_cancel hSne.card_pos).symm
    rw [Finset.coe_image, Set.image_id, hS_fin.coe_toFinset, ← direction_affineSpan,
      ← affineSpan_convexHull S, direction_affineSpan, ← hS_hull,
      ← Convex.affineDim_def] at hspan
    have hdim2 : Convex.affineDim G = 2 := (Convex.isKFace_iff.mp hG_K).2.2
    omega
  let a₁p := spVec4 1 1 0 0; let a₁n := spVec4 1 (-1) 0 0
  let a₂p := spVec4 1 0 1 0; let a₂n := spVec4 1 0 (-1) 0
  let a₃p := spVec4 1 0 0 1; let a₃n := spVec4 1 0 0 (-1)
  have hSfin_sub : ∀ x ∈ Sfin, x ∈ ({a₁p, a₁n, a₂p, a₂n, a₃p, a₃n} : Set _) := by
    intro x hx
    rw [hS_fin.mem_toFinset] at hx
    have hxP := hx.1
    rw [extremePoints_twentyFourCell] at hxP
    have hxH := hH₀_eq0 ▸ hG_sub_H hx.2
    obtain ⟨i, j, hij, b₁, b₂, rfl⟩ := mem_tfcVerts_iff.mp hxP
    obtain ⟨k, hk0, b, heq⟩ := tfc_vert_coord0_eq_one hij hxH.2
    rw [heq]
    fin_cases k <;> cases b
    · exact absurd rfl hk0
    · exact absurd rfl hk0
    · right; left; ext m; fin_cases m <;> simp [a₁n, PiLp.add_apply]
    · left; ext m; fin_cases m <;> simp [a₁p, PiLp.add_apply]
    · right; right; right; left; ext m; fin_cases m <;> simp [a₂n, PiLp.add_apply]
    · right; right; left; ext m; fin_cases m <;> simp [a₂p, PiLp.add_apply]
    · right; right; right; right; right; ext m; fin_cases m <;> simp [a₃n, PiLp.add_apply]
    · right; right; right; right; left; ext m; fin_cases m <;> simp [a₃p, PiLp.add_apply]
  have hH_face : Convex.IsFace twentyFourCell {x ∈ twentyFourCell | x 0 = 1} :=
    hH₀_eq0 ▸ (Convex.isKFace_iff.mp hH₀_K).1
  have hH_dim : Convex.affineDim {x ∈ twentyFourCell | x 0 = 1} = 3 :=
    hH₀_eq0 ▸ (Convex.isKFace_iff.mp hH₀_K).2.2
  have hnot_pair (k : Fin 4) (p q : EuclideanSpace ℝ (Fin 4))
      (hp_eq : p = EuclideanSpace.single (0 : Fin 4) 1 +
        spSgn true • EuclideanSpace.single k 1)
      (hq_eq : q = EuclideanSpace.single (0 : Fin 4) 1 +
        spSgn false • EuclideanSpace.single k 1) : ¬ (p ∈ Sfin ∧ q ∈ Sfin) := by
    rintro ⟨h1, h2⟩
    rw [hS_fin.mem_toFinset] at h1 h2
    refine tfc_coord_pair_elim hG_face (hH₀_eq0 ▸ hG_sub_H) (Convex.isKFace_iff.mp hG_K).2.2
      hH_dim hH_face p q ?_ ⟨h1.2, h2.2⟩
    rw [hp_eq, hq_eq, spSgn_true, spSgn_false,
      show (1 / 2 : ℝ) • (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
          (1 : ℝ) • EuclideanSpace.single k (1 : ℝ)) +
        (1 / 2 : ℝ) • (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
          (-1 : ℝ) • EuclideanSpace.single k (1 : ℝ)) =
        EuclideanSpace.single (0 : Fin 4) (1 : ℝ) by module]
    ext m; fin_cases m <;> simp
  have hnot1 : ¬ (a₁p ∈ Sfin ∧ a₁n ∈ Sfin) := hnot_pair 1 a₁p a₁n
    (by ext m; fin_cases m <;> simp [a₁p, PiLp.add_apply])
    (by ext m; fin_cases m <;> simp [a₁n, PiLp.add_apply])
  have hnot2 : ¬ (a₂p ∈ Sfin ∧ a₂n ∈ Sfin) := hnot_pair 2 a₂p a₂n
    (by ext m; fin_cases m <;> simp [a₂p, PiLp.add_apply])
    (by ext m; fin_cases m <;> simp [a₂n, PiLp.add_apply])
  have hnot3 : ¬ (a₃p ∈ Sfin ∧ a₃n ∈ Sfin) := hnot_pair 3 a₃p a₃n
    (by ext m; fin_cases m <;> simp [a₃p, PiLp.add_apply])
    (by ext m; fin_cases m <;> simp [a₃n, PiLp.add_apply])
  have hpair_card (p q : EuclideanSpace ℝ (Fin 4)) (hnot : ¬ (p ∈ Sfin ∧ q ∈ Sfin)) :
      (Sfin.filter fun x ↦ x = p ∨ x = q).card ≤ 1 := by
    by_cases hp : p ∈ Sfin
    · have hq : q ∉ Sfin := fun hq ↦ hnot ⟨hp, hq⟩
      have hsub : (Sfin.filter fun x ↦ x = p ∨ x = q) ⊆ {p} := fun x hx ↦ by
        rcases Finset.mem_filter.mp hx with ⟨hxS, rfl | rfl⟩
        · exact Finset.mem_singleton_self _
        · exact absurd hxS hq
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : (Sfin.filter fun x ↦ x = p ∨ x = q) ⊆ {q} := fun x hx ↦ by
        rcases Finset.mem_filter.mp hx with ⟨hxS, rfl | rfl⟩
        · exact absurd hxS hp
        · exact Finset.mem_singleton_self _
      exact (Finset.card_le_card hsub).trans (by simp)
  let F₁ := Sfin.filter fun x ↦ x = a₁p ∨ x = a₁n
  let F₂ := Sfin.filter fun x ↦ x = a₂p ∨ x = a₂n
  let F₃ := Sfin.filter fun x ↦ x = a₃p ∨ x = a₃n
  have hSfin_eq : Sfin = F₁ ∪ F₂ ∪ F₃ := by
    ext x; simp only [Finset.mem_union, F₁, F₂, F₃, Finset.mem_filter]
    constructor
    · intro hx
      rcases hSfin_sub x hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨hx, Or.inl rfl⟩)
      · exact Or.inl (Or.inl ⟨hx, Or.inr rfl⟩)
      · exact Or.inl (Or.inr ⟨hx, Or.inl rfl⟩)
      · exact Or.inl (Or.inr ⟨hx, Or.inr rfl⟩)
      · exact Or.inr ⟨hx, Or.inl rfl⟩
      · exact Or.inr ⟨hx, Or.inr rfl⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hle_sum : Sfin.card ≤ F₁.card + F₂.card + F₃.card := by
    have h12 : (F₁ ∪ F₂).card ≤ F₁.card + F₂.card := Finset.card_union_le F₁ F₂
    have h123 : (F₁ ∪ F₂ ∪ F₃).card ≤ (F₁ ∪ F₂).card + F₃.card :=
      Finset.card_union_le (F₁ ∪ F₂) F₃
    rw [hSfin_eq]; omega
  have hc1 : F₁.card ≤ 1 := hpair_card a₁p a₁n hnot1
  have hc2 : F₂.card ≤ 1 := hpair_card a₂p a₂n hnot2
  have hc3 : F₃.card ≤ 1 := hpair_card a₃p a₃n hnot3
  have hpos1 : F₁.Nonempty := Finset.card_pos.mp (by omega)
  have hpos2 : F₂.Nonempty := Finset.card_pos.mp (by omega)
  have hpos3 : F₃.Nonempty := Finset.card_pos.mp (by omega)
  have hchoose_pair (p q : EuclideanSpace ℝ (Fin 4))
      (hne : (Sfin.filter fun x ↦ x = p ∨ x = q).Nonempty) :
      ∃ b : Bool, (if b then p else q) ∈ Sfin := by
    obtain ⟨x, hx⟩ := hne
    rcases Finset.mem_filter.mp hx with ⟨hxS, rfl | rfl⟩
    · exact ⟨true, hxS⟩
    · exact ⟨false, hxS⟩
  obtain ⟨b₁, hb₁⟩ := hchoose_pair a₁p a₁n hpos1
  obtain ⟨b₂, hb₂⟩ := hchoose_pair a₂p a₂n hpos2
  obtain ⟨b₃, hb₃⟩ := hchoose_pair a₃p a₃n hpos3
  have hS_eq : S =
      {if b₁ then a₁p else a₁n, if b₂ then a₂p else a₂n, if b₃ then a₃p else a₃n} := by
    rw [← hS_fin.coe_toFinset]
    ext x
    simp only [Finset.mem_coe, mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hx
      rcases hSfin_sub x hx with rfl | rfl | rfl | rfl | rfl | rfl
      · left; cases b₁
        · exact absurd ⟨hx, hb₁⟩ hnot1
        · rfl
      · left; cases b₁
        · rfl
        · exact absurd ⟨hb₁, hx⟩ hnot1
      · right; left; cases b₂
        · exact absurd ⟨hx, hb₂⟩ hnot2
        · rfl
      · right; left; cases b₂
        · rfl
        · exact absurd ⟨hb₂, hx⟩ hnot2
      · right; right; cases b₃
        · exact absurd ⟨hx, hb₃⟩ hnot3
        · rfl
      · right; right; cases b₃
        · rfl
        · exact absurd ⟨hb₃, hx⟩ hnot3
    · rintro (rfl | rfl | rfl) <;> assumption
  let s₂ : Fin 4 → Bool := ![true, b₁, b₂, b₃]
  let g₂ := spSignFlip s₂
  have hg₂_tfc : (g₂ : _ → _) '' twentyFourCell = twentyFourCell :=
    spLinearIsometryEquiv_image_convexHull g₂ tfcVerts (fun _ ↦ signFlip_mem_tfcVerts s₂)
  have hg₂_u₀ : g₂ u₀ = u₀ := by
    ext i; fin_cases i <;> simp [g₂, s₂, u₀]
  have hg₂_H₀ : (g₂ : _ → _) '' H₀ = H₀ := by
    ext y; simp only [mem_image, mem_ofPred_eq, H₀]; constructor
    · rintro ⟨x, ⟨hxP, hxu⟩, rfl⟩
      exact ⟨hg₂_tfc ▸ ⟨x, hxP, rfl⟩, by rw [← hg₂_u₀, g₂.inner_map_map, hxu]⟩
    · rintro ⟨hyP, hyu⟩
      have hxP : g₂.symm y ∈ twentyFourCell := by
        rcases (hg₂_tfc ▸ hyP) with ⟨x, hx, rfl⟩; simpa using hx
      refine ⟨g₂.symm y, ⟨hxP, ?_⟩, g₂.apply_symm_apply y⟩
      rw [← g₂.inner_map_map (g₂.symm y) u₀, g₂.apply_symm_apply, hg₂_u₀, hyu]
  have hg₂_S : (g₂ : _ → _) '' S = {v₀, v₁, v₂} := by
    rw [hS_eq]
    ext y; simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩
      · left; cases b₁ <;> ext i <;> fin_cases i <;> simp [g₂, s₂, a₁p, a₁n, v₀]
      · right; left; cases b₂ <;> ext i <;> fin_cases i <;> simp [g₂, s₂, a₂p, a₂n, v₁]
      · right; right; cases b₃ <;> ext i <;> fin_cases i <;> simp [g₂, s₂, a₃p, a₃n, v₂]
    · rintro (rfl | rfl | rfl)
      · refine ⟨if b₁ then a₁p else a₁n, Or.inl rfl, ?_⟩
        cases b₁ <;> ext i <;> fin_cases i <;> simp [g₂, s₂, a₁p, a₁n, v₀]
      · refine ⟨if b₂ then a₂p else a₂n, Or.inr (Or.inl rfl), ?_⟩
        cases b₂ <;> ext i <;> fin_cases i <;> simp [g₂, s₂, a₂p, a₂n, v₁]
      · refine ⟨if b₃ then a₃p else a₃n, Or.inr (Or.inr rfl), ?_⟩
        cases b₃ <;> ext i <;> fin_cases i <;> simp [g₂, s₂, a₃p, a₃n, v₂]
  have hg₂_G : (g₂ : _ → _) '' G = T₀ := by
    have hmap := g₂.toLinearEquiv.toLinearMap.toAffineMap.image_convexHull S
    have hcoe : (g₂.toLinearEquiv.toLinearMap.toAffineMap : _ → _) = g₂ := rfl
    rw [hS_hull, ← hcoe, hmap, hcoe, hg₂_S]
  have hT₀_K : Convex.IsKFace twentyFourCell 2 T₀ :=
    hg₂_G ▸ spIsKFace_image_linearIsometryEquiv g₂ hg₂_tfc hG_K
  have hT₀_ext : twentyFourCell.extremePoints ℝ ∩ T₀ = {v₀, v₁, v₂} := by
    have hext_img : (g₂ : _ → _) '' (twentyFourCell.extremePoints ℝ) =
        twentyFourCell.extremePoints ℝ := by
      have h1 := extremePoints_image_affineEquiv g₂.toLinearEquiv.toAffineEquiv twentyFourCell
      change (g₂ : _ → _) '' (twentyFourCell.extremePoints ℝ) =
        ((g₂ : _ → _) '' twentyFourCell).extremePoints ℝ at h1
      rwa [hg₂_tfc] at h1
    rw [← hext_img, ← hg₂_G, ← Set.image_inter g₂.injective]
    exact hg₂_S
  have hv01 : v₀ ≠ v₁ := fun h ↦ by
    have h1 := congrArg (· 1) h; simp [v₀, v₁] at h1
  have hv02 : v₀ ≠ v₂ := fun h ↦ by
    have h1 := congrArg (· 1) h; simp [v₀, v₂] at h1
  have hv12 : v₁ ≠ v₂ := fun h ↦ by
    have h1 := congrArg (· 2) h; simp [v₁, v₂] at h1
  let g₁₂ := g₁.trans g₂
  have hg₁₂_tfc : (g₁₂ : _ → _) '' twentyFourCell = twentyFourCell := by
    calc (⇑g₁₂ '' twentyFourCell) = ⇑g₂ '' (⇑g₁ '' twentyFourCell) := by ext y; simp [g₁₂]
      _ = twentyFourCell := by rw [hg₁_tfc, hg₂_tfc]
  have hg₁₂_F3 : (g₁₂ : _ → _) '' F 3 = H₀ := by
    calc (⇑g₁₂ '' F 3) = ⇑g₂ '' (⇑g₁ '' F 3) := by ext y; simp [g₁₂]
      _ = H₀ := by rw [hg₁_H, hg₂_H₀]
  have hg₁₂_F2 : (g₁₂ : _ → _) '' F 2 = T₀ := by
    calc (⇑g₁₂ '' F 2) = ⇑g₂ '' (⇑g₁ '' F 2) := by ext y; simp [g₁₂]
      _ = T₀ := hg₂_G
  have hg₁₂F1 := spIsKFace_image_linearIsometryEquiv g₁₂ hg₁₂_tfc (hF.isKFace 1)
  have hg₁₂F0 := spIsKFace_image_linearIsometryEquiv g₁₂ hg₁₂_tfc (hF.isKFace 0)
  have h01 : (g₁₂ : _ → _) '' F 0 ⊆ (g₁₂ : _ → _) '' F 1 :=
    Set.image_mono (hF.monotone (by decide : (0 : Fin 5) ≤ 1))
  have h12 : (g₁₂ : _ → _) '' F 1 ⊆ T₀ :=
    hg₁₂_F2 ▸ Set.image_mono (hF.monotone (by decide : (1 : Fin 5) ≤ 2))
  obtain ⟨v, hv, w, hw, hvw, hF0_eq, hF1_eq⟩ := spTriangle_face_classify isPolytope_twentyFourCell
    hv01 hv02 hv12 (Convex.isKFace_iff.mp hT₀_K).1 (Convex.isKFace_iff.mp hT₀_K).2.2 hT₀_ext
    hg₁₂F1 hg₁₂F0 h01 h12
  have hperm_good (σ : Equiv.Perm (Fin 4)) (hσ0 : σ 0 = 0) :
      (spCoordPerm σ : _ → _) '' twentyFourCell = twentyFourCell ∧
        spCoordPerm σ u₀ = u₀ ∧ (spCoordPerm σ : _ → _) '' T₀ = T₀ := by
    have htfc := spLinearIsometryEquiv_image_convexHull (spCoordPerm σ) tfcVerts
      (fun _ ↦ coordPerm_mem_tfcVerts σ)
    have hu0 : spCoordPerm σ u₀ = u₀ := by
      have hsym : σ.symm 0 = 0 := σ.symm_apply_eq.mpr hσ0.symm
      rw [show u₀ = EuclideanSpace.single (0 : Fin 4) (1 : ℝ) by
        ext i; fin_cases i <;> simp [u₀], coordPerm_basis, hsym]
    have himg_set : (spCoordPerm σ : _ → _) '' ({v₀, v₁, v₂} : Set _) = {v₀, v₁, v₂} := by
      have hmem (x : EuclideanSpace ℝ (Fin 4)) (hx : x ∈ ({v₀, v₁, v₂} : Set _)) :
          spCoordPerm σ x ∈ ({v₀, v₁, v₂} : Set _) := by
        have hsym_ne : ∀ k : Fin 4, k ≠ 0 → σ.symm k ≠ 0 := fun k hk h ↦
          hk (by rw [← hσ0, ← h, σ.apply_symm_apply])
        have hval (k : Fin 4) (hk : k ≠ 0) :
            EuclideanSpace.single (0 : Fin 4) (1 : ℝ) + EuclideanSpace.single k (1 : ℝ) ∈
              ({v₀, v₁, v₂} : Set _) := by
          fin_cases k
          · exact absurd rfl hk
          · left; ext m; fin_cases m <;> simp [v₀, PiLp.add_apply]
          · right; left; ext m; fin_cases m <;> simp [v₁, PiLp.add_apply]
          · right; right; ext m; fin_cases m <;> simp [v₂, PiLp.add_apply]
        have hsym : σ.symm 0 = 0 := σ.symm_apply_eq.mpr hσ0.symm
        have hv₀_eq : v₀ = EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
            EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := by
          ext m; fin_cases m <;> simp [v₀, PiLp.add_apply]
        have hv₁_eq : v₁ = EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
            EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by
          ext m; fin_cases m <;> simp [v₁, PiLp.add_apply]
        have hv₂_eq : v₂ = EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
            EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
          ext m; fin_cases m <;> simp [v₂, PiLp.add_apply]
        rcases hx with rfl | rfl | rfl
        · have h0 : spCoordPerm σ v₀ = EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
              EuclideanSpace.single (σ.symm 1) (1 : ℝ) := by
            rw [hv₀_eq, map_add, coordPerm_basis, coordPerm_basis, hsym]
          exact h0 ▸ hval (σ.symm 1) (hsym_ne 1 (by decide))
        · have h1 : spCoordPerm σ v₁ = EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
              EuclideanSpace.single (σ.symm 2) (1 : ℝ) := by
            rw [hv₁_eq, map_add, coordPerm_basis, coordPerm_basis, hsym]
          exact h1 ▸ hval (σ.symm 2) (hsym_ne 2 (by decide))
        · have h2 : spCoordPerm σ v₂ = EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
              EuclideanSpace.single (σ.symm 3) (1 : ℝ) := by
            rw [hv₂_eq, map_add, coordPerm_basis, coordPerm_basis, hsym]
          exact h2 ▸ hval (σ.symm 3) (hsym_ne 3 (by decide))
      have hfin : ({v₀, v₁, v₂} : Set _).Finite := by simp
      have hsub : (spCoordPerm σ : _ → _) '' ({v₀, v₁, v₂} : Set _) ⊆ {v₀, v₁, v₂} := by
        rintro _ ⟨x, hx, rfl⟩; exact hmem x hx
      refine Set.eq_of_subset_of_ncard_le hsub ?_ hfin
      rw [Set.ncard_image_of_injective _ (spCoordPerm σ).injective]
    have hT : (spCoordPerm σ : _ → _) '' T₀ = T₀ := by
      have hmap := (spCoordPerm σ).toLinearEquiv.toLinearMap.toAffineMap.image_convexHull
        ({v₀, v₁, v₂} : Set _)
      have hcoe : ((spCoordPerm σ).toLinearEquiv.toLinearMap.toAffineMap : _ → _) =
          spCoordPerm σ := rfl
      rw [← hcoe, hmap, hcoe, himg_set]
    exact ⟨htfc, hu0, hT⟩
  obtain ⟨g₃, hg₃_tfc, hg₃_u₀, hg₃_T₀, hg₃_v, hg₃_w⟩ :
      ∃ g₃ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
        (g₃ : _ → _) '' twentyFourCell = twentyFourCell ∧ g₃ u₀ = u₀ ∧
          (g₃ : _ → _) '' T₀ = T₀ ∧ g₃ v = v₀ ∧ g₃ w = v₁ := by
    have hperm_case (σ : Equiv.Perm (Fin 4)) (hσ0 : σ 0 = 0)
        (h1 : spCoordPerm σ v = v₀) (h2 : spCoordPerm σ w = v₁) :
        ∃ g₃ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
          (g₃ : _ → _) '' twentyFourCell = twentyFourCell ∧ g₃ u₀ = u₀ ∧
            (g₃ : _ → _) '' T₀ = T₀ ∧ g₃ v = v₀ ∧ g₃ w = v₁ :=
      let hp := hperm_good σ hσ0
      ⟨spCoordPerm σ, hp.1, hp.2.1, hp.2.2, h1, h2⟩
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · exact absurd rfl hvw
    · exact ⟨LinearIsometryEquiv.refl ℝ _, by simp, rfl, by simp, rfl, rfl⟩
    · exact hperm_case (Equiv.swap 2 3) (by decide)
        (by ext i; fin_cases i <;> simp [spCoordPerm_apply, Equiv.swap_apply_def, v₀])
        (by ext i; fin_cases i <;> simp [spCoordPerm_apply, Equiv.swap_apply_def, v₁, v₂])
    · exact hperm_case (Equiv.swap 1 2) (by decide)
        (by ext i; fin_cases i <;> simp [spCoordPerm_apply, Equiv.swap_apply_def, v₀, v₁])
        (by ext i; fin_cases i <;> simp [spCoordPerm_apply, Equiv.swap_apply_def, v₀, v₁])
    · exact absurd rfl hvw
    · exact hperm_case ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap 1 2)) (by decide)
        (by ext i; fin_cases i <;>
          simp [spCoordPerm_apply, Equiv.swap_apply_def, Equiv.trans_apply, v₀, v₁])
        (by ext i; fin_cases i <;>
          simp [spCoordPerm_apply, Equiv.swap_apply_def, Equiv.trans_apply, v₁, v₂])
    · exact hperm_case ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.swap 2 3)) (by decide)
        (by ext i; fin_cases i <;>
          simp [spCoordPerm_apply, Equiv.swap_apply_def, Equiv.trans_apply, v₀, v₂])
        (by ext i; fin_cases i <;>
          simp [spCoordPerm_apply, Equiv.swap_apply_def, Equiv.trans_apply, v₀, v₁])
    · exact hperm_case (Equiv.swap 1 3) (by decide)
        (by ext i; fin_cases i <;> simp [spCoordPerm_apply, Equiv.swap_apply_def, v₀, v₂])
        (by ext i; fin_cases i <;> simp [spCoordPerm_apply, Equiv.swap_apply_def, v₁])
    · exact absurd rfl hvw
  let g : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := g₁₂.trans g₃
  have hg_tfc : (g : _ → _) '' twentyFourCell = twentyFourCell := by
    calc (⇑g '' twentyFourCell) = ⇑g₃ '' (⇑g₁₂ '' twentyFourCell) := by ext y; simp [g]
      _ = twentyFourCell := by rw [hg₁₂_tfc, hg₃_tfc]
  have hg₃_H₀ : (g₃ : _ → _) '' H₀ = H₀ := by
    ext y; simp only [mem_image, mem_ofPred_eq, H₀]; constructor
    · rintro ⟨x, ⟨hxP, hxu⟩, rfl⟩
      exact ⟨hg₃_tfc ▸ ⟨x, hxP, rfl⟩, by rw [← hg₃_u₀, g₃.inner_map_map, hxu]⟩
    · rintro ⟨hyP, hyu⟩
      have hxP : g₃.symm y ∈ twentyFourCell := by
        rcases (hg₃_tfc ▸ hyP) with ⟨x, hx, rfl⟩; simpa using hx
      refine ⟨g₃.symm y, ⟨hxP, ?_⟩, g₃.apply_symm_apply y⟩
      rw [← g₃.inner_map_map (g₃.symm y) u₀, g₃.apply_symm_apply, hg₃_u₀, hyu]
  have hg_F : ∀ i : Fin 5, (g : _ → _) '' F i = F₀ i := fun i ↦ by
    have hcomp (A : Set (EuclideanSpace ℝ (Fin 4))) :
        (g : _ → _) '' A = (g₃ : _ → _) '' ((g₁₂ : _ → _) '' A) := by ext y; simp [g]
    fin_cases i
    · change (g : _ → _) '' F 0 = F₀ 0; rw [hcomp, hF0_eq]; simp [F₀, hg₃_v]
    · change (g : _ → _) '' F 1 = F₀ 1; rw [hcomp, hF1_eq]
      have hseg := image_segment ℝ g₃.toLinearEquiv.toLinearMap.toAffineMap v w
      change (g₃ : _ → _) '' segment ℝ v w = segment ℝ (g₃ v) (g₃ w) at hseg
      rw [hseg]; simp [F₀, hg₃_v, hg₃_w]
    · change (g : _ → _) '' F 2 = F₀ 2; rw [hcomp, hg₁₂_F2]; exact hg₃_T₀
    · change (g : _ → _) '' F 3 = F₀ 3; rw [hcomp, hg₁₂_F3]; exact hg₃_H₀
    · change (g : _ → _) '' F 4 = twentyFourCell
      rw [show F 4 = twentyFourCell from hF.last_eq]; exact hg_tfc
  refine ⟨g, hg_tfc, ?_⟩; rw [hC_eq]; ext Q
  simp only [C₀, mem_image, mem_insert_iff, mem_range,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv]
  constructor
  · rintro ⟨R, rfl | ⟨i, rfl⟩, rfl⟩; exacts [Or.inl (by simp), Or.inr ⟨i, (hg_F i).symm⟩]
  · rintro (rfl | ⟨i, rfl⟩); exacts [⟨∅, Or.inl rfl, by simp⟩, ⟨F i, Or.inr ⟨i, rfl⟩, hg_F i⟩]

/-! ### 4. Edge classification, geometric invariants, and optimal ratio (Table 3) -/

private lemma tfc_inner_dichotomy {u v : EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ tfcVerts) (hv : v ∈ tfcVerts) (huv : u ≠ v) :
    ⟪u, v⟫ = 1 ∨ ⟪u, v⟫ ≤ 0 := by
  obtain ⟨i₁, j₁, hij₁, a₁, a₂, rfl⟩ := mem_tfcVerts_iff.mp hu
  obtain ⟨i₂, j₂, hij₂, b₁, b₂, rfl⟩ := mem_tfcVerts_iff.mp hv
  let zsgn (b : Bool) : ℤ := if b then 1 else -1
  have hzsgn (b : Bool) : (zsgn b : ℝ) = spSgn b := by cases b <;> simp [zsgn]
  let n : ℤ :=
    (if i₁ = i₂ then zsgn a₁ * zsgn b₁ else 0) +
    (if i₁ = j₂ then zsgn a₁ * zsgn b₂ else 0) +
    (if j₁ = i₂ then zsgn a₂ * zsgn b₁ else 0) +
    (if j₁ = j₂ then zsgn a₂ * zsgn b₂ else 0)
  have hin : ⟪spSgn a₁ • EuclideanSpace.single i₁ (1 : ℝ) +
      spSgn a₂ • EuclideanSpace.single j₁ (1 : ℝ),
      spSgn b₁ • EuclideanSpace.single i₂ (1 : ℝ) +
      spSgn b₂ • EuclideanSpace.single j₂ (1 : ℝ)⟫ = (n : ℝ) := by
    have hterm (p q : Fin 4) (a b : Bool) :
        ⟪spSgn a • EuclideanSpace.single p (1 : ℝ), spSgn b • EuclideanSpace.single q (1 : ℝ)⟫ =
          ((if p = q then zsgn a * zsgn b else 0 : ℤ) : ℝ) := by
      rw [real_inner_smul_left, real_inner_smul_right, inner_basis_left, PiLp.single_apply]
      by_cases h : p = q <;> cases a <;> cases b <;> simp [h, zsgn]
    rw [inner_add_left, inner_add_right, inner_add_right,
      hterm i₁ i₂ a₁ b₁, hterm i₁ j₂ a₁ b₂, hterm j₁ i₂ a₂ b₁, hterm j₁ j₂ a₂ b₂]
    push_cast [n]
    ring
  have hnorm_pos : 0 < ‖(spSgn a₁ • EuclideanSpace.single i₁ (1 : ℝ) +
      spSgn a₂ • EuclideanSpace.single j₁ (1 : ℝ)) -
      (spSgn b₁ • EuclideanSpace.single i₂ (1 : ℝ) +
      spSgn b₂ • EuclideanSpace.single j₂ (1 : ℝ))‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
  rw [norm_sub_sq_real, norm_mem_tfcVerts hu, norm_mem_tfcVerts hv,
    Real.sq_sqrt (by norm_num)] at hnorm_pos
  have hn_lt : n < 2 := by
    have hlt_real : (n : ℝ) < 2 := by rw [← hin]; linarith
    exact_mod_cast hlt_real
  rw [hin]
  rcases (by omega : n = 1 ∨ n ≤ 0) with hn1 | hn0
  · left; rw [hn1]; simp
  · right; exact_mod_cast hn0

/-- Two vertices `u, v ∈ tfcVerts` with `⟪u, v⟫ = 1` span an edge of `twentyFourCell`. -/
theorem isEdge_twentyFourCell_of_inner_eq {u v : EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ tfcVerts) (hv : v ∈ tfcVerts) (huv : u ≠ v) (hinner : ⟪u, v⟫ = 1) :
    Convex.IsEdge twentyFourCell (segment ℝ u v) := by
  refine spIsEdge_of_tight_two twentyFourCell_def hu hv huv (innerSL ℝ (u + v)) 3 ?_ ?_ ?_
  · simp only [innerSL_apply_apply, inner_add_left, real_inner_self_eq_norm_sq,
      norm_mem_tfcVerts hu]
    rw [Real.sq_sqrt (by norm_num), real_inner_comm, hinner]; norm_num
  · simp only [innerSL_apply_apply, inner_add_left, real_inner_self_eq_norm_sq,
      norm_mem_tfcVerts hv]
    rw [Real.sq_sqrt (by norm_num), hinner]; norm_num
  · intro w hw hwu hwv
    simp only [innerSL_apply_apply, inner_add_left]
    have h1 : ⟪u, w⟫ ≤ 1 := (tfc_inner_dichotomy hu hw hwu.symm).elim le_of_eq (fun h ↦ by linarith)
    have h2 : ⟪v, w⟫ ≤ 1 := (tfc_inner_dichotomy hv hw hwv.symm).elim le_of_eq (fun h ↦ by linarith)
    linarith

private lemma not_isEdge_tfc_base_aux {w : EuclideanSpace ℝ (Fin 4)} (hw : w ∈ tfcVerts)
    (hle : ⟪spVec4 1 1 0 0, w⟫ ≤ 0)
    (hedge : Convex.IsEdge twentyFourCell (segment ℝ (spVec4 1 1 0 0) w)) : False := by
  let u₀ := spVec4 1 1 0 0
  change Convex.IsEdge twentyFourCell (segment ℝ u₀ w) at hedge
  have hext : IsExtreme ℝ twentyFourCell (segment ℝ u₀ w) :=
    (Convex.isEdge_iff.mp hedge).1.isExtreme
  have hm_seg : (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • w ∈ segment ℝ u₀ w :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hcontra : ∀ p q : EuclideanSpace ℝ (Fin 4), p ∈ tfcVerts → q ∈ tfcVerts →
      (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • w →
      p ∉ segment ℝ u₀ w → False := fun p q hp hq hmid hpnot ↦
    hpnot (hext.2 (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hq)) hm_seg
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩)
  have h0_contra : ∀ m : EuclideanSpace ℝ (Fin 4), m ∈ tfcVerts →
      (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 4)) + (1 / 2 : ℝ) • m =
        (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • w →
      (0 : EuclideanSpace ℝ (Fin 4)) ∉ segment ℝ u₀ w → False := fun m hm hmid h0not ↦
    h0not (hext.2 zero_mem_twentyFourCell (subset_convexHull ℝ _ (Finset.mem_coe.mpr hm))
      hm_seg ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩)
  obtain ⟨⟨⟨i, j⟩, ⟨b₁, b₂⟩⟩, hmem, hw_eq⟩ := Finset.mem_image.mp hw
  have hij : i < j := (Finset.mem_filter.mp hmem).2
  subst hw_eq
  dsimp only at hle hext hm_seg hcontra h0_contra
  have hcases : (i = 0 ∧ j = 1) ∨ ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) ∨ (i = 2 ∧ j = 3) := by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  rcases hcases with ⟨rfl, rfl⟩ | ⟨hi01, hj23⟩ | ⟨rfl, rfl⟩
  · have hcoord2 (p q : EuclideanSpace ℝ (Fin 4)) (hp : p ∈ tfcVerts) (hq : q ∈ tfcVerts)
        (hp2 : p 2 ≠ 0) (hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = (1 / 2 : ℝ) • u₀ +
          (1 / 2 : ℝ) • (spSgn b₁ • EuclideanSpace.single (0 : Fin 4) 1 +
            spSgn b₂ • EuclideanSpace.single (1 : Fin 4) 1)) : False :=
      hcontra p q hp hq hmid fun ⟨c₁, c₂, _, _, _, hc⟩ ↦
        hp2 <| (congrArg (· 2) hc).symm.trans (by simp [u₀])
    cases b₁ <;> cases b₂
    · refine hcoord2 (spVec4 0 0 1 1) (spVec4 0 0 (-1) (-1))
        (mem_tfcVerts_iff.mpr ⟨2, 3, by decide, true, true, by
          ext k; fin_cases k <;> simp [PiLp.add_apply]⟩)
        (mem_tfcVerts_iff.mpr ⟨2, 3, by decide, false, false, by
          ext k; fin_cases k <;> simp [PiLp.add_apply]⟩)
        (by simp) (by ext k; fin_cases k <;> simp [u₀, PiLp.add_apply])
    · refine hcoord2 (spVec4 0 1 1 0) (spVec4 0 1 (-1) 0)
        (mem_tfcVerts_iff.mpr ⟨1, 2, by decide, true, true, by
          ext k; fin_cases k <;> simp [PiLp.add_apply]⟩)
        (mem_tfcVerts_iff.mpr ⟨1, 2, by decide, true, false, by
          ext k; fin_cases k <;> simp [PiLp.add_apply]⟩)
        (by simp) (by ext k; fin_cases k <;> simp [u₀, PiLp.add_apply])
    · refine hcoord2 (spVec4 1 0 1 0) (spVec4 1 0 (-1) 0)
        (mem_tfcVerts_iff.mpr ⟨0, 2, by decide, true, true, by
          ext k; fin_cases k <;> simp [PiLp.add_apply]⟩)
        (mem_tfcVerts_iff.mpr ⟨0, 2, by decide, true, false, by
          ext k; fin_cases k <;> simp [PiLp.add_apply]⟩)
        (by simp) (by ext k; fin_cases k <;> simp [u₀, PiLp.add_apply])
    · rw [spE4Inner] at hle; simp at hle; norm_num at hle
  · have hb₁ : b₁ = false := by
      rw [spE4Inner] at hle
      rcases hi01 with rfl | rfl <;> rcases hj23 with rfl | rfl <;>
        cases b₁ <;> first | rfl | (simp at hle; norm_num at hle)
    subst hb₁
    let a : Fin 4 := if i = 0 then 1 else 0
    have ha_ne_j : a ≠ j := by
      rcases hi01 with rfl | rfl <;> rcases hj23 with rfl | rfl <;> decide
    have ha_ne_i : a ≠ i := by rcases hi01 with rfl | rfl <;> decide
    have hu₀_eq : u₀ = EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single a (1 : ℝ) := by
      rcases hi01 with rfl | rfl <;> ext k <;> fin_cases k <;> simp [u₀, a, PiLp.add_apply]
    refine h0_contra (EuclideanSpace.single a 1 + spSgn b₂ • EuclideanSpace.single j 1)
      (mem_tfcVerts_iff.mpr ⟨a, j, ha_ne_j, true, b₂, by simp [spSgn_true]⟩)
      ?_ fun ⟨c₁, c₂, _, _, hsum, hc⟩ ↦ ?_
    · rw [hu₀_eq, spSgn_false, neg_smul, one_smul]; module
    · have hka := congrArg (· a) hc
      have hki := congrArg (· i) hc
      simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu₀_eq,
        PiLp.single_apply, ite_true, ha_ne_i, ha_ne_j, ite_false, add_zero, zero_add,
        mul_one, mul_zero] at hka
      simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu₀_eq,
        PiLp.single_apply, ite_true, ha_ne_i.symm, hij.ne, ite_false, add_zero,
        mul_one, mul_zero, spSgn_false, mul_neg] at hki
      linarith
  · refine hcontra (EuclideanSpace.single 0 1 + spSgn b₁ • EuclideanSpace.single 2 1)
      (EuclideanSpace.single 1 1 + spSgn b₂ • EuclideanSpace.single 3 1)
      (mem_tfcVerts_iff.mpr ⟨0, 2, by decide, true, b₁, by simp [spSgn_true]⟩)
      (mem_tfcVerts_iff.mpr ⟨1, 3, by decide, true, b₂, by simp [spSgn_true]⟩)
      (by ext k; fin_cases k <;> simp [u₀, PiLp.add_apply])
      fun ⟨c₁, c₂, _, _, _, hc⟩ ↦ by
        have hk0 := congrArg (· 0) hc
        have hk1 := congrArg (· 1) hc
        simp [u₀, PiLp.add_apply] at hk0 hk1
        linarith

/-- Exact edge characterization on `tfcVerts`: `segment ℝ u v` is an edge of `twentyFourCell` if
and only if `u ≠ v` and `⟪u, v⟫ = 1`. -/
theorem isEdge_twentyFourCell_iff {u v : EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ tfcVerts) (hv : v ∈ tfcVerts) :
    Convex.IsEdge twentyFourCell (segment ℝ u v) ↔ u ≠ v ∧ ⟪u, v⟫ = 1 := by
  refine ⟨fun hedge ↦ ⟨ne_of_isEdge_segment hedge, ?_⟩,
    fun ⟨huv, hinner⟩ ↦ isEdge_twentyFourCell_of_inner_eq hu hv huv hinner⟩
  have huv : u ≠ v := ne_of_isEdge_segment hedge
  refine (tfc_inner_dichotomy hu hv huv).resolve_right fun hle ↦ ?_
  obtain ⟨i₁, j₁, hij₁, a₁, a₂, rfl⟩ := mem_tfcVerts_iff.mp hu
  let s : Fin 4 → Bool := fun k ↦ if k = i₁ then a₁ else if k = j₁ then a₂ else true
  let gs := spSignFlip s
  have hgs_u : gs (spSgn a₁ • EuclideanSpace.single i₁ (1 : ℝ) +
      spSgn a₂ • EuclideanSpace.single j₁ (1 : ℝ)) =
      EuclideanSpace.single i₁ (1 : ℝ) + EuclideanSpace.single j₁ (1 : ℝ) := by
    ext k
    simp only [gs, spSignFlip_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, s]
    by_cases hki : k = i₁ <;> by_cases hkj : k = j₁
    · exact absurd (hki.symm.trans hkj) hij₁
    · subst hki; simp [hij₁, ← sq, spSgn_sq]
    · subst hkj; simp [hij₁.symm, ← sq, spSgn_sq]
    · simp [hki, hkj]
  let σ₁ := Equiv.swap (0 : Fin 4) i₁
  let σ₂ := Equiv.swap (1 : Fin 4) (σ₁ j₁)
  let σ := σ₂.trans σ₁
  have hσ10 : σ₁ j₁ ≠ 0 := fun h ↦ hij₁.symm <| by
    have := congrArg σ₁ h
    simpa [σ₁] using this
  have hσ0 : σ 0 = i₁ := by
    simp [σ, σ₂, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hσ10.symm, σ₁]
  have hσ1 : σ 1 = j₁ := by simp [σ, σ₂, σ₁]
  let g := gs.trans (spCoordPerm σ)
  have hg_tfc : (g : _ → _) '' twentyFourCell = twentyFourCell := by
    have h1 := spLinearIsometryEquiv_image_convexHull gs tfcVerts (fun _ ↦ signFlip_mem_tfcVerts s)
    have h2 := spLinearIsometryEquiv_image_convexHull (spCoordPerm σ) tfcVerts
      (fun _ ↦ coordPerm_mem_tfcVerts σ)
    calc (⇑g '' twentyFourCell) = ⇑(spCoordPerm σ) '' (⇑gs '' twentyFourCell) := by
          ext y; simp [g]
      _ = twentyFourCell := by rw [twentyFourCell_def, h1, h2]
  have hg_u : g (spSgn a₁ • EuclideanSpace.single i₁ (1 : ℝ) +
      spSgn a₂ • EuclideanSpace.single j₁ (1 : ℝ)) = spVec4 1 1 0 0 := by
    rw [LinearIsometryEquiv.trans_apply, hgs_u, map_add, coordPerm_basis, coordPerm_basis,
      σ.symm_apply_eq.mpr hσ0.symm, σ.symm_apply_eq.mpr hσ1.symm]
    ext k; fin_cases k <;> simp [PiLp.add_apply]
  have hg_v : g v ∈ tfcVerts := coordPerm_mem_tfcVerts σ (signFlip_mem_tfcVerts s hv)
  have hgle : ⟪spVec4 1 1 0 0, g v⟫ ≤ 0 := by
    rw [← hg_u, g.inner_map_map]; exact hle
  have hseg : (g : _ → _) '' segment ℝ (spSgn a₁ • EuclideanSpace.single i₁ (1 : ℝ) +
      spSgn a₂ • EuclideanSpace.single j₁ (1 : ℝ)) v = segment ℝ (spVec4 1 1 0 0) (g v) := by
    have hs := image_segment ℝ g.toLinearEquiv.toLinearMap.toAffineMap
      (spSgn a₁ • EuclideanSpace.single i₁ (1 : ℝ) +
        spSgn a₂ • EuclideanSpace.single j₁ (1 : ℝ)) v
    change (g : _ → _) '' _ = segment ℝ (g _) (g v) at hs
    rwa [hg_u] at hs
  have hK1 : Convex.IsKFace twentyFourCell 1 (segment ℝ (spVec4 1 1 0 0) (g v)) := by
    rw [← hseg]
    exact spIsKFace_image_linearIsometryEquiv g hg_tfc (Convex.isEdge_iff.mp hedge)
  exact not_isEdge_tfc_base_aux hg_v hgle (Convex.isEdge_iff.mpr hK1)

/-- The segment joining `(1, 1, 0, 0)` and `(1, 0, 1, 0)` is an edge of `twentyFourCell`. -/
theorem isEdge_twentyFourCell_base :
    Convex.IsEdge twentyFourCell (segment ℝ (spVec4 1 1 0 0) (spVec4 1 0 1 0)) := by
  have h1 : spVec4 1 1 0 0 ∈ tfcVerts := mem_tfcVerts_iff.mpr ⟨0, 1, by decide, true, true, by
    ext i; fin_cases i <;> simp [PiLp.add_apply]⟩
  have h2 : spVec4 1 0 1 0 ∈ tfcVerts := mem_tfcVerts_iff.mpr ⟨0, 2, by decide, true, true, by
    ext i; fin_cases i <;> simp [PiLp.add_apply]⟩
  refine isEdge_twentyFourCell_of_inner_eq h1 h2 (fun h ↦ by
    have := congrArg (· 1) h; simp at this) ?_
  rw [spE4Inner]; norm_num

/-- The edge length of the regular 24-cell is `√2`. -/
theorem edgeLength_twentyFourCell : edgeLength twentyFourCell = Real.sqrt 2 := by
  let u := spVec4 1 1 0 0
  let v := spVec4 1 0 1 0
  have hu : u ∈ twentyFourCell.extremePoints ℝ := by
    rw [extremePoints_twentyFourCell]
    exact mem_tfcVerts_iff.mpr ⟨0, 1, by decide, true, true, by
      ext i; fin_cases i <;> simp [u, PiLp.add_apply]⟩
  have hv : v ∈ twentyFourCell.extremePoints ℝ := by
    rw [extremePoints_twentyFourCell]
    exact mem_tfcVerts_iff.mpr ⟨0, 2, by decide, true, true, by
      ext i; fin_cases i <;> simp [v, PiLp.add_apply]⟩
  have hdist : dist u v = Real.sqrt 2 := by
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      spE4NormSq]
    simp [u, v]; norm_num
  rw [← hdist]
  exact (dist_eq_edgeLength_of_isRegularPolytope isRegularPolytope_twentyFourCell
    isFullDimensional_twentyFourCell (by rw [finrank_euclideanSpace_fin]; norm_num)
    hu hv isEdge_twentyFourCell_base).symm

/-- The parallel diameter of the regular 24-cell is `2 * √2`. -/
theorem deltaParallel_twentyFourCell : deltaParallel twentyFourCell = 2 * Real.sqrt 2 := by
  let u := spVec4 1 1 0 0
  let v := spVec4 1 0 1 0
  have hu : u ∈ twentyFourCell.extremePoints ℝ := by
    rw [extremePoints_twentyFourCell]
    exact mem_tfcVerts_iff.mpr ⟨0, 1, by decide, true, true, by
      ext i; fin_cases i <;> simp [u, PiLp.add_apply]⟩
  have hv : v ∈ twentyFourCell.extremePoints ℝ := by
    rw [extremePoints_twentyFourCell]
    exact mem_tfcVerts_iff.mpr ⟨0, 2, by decide, true, true, by
      ext i; fin_cases i <;> simp [v, PiLp.add_apply]⟩
  rw [deltaParallel_eq_directionalWidth_of_isRegularPolytope isRegularPolytope_twentyFourCell
    isFullDimensional_twentyFourCell (by rw [finrank_euclideanSpace_fin]; norm_num)
    hu hv isEdge_twentyFourCell_base,
    directionalWidth_eq_extremePoints isPolytope_twentyFourCell,
    extremePoints_twentyFourCell, directionalWidth_def]
  have hvu : v - u = spVec4 0 (-1) 1 0 := by ext i; fin_cases i <;> simp [u, v]
  have hnorm : ‖v - u‖ = Real.sqrt 2 := by
    rw [hvu, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      spE4NormSq]
    norm_num
  let e : EuclideanSpace ℝ (Fin 4) := (Real.sqrt 2)⁻¹ • spVec4 0 (-1) 1 0
  rw [show ‖v - u‖⁻¹ • (v - u) = e by rw [hnorm, hvu]]
  have hcoord_le (w : EuclideanSpace ℝ (Fin 4)) (hw : w ∈ tfcVerts) (k : Fin 4) :
      -1 ≤ w k ∧ w k ≤ 1 := by
    obtain ⟨i, j, hij, b₁, b₂, rfl⟩ := mem_tfcVerts_iff.mp hw
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    by_cases hki : k = i <;> by_cases hkj : k = j
    · exact absurd (hki.symm.trans hkj) hij
    · subst hki; cases b₁ <;> simp [hij]
    · subst hkj; cases b₂ <;> simp [hij.symm]
    · simp [hki, hkj]
  have hinner_w (w : EuclideanSpace ℝ (Fin 4)) :
      ⟪w, e⟫ = (w 2 - w 1) / Real.sqrt 2 := by
    rw [real_inner_smul_right, spE4Inner]
    simp [div_eq_inv_mul]; ring
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let wmax := spVec4 0 (-1) 1 0
  let wmin := spVec4 0 1 (-1) 0
  have hwmax_mem : wmax ∈ tfcVerts := mem_tfcVerts_iff.mpr ⟨1, 2, by decide, false, true, by
    ext i; fin_cases i <;> simp [wmax, PiLp.add_apply]⟩
  have hwmin_mem : wmin ∈ tfcVerts := mem_tfcVerts_iff.mpr ⟨1, 2, by decide, true, false, by
    ext i; fin_cases i <;> simp [wmin, PiLp.add_apply]⟩
  have hsup : sSup ((fun x : EuclideanSpace ℝ (Fin 4) ↦ ⟪x, e⟫) '' tfcVerts) =
      2 / Real.sqrt 2 := by
    refine le_antisymm (csSup_le ⟨_, wmax, hwmax_mem, rfl⟩ ?_)
      (le_csSup ((tfcVerts.finite_toSet.image _).bddAbove) ⟨wmax, hwmax_mem, ?_⟩)
    · rintro _ ⟨w, hw, rfl⟩
      dsimp only
      rw [hinner_w w]
      exact div_le_div_of_nonneg_right (by linarith [(hcoord_le w hw 2).2, (hcoord_le w hw 1).1])
        hs2_pos.le
    · dsimp only
      rw [hinner_w wmax]; simp only [wmax, spVec4_2, spVec4_1]; ring
  have hinf : sInf ((fun x : EuclideanSpace ℝ (Fin 4) ↦ ⟪x, e⟫) '' tfcVerts) =
      -(2 / Real.sqrt 2) := by
    refine le_antisymm (csInf_le ((tfcVerts.finite_toSet.image _).bddBelow) ⟨wmin, hwmin_mem, ?_⟩)
      (le_csInf ⟨_, wmin, hwmin_mem, rfl⟩ ?_)
    · dsimp only
      rw [hinner_w wmin]; simp only [wmin, spVec4_2, spVec4_1]; ring
    · rintro _ ⟨w, hw, rfl⟩
      dsimp only
      rw [hinner_w w]
      have h1 : -(2 : ℝ) ≤ w 2 - w 1 := by linarith [(hcoord_le w hw 2).1, (hcoord_le w hw 1).2]
      calc -(2 / Real.sqrt 2) = (-2) / Real.sqrt 2 := by ring
        _ ≤ (w 2 - w 1) / Real.sqrt 2 := div_le_div_of_nonneg_right h1 hs2_pos.le
  rw [hsup, hinf]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hs2_pos.ne']
  nlinarith [hsq2]

/-- The optimal ratio formula evaluates to `2 / 3` on `twentyFourCell`. -/
theorem optimalRatioFormula_twentyFourCell : optimalRatioFormula twentyFourCell = 2 / 3 := by
  rw [optimalRatioFormula_def, deltaParallel_twentyFourCell, edgeLength_twentyFourCell]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs2]; ring

/-- Table 3 (Regular 24-cell): $\delta_\parallel = 2\ell$, $r_{\mathrm{opt}} = 2 / 3$, and
`2 / 3` is the unique optimal GCG contraction ratio of `twentyFourCell`. -/
theorem isOptimalRatio_twentyFourCell :
    deltaParallel twentyFourCell = 2 * edgeLength twentyFourCell ∧
      optimalRatioFormula twentyFourCell = 2 / 3 ∧
      IsOptimalRatio twentyFourCell (2 / 3) ∧
      ∀ r : ℝ, IsOptimalRatio twentyFourCell r ↔ r = 2 / 3 := by
  have hsub : twentyFourCell ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) (Real.sqrt 2) :=
    convexHull_min (fun v hv ↦ by
      simp [Metric.mem_closedBall, dist_zero_right, norm_mem_tfcVerts (Finset.mem_coe.mp hv)])
      (convex_closedBall 0 (Real.sqrt 2))
  have hsep : ∀ u ∈ twentyFourCell.extremePoints ℝ, ∀ v ∈ twentyFourCell.extremePoints ℝ,
      u ≠ v → ¬ Convex.IsEdge twentyFourCell (segment ℝ u v) →
      2 * Real.sqrt 2 ≤ (deltaParallel twentyFourCell / edgeLength twentyFourCell) * dist u v := by
    intro u hu v hv huv hnot
    rw [extremePoints_twentyFourCell] at hu hv
    have hle : ⟪u, v⟫ ≤ 0 := (tfc_inner_dichotomy hu hv huv).resolve_left fun heq ↦
      hnot (isEdge_twentyFourCell_of_inner_eq hu hv huv heq)
    have hdist_sq : (2 : ℝ) ^ 2 ≤ dist u v ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, norm_mem_tfcVerts hu, norm_mem_tfcVerts hv,
        Real.sq_sqrt (by norm_num)]
      linarith
    have hdist : 2 ≤ dist u v := (sq_le_sq₀ (by norm_num) dist_nonneg).mp hdist_sq
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    rw [deltaParallel_twentyFourCell, edgeLength_twentyFourCell,
      show 2 * Real.sqrt 2 / Real.sqrt 2 = 2 by field_simp [hs2]]
    have hsqrt_le : Real.sqrt 2 ≤ 2 := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp ?_
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hopt :=
    isOptimalRatio_optimalRatioFormula_of_ball_separation isRegularPolytope_twentyFourCell
      isFullDimensional_twentyFourCell (by rw [finrank_euclideanSpace_fin]; norm_num) hsub hsep
  have huniq :=
    isOptimalRatio_iff_eq_of_ball_separation isRegularPolytope_twentyFourCell
      isFullDimensional_twentyFourCell (by rw [finrank_euclideanSpace_fin]; norm_num) hsub hsep
  rw [optimalRatioFormula_twentyFourCell] at hopt huniq
  exact ⟨by rw [deltaParallel_twentyFourCell, edgeLength_twentyFourCell],
    optimalRatioFormula_twentyFourCell, hopt, huniq⟩

/-- `2 / 3` is the unique optimal GCG contraction ratio of `twentyFourCell`. -/
theorem isOptimalRatio_twentyFourCell_iff (r : ℝ) :
    IsOptimalRatio twentyFourCell r ↔ r = 2 / 3 :=
  isOptimalRatio_twentyFourCell.2.2.2 r

/-- At the optimal ratio `2 / 3`, the GCG IFS on `tfcVerts` satisfies the Open Set Condition with
open set `interior twentyFourCell`. -/
theorem satisfiesOSC_twentyFourCell :
    Dynamics.SatisfiesOSC (gcgIFS (2 / 3) tfcVerts) := by
  have hno := isOptimalRatio_twentyFourCell.2.2.1.2.1
  rw [← optimalRatioFormula_twentyFourCell] at hno ⊢
  exact satisfiesOSC_optimalRatioFormula_of_noInteriorOverlap isRegularPolytope_twentyFourCell
    isFullDimensional_twentyFourCell (by rw [finrank_euclideanSpace_fin]; norm_num)
    extremePoints_twentyFourCell.symm hno

end Papers.arxiv_2505_18669
