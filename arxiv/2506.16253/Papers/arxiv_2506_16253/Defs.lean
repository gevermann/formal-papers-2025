module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadar Tal, Oron Sabag, "Optimal Online
   Bookmaking for Any Number of Outcomes", arXiv:2506.16253 (v1),
   https://arxiv.org/abs/2506.16253v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Core Simplices, Correspondences, and Sequential Bookmaking Game Definitions

This module formalizes the foundational carriers, set-valued correspondences, and sequential game
definitions for online bookmaking with $K$ outcomes over a finite horizon under standard Lean
axioms:

1. **Vectors, simplices, and coordinate deletion**: constant vectors $c \cdot \mathbf{1}_K$,
   standard basis vectors $\mathbf{e}_k$ and vertex set $\mathcal{E}_K$, the probability simplex
   $\Delta^{K-1}$ (bridged to `Convexity.StdSimplex ℝ (Fin K)`) and its relative interior
   $\mathrm{Int}(\Delta^{K-1})$, element-wise vector division $x \oslash y$ and multiplication
   $x \odot y$, and index/subset deletion operators $v^{\setminus k}$ and
   $v^{\setminus \mathfrak{I}}$.
2. **Correspondences and Berge's maximum theorem**: compact-valued and continuous correspondences
   $\mathcal{Z} : \Theta \rightrightarrows X$, the optimal value function $f^\star$ and maximizer
   correspondence $\mathcal{Z}^\star$, and Berge's maximum theorem via
   `PaperLib.MeasureTheory.Constructions.BergeMaximum`.
3. **Sequential bookmaking strategies, overround, and loss functions**: real roots and largest real
   roots of univariate polynomials, published betting odds $\gamma_t(k) = \frac{1}{\Gamma r_t(k)}$
   and overround $\Gamma = \sum_k \frac{1}{\gamma_t(k)}$, sequential bookmaker strategies $\Psi^H$,
   general history-dependent bookmaker and gambler strategies, opportunistic optimal loss
   $L^\star_{H,K}(s)$, and optimal bookmaking loss $L^\star_{T,K}$.

## Main declarations

- `Papers.arxiv_2506_16253.constVec`, `Papers.arxiv_2506_16253.basisVec`,
  `Papers.arxiv_2506_16253.stdBasis`, `Papers.arxiv_2506_16253.simplex`,
  `Papers.arxiv_2506_16253.openSimplex`, `Papers.arxiv_2506_16253.vecDiv`,
  `Papers.arxiv_2506_16253.vecMul`, `Papers.arxiv_2506_16253.deleteAt`,
  `Papers.arxiv_2506_16253.deleteSet`.
- `Papers.arxiv_2506_16253.Correspondence`, `Papers.arxiv_2506_16253.IsCompactValued`,
  `Papers.arxiv_2506_16253.IsContinuousCorrespondence`,
  `Papers.arxiv_2506_16253.correspondenceMax`, `Papers.arxiv_2506_16253.correspondenceArgmax`,
  `Papers.arxiv_2506_16253.berges_maximum_theorem`.
- `Papers.arxiv_2506_16253.realRoots`, `Papers.arxiv_2506_16253.IsLargestRealRoot`,
  `Papers.arxiv_2506_16253.largestRealRoot`, `Papers.arxiv_2506_16253.publishedOdds`,
  `Papers.arxiv_2506_16253.overround`, `Papers.arxiv_2506_16253.BookmakerStrategy`,
  `Papers.arxiv_2506_16253.HistoryBookmakerStrategy`,
  `Papers.arxiv_2506_16253.GamblerStrategy`, `Papers.arxiv_2506_16253.oddsSeq`,
  `Papers.arxiv_2506_16253.totalPayout`, `Papers.arxiv_2506_16253.worstCaseOutcomePayout`,
  `Papers.arxiv_2506_16253.strategyLoss`, `Papers.arxiv_2506_16253.opportunisticOptimalLoss`,
  `Papers.arxiv_2506_16253.optimalBookmakingLoss`.

## Source correspondence

Source file: `main.tex` (arXiv:2506.16253v1)

- Section 1, Section 2.1, Section 2.2, Section 2.3.
- Appendix A.1, Appendix A.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16253

open Finset Polynomial

/-! ### 1. Vectors, Simplices, and Index Deletion -/

/-- The constant vector $c \cdot \mathbf{1}_K \in \mathbb{R}^K$. -/
def constVec (K : ℕ) (c : ℝ) : Fin K → ℝ := fun _ ↦ c

theorem constVec_def (K : ℕ) (c : ℝ) : constVec K c = fun _ ↦ c := by rfl

@[simp, grind =]
theorem constVec_apply (K : ℕ) (c : ℝ) (k : Fin K) : constVec K c k = c := by rfl

@[simp]
theorem constVec_zero (K : ℕ) : constVec K 0 = 0 := by rfl

/-- The standard basis vector $\mathbf{e}_k \in \mathbb{R}^K$. -/
noncomputable def basisVec (K : ℕ) (k : Fin K) : Fin K → ℝ := Pi.single k 1

theorem basisVec_def (K : ℕ) (k : Fin K) : basisVec K k = Pi.single k 1 := by rfl

theorem basisVec_apply (K : ℕ) (k i : Fin K) :
    basisVec K k i = if i = k then 1 else 0 := by exact Pi.single_apply k (1 : ℝ) i

@[simp, grind =]
theorem basisVec_self (K : ℕ) (k : Fin K) : basisVec K k k = 1 := by exact Pi.single_eq_same k 1

theorem basisVec_ne (K : ℕ) {k i : Fin K} (h : i ≠ k) : basisVec K k i = 0 := by
  exact Pi.single_eq_of_ne h 1

theorem basisVec_nonneg (K : ℕ) (k i : Fin K) : 0 ≤ basisVec K k i := by
  rw [basisVec_apply]; split_ifs <;> norm_num

@[simp]
theorem sum_basisVec (K : ℕ) (k : Fin K) : ∑ i : Fin K, basisVec K k i = 1 := by
  simp [basisVec]

/-- Injectivity of the standard basis map `k ↦ basisVec K k`. -/
theorem basisVec_injective (K : ℕ) : Function.Injective (basisVec K) := by
  intro k₁ k₂ h
  by_contra hne
  have h1 : basisVec K k₁ k₁ = 1 := basisVec_self K k₁
  have h2 : basisVec K k₂ k₁ = 0 := basisVec_ne K hne
  rw [h] at h1
  linarith

/-- The set $\mathcal{E}_K = \{\mathbf{e}_1, \ldots, \mathbf{e}_K\}$ of standard basis vectors in
$\mathbb{R}^K$. -/
noncomputable def stdBasis (K : ℕ) : Set (Fin K → ℝ) := Set.range (basisVec K)

theorem stdBasis_def (K : ℕ) : stdBasis K = Set.range (basisVec K) := by rfl

@[simp, grind =]
theorem mem_stdBasis_iff {K : ℕ} {q : Fin K → ℝ} :
    q ∈ stdBasis K ↔ ∃ k : Fin K, basisVec K k = q := by rfl

theorem basisVec_mem_stdBasis (K : ℕ) (k : Fin K) : basisVec K k ∈ stdBasis K := ⟨k, rfl⟩

/-- The $(K - 1)$-dimensional probability simplex
$\Delta^{K-1} = \{q \in \mathbb{R}^K \mid (\forall k,\, 0 \le q(k)) \land \sum_k q(k) = 1\}$. -/
def simplex (K : ℕ) : Set (Fin K → ℝ) := {q | (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1}

theorem simplex_def (K : ℕ) : simplex K = {q | (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1} := by rfl

@[simp, grind =]
theorem mem_simplex_iff {K : ℕ} {q : Fin K → ℝ} :
    q ∈ simplex K ↔ (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1 := by rfl

/-- Canonical bridge identifying `simplex K` with the weight image of Mathlib's
`Convexity.StdSimplex ℝ (Fin K)`. -/
theorem simplex_eq_range_stdSimplex (K : ℕ) :
    simplex K =
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext q
  simp [simplex]

theorem basisVec_mem_simplex (K : ℕ) (k : Fin K) : basisVec K k ∈ simplex K :=
  ⟨basisVec_nonneg K k, sum_basisVec K k⟩

theorem stdBasis_subset_simplex (K : ℕ) : stdBasis K ⊆ simplex K := by
  rintro _ ⟨k, rfl⟩; exact basisVec_mem_simplex K k

theorem constVec_inv_mem_simplex {K : ℕ} (hK : 1 ≤ K) : constVec K (K : ℝ)⁻¹ ∈ simplex K := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg K), by simp [hK0]⟩

/-- The probability simplex $\Delta^{K-1}$ is compact in $\mathbb{R}^K$. -/
theorem isCompact_simplex (K : ℕ) : IsCompact (simplex K) := by
  have h_box : IsCompact (Set.pi Set.univ fun _ : Fin K ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h_closed : IsClosed (simplex K) := by
    have h_eq : simplex K =
        (⋂ k : Fin K, {q : Fin K → ℝ | 0 ≤ q k}) ∩ {q : Fin K → ℝ | ∑ k, q k = 1} := by
      ext q; simp [simplex]
    rw [h_eq]
    exact (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  refine h_box.of_isClosed_subset h_closed fun q hq k _ ↦ ⟨hq.1 k, ?_⟩
  rw [← hq.2]; exact single_le_sum (fun i _ ↦ hq.1 i) (mem_univ k)

/-- The probability simplex $\Delta^{K-1}$ is convex in $\mathbb{R}^K$. -/
theorem convex_simplex (K : ℕ) : Convex ℝ (simplex K) := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hf.1 k)) (mul_nonneg hb (hg.1 k)), ?_⟩
  simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hf.2, hg.2, mul_one, mul_one, hab]

/-- The relative interior $\mathrm{Int}(\Delta^{K-1}) =
\{r \in \mathbb{R}^K \mid (\forall k,\, 0 < r(k)) \land \sum_k r(k) = 1\}$. -/
def openSimplex (K : ℕ) : Set (Fin K → ℝ) := {r | (∀ k, 0 < r k) ∧ ∑ k, r k = 1}

theorem openSimplex_def (K : ℕ) : openSimplex K = {r | (∀ k, 0 < r k) ∧ ∑ k, r k = 1} := by rfl

@[simp, grind =]
theorem mem_openSimplex_iff {K : ℕ} {r : Fin K → ℝ} :
    r ∈ openSimplex K ↔ (∀ k, 0 < r k) ∧ ∑ k, r k = 1 := by rfl

theorem openSimplex_subset_simplex (K : ℕ) : openSimplex K ⊆ simplex K :=
  fun _ hr ↦ ⟨fun k ↦ (hr.1 k).le, hr.2⟩

theorem constVec_inv_mem_openSimplex {K : ℕ} (hK : 1 ≤ K) :
    constVec K (K : ℝ)⁻¹ ∈ openSimplex K :=
  ⟨fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (by omega)), (constVec_inv_mem_simplex hK).2⟩

/-- If the open simplex $\mathrm{Int}(\Delta^{K-1})$ contains a vector $r$, then $1 \le K$. -/
theorem one_le_of_mem_openSimplex {K : ℕ} {r : Fin K → ℝ} (hr : r ∈ openSimplex K) : 1 ≤ K := by
  by_contra hK
  have hK0 : K = 0 := by omega
  subst hK0
  have hsum := hr.2
  simp at hsum

/-- The open simplex $\mathrm{Int}(\Delta^{K-1})$ is convex in $\mathbb{R}^K$. -/
theorem convex_openSimplex (K : ℕ) : Convex ℝ (openSimplex K) := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun k ↦ ?_, (convex_simplex K (openSimplex_subset_simplex K hf)
    (openSimplex_subset_simplex K hg) ha hb hab).2⟩
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simp [hg.1 k]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hf.1 k)) (mul_nonneg hb (hg.1 k).le)

/-- Element-wise vector division $(x \oslash y)(k) = x(k) / y(k)$ on $\mathbb{R}^K$. -/
noncomputable def vecDiv {K : ℕ} (x y : Fin K → ℝ) : Fin K → ℝ := fun k ↦ x k / y k

theorem vecDiv_def {K : ℕ} (x y : Fin K → ℝ) : vecDiv x y = fun k ↦ x k / y k := by rfl

@[simp, grind =]
theorem vecDiv_apply {K : ℕ} (x y : Fin K → ℝ) (k : Fin K) : vecDiv x y k = x k / y k := by rfl

/-- Element-wise vector multiplication $(x \odot y)(k) = x(k) y(k)$ on $\mathbb{R}^K$. -/
def vecMul {K : ℕ} (x y : Fin K → ℝ) : Fin K → ℝ := fun k ↦ x k * y k

theorem vecMul_def {K : ℕ} (x y : Fin K → ℝ) : vecMul x y = fun k ↦ x k * y k := by rfl

@[simp, grind =]
theorem vecMul_apply {K : ℕ} (x y : Fin K → ℝ) (k : Fin K) : vecMul x y k = x k * y k := by rfl

/-- Deletion of the $k$-th coordinate from a vector $v \in \mathbb{R}^K$, yielding
$v^{\setminus k} \in \mathbb{R}^{K-1}$. -/
def deleteAt : {K : ℕ} → (Fin K → ℝ) → Fin K → Fin (K - 1) → ℝ
  | 0, _, k => k.elim0
  | _ + 1, v, k => k.removeNth v

@[simp, grind =]
theorem deleteAt_succ {K : ℕ} (v : Fin (K + 1) → ℝ) (k : Fin (K + 1)) (i : Fin K) :
    deleteAt v k i = v (k.succAbove i) := by rfl

@[simp]
theorem deleteAt_constVec {K : ℕ} (c : ℝ) (k : Fin K) :
    deleteAt (constVec K c) k = constVec (K - 1) c := by
  cases K with
  | zero => exact k.elim0
  | succ K => rfl

@[simp]
theorem deleteAt_update_self {K : ℕ} (v : Fin K → ℝ) (k : Fin K) (t : ℝ) :
    deleteAt (Function.update v k t) k = deleteAt v k := by
  cases K with
  | zero => exact k.elim0
  | succ K => ext i; simp [Fin.succAbove_ne]

private lemma card_sdiff_fin {K : ℕ} (I : Finset (Fin K)) : (univ \ I).card = K - I.card := by
  rw [card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin]

/-- Canonical order-preserving embedding $\mathrm{Fin}(K - |\mathfrak{I}|) \hookrightarrow
\mathrm{Fin}\,K$ enumerating $[K] \setminus \mathfrak{I}$. -/
noncomputable def deleteSetEmb {K : ℕ} (I : Finset (Fin K)) : Fin (K - I.card) ↪ Fin K :=
  ((univ \ I).orderEmbOfFin (card_sdiff_fin I)).toEmbedding

lemma deleteSetEmb_mem {K : ℕ} (I : Finset (Fin K)) (i : Fin (K - I.card)) :
    deleteSetEmb I i ∈ univ \ I := orderEmbOfFin_mem (univ \ I) (card_sdiff_fin I) i

lemma map_univ_deleteSetEmb {K : ℕ} (I : Finset (Fin K)) :
    (univ : Finset (Fin (K - I.card))).map (deleteSetEmb I) = univ \ I :=
  map_orderEmbOfFin_univ (univ \ I) (card_sdiff_fin I)

/-- Deletion of a finite index subset $\mathfrak{I} \subseteq [K]$ from $v \in \mathbb{R}^K$,
yielding $v^{\setminus \mathfrak{I}} \in \mathbb{R}^{K - |\mathfrak{I}|}$. -/
noncomputable def deleteSet {K : ℕ} (v : Fin K → ℝ) (I : Finset (Fin K)) : Fin (K - I.card) → ℝ :=
  fun i ↦ v (deleteSetEmb I i)

theorem deleteSet_def {K : ℕ} (v : Fin K → ℝ) (I : Finset (Fin K)) :
    deleteSet v I = fun i ↦ v (deleteSetEmb I i) := by rfl

@[simp, grind =]
theorem deleteSet_apply {K : ℕ} (v : Fin K → ℝ) (I : Finset (Fin K)) (i : Fin (K - I.card)) :
    deleteSet v I i = v (deleteSetEmb I i) := by rfl

theorem deleteSet_update_of_mem {K : ℕ} (v : Fin K → ℝ) {I : Finset (Fin K)} {k : Fin K}
    (hk : k ∈ I) (t : ℝ) :
    deleteSet (Function.update v k t) I = deleteSet v I := by
  ext i; rw [deleteSet_apply, deleteSet_apply]
  have hmem := deleteSetEmb_mem I i
  refine Function.update_of_ne (fun h ↦ ?_) t v
  rw [h, mem_sdiff] at hmem; exact hmem.2 hk

/-! ### 2. Correspondences and Berge's Maximum Theorem -/

/-- A set-valued correspondence $\mathcal{Z} : \Theta \rightrightarrows X$. -/
abbrev Correspondence (Θ X : Type*) := Θ → Set X

/-- A correspondence $\mathcal{Z} : \Theta \rightrightarrows X$ is compact-valued if
$\mathcal{Z}(\theta)$ is compact in $X$ for every $\theta \in \Theta$. -/
def IsCompactValued {Θ X : Type*} [TopologicalSpace X] (Z : Correspondence Θ X) : Prop :=
  ∀ θ, IsCompact (Z θ)

theorem isCompactValued_def {Θ X : Type*} [TopologicalSpace X] (Z : Correspondence Θ X) :
    IsCompactValued Z = ∀ θ, IsCompact (Z θ) := by rfl

@[simp, grind =]
theorem isCompactValued_iff {Θ X : Type*} [TopologicalSpace X] {Z : Correspondence Θ X} :
    IsCompactValued Z ↔ ∀ θ, IsCompact (Z θ) := by rfl

/-- A correspondence $\mathcal{Z} : \Theta \rightrightarrows X$ is continuous if it is both upper
hemicontinuous and lower hemicontinuous. -/
def IsContinuousCorrespondence {Θ X : Type*} [TopologicalSpace Θ] [TopologicalSpace X]
    (Z : Correspondence Θ X) : Prop := UpperHemicontinuous Z ∧ LowerHemicontinuous Z

theorem isContinuousCorrespondence_def {Θ X : Type*} [TopologicalSpace Θ] [TopologicalSpace X]
    (Z : Correspondence Θ X) :
    IsContinuousCorrespondence Z = (UpperHemicontinuous Z ∧ LowerHemicontinuous Z) := by rfl

@[simp, grind =]
theorem isContinuousCorrespondence_iff {Θ X : Type*} [TopologicalSpace Θ] [TopologicalSpace X]
    {Z : Correspondence Θ X} :
    IsContinuousCorrespondence Z ↔ UpperHemicontinuous Z ∧ LowerHemicontinuous Z := by rfl

/-- The optimal value function $f^\star(\theta) = \sup_{x \in \mathcal{Z}(\theta)} f(x, \theta)$. -/
noncomputable def correspondenceMax {Θ X : Type*} (Z : Correspondence Θ X) (f : X × Θ → ℝ)
    (θ : Θ) : ℝ := MeasureTheory.correspondenceSup Z (fun θ x ↦ f (x, θ)) θ

theorem correspondenceMax_def {Θ X : Type*} (Z : Correspondence Θ X) (f : X × Θ → ℝ) :
    correspondenceMax Z f = MeasureTheory.correspondenceSup Z (fun θ x ↦ f (x, θ)) := by rfl

@[simp, grind =]
theorem correspondenceMax_apply {Θ X : Type*} (Z : Correspondence Θ X) (f : X × Θ → ℝ) (θ : Θ) :
    correspondenceMax Z f θ = sSup ((fun x ↦ f (x, θ)) '' Z θ) := by rfl

/-- The maximizer correspondence
$\mathcal{Z}^\star(\theta) = \arg\max_{x \in \mathcal{Z}(\theta)} f(x, \theta)$. -/
def correspondenceArgmax {Θ X : Type*} (Z : Correspondence Θ X) (f : X × Θ → ℝ)
    (θ : Θ) : Set X := MeasureTheory.argmaxCorrespondence Z (fun θ x ↦ f (x, θ)) θ

theorem correspondenceArgmax_def {Θ X : Type*} (Z : Correspondence Θ X) (f : X × Θ → ℝ) :
    correspondenceArgmax Z f = MeasureTheory.argmaxCorrespondence Z (fun θ x ↦ f (x, θ)) := by rfl

@[simp, grind =]
theorem mem_correspondenceArgmax_iff {Θ X : Type*} {Z : Correspondence Θ X} {f : X × Θ → ℝ}
    {θ : Θ} {x : X} :
    x ∈ correspondenceArgmax Z f θ ↔ x ∈ Z θ ∧ IsMaxOn (fun x' ↦ f (x', θ)) (Z θ) x := by rfl

/-- **Berge's maximum theorem**: if $f : X \times \Theta \to \mathbb{R}$ is continuous and
$\mathcal{Z} : \Theta \rightrightarrows X$ is a nonempty, compact-valued, continuous
correspondence, then $f^\star : \Theta \to \mathbb{R}$ is continuous and
$\mathcal{Z}^\star : \Theta \rightrightarrows X$ is compact-valued, upper hemicontinuous, and
nonempty-valued. -/
theorem berges_maximum_theorem {Θ X : Type*} [TopologicalSpace Θ] [TopologicalSpace X]
    {Z : Correspondence Θ X} {f : X × Θ → ℝ} (hf : Continuous f)
    (hcomp : IsCompactValued Z) (hne : ∀ θ, (Z θ).Nonempty)
    (hcont : IsContinuousCorrespondence Z) :
    Continuous (correspondenceMax Z f) ∧
      IsCompactValued (correspondenceArgmax Z f) ∧
      UpperHemicontinuous (correspondenceArgmax Z f) ∧
      ∀ θ, (correspondenceArgmax Z f θ).Nonempty := by
  have hZ : MeasureTheory.IsContinuousCorrespondence Z := ⟨hne, hcomp, hcont.1, hcont.2⟩
  have hF : Continuous (Function.uncurry fun θ x ↦ f (x, θ)) := hf.comp continuous_swap
  exact ⟨MeasureTheory.continuous_correspondenceSup hZ hF,
    MeasureTheory.isCompact_argmaxCorrespondence hZ hF.continuousOn,
    MeasureTheory.upperHemicontinuous_argmaxCorrespondence hZ hF,
    MeasureTheory.argmaxCorrespondence_nonempty hZ hF.continuousOn⟩

/-! ### 3. Sequential Game Strategies, Overround, and Loss Definitions -/

/-- The set $\mathrm{Roots}(P) = \{x \in \mathbb{R} \mid P(x) = 0\}$ of real roots of
$P \in \mathbb{R}[X]$. -/
def realRoots (P : ℝ[X]) : Set ℝ := {x : ℝ | P.eval x = 0}

theorem realRoots_def (P : ℝ[X]) : realRoots P = {x : ℝ | P.eval x = 0} := by rfl

@[simp, grind =]
theorem mem_realRoots_iff {P : ℝ[X]} {x : ℝ} : x ∈ realRoots P ↔ P.eval x = 0 := by rfl

/-- Predicate stating that $r \in \mathbb{R}$ is the largest real root of $P \in \mathbb{R}[X]$. -/
def IsLargestRealRoot (P : ℝ[X]) (r : ℝ) : Prop := IsGreatest (realRoots P) r

theorem isLargestRealRoot_def (P : ℝ[X]) (r : ℝ) :
    IsLargestRealRoot P r = IsGreatest (realRoots P) r := by rfl

@[simp, grind =]
theorem isLargestRealRoot_iff {P : ℝ[X]} {r : ℝ} :
    IsLargestRealRoot P r ↔ P.eval r = 0 ∧ ∀ x : ℝ, P.eval x = 0 → x ≤ r := by rfl

/-- The largest real root $\arg\max \mathrm{Roots}(P) = \sup \mathrm{Roots}(P)$ of
$P \in \mathbb{R}[X]$. -/
noncomputable def largestRealRoot (P : ℝ[X]) : ℝ := sSup (realRoots P)

theorem largestRealRoot_def (P : ℝ[X]) : largestRealRoot P = sSup (realRoots P) := by rfl

theorem IsLargestRealRoot.largestRealRoot_eq {P : ℝ[X]} {r : ℝ} (h : IsLargestRealRoot P r) :
    largestRealRoot P = r := by exact h.csSup_eq

theorem IsLargestRealRoot.unique {P : ℝ[X]} {r₁ r₂ : ℝ}
    (h₁ : IsLargestRealRoot P r₁) (h₂ : IsLargestRealRoot P r₂) : r₁ = r₂ := by
  exact IsGreatest.unique h₁ h₂

/-- Published betting odds $\gamma_t(k) = \frac{1}{\Gamma r_t(k)}$ for overround parameter
$\Gamma > 0$ and probability vector $r_t \in \mathrm{Int}(\Delta^{K-1})$. -/
noncomputable def publishedOdds {K : ℕ} (Γ : ℝ) (r : Fin K → ℝ) (k : Fin K) : ℝ :=
  1 / (Γ * r k)

@[simp, grind =]
theorem publishedOdds_apply {K : ℕ} (Γ : ℝ) (r : Fin K → ℝ) (k : Fin K) :
    publishedOdds Γ r k = 1 / (Γ * r k) := by rfl

/-- The overround (bookmaker margin / vigorish) $\Gamma = \sum_{k=1}^K \frac{1}{\gamma(k)}$ of a
published odds vector $\gamma \in \mathbb{R}^K$. -/
noncomputable def overround {K : ℕ} (γ : Fin K → ℝ) : ℝ := ∑ k : Fin K, 1 / γ k

theorem overround_def {K : ℕ} (γ : Fin K → ℝ) : overround γ = ∑ k : Fin K, 1 / γ k := by rfl

/-- For any probability vector $r \in \mathrm{Int}(\Delta^{K-1})$, the overround of
`publishedOdds Γ r` equals $\Gamma$. -/
@[simp]
theorem overround_publishedOdds {K : ℕ} {Γ : ℝ} {r : Fin K → ℝ} (hr : r ∈ openSimplex K) :
    overround (publishedOdds Γ r) = Γ := by
  simp_rw [overround_def, publishedOdds_apply, one_div_one_div]
  rw [← mul_sum, hr.2, mul_one]

/-- A sequential $H$-round bookmaker strategy $\Psi^H$ for an event with $K$ outcomes: in the first
round, the bookmaker selects strictly positive probability odds
$r_1 \in \mathrm{Int}(\Delta^{K-1})$, and after observing the gambler's bet $q_1 \in \mathbb{R}^K$,
continues with an $(H-1)$-round strategy `next q₁`. -/
inductive BookmakerStrategy (K : ℕ) : ℕ → Type
  | nil : BookmakerStrategy K 0
  | cons {H : ℕ} (r : Fin K → ℝ) (hr : r ∈ openSimplex K)
      (next : (Fin K → ℝ) → BookmakerStrategy K H) : BookmakerStrategy K (H + 1)

/-- The sequence of odds vectors $(r_1, \ldots, r_H) \in (\mathrm{Int}(\Delta^{K-1}))^H$ produced by
a bookmaker strategy $\Psi^H$ in response to a sequence of gambler bets
$q = (q_1, \ldots, q_H)$. -/
def oddsSeq {K : ℕ} : {H : ℕ} → BookmakerStrategy K H → (Fin H → Fin K → ℝ) → Fin H → Fin K → ℝ
  | 0, .nil, _ => Fin.elim0
  | _ + 1, .cons r _ next, q => Fin.cons r (oddsSeq (next (q 0)) (Fin.tail q))

@[simp, grind =]
theorem oddsSeq_cons_zero {K H : ℕ} (r : Fin K → ℝ) (hr : r ∈ openSimplex K)
    (next : (Fin K → ℝ) → BookmakerStrategy K H) (q : Fin (H + 1) → Fin K → ℝ) :
    oddsSeq (.cons r hr next) q 0 = r := by rfl

@[simp, grind =]
theorem oddsSeq_cons_succ {K H : ℕ} (r : Fin K → ℝ) (hr : r ∈ openSimplex K)
    (next : (Fin K → ℝ) → BookmakerStrategy K H) (q : Fin (H + 1) → Fin K → ℝ) (h : Fin H) :
    oddsSeq (.cons r hr next) q h.succ = oddsSeq (next (q 0)) (Fin.tail q) h := by rfl

theorem oddsSeq_mem_openSimplex {K H : ℕ} (Ψ : BookmakerStrategy K H)
    (q : Fin H → Fin K → ℝ) (h : Fin H) :
    oddsSeq Ψ q h ∈ openSimplex K := by
  induction Ψ with
  | nil => exact h.elim0
  | cons r hr next ih => exact Fin.cases hr (fun i ↦ ih (q 0) (Fin.tail q) i) h

theorem oddsSeq_pos {K H : ℕ} (Ψ : BookmakerStrategy K H) (q : Fin H → Fin K → ℝ)
    (h : Fin H) (k : Fin K) :
    0 < oddsSeq Ψ q h k := (oddsSeq_mem_openSimplex Ψ q h).1 k

/-- General history-dependent bookmaker strategy $\Psi_t(r^{t-1}, q^{t-1}) \in
\mathrm{Int}(\Delta^{K-1})$ depending on both past odds and past bets. -/
structure HistoryBookmakerStrategy (K T : ℕ) where
  /-- Round-$t$ mapping from $(r^{t-1}, q^{t-1})$ to $r_t$. -/
  act : (t : Fin T) → (Fin t.1 → Fin K → ℝ) → (Fin t.1 → Fin K → ℝ) → (Fin K → ℝ)
  /-- Each output $r_t$ belongs to $\mathrm{Int}(\Delta^{K-1})$. -/
  act_mem : ∀ t rHist qHist, act t rHist qHist ∈ openSimplex K

/-- Canonical conversion of a `HistoryBookmakerStrategy` (which deterministically computes its own
past odds $r^{t-1}$ from $q^{t-1}$) into an equivalent `BookmakerStrategy`. -/
def HistoryBookmakerStrategy.toBookmakerStrategy {K : ℕ} :
    {T : ℕ} → HistoryBookmakerStrategy K T → BookmakerStrategy K T
  | 0, _ => .nil
  | _ + 1, Φ =>
      let r₀ := Φ.act 0 Fin.elim0 Fin.elim0
      let hr₀ := Φ.act_mem 0 Fin.elim0 Fin.elim0
      .cons r₀ hr₀ fun q₀ ↦
        HistoryBookmakerStrategy.toBookmakerStrategy
          { act := fun t rHist qHist ↦
              Φ.act t.succ (Fin.cons r₀ rHist) (Fin.cons q₀ qHist)
            act_mem := fun t rHist qHist ↦
              Φ.act_mem t.succ (Fin.cons r₀ rHist) (Fin.cons q₀ qHist) }

/-- Sequential gambler strategy $\Lambda_t(r^t, q^{t-1}) \in \Delta^{K-1}$ observing current and
past odds $r^t$ together with past bets $q^{t-1}$. -/
structure GamblerStrategy (K T : ℕ) where
  /-- Round-$t$ bet mapping from $(r^t, q^{t-1})$ to $q_t \in \Delta^{K-1}$. -/
  bet : (t : Fin T) → (Fin (t.1 + 1) → Fin K → ℝ) → (Fin t.1 → Fin K → ℝ) → (Fin K → ℝ)
  /-- Each bet $q_t$ belongs to the probability simplex $\Delta^{K-1}$. -/
  bet_mem : ∀ t rHist qHist, bet t rHist qHist ∈ simplex K

/-- The bet sequence $(q_1, \ldots, q_T) \in (\Delta^{K-1})^T$ generated when a `BookmakerStrategy`
plays against a `GamblerStrategy`. -/
def playGamblerStrategy {K : ℕ} :
    {T : ℕ} → BookmakerStrategy K T → GamblerStrategy K T → Fin T → Fin K → ℝ
  | 0, .nil, _ => Fin.elim0
  | _ + 1, .cons r _ next, Λ =>
      let q₀ := Λ.bet 0 (fun _ ↦ r) Fin.elim0
      Fin.cons q₀ (playGamblerStrategy (next q₀)
        { bet := fun t rHist qHist ↦ Λ.bet t.succ (Fin.cons r rHist) (Fin.cons q₀ qHist)
          bet_mem := fun t rHist qHist ↦ Λ.bet_mem t.succ (Fin.cons r rHist) (Fin.cons q₀ qHist) })

theorem playGamblerStrategy_mem_simplex {K T : ℕ} (Ψ : BookmakerStrategy K T)
    (Λ : GamblerStrategy K T) (t : Fin T) :
    playGamblerStrategy Ψ Λ t ∈ simplex K := by
  induction Ψ with
  | nil => exact t.elim0
  | cons r _ next ih =>
    refine Fin.cases (Λ.bet_mem 0 (fun _ ↦ r) Fin.elim0) (fun i ↦ ?_) t
    exact ih _ _ i

/-- Every fixed bet sequence $q \in (\Delta^{K-1})^T$ is realized by the open-loop `GamblerStrategy`
ignoring $(r^t, q^{t-1})$ and playing $q_t$ at round $t$. -/
def GamblerStrategy.ofSeq {K T : ℕ} (q : Fin T → Fin K → ℝ) (hq : ∀ t, q t ∈ simplex K) :
    GamblerStrategy K T where
  bet := fun t _ _ ↦ q t
  bet_mem := fun t _ _ ↦ hq t

@[simp]
theorem playGamblerStrategy_ofSeq {K T : ℕ} (Ψ : BookmakerStrategy K T)
    (q : Fin T → Fin K → ℝ) (hq : ∀ t, q t ∈ simplex K) :
    playGamblerStrategy Ψ (GamblerStrategy.ofSeq q hq) = q := by
  induction Ψ with
  | nil => ext t; exact t.elim0
  | cons r _ next ih =>
    ext t k
    refine Fin.cases rfl (fun i ↦ ?_) t
    exact congrFun (congrFun (ih (q 0) (Fin.tail q) (fun j ↦ hq j.succ)) i) k

/-- The total payout $s(k) + \sum_{h=1}^H \frac{q_h(k)}{r_h(k)}$ committed to outcome $k \in [K]$
from initial state $s \in \mathbb{R}^K$ under bookmaker strategy $\Psi^H$ and gambler bet sequence
$q^H$. -/
noncomputable def totalPayout {K H : ℕ} (s : Fin K → ℝ) (Ψ : BookmakerStrategy K H)
    (q : Fin H → Fin K → ℝ) (k : Fin K) : ℝ := s k + ∑ h : Fin H, q h k / oddsSeq Ψ q h k

theorem totalPayout_def {K H : ℕ} (s : Fin K → ℝ) (Ψ : BookmakerStrategy K H)
    (q : Fin H → Fin K → ℝ) (k : Fin K) :
    totalPayout s Ψ q k = s k + ∑ h : Fin H, q h k / oddsSeq Ψ q h k := by rfl

@[simp]
theorem totalPayout_nil {K : ℕ} (s : Fin K → ℝ) (q : Fin 0 → Fin K → ℝ) (k : Fin K) :
    totalPayout s .nil q k = s k := by simp [totalPayout]

theorem totalPayout_cons {K H : ℕ} (s : Fin K → ℝ) (r : Fin K → ℝ) (hr : r ∈ openSimplex K)
    (next : (Fin K → ℝ) → BookmakerStrategy K H) (q : Fin (H + 1) → Fin K → ℝ) (k : Fin K) :
    totalPayout s (.cons r hr next) q k =
      totalPayout (s + vecDiv (q 0) r) (next (q 0)) (Fin.tail q) k := by
  simp only [totalPayout, Fin.sum_univ_succ, oddsSeq_cons_zero, oddsSeq_cons_succ, Pi.add_apply,
    vecDiv_apply, add_assoc]
  rfl

/-- The worst-case payout $\max_{k \in [K]} \left(s(k) + \sum_{h=1}^H \frac{q_h(k)}{r_h(k)}\right)$
across all outcomes $k \in [K]$ for a given strategy $\Psi^H$ and bet sequence $q^H$. -/
noncomputable def worstCaseOutcomePayout {K H : ℕ} (s : Fin K → ℝ) (Ψ : BookmakerStrategy K H)
    (q : Fin H → Fin K → ℝ) : ℝ := sSup (Set.range (totalPayout s Ψ q))

theorem worstCaseOutcomePayout_def {K H : ℕ} (s : Fin K → ℝ) (Ψ : BookmakerStrategy K H)
    (q : Fin H → Fin K → ℝ) :
    worstCaseOutcomePayout s Ψ q = sSup (Set.range (totalPayout s Ψ q)) := by rfl

theorem worstCaseOutcomePayout_cons {K H : ℕ} (s : Fin K → ℝ) (r : Fin K → ℝ)
    (hr : r ∈ openSimplex K) (next : (Fin K → ℝ) → BookmakerStrategy K H)
    (q : Fin (H + 1) → Fin K → ℝ) :
    worstCaseOutcomePayout s (.cons r hr next) q =
      worstCaseOutcomePayout (s + vecDiv (q 0) r) (next (q 0)) (Fin.tail q) := by
  simp only [worstCaseOutcomePayout]; congr 1; ext y; simp [totalPayout_cons]

/-- The worst-case adversarial loss
$\sup_{q^H \in (\Delta^{K-1})^H} \max_{k \in [K]}
\left(s(k) + \sum_{h=1}^H \frac{q_h(k)}{r_h(k)}\right)$ of a bookmaker strategy $\Psi^H$ starting
from state $s \in \mathbb{R}^K$. -/
noncomputable def strategyLoss {K H : ℕ} (s : Fin K → ℝ) (Ψ : BookmakerStrategy K H) : ℝ :=
  sSup (worstCaseOutcomePayout s Ψ '' {q : Fin H → Fin K → ℝ | ∀ h, q h ∈ simplex K})

theorem strategyLoss_def {K H : ℕ} (s : Fin K → ℝ) (Ψ : BookmakerStrategy K H) :
    strategyLoss s Ψ =
      sSup (worstCaseOutcomePayout s Ψ '' {q : Fin H → Fin K → ℝ | ∀ h, q h ∈ simplex K}) := by
  rfl

/-- Maximizing `worstCaseOutcomePayout` over closed-loop `GamblerStrategy` adversaries coincides
with maximizing over all bet sequences $q^H \in (\Delta^{K-1})^H$. -/
theorem sSup_gamblerStrategy_eq_strategyLoss {K H : ℕ} (s : Fin K → ℝ)
    (Ψ : BookmakerStrategy K H) :
    sSup (Set.range fun Λ : GamblerStrategy K H ↦
      worstCaseOutcomePayout s Ψ (playGamblerStrategy Ψ Λ)) = strategyLoss s Ψ := by
  rw [strategyLoss_def]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Λ, rfl⟩
    exact ⟨playGamblerStrategy Ψ Λ, playGamblerStrategy_mem_simplex Ψ Λ, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨GamblerStrategy.ofSeq q hq, by simp⟩

/-- Extended-real worst-case adversarial loss
$\sup_{q^H \in (\Delta^{K-1})^H} \max_{k \in [K]}
\left(s(k) + \sum_{h=1}^H \frac{q_h(k)}{r_h(k)}\right) \in [-\infty, +\infty]$ of a bookmaker
strategy $\Psi^H$, taking value `⊤` whenever payouts are unbounded above. -/
noncomputable def erealStrategyLoss {K H : ℕ} (s : Fin K → ℝ)
    (Ψ : BookmakerStrategy K H) : EReal :=
  ⨆ (q : Fin H → Fin K → ℝ) (_ : ∀ h, q h ∈ simplex K), (worstCaseOutcomePayout s Ψ q : EReal)

theorem erealStrategyLoss_def {K H : ℕ} (s : Fin K → ℝ) (Ψ : BookmakerStrategy K H) :
    erealStrategyLoss s Ψ =
      ⨆ (q : Fin H → Fin K → ℝ) (_ : ∀ h, q h ∈ simplex K),
        (worstCaseOutcomePayout s Ψ q : EReal) := by rfl

/-- Maximizing `worstCaseOutcomePayout` in `EReal` over closed-loop `GamblerStrategy` adversaries
coincides with `erealStrategyLoss`. -/
theorem iSup_gamblerStrategy_eq_erealStrategyLoss {K H : ℕ} (s : Fin K → ℝ)
    (Ψ : BookmakerStrategy K H) :
    (⨆ Λ : GamblerStrategy K H,
      (worstCaseOutcomePayout s Ψ (playGamblerStrategy Ψ Λ) : EReal)) =
      erealStrategyLoss s Ψ := by
  rw [erealStrategyLoss_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun Λ ↦ le_iSup₂_of_le (playGamblerStrategy Ψ Λ)
      (playGamblerStrategy_mem_simplex Ψ Λ) le_rfl
  · refine iSup₂_le fun q hq ↦ ?_
    refine le_iSup_of_le (GamblerStrategy.ofSeq q hq) ?_
    simp

/-- Extended-real optimal opportunistic bookmaking loss
$\inf_{\Psi^H} \sup_{q^H \in (\Delta^{K-1})^H} \max_{k \in [K]}
\left(s(k) + \sum_{h=1}^H \frac{q_h(k)}{r_h(k)}\right) \in [-\infty, +\infty]$. -/
noncomputable def erealOpportunisticOptimalLoss (H K : ℕ) (s : Fin K → ℝ) : EReal :=
  ⨅ Ψ : BookmakerStrategy K H, erealStrategyLoss s Ψ

theorem erealOpportunisticOptimalLoss_def (H K : ℕ) (s : Fin K → ℝ) :
    erealOpportunisticOptimalLoss H K s =
      ⨅ Ψ : BookmakerStrategy K H, erealStrategyLoss s Ψ := by rfl

/-- The optimal opportunistic bookmaking loss (OOBL)
$L^\star_{H,K}(s) = \inf_{\Psi^H} \sup_{q^H \in (\Delta^{K-1})^H} \max_{k \in [K]}
\left(s(k) + \sum_{h=1}^H \frac{q_h(k)}{r_h(k)}\right)$, obtained as the real value of the
extended-real minimax game `erealOpportunisticOptimalLoss H K s`. -/
noncomputable def opportunisticOptimalLoss (H K : ℕ) (s : Fin K → ℝ) : ℝ :=
  (erealOpportunisticOptimalLoss H K s).toReal

theorem opportunisticOptimalLoss_def (H K : ℕ) (s : Fin K → ℝ) :
    opportunisticOptimalLoss H K s =
      (⨅ Ψ : BookmakerStrategy K H, erealStrategyLoss s Ψ).toReal := by rfl

/-- The optimal bookmaking loss $L^\star_{T,K} = L^\star_{T,K}(\mathbf{0}_K)$ over $T$ rounds
with $K$ outcomes starting from the zero committed-payout state. -/
noncomputable def optimalBookmakingLoss (T K : ℕ) : ℝ := opportunisticOptimalLoss T K 0

theorem optimalBookmakingLoss_def (T K : ℕ) :
    optimalBookmakingLoss T K = opportunisticOptimalLoss T K 0 := by rfl

end Papers.arxiv_2506_16253
