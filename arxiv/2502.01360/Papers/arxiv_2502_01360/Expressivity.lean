module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosio Beshkov, "A Quotient Homology Theory
   of Representation in Neural Networks", arXiv:2502.01360 (v4),
   https://arxiv.org/abs/2502.01360. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Papers.arxiv_2502_01360.Defs
public import Papers.arxiv_2502_01360.QuotientTopology

import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# XOR Expressivity Constructions (Section C.1, Proposition C.2)

Formalization of Proposition C.2 (`\label{xor example}`) in Section C.1 of `arXiv:2502.01360v4`
(`main.tex:633-687`), built on `Defs.lean` and
`QuotientTopology.lean` under standard Lean axioms:

- **Proposition C.2 (`\label{xor example}`, `main.tex:633-687`)**:
  - `xorPoints`, `IsXorLinearlySeparable`: the 4-point XOR dataset and linear separability of
    `{![1, 0], ![0, 1]}` from `{![0, 0], ![1, 1]}`.
  - `xorRankWidth`, `xorRankParams`, `xor_pure_rank_solution`, `xor_pure_rank_homologyIso`,
    `xor_pure_rank_homology`: the `[2, 2, 1]` pure-rank solution solving XOR with empty overlap
    decomposition, nonempty rank decomposition, and `H₀(Φ¹(xorPoints); k) ≅ H₀(xorPoints / ~; k)`
    of rank `3`.
  - `xorPaperOverlapWidth`, `xorPaperOverlapParams`, `xor_paper_overlap_solution`,
    `xor_paper_overlap_low_rank`: the paper's `[2, 4, 2, 1]` overlap construction solving XOR
    with nontrivial overlap decomposition `{{![0, 0], ![1, 1]}}`, together with the verification
    that all 4 points actually still lie in rank-`< 2` regions.
  - `xorPureOverlapWidth`, `xorPureOverlapParams`, `xor_pure_overlap_solution`: a `[2, 3, 2, 1]`
    genuine trivial-rank / nontrivial-overlap solution (`rankDecomposition = ∅`,
    `overlapDecomposition ≠ ∅`).
  - `xor_not_both_trivial`, `xor_realize_not_both_trivial`: `rankDecomposition` and
    `overlapDecomposition` cannot both be empty whenever `(0, 0)` and `(1, 1)` are identified.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_01360

open AlgebraicTopology CategoryTheory Matrix Set
open TauCeti.Neuromanifold
open scoped BigOperators DirectSum

/-! ### 1. XOR Dataset, Linear Separability, and Pure-Rank / Overlap Solutions -/

section XorExpressivity

/-- The four Boolean points `{(0, 0), (1, 1), (1, 0), (0, 1)} ⊂ ℝ²` forming the XOR dataset
(`main.tex:635`). -/
def xorPoints : Set (Fin 2 → ℝ) :=
  {![0, 0], ![1, 1], ![1, 0], ![0, 1]}

theorem xorPoints_def : xorPoints = {![0, 0], ![1, 1], ![1, 0], ![0, 1]} := by rfl

@[simp] theorem mem_xorPoints_iff {x : Fin 2 → ℝ} :
    x ∈ xorPoints ↔ x = ![0, 0] ∨ x = ![1, 1] ∨ x = ![1, 0] ∨ x = ![0, 1] := by
  simp only [xorPoints, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Linear separability of the two XOR classes `{![1, 0], ![0, 1]}` and `{![0, 0], ![1, 1]}`
under a feature map `φ : ℝ² → ℝ^d` (`main.tex:635`). -/
def IsXorLinearlySeparable {d : ℕ} (φ : (Fin 2 → ℝ) → (Fin d → ℝ)) : Prop :=
  ∃ (w : Fin d → ℝ) (c : ℝ),
    (∀ x ∈ ({![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)), c < w ⬝ᵥ φ x) ∧
    (∀ x ∈ ({![0, 0], ![1, 1]} : Set (Fin 2 → ℝ)), w ⬝ᵥ φ x < c)

theorem isXorLinearlySeparable_def {d : ℕ} (φ : (Fin 2 → ℝ) → (Fin d → ℝ)) :
    IsXorLinearlySeparable φ =
      ∃ (w : Fin d → ℝ) (c : ℝ),
        (∀ x ∈ ({![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)), c < w ⬝ᵥ φ x) ∧
        (∀ x ∈ ({![0, 0], ![1, 1]} : Set (Fin 2 → ℝ)), w ⬝ᵥ φ x < c) := by
  rfl

private theorem fin2_vec_ne_00_11 : (![0, 0] : Fin 2 → ℝ) ≠ ![1, 1] := by
  intro h
  have h0 := congrFun h 0
  norm_num at h0

private theorem fin2_vec_ne_00_0half : (![0, 0] : Fin 2 → ℝ) ≠ ![0, 1 / 2] := by
  intro h
  have h1 := congrFun h 1
  norm_num at h1

private theorem fin2_vec_ne_00_half0 : (![0, 0] : Fin 2 → ℝ) ≠ ![1 / 2, 0] := by
  intro h
  have h0 := congrFun h 0
  norm_num at h0

private theorem fin2_vec_ne_0half_half0 : (![0, 1 / 2] : Fin 2 → ℝ) ≠ ![1 / 2, 0] := by
  intro h
  have h0 := congrFun h 0
  norm_num at h0

private theorem affine_matrix_entry {L : ℕ} (width : Fin (L + 1) → ℕ)
    (θ : (reluSpec width).Parameters) (l : ℕ) (hl : l ≤ L)
    (J : (j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool)
    (i : Fin (width ⟨l, by omega⟩)) (c : Fin (width 0)) :
    (networkAffineMap width θ l hl J).contLinear.toLinearMap.toMatrix' i c =
      networkAffineMap width θ l hl J (Pi.single c 1) i -
        networkAffineMap width θ l hl J 0 i := by
  rw [LinearMap.toMatrix'_apply]
  have hd := congrFun (congrFun (networkAffineMap width θ l hl J).decomp (Pi.single c 1)) i
  change networkAffineMap width θ l hl J (Pi.single c 1) i =
    (networkAffineMap width θ l hl J).contLinear (Pi.single c 1) i +
      networkAffineMap width θ l hl J 0 i at hd
  change (networkAffineMap width θ l hl J).contLinear (Pi.single c 1) i = _
  linarith

/-! #### 1a. Pure-rank `[2, 2, 1]` XOR construction (`main.tex:641-656`) -/

/-- Layer widths `[2, 2, 1]` for the pure-rank XOR solution (`main.tex:641-656`), written in
`· + 1` form for canonical `Fin` instances. -/
abbrev xorRankWidth : Fin 3 → ℕ :=
  fun i ↦ (if i.val = 2 then 0 else 1) + 1

/-- Parameters implementing the `[2, 2, 1]` pure-rank XOR solution (`main.tex:641-648`):
`W₁ = !![-1, 1; 1, -1]`, `b₁ = ![-(1/2), -(1/2)]`, `W₂ = !![1, 1]`, `b₂ = ![0]`. -/
def xorRankParams : (reluSpec xorRankWidth).Parameters
  | ⟨0, _⟩ => (Matrix.of ![![(-1 : ℝ), 1], ![1, -1]], ![-(1 / 2), -(1 / 2)])
  | ⟨1, _⟩ => (Matrix.of ![![(1 : ℝ), 1]], ![0])

private theorem xorRank_evalPrefix_one (x : Fin 2 → ℝ) :
    (reluSpec xorRankWidth).evalPrefix xorRankParams x 1 =
      ![max 0 (-x 0 + x 1 - 1 / 2), max 0 (x 0 - x 1 - 1 / 2)] := by
  have hact0 : (reluSpec xorRankWidth).layerActivation 0 = fun t ↦ max 0 t :=
    reluSpec_layerActivation_of_lt xorRankWidth 0 (by decide)
  change (reluSpec xorRankWidth).evalPrefix xorRankParams x (0 : Fin 2).succ = _
  rw [MLPSpec.evalPrefix_succ, hact0]
  simp only [Fin.castSucc_zero, MLPSpec.evalPrefix_zero]
  ext r
  fin_cases r <;>
    simp [xorRankParams, xorRankWidth, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring_nf

private theorem xorRank_realize_zero (x : Fin 2 → ℝ) :
    (reluSpec xorRankWidth).realize xorRankParams x 0 =
      max 0 (-x 0 + x 1 - 1 / 2) + max 0 (x 0 - x 1 - 1 / 2) := by
  rw [MLPSpec.realize_succ]
  have h1 : (reluSpec xorRankWidth).evalPrefix xorRankParams x 1 =
      ![max 0 (-x 0 + x 1 - 1 / 2), max 0 (x 0 - x 1 - 1 / 2)] :=
    xorRank_evalPrefix_one x
  change ((xorRankParams 1).1 *ᵥ
    (reluSpec xorRankWidth).evalPrefix xorRankParams x 1 + (xorRankParams 1).2) 0 = _
  rw [h1]
  simp [xorRankParams, xorRankWidth]

/-- Proposition (`\label{xor example}`, part 1, `main.tex:641-656`): the `[2, 2, 1]` network
`xorRankParams` solves XOR, makes `Φ¹(xorPoints)` linearly separable, has empty overlap
decomposition, and has nonempty rank decomposition `R_Φ` containing `[(0, 0)]`. -/
theorem xor_pure_rank_solution :
    let Φ₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun x ↦ (reluSpec xorRankWidth).evalPrefix xorRankParams x 1
    let f : xorPoints → Fin 2 → ℝ := fun x ↦ Φ₁ x.1
    let G : ((j : Fin 1) → Fin (xorRankWidth ⟨j.val + 1, by omega⟩) → Bool) → Set xorPoints :=
      fun J ↦ {x : xorPoints |
        x.1 ∈ globalCodewordSet (reluSpec xorRankWidth) xorRankParams 1 (by decide) xorPoints J}
    (reluSpec xorRankWidth).realize xorRankParams ![1, 0] 0 = 1 / 2 ∧
    (reluSpec xorRankWidth).realize xorRankParams ![0, 1] 0 = 1 / 2 ∧
    (reluSpec xorRankWidth).realize xorRankParams ![0, 0] 0 = 0 ∧
    (reluSpec xorRankWidth).realize xorRankParams ![1, 1] 0 = 0 ∧
    Φ₁ ![0, 0] = ![0, 0] ∧
    Φ₁ ![1, 1] = ![0, 0] ∧
    Φ₁ ![1, 0] = ![0, 1 / 2] ∧
    Φ₁ ![0, 1] = ![1 / 2, 0] ∧
    IsXorLinearlySeparable Φ₁ ∧
    overlapDecomposition f G = ∅ ∧
    fiberClass f ⟨![0, 0], by simp [xorPoints]⟩ ∈
      rankDecomposition xorRankWidth xorRankParams 1 (by decide) xorPoints 2 ∧
    (rankDecomposition xorRankWidth xorRankParams 1 (by decide) xorPoints 2).Nonempty := by
  intro Φ₁ f G
  have hΦ00 : Φ₁ ![0, 0] = ![0, 0] := by
    dsimp only [Φ₁]; rw [xorRank_evalPrefix_one]; ext i; fin_cases i <;> norm_num
  have hΦ11 : Φ₁ ![1, 1] = ![0, 0] := by
    dsimp only [Φ₁]; rw [xorRank_evalPrefix_one]; ext i; fin_cases i <;> norm_num
  have hΦ10 : Φ₁ ![1, 0] = ![0, 1 / 2] := by
    dsimp only [Φ₁]; rw [xorRank_evalPrefix_one]; ext i; fin_cases i <;> norm_num
  have hΦ01 : Φ₁ ![0, 1] = ![1 / 2, 0] := by
    dsimp only [Φ₁]; rw [xorRank_evalPrefix_one]; ext i; fin_cases i <;> norm_num
  have hlin : IsXorLinearlySeparable Φ₁ := by
    refine ⟨![1, 1], 1 / 4, ?_, ?_⟩
    · intro x hx
      rcases hx with rfl | rfl
      · rw [hΦ10]; norm_num [dotProduct, Fin.sum_univ_two]
      · rw [hΦ01]; norm_num [dotProduct, Fin.sum_univ_two]
    · intro x hx
      rcases hx with rfl | rfl
      · rw [hΦ00]; norm_num [dotProduct, Fin.sum_univ_two]
      · rw [hΦ11]; norm_num [dotProduct, Fin.sum_univ_two]
  have hov : overlapDecomposition f G = ∅ :=
    singleLayer_overlapDecomposition_eq_empty xorRankWidth (by decide) xorRankParams xorPoints
  have hmemR : fiberClass f ⟨![0, 0], by simp [xorPoints]⟩ ∈
      rankDecomposition xorRankWidth xorRankParams 1 (by decide) xorPoints 2 := by
    rw [mem_rankDecomposition_iff]
    let J₀ : (j : Fin 1) → Fin (xorRankWidth ⟨j.val + 1, by omega⟩) → Bool :=
      globalCodeword (reluSpec xorRankWidth) xorRankParams 1 (by decide) ![0, 0]
    refine ⟨⟨![0, 0], by simp [xorPoints]⟩, J₀, rfl,
      (mem_globalCodewordSet_iff _ _ _ _ _ _).mpr ⟨by simp [xorPoints], rfl⟩, ?_⟩
    have hJ₀ : J₀ 0 = ![false, false] := by
      ext r
      dsimp only [J₀]
      rw [globalCodeword_apply, localCodeword_apply]
      change codewordSign (Φ₁ ![0, 0] r) = _
      rw [hΦ00]
      fin_cases r <;> simp
    let A := networkAffineMap xorRankWidth xorRankParams 1 (by decide) J₀
    have hA_zero_mat : A.contLinear.toLinearMap.toMatrix' = 0 := by
      ext i c
      rw [affine_matrix_entry]
      have h1 : A (Pi.single c 1) = 0 := by
        dsimp only [A]
        rw [networkAffineMap_of_lt _ _ _ (by decide), prefixAffineMap_succ_apply]
        ext r
        have hfalse : J₀ (Fin.last 0) r = false := by
          change J₀ 0 r = false
          rw [hJ₀]
          fin_cases r <;> rfl
        rw [diagBool_mulVec_apply, hfalse]
        simp
      have h0 : A 0 = 0 := by
        dsimp only [A]
        rw [networkAffineMap_of_lt _ _ _ (by decide), prefixAffineMap_succ_apply]
        ext r
        have hfalse : J₀ (Fin.last 0) r = false := by
          change J₀ 0 r = false
          rw [hJ₀]
          fin_cases r <;> rfl
        rw [diagBool_mulVec_apply, hfalse]
        simp
      rw [h1, h0]
      simp
    rw [show (networkAffineMap xorRankWidth xorRankParams 1
        (by decide) J₀).contLinear.toLinearMap.toMatrix' = 0
      from hA_zero_mat, Matrix.rank_zero]
    decide
  refine ⟨?_, ?_, ?_, ?_, hΦ00, hΦ11, hΦ10, hΦ01, hlin, hov, hmemR, ⟨_, hmemR⟩⟩ <;>
    · rw [xorRank_realize_zero]; norm_num

/-- Explicit `H₀` isomorphism `H₀(Φ¹(xorPoints); k) ≅ H₀(xorPoints / ~_{Φ¹}; k)` for any
commutative ring `k` (`main.tex:656`). -/
def xor_pure_rank_homologyIso (k : Type) [CommRing k] :
    let Φ₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun x ↦ (reluSpec xorRankWidth).evalPrefix xorRankParams x 1
    let f : xorPoints → Fin 2 → ℝ := fun x ↦ Φ₁ x.1
    ((singularHomologyFunctor.{0} (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)).obj
        (TopCat.of (Set.range f)) ≅
      ((singularHomologyFunctor.{0} (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)).obj
        (TopCat.of (Quotient (fiberSetoid f))) := by
  intro Φ₁ f
  have hfin : xorPoints.Finite := by
    rw [xorPoints_def]
    exact (((Set.finite_singleton _).insert _).insert _).insert _
  have : CompactSpace xorPoints := isCompact_iff_compactSpace.mp hfin.isCompact
  have hcont : Continuous f :=
    (continuous_evalPrefix xorRankWidth xorRankParams 1).comp continuous_subtype_val
  exact homology_range_iso_quotient_of_compact hcont (ModuleCat.{0} k) (ModuleCat.of k k) 0

/-- Homological verification for the pure-rank XOR solution (`main.tex:656`): for any nontrivial
commutative ring `k`, `H₀(Φ¹(xorPoints); k) ≅ H₀(xorPoints / ~_{Φ¹}; k)` has rank `3`. -/
theorem xor_pure_rank_homology (k : Type) [CommRing k] [Nontrivial k] :
    let Φ₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun x ↦ (reluSpec xorRankWidth).evalPrefix xorRankParams x 1
    let f : xorPoints → Fin 2 → ℝ := fun x ↦ Φ₁ x.1
    Nonempty
      (((singularHomologyFunctor.{0} (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)).obj
          (TopCat.of (Set.range f)) ≅
        ((singularHomologyFunctor.{0} (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)).obj
          (TopCat.of (Quotient (fiberSetoid f)))) ∧
    Module.finrank k
      (((singularHomologyFunctor.{0} (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)).obj
        (TopCat.of (Set.range f))) = 3 := by
  intro Φ₁ f
  refine ⟨⟨xor_pure_rank_homologyIso k⟩, ?_⟩
  obtain ⟨_, _, _, _, h00, h11, h10, h01, _⟩ := xor_pure_rank_solution
  have hrange : Set.range f = {![0, 0], ![0, 1 / 2], ![1 / 2, 0]} := by
    ext y
    simp only [Set.mem_range, Subtype.exists, mem_xorPoints_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inl h00
      · exact Or.inl h11
      · exact Or.inr (Or.inl h10)
      · exact Or.inr (Or.inr h01)
    · rintro (rfl | rfl | rfl)
      · exact ⟨![0, 0], Or.inl rfl, h00⟩
      · exact ⟨![1, 0], Or.inr (Or.inr (Or.inl rfl)), h10⟩
      · exact ⟨![0, 1], Or.inr (Or.inr (Or.inr rfl)), h01⟩
  have hfin_xor : xorPoints.Finite := by
    rw [xorPoints_def]
    exact (((Set.finite_singleton _).insert _).insert _).insert _
  have : Finite xorPoints := hfin_xor.to_subtype
  have : Finite (Set.range f) := Set.finite_range f |>.to_subtype
  have hdisc : DiscreteTopology (Set.range f) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro y
    rw [← isClosed_compl_iff]
    exact ({y}ᶜ : Set (Set.range f)).toFinite.isClosed
  have htdc : TotallyDisconnectedSpace (Set.range f) := inferInstance
  let isoTD :=
    AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
      (ModuleCat.{0} k) (ModuleCat.of k k) (TopCat.of (Set.range f))
  let isoDS : (∐ fun _ : TopCat.of (Set.range f) ↦ ModuleCat.of k k) ≅
      ModuleCat.of k (⨁ _ : Set.range f, k) :=
    ModuleCat.coprodIsoDirectSum (fun _ : Set.range f ↦ ModuleCat.of k k)
  have hrank_eq : Module.finrank k
      (((singularHomologyFunctor.{0} (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)).obj
        (TopCat.of (Set.range f))) =
      Module.finrank k (⨁ _ : Set.range f, k) :=
    (isoTD ≪≫ isoDS).toLinearEquiv.finrank_eq
  have : Fintype (Set.range f) := Fintype.ofFinite (Set.range f)
  have hcard : Fintype.card (Set.range f) = 3 := by
    let e : Set.range f ≃ Fin 3 :=
      { toFun := fun y ↦
          if y.1 = ![0, 0] then 0
          else if y.1 = ![0, 1 / 2] then 1
          else 2
        invFun := fun i ↦ match i with
          | 0 => ⟨![0, 0], by rw [hrange]; simp⟩
          | 1 => ⟨![0, 1 / 2], by rw [hrange]; simp⟩
          | 2 => ⟨![1 / 2, 0], by rw [hrange]; simp⟩
        left_inv := fun y ↦ by
          rcases y with ⟨yv, hy⟩
          rw [hrange] at hy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl | rfl <;> (apply Subtype.ext; simp)
        right_inv := fun i ↦ by
          fin_cases i <;> simp }
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [hrank_eq, Module.finrank_directSum, Finset.sum_const, Finset.card_univ, hcard,
    smul_eq_mul, Module.finrank_self, mul_one]

/-! #### 1b. Paper's `[2, 4, 2, 1]` overlap construction (`main.tex:658-683`) -/

/-- Layer widths `[2, 4, 2, 1]` for the paper's overlap XOR construction (`main.tex:658-674`),
written in `· + 1` form for canonical `Fin` instances. -/
abbrev xorPaperOverlapWidth : Fin 4 → ℕ :=
  fun i ↦ (if i.val = 1 then 3 else if i.val = 3 then 0 else 1) + 1

/-- Parameters for the `[2, 4, 2, 1]` network in `main.tex:660-674`. -/
def xorPaperOverlapParams : (reluSpec xorPaperOverlapWidth).Parameters
  | ⟨0, _⟩ =>
    (Matrix.of ![![(2 : ℝ), 1], ![1, 2], ![-2, -1], ![-1, -2]],
      ![-(1 / 2), -(1 / 2), 5 / 2, 5 / 2])
  | ⟨1, _⟩ => (Matrix.of ![![(1 : ℝ), -1, 0, 0], ![0, 0, 1, -1]], ![0, 0])
  | ⟨2, _⟩ => (Matrix.of ![![(1 : ℝ), 1]], ![0])

private theorem xorPaperOverlap_evalPrefix_one (x : Fin 2 → ℝ) :
    (reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams x 1 =
      ![max 0 (2 * x 0 + x 1 - 1 / 2), max 0 (x 0 + 2 * x 1 - 1 / 2),
        max 0 (-2 * x 0 - x 1 + 5 / 2), max 0 (-x 0 - 2 * x 1 + 5 / 2)] := by
  have hact0 : (reluSpec xorPaperOverlapWidth).layerActivation 0 = fun t ↦ max 0 t :=
    reluSpec_layerActivation_of_lt xorPaperOverlapWidth 0 (by decide)
  change (reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams x (0 : Fin 3).succ = _
  rw [MLPSpec.evalPrefix_succ, hact0]
  simp only [Fin.castSucc_zero, MLPSpec.evalPrefix_zero]
  ext r
  fin_cases r <;>
    simp [xorPaperOverlapParams, xorPaperOverlapWidth, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring_nf

private theorem xorPaperOverlap_evalPrefix_two (x : Fin 2 → ℝ) :
    (reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams x ⟨2, by decide⟩ =
      let z := (reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams x 1
      ![max 0 (z 0 - z 1), max 0 (z 2 - z 3)] := by
  have hact1 : (reluSpec xorPaperOverlapWidth).layerActivation 1 = fun t ↦ max 0 t :=
    reluSpec_layerActivation_of_lt xorPaperOverlapWidth 1 (by decide)
  change (reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams x (1 : Fin 3).succ = _
  rw [MLPSpec.evalPrefix_succ, hact1]
  ext r
  fin_cases r <;>
    simp [xorPaperOverlapParams, xorPaperOverlapWidth, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] <;> ring_nf

private theorem xorPaperOverlap_realize_zero (x : Fin 2 → ℝ) :
    (reluSpec xorPaperOverlapWidth).realize xorPaperOverlapParams x 0 =
      (reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams x ⟨2, by decide⟩ 0 +
        (reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams x ⟨2, by decide⟩ 1 := by
  rw [MLPSpec.realize_succ]
  change ((xorPaperOverlapParams 2).1 *ᵥ
    (reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams x ⟨2, by decide⟩ +
      (xorPaperOverlapParams 2).2) 0 = _
  simp [xorPaperOverlapParams, xorPaperOverlapWidth, dotProduct, Fin.sum_univ_two]

/-- Proposition (`\label{xor example}`, part 2, `main.tex:658-683`): the `[2, 4, 2, 1]` network
`xorPaperOverlapParams` maps `(0, 0), (1, 1) ↦ (0, 0)`, `(1, 0) ↦ (1, 0)`, `(0, 1) ↦ (0, 1)`,
solves XOR linearly, and has `overlapDecomposition f G = {{(0, 0), (1, 1)}}`. -/
theorem xor_paper_overlap_solution :
    let Φ₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun x ↦ (reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams x ⟨2, by decide⟩
    let f : xorPoints → Fin 2 → ℝ := fun x ↦ Φ₂ x.1
    let G : ((j : Fin 2) → Fin (xorPaperOverlapWidth ⟨j.val + 1, by omega⟩) → Bool) →
        Set xorPoints :=
      fun J ↦ {x : xorPoints |
        x.1 ∈ globalCodewordSet (reluSpec xorPaperOverlapWidth) xorPaperOverlapParams 2
          (by decide) xorPoints J}
    Φ₂ ![0, 0] = ![0, 0] ∧
    Φ₂ ![1, 1] = ![0, 0] ∧
    Φ₂ ![1, 0] = ![1, 0] ∧
    Φ₂ ![0, 1] = ![0, 1] ∧
    (reluSpec xorPaperOverlapWidth).realize xorPaperOverlapParams ![1, 0] 0 = 1 ∧
    (reluSpec xorPaperOverlapWidth).realize xorPaperOverlapParams ![0, 1] 0 = 1 ∧
    (reluSpec xorPaperOverlapWidth).realize xorPaperOverlapParams ![0, 0] 0 = 0 ∧
    (reluSpec xorPaperOverlapWidth).realize xorPaperOverlapParams ![1, 1] 0 = 0 ∧
    IsXorLinearlySeparable Φ₂ ∧
    {x : xorPoints | x.1 = ![0, 0] ∨ x.1 = ![1, 1]} ∈ overlapDecomposition f G ∧
    overlapDecomposition f G = {{x : xorPoints | x.1 = ![0, 0] ∨ x.1 = ![1, 1]}} := by
  intro Φ₂ f G
  have h1_00 : (reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams ![0, 0] 1 =
      ![0, 0, 5 / 2, 5 / 2] := by
    rw [xorPaperOverlap_evalPrefix_one]; ext i; fin_cases i <;> norm_num
  have h1_11 : (reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams ![1, 1] 1 =
      ![5 / 2, 5 / 2, 0, 0] := by
    rw [xorPaperOverlap_evalPrefix_one]; ext i; fin_cases i <;> norm_num
  have h1_10 : (reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams ![1, 0] 1 =
      ![3 / 2, 1 / 2, 1 / 2, 3 / 2] := by
    rw [xorPaperOverlap_evalPrefix_one]; ext i; fin_cases i <;> norm_num
  have h1_01 : (reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams ![0, 1] 1 =
      ![1 / 2, 3 / 2, 3 / 2, 1 / 2] := by
    rw [xorPaperOverlap_evalPrefix_one]; ext i; fin_cases i <;> norm_num
  have h00 : Φ₂ ![0, 0] = ![0, 0] := by
    dsimp only [Φ₂]; rw [xorPaperOverlap_evalPrefix_two, h1_00]; ext i; fin_cases i <;> norm_num
  have h11 : Φ₂ ![1, 1] = ![0, 0] := by
    dsimp only [Φ₂]; rw [xorPaperOverlap_evalPrefix_two, h1_11]; ext i; fin_cases i <;> norm_num
  have h10 : Φ₂ ![1, 0] = ![1, 0] := by
    dsimp only [Φ₂]; rw [xorPaperOverlap_evalPrefix_two, h1_10]; ext i; fin_cases i <;> norm_num
  have h01 : Φ₂ ![0, 1] = ![0, 1] := by
    dsimp only [Φ₂]; rw [xorPaperOverlap_evalPrefix_two, h1_01]; ext i; fin_cases i <;> norm_num
  have hr10 : (reluSpec xorPaperOverlapWidth).realize xorPaperOverlapParams ![1, 0] 0 = 1 := by
    rw [xorPaperOverlap_realize_zero]; change Φ₂ ![1, 0] 0 + Φ₂ ![1, 0] 1 = 1; rw [h10]; norm_num
  have hr01 : (reluSpec xorPaperOverlapWidth).realize xorPaperOverlapParams ![0, 1] 0 = 1 := by
    rw [xorPaperOverlap_realize_zero]; change Φ₂ ![0, 1] 0 + Φ₂ ![0, 1] 1 = 1; rw [h01]; norm_num
  have hr00 : (reluSpec xorPaperOverlapWidth).realize xorPaperOverlapParams ![0, 0] 0 = 0 := by
    rw [xorPaperOverlap_realize_zero]; change Φ₂ ![0, 0] 0 + Φ₂ ![0, 0] 1 = 0; rw [h00]; norm_num
  have hr11 : (reluSpec xorPaperOverlapWidth).realize xorPaperOverlapParams ![1, 1] 0 = 0 := by
    rw [xorPaperOverlap_realize_zero]; change Φ₂ ![1, 1] 0 + Φ₂ ![1, 1] 1 = 0; rw [h11]; norm_num
  have hlin : IsXorLinearlySeparable Φ₂ := by
    refine ⟨![1, 1], 1 / 2, ?_, ?_⟩
    · intro x hx
      rcases hx with rfl | rfl
      · rw [h10]; norm_num [dotProduct, Fin.sum_univ_two]
      · rw [h01]; norm_num [dotProduct, Fin.sum_univ_two]
    · intro x hx
      rcases hx with rfl | rfl
      · rw [h00]; norm_num [dotProduct, Fin.sum_univ_two]
      · rw [h11]; norm_num [dotProduct, Fin.sum_univ_two]
  let S₀ : Set xorPoints := {x : xorPoints | x.1 = ![0, 0] ∨ x.1 = ![1, 1]}
  have hfc00 : fiberClass f ⟨![0, 0], by simp [xorPoints]⟩ = S₀ := by
    ext x
    rw [mem_fiberClass_iff]
    rcases x with ⟨xv, hx⟩
    simp only [mem_xorPoints_iff] at hx
    simp only [S₀, Set.mem_ofPred_eq, f]
    rcases hx with rfl | rfl | rfl | rfl
    · simp [h00]
    · simp [h00, h11]
    · constructor
      · intro h; exfalso; rw [h00, h10] at h; exact absurd (congrFun h 0) (by norm_num)
      · rintro (h | h)
        · exact absurd (congrFun h 0) (by norm_num)
        · exact absurd (congrFun h 1) (by norm_num)
    · constructor
      · intro h; exfalso; rw [h00, h01] at h; exact absurd (congrFun h 1) (by norm_num)
      · rintro (h | h)
        · exact absurd (congrFun h 1) (by norm_num)
        · exact absurd (congrFun h 0) (by norm_num)
  have hfc11 : fiberClass f ⟨![1, 1], by simp [xorPoints]⟩ = S₀ := by
    rw [← hfc00]
    ext x
    simp [mem_fiberClass_iff, f, h00, h11]
  have hJne :
      globalCodeword (reluSpec xorPaperOverlapWidth) xorPaperOverlapParams 2 (by decide) ![0, 0] ≠
      globalCodeword (reluSpec xorPaperOverlapWidth) xorPaperOverlapParams 2 (by decide) ![1,
        1] := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    rw [globalCodeword_apply, localCodeword_apply, globalCodeword_apply, localCodeword_apply] at h0
    change codewordSign ((reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams
      ![0, 0] 1 0) = codewordSign ((reluSpec xorPaperOverlapWidth).evalPrefix
      xorPaperOverlapParams ![1, 1] 1 0) at h0
    rw [h1_00, h1_11, codewordSign_def, codewordSign_def] at h0
    norm_num at h0
  have hov00 : IsOverlapPoint f G ⟨![0, 0], by simp [xorPoints]⟩ := by
    rw [isOverlapPoint_iff_exists_ne]
    refine ⟨globalCodeword (reluSpec xorPaperOverlapWidth) xorPaperOverlapParams 2 (by decide) ![0,
      0],
      globalCodeword (reluSpec xorPaperOverlapWidth) xorPaperOverlapParams 2 (by decide) ![1, 1],
      hJne,
      ⟨⟨![0, 0], by simp [xorPoints]⟩,
        (mem_globalCodewordSet_iff _ _ _ _ _ _).mpr ⟨by simp [xorPoints], rfl⟩, rfl⟩,
      ⟨⟨![1, 1], by simp [xorPoints]⟩,
        (mem_globalCodewordSet_iff _ _ _ _ _ _).mpr ⟨by simp [xorPoints], rfl⟩,
        by simp [f, h00, h11]⟩⟩
  have hS₀_mem : S₀ ∈ overlapDecomposition f G := by
    rw [mem_overlapDecomposition_iff]
    exact ⟨⟨![0, 0], by simp [xorPoints]⟩, hfc00.symm, hov00⟩
  have hnot10 : ¬ IsOverlapPoint f G ⟨![1, 0], by simp [xorPoints]⟩ := by
    rw [isOverlapPoint_iff_exists_ne]
    rintro ⟨J₁, J₂, hne, ⟨y₁, hy₁, hy₁eq⟩, ⟨y₂, hy₂, hy₂eq⟩⟩
    have hy1_eq : y₁.1 = ![1, 0] := by
      rcases y₁ with ⟨yv, hy⟩
      simp only [mem_xorPoints_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso; have h := congrFun hy₁eq 0; norm_num [f, h00, h10] at h
      · exfalso; have h := congrFun hy₁eq 0; norm_num [f, h11, h10] at h
      · rfl
      · exfalso; have h := congrFun hy₁eq 0; norm_num [f, h01, h10] at h
    have hy2_eq : y₂.1 = ![1, 0] := by
      rcases y₂ with ⟨yv, hy⟩
      simp only [mem_xorPoints_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso; have h := congrFun hy₂eq 0; norm_num [f, h00, h10] at h
      · exfalso; have h := congrFun hy₂eq 0; norm_num [f, h11, h10] at h
      · rfl
      · exfalso; have h := congrFun hy₂eq 0; norm_num [f, h01, h10] at h
    have hy₁' : y₁.1 ∈ globalCodewordSet (reluSpec xorPaperOverlapWidth) xorPaperOverlapParams 2
        (by decide) xorPoints J₁ := hy₁
    have hy₂' : y₂.1 ∈ globalCodewordSet (reluSpec xorPaperOverlapWidth) xorPaperOverlapParams 2
        (by decide) xorPoints J₂ := hy₂
    rw [mem_globalCodewordSet_iff] at hy₁' hy₂'
    exact hne (hy₁'.2.symm.trans (by rw [hy1_eq, hy2_eq] at *; exact hy₂'.2))
  have hnot01 : ¬ IsOverlapPoint f G ⟨![0, 1], by simp [xorPoints]⟩ := by
    rw [isOverlapPoint_iff_exists_ne]
    rintro ⟨J₁, J₂, hne, ⟨y₁, hy₁, hy₁eq⟩, ⟨y₂, hy₂, hy₂eq⟩⟩
    have hy1_eq : y₁.1 = ![0, 1] := by
      rcases y₁ with ⟨yv, hy⟩
      simp only [mem_xorPoints_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso; have h := congrFun hy₁eq 1; norm_num [f, h00, h01] at h
      · exfalso; have h := congrFun hy₁eq 1; norm_num [f, h11, h01] at h
      · exfalso; have h := congrFun hy₁eq 1; norm_num [f, h10, h01] at h
      · rfl
    have hy2_eq : y₂.1 = ![0, 1] := by
      rcases y₂ with ⟨yv, hy⟩
      simp only [mem_xorPoints_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso; have h := congrFun hy₂eq 1; norm_num [f, h00, h01] at h
      · exfalso; have h := congrFun hy₂eq 1; norm_num [f, h11, h01] at h
      · exfalso; have h := congrFun hy₂eq 1; norm_num [f, h10, h01] at h
      · rfl
    have hy₁' : y₁.1 ∈ globalCodewordSet (reluSpec xorPaperOverlapWidth) xorPaperOverlapParams 2
        (by decide) xorPoints J₁ := hy₁
    have hy₂' : y₂.1 ∈ globalCodewordSet (reluSpec xorPaperOverlapWidth) xorPaperOverlapParams 2
        (by decide) xorPoints J₂ := hy₂
    rw [mem_globalCodewordSet_iff] at hy₁' hy₂'
    exact hne (hy₁'.2.symm.trans (by rw [hy1_eq, hy2_eq] at *; exact hy₂'.2))
  have hov_eq : overlapDecomposition f G = {S₀} := by
    ext S
    rw [mem_overlapDecomposition_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨xv, hx⟩, rfl, hox⟩
      simp only [mem_xorPoints_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hfc00
      · exact hfc11
      · exact absurd hox hnot10
      · exact absurd hox hnot01
    · rintro rfl
      exact ⟨⟨![0, 0], by simp [xorPoints]⟩, hfc00.symm, hov00⟩
  exact ⟨h00, h11, h10, h01, hr10, hr01, hr00, hr11, hlin, hS₀_mem, hov_eq⟩

/-- Verification that in the paper's `[2, 4, 2, 1]` construction (`xorPaperOverlapParams`,
`main.tex:660-674`), every point of `xorPoints` actually lies in a region whose affine Jacobian at
layer 2 has `Matrix.rank < 2` (rank `0` at `(0, 0)` and `(1, 1)`, rank `1` at `(1, 0)` and
`(0, 1)`). -/
theorem xor_paper_overlap_low_rank :
    ∀ x ∈ xorPoints,
      let J := globalCodeword (reluSpec xorPaperOverlapWidth) xorPaperOverlapParams 2 (by decide) x
      Matrix.rank
        (networkAffineMap xorPaperOverlapWidth xorPaperOverlapParams 2
          (by decide) J).contLinear.toLinearMap.toMatrix' < 2 := by
  intro x hx J
  have h1_00 : (reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams ![0, 0] 1 =
      ![0, 0, 5 / 2, 5 / 2] := by
    rw [xorPaperOverlap_evalPrefix_one]; ext i; fin_cases i <;> norm_num
  have h1_11 : (reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams ![1, 1] 1 =
      ![5 / 2, 5 / 2, 0, 0] := by
    rw [xorPaperOverlap_evalPrefix_one]; ext i; fin_cases i <;> norm_num
  have h1_10 : (reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams ![1, 0] 1 =
      ![3 / 2, 1 / 2, 1 / 2, 3 / 2] := by
    rw [xorPaperOverlap_evalPrefix_one]; ext i; fin_cases i <;> norm_num
  have h1_01 : (reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams ![0, 1] 1 =
      ![1 / 2, 3 / 2, 3 / 2, 1 / 2] := by
    rw [xorPaperOverlap_evalPrefix_one]; ext i; fin_cases i <;> norm_num
  obtain ⟨h2_00, h2_11, h2_10, h2_01, _⟩ := xor_paper_overlap_solution
  dsimp only at h2_00 h2_11 h2_10 h2_01
  let A := networkAffineMap xorPaperOverlapWidth xorPaperOverlapParams 2 (by decide) J
  have hA_eval : ∀ z (i : Fin 2), A z i =
      (if J 1 i then
        ((xorPaperOverlapParams 1).1 *ᵥ
          (diagBool (J 0) *ᵥ ((xorPaperOverlapParams 0).1 *ᵥ z + (xorPaperOverlapParams 0).2)) +
          (xorPaperOverlapParams 1).2) i
      else 0) := by
    intro z i
    dsimp only [A]
    rw [networkAffineMap_of_lt _ _ _ (by decide), prefixAffineMap_succ_apply, diagBool_mulVec_apply]
    change (if J 1 i then _ else 0) = _
    split_ifs with hJi
    · rw [prefixAffineMap_succ_apply, prefixAffineMap_zero]
      rfl
    · rfl
  simp only [mem_xorPoints_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have hJ1 : J 1 = ![false, false] := by
      ext i
      dsimp only [J]
      rw [globalCodeword_apply, localCodeword_apply]
      change codewordSign ((reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams
        ![0, 0] ⟨2, by decide⟩ i) = _
      rw [h2_00]; fin_cases i <;> simp
    have hM : A.contLinear.toLinearMap.toMatrix' = 0 := by
      ext i c
      rw [affine_matrix_entry]
      have hJi : J 1 i = false := by rw [hJ1]; fin_cases i <;> rfl
      rw [hA_eval _ i, hA_eval _ i, hJi]
      simp
    change A.contLinear.toLinearMap.toMatrix'.rank < 2
    rw [hM, Matrix.rank_zero]
    decide
  · have hJ1 : J 1 = ![false, false] := by
      ext i
      dsimp only [J]
      rw [globalCodeword_apply, localCodeword_apply]
      change codewordSign ((reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams
        ![1, 1] ⟨2, by decide⟩ i) = _
      rw [h2_11]; fin_cases i <;> simp
    have hM : A.contLinear.toLinearMap.toMatrix' = 0 := by
      ext i c
      rw [affine_matrix_entry]
      have hJi : J 1 i = false := by rw [hJ1]; fin_cases i <;> rfl
      rw [hA_eval _ i, hA_eval _ i, hJi]
      simp
    change A.contLinear.toLinearMap.toMatrix'.rank < 2
    rw [hM, Matrix.rank_zero]
    decide
  · have hJ1 : J 1 = ![true, false] := by
      ext i
      dsimp only [J]
      rw [globalCodeword_apply, localCodeword_apply]
      change codewordSign ((reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams
        ![1, 0] ⟨2, by decide⟩ i) = _
      rw [h2_10]; fin_cases i <;> simp
    have hrow1 : ∀ c : Fin (xorPaperOverlapWidth 0),
        A.contLinear.toLinearMap.toMatrix' 1 c = 0 := by
      intro c
      rw [affine_matrix_entry, hA_eval _ 1, hA_eval _ 1]
      have h1f : J 1 1 = false := by rw [hJ1]; rfl
      rw [h1f]
      simp
    change A.contLinear.toLinearMap.toMatrix'.rank < 2
    rw [Nat.lt_succ_iff, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    intro r c
    rw [Matrix.det_fin_two]
    have hsurj : Function.Surjective r := (Fintype.bijective_iff_injective_and_card r).mpr
      ⟨r.injective, by simp [xorPaperOverlapWidth]⟩ |>.2
    obtain ⟨k, hk⟩ := hsurj 1
    fin_cases k
    · have hk0 : r 0 = 1 := hk
      simp only [Matrix.submatrix_apply]
      rw [hk0, hrow1, hrow1]
      ring
    · have hk1 : r 1 = 1 := hk
      simp only [Matrix.submatrix_apply]
      rw [hk1, hrow1, hrow1]
      ring
  · have hJ1 : J 1 = ![false, true] := by
      ext i
      dsimp only [J]
      rw [globalCodeword_apply, localCodeword_apply]
      change codewordSign ((reluSpec xorPaperOverlapWidth).evalPrefix xorPaperOverlapParams
        ![0, 1] ⟨2, by decide⟩ i) = _
      rw [h2_01]; fin_cases i <;> simp
    have hrow0 : ∀ c : Fin (xorPaperOverlapWidth 0),
        A.contLinear.toLinearMap.toMatrix' 0 c = 0 := by
      intro c
      rw [affine_matrix_entry, hA_eval _ 0, hA_eval _ 0]
      have h0f : J 1 0 = false := by rw [hJ1]; rfl
      rw [h0f]
      simp
    change A.contLinear.toLinearMap.toMatrix'.rank < 2
    rw [Nat.lt_succ_iff, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    intro r c
    rw [Matrix.det_fin_two]
    have hsurj : Function.Surjective r := (Fintype.bijective_iff_injective_and_card r).mpr
      ⟨r.injective, by simp [xorPaperOverlapWidth]⟩ |>.2
    obtain ⟨k, hk⟩ := hsurj 0
    fin_cases k
    · have hk0 : r 0 = 0 := hk
      simp only [Matrix.submatrix_apply]
      rw [hk0, hrow0, hrow0]
      ring
    · have hk1 : r 1 = 0 := hk
      simp only [Matrix.submatrix_apply]
      rw [hk1, hrow0, hrow0]
      ring

/-! #### 1c. Genuine trivial-rank / nontrivial-overlap `[2, 3, 2, 1]` XOR construction -/

/-- Layer widths `[2, 3, 2, 1]` for a genuine pure-overlap XOR solution (`rankDecomposition = ∅`
and `overlapDecomposition ≠ ∅`), written in `· + 1` form for canonical `Fin` instances. -/
abbrev xorPureOverlapWidth : Fin 4 → ℕ :=
  fun i ↦ (if i.val = 1 then 2 else if i.val = 3 then 0 else 1) + 1

/-- Parameters implementing the `[2, 3, 2, 1]` pure-overlap XOR solution:
`W₁ = !![1, 0; 0, 1; 2, 2]`, `b₁ = ![1, 1, -3]`,
`W₂ = !![1, 0, -1; 0, 1, -1]`, `b₂ = ![0, 0]`,
`W₃ = !![1, 1]`, `b₃ = ![-2]`. -/
def xorPureOverlapParams : (reluSpec xorPureOverlapWidth).Parameters
  | ⟨0, _⟩ => (Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![2, 2]], ![1, 1, -3])
  | ⟨1, _⟩ => (Matrix.of ![![(1 : ℝ), 0, -1], ![0, 1, -1]], ![0, 0])
  | ⟨2, _⟩ => (Matrix.of ![![(1 : ℝ), 1]], ![-2])

private theorem xorPureOverlap_evalPrefix_one (x : Fin 2 → ℝ) :
    (reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams x 1 =
      ![max 0 (x 0 + 1), max 0 (x 1 + 1), max 0 (2 * x 0 + 2 * x 1 - 3)] := by
  have hact0 : (reluSpec xorPureOverlapWidth).layerActivation 0 = fun t ↦ max 0 t :=
    reluSpec_layerActivation_of_lt xorPureOverlapWidth 0 (by decide)
  change (reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams x (0 : Fin 3).succ = _
  rw [MLPSpec.evalPrefix_succ, hact0]
  simp only [Fin.castSucc_zero, MLPSpec.evalPrefix_zero]
  ext r
  fin_cases r <;>
    simp [xorPureOverlapParams, xorPureOverlapWidth, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]; ring_nf

private theorem xorPureOverlap_evalPrefix_two (x : Fin 2 → ℝ) :
    (reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams x ⟨2, by decide⟩ =
      let z := (reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams x 1
      ![max 0 (z 0 - z 2), max 0 (z 1 - z 2)] := by
  have hact1 : (reluSpec xorPureOverlapWidth).layerActivation 1 = fun t ↦ max 0 t :=
    reluSpec_layerActivation_of_lt xorPureOverlapWidth 1 (by decide)
  change (reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams x (1 : Fin 3).succ = _
  rw [MLPSpec.evalPrefix_succ, hact1]
  ext r
  fin_cases r <;>
    simp [xorPureOverlapParams, xorPureOverlapWidth, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring_nf

private theorem xorPureOverlap_realize_zero (x : Fin 2 → ℝ) :
    (reluSpec xorPureOverlapWidth).realize xorPureOverlapParams x 0 =
      (reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams x ⟨2, by decide⟩ 0 +
        (reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams x ⟨2, by decide⟩ 1 - 2 := by
  rw [MLPSpec.realize_succ]
  change ((xorPureOverlapParams 2).1 *ᵥ
    (reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams x ⟨2, by decide⟩ +
      (xorPureOverlapParams 2).2) 0 = _
  simp [xorPureOverlapParams, xorPureOverlapWidth, dotProduct, Fin.sum_univ_two]
  ring

/-- Genuine trivial-rank / nontrivial-overlap XOR solution (`main.tex:635, 658-683`):
`xorPureOverlapParams` maps `(0, 0), (1, 1) ↦ (1, 1)`, `(1, 0) ↦ (2, 1)`, `(0, 1) ↦ (1, 2)`,
solves XOR linearly, has full rank `2` at all 4 points (`rankDecomposition ... 2 = ∅`), and has
nontrivial overlap decomposition `{{(0, 0), (1, 1)}}`. -/
theorem xor_pure_overlap_solution :
    let Φ₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun x ↦ (reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams x ⟨2, by decide⟩
    let f : xorPoints → Fin 2 → ℝ := fun x ↦ Φ₂ x.1
    let G : ((j : Fin 2) → Fin (xorPureOverlapWidth ⟨j.val + 1, by omega⟩) → Bool) →
        Set xorPoints :=
      fun J ↦ {x : xorPoints |
        x.1 ∈ globalCodewordSet (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2
          (by decide) xorPoints J}
    Φ₂ ![0, 0] = ![1, 1] ∧
    Φ₂ ![1, 1] = ![1, 1] ∧
    Φ₂ ![1, 0] = ![2, 1] ∧
    Φ₂ ![0, 1] = ![1, 2] ∧
    (reluSpec xorPureOverlapWidth).realize xorPureOverlapParams ![1, 0] 0 = 1 ∧
    (reluSpec xorPureOverlapWidth).realize xorPureOverlapParams ![0, 1] 0 = 1 ∧
    (reluSpec xorPureOverlapWidth).realize xorPureOverlapParams ![0, 0] 0 = 0 ∧
    (reluSpec xorPureOverlapWidth).realize xorPureOverlapParams ![1, 1] 0 = 0 ∧
    IsXorLinearlySeparable Φ₂ ∧
    rankDecomposition xorPureOverlapWidth xorPureOverlapParams 2 (by decide) xorPoints 2 = ∅ ∧
    overlapDecomposition f G = {{x : xorPoints | x.1 = ![0, 0] ∨ x.1 = ![1, 1]}} ∧
    (overlapDecomposition f G).Nonempty := by
  intro Φ₂ f G
  have h1_00 : (reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams ![0, 0] 1 =
      ![1, 1, 0] := by
    rw [xorPureOverlap_evalPrefix_one]; ext i; fin_cases i <;> norm_num
  have h1_11 : (reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams ![1, 1] 1 =
      ![2, 2, 1] := by
    rw [xorPureOverlap_evalPrefix_one]; ext i; fin_cases i <;> norm_num
  have h1_10 : (reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams ![1, 0] 1 =
      ![2, 1, 0] := by
    rw [xorPureOverlap_evalPrefix_one]; ext i; fin_cases i <;> norm_num
  have h1_01 : (reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams ![0, 1] 1 =
      ![1, 2, 0] := by
    rw [xorPureOverlap_evalPrefix_one]; ext i; fin_cases i <;> norm_num
  have h00 : Φ₂ ![0, 0] = ![1, 1] := by
    dsimp only [Φ₂]; rw [xorPureOverlap_evalPrefix_two, h1_00]; ext i; fin_cases i <;> norm_num
  have h11 : Φ₂ ![1, 1] = ![1, 1] := by
    dsimp only [Φ₂]; rw [xorPureOverlap_evalPrefix_two, h1_11]; ext i; fin_cases i <;> norm_num
  have h10 : Φ₂ ![1, 0] = ![2, 1] := by
    dsimp only [Φ₂]; rw [xorPureOverlap_evalPrefix_two, h1_10]; ext i; fin_cases i <;> norm_num
  have h01 : Φ₂ ![0, 1] = ![1, 2] := by
    dsimp only [Φ₂]; rw [xorPureOverlap_evalPrefix_two, h1_01]; ext i; fin_cases i <;> norm_num
  have hr10 : (reluSpec xorPureOverlapWidth).realize xorPureOverlapParams ![1, 0] 0 = 1 := by
    rw [xorPureOverlap_realize_zero]; change Φ₂ ![1, 0] 0 + Φ₂ ![1, 0] 1 - 2 = 1
    rw [h10]; norm_num
  have hr01 : (reluSpec xorPureOverlapWidth).realize xorPureOverlapParams ![0, 1] 0 = 1 := by
    rw [xorPureOverlap_realize_zero]; change Φ₂ ![0, 1] 0 + Φ₂ ![0, 1] 1 - 2 = 1
    rw [h01]; norm_num
  have hr00 : (reluSpec xorPureOverlapWidth).realize xorPureOverlapParams ![0, 0] 0 = 0 := by
    rw [xorPureOverlap_realize_zero]; change Φ₂ ![0, 0] 0 + Φ₂ ![0, 0] 1 - 2 = 0
    rw [h00]; norm_num
  have hr11 : (reluSpec xorPureOverlapWidth).realize xorPureOverlapParams ![1, 1] 0 = 0 := by
    rw [xorPureOverlap_realize_zero]; change Φ₂ ![1, 1] 0 + Φ₂ ![1, 1] 1 - 2 = 0
    rw [h11]; norm_num
  have hlin : IsXorLinearlySeparable Φ₂ := by
    refine ⟨![1, 1], 5 / 2, ?_, ?_⟩
    · intro x hx
      rcases hx with rfl | rfl
      · rw [h10]; norm_num [dotProduct, Fin.sum_univ_two]
      · rw [h01]; norm_num [dotProduct, Fin.sum_univ_two]
    · intro x hx
      rcases hx with rfl | rfl
      · rw [h00]; norm_num [dotProduct, Fin.sum_univ_two]
      · rw [h11]; norm_num [dotProduct, Fin.sum_univ_two]
  have hrank_empty :
      rankDecomposition xorPureOverlapWidth xorPureOverlapParams 2 (by decide) xorPoints 2 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro S hS
    rw [mem_rankDecomposition_iff] at hS
    rcases hS with ⟨⟨xv, hxv⟩, J, _, hxJ, hlt⟩
    have hJ_eq : J =
        globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2 (by decide) xv :=
      (mem_globalCodewordSet_iff _ _ _ _ _ _).mp hxJ |>.2.symm
    subst hJ_eq
    let A := networkAffineMap xorPureOverlapWidth xorPureOverlapParams 2 (by decide)
      (globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2 (by decide) xv)
    have hA_eval : ∀ z (i : Fin (xorPureOverlapWidth ⟨2, by decide⟩)), A z i =
        (if globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2 (by decide) xv 1 i
        then
          ((xorPureOverlapParams 1).1 *ᵥ
            (diagBool (globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2
              (by decide) xv 0) *ᵥ
              ((xorPureOverlapParams 0).1 *ᵥ z + (xorPureOverlapParams 0).2)) +
            (xorPureOverlapParams 1).2) i
        else 0) := by
      intro z i
      dsimp only [A]
      rw [networkAffineMap_of_lt _ _ _ (by decide), prefixAffineMap_succ_apply,
        diagBool_mulVec_apply]
      by_cases hJi :
          globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2 (by decide) xv 1 i =
            true
      · have hJi' :
            globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2
              (by decide) xv (Fin.last 1) i = true := hJi
        simp only [hJi, hJi', ↓reduceIte, prefixAffineMap_succ_apply, prefixAffineMap_zero]
        rfl
      · have hJi' :
            globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2
              (by decide) xv (Fin.last 1) i = false :=
          Bool.eq_false_iff.mpr hJi
        simp only [hJi, hJi', Bool.false_eq_true, ↓reduceIte]
    have hJ1_true : globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2
        (by decide) xv 1 = ![true, true] := by
      ext i
      rw [globalCodeword_apply, localCodeword_apply]
      change codewordSign (Φ₂ xv i) = _
      have hxv2 : xv = ![0, 0] ∨ xv = ![1, 1] ∨ xv = ![1, 0] ∨ xv = ![0, 1] :=
        mem_xorPoints_iff.mp hxv
      rcases hxv2 with hpt | hpt | hpt | hpt
      · rw [hpt, h00]; fin_cases i <;> simp
      · rw [hpt, h11]; fin_cases i <;> simp
      · rw [hpt, h10]; fin_cases i <;> simp
      · rw [hpt, h01]; fin_cases i <;> simp
    have hrank2 :
        2 ≤ A.contLinear.toLinearMap.toMatrix'.rank := by
      rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
      let e₂ : Fin 2 ↪ Fin (xorPureOverlapWidth ⟨2, by decide⟩) :=
        ⟨Fin.cast (by simp [xorPureOverlapWidth]), Fin.cast_injective _⟩
      let e₀ : Fin 2 ↪ Fin (xorPureOverlapWidth 0) :=
        ⟨Fin.cast (by simp [xorPureOverlapWidth]), Fin.cast_injective _⟩
      refine ⟨e₂, e₀, ?_⟩
      rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply]
      have hxv2 : xv = ![0, 0] ∨ xv = ![1, 1] ∨ xv = ![1, 0] ∨ xv = ![0, 1] :=
        mem_xorPoints_iff.mp hxv
      have hJ0_cases :
          globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2 (by decide) xv 0 =
            ![true, true, false] ∨
          globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2 (by decide) xv 0 =
            ![true, true, true] := by
        rcases hxv2 with hpt | hpt | hpt | hpt
        · left; ext r
          rw [globalCodeword_apply, localCodeword_apply]
          change codewordSign ((reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams
            xv 1 r) = _
          rw [hpt, h1_00]; fin_cases r <;> simp
        · right; ext r
          rw [globalCodeword_apply, localCodeword_apply]
          change codewordSign ((reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams
            xv 1 r) = _
          rw [hpt, h1_11]; fin_cases r <;> simp
        · left; ext r
          rw [globalCodeword_apply, localCodeword_apply]
          change codewordSign ((reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams
            xv 1 r) = _
          rw [hpt, h1_10]; fin_cases r <;> simp
        · left; ext r
          rw [globalCodeword_apply, localCodeword_apply]
          change codewordSign ((reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams
            xv 1 r) = _
          rw [hpt, h1_01]; fin_cases r <;> simp
      rcases hJ0_cases with hJ0 | hJ0
      · have hdiag2 : ∀ v : Fin 3 → ℝ,
            diagBool ![true, true, false] *ᵥ v = ![v 0, v 1, 0] := by
          intro v
          ext r
          rw [diagBool_mulVec_apply]
          fin_cases r <;> simp
        have hent : ∀ i c : Fin 2,
            A.contLinear.toLinearMap.toMatrix' (e₂ i) (e₀ c) =
              if i = c then 1 else 0 := by
          intro i c
          rw [affine_matrix_entry, hA_eval _ (e₂ i), hA_eval _ (e₂ i)]
          have h1t : globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2
              (by decide) xv 1 (e₂ i) = true := by rw [hJ1_true]; fin_cases i <;> rfl
          rw [h1t, hJ0, hdiag2, hdiag2]
          fin_cases i <;> fin_cases c <;>
            simp [e₂, e₀, xorPureOverlapParams, xorPureOverlapWidth]
        rw [hent 0 0, hent 1 1, hent 0 1, hent 1 0]
        norm_num
      · have hdiag1 : diagBool ![true, true, true] = 1 := by
          ext i j
          rw [diagBool_def]
          fin_cases i <;> fin_cases j <;> simp
        have hent00 : A.contLinear.toLinearMap.toMatrix' (e₂ 0) (e₀ 0) = -1 := by
          rw [affine_matrix_entry, hA_eval _ (e₂ 0), hA_eval _ (e₂ 0)]
          have h1t : globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2
              (by decide) xv 1 (e₂ 0) = true := by rw [hJ1_true]; rfl
          rw [h1t, hJ0, hdiag1]
          simp [e₂, e₀, xorPureOverlapParams, xorPureOverlapWidth]
          norm_num
        have hent01 : A.contLinear.toLinearMap.toMatrix' (e₂ 0) (e₀ 1) = -2 := by
          rw [affine_matrix_entry, hA_eval _ (e₂ 0), hA_eval _ (e₂ 0)]
          have h1t : globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2
              (by decide) xv 1 (e₂ 0) = true := by rw [hJ1_true]; rfl
          rw [h1t, hJ0, hdiag1]
          simp [e₂, e₀, xorPureOverlapParams, xorPureOverlapWidth]
        have hent10 : A.contLinear.toLinearMap.toMatrix' (e₂ 1) (e₀ 0) = -2 := by
          rw [affine_matrix_entry, hA_eval _ (e₂ 1), hA_eval _ (e₂ 1)]
          have h1t : globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2
              (by decide) xv 1 (e₂ 1) = true := by rw [hJ1_true]; rfl
          rw [h1t, hJ0, hdiag1]
          simp [e₂, e₀, xorPureOverlapParams, xorPureOverlapWidth]
        have hent11 : A.contLinear.toLinearMap.toMatrix' (e₂ 1) (e₀ 1) = -1 := by
          rw [affine_matrix_entry, hA_eval _ (e₂ 1), hA_eval _ (e₂ 1)]
          have h1t : globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2
              (by decide) xv 1 (e₂ 1) = true := by rw [hJ1_true]; rfl
          rw [h1t, hJ0, hdiag1]
          simp [e₂, e₀, xorPureOverlapParams, xorPureOverlapWidth]
          norm_num
        rw [hent00, hent01, hent10, hent11]
        norm_num
    change A.contLinear.toLinearMap.toMatrix'.rank < 2 at hlt
    omega
  let S₀ : Set xorPoints := {x : xorPoints | x.1 = ![0, 0] ∨ x.1 = ![1, 1]}
  have hfc00 : fiberClass f ⟨![0, 0], by simp [xorPoints]⟩ = S₀ := by
    ext x
    rw [mem_fiberClass_iff]
    rcases x with ⟨xv, hx⟩
    simp only [mem_xorPoints_iff] at hx
    simp only [S₀, Set.mem_ofPred_eq, f]
    rcases hx with rfl | rfl | rfl | rfl
    · simp [h00]
    · simp [h00, h11]
    · constructor
      · intro h; exfalso; rw [h00, h10] at h; exact absurd (congrFun h 0) (by norm_num)
      · rintro (h | h)
        · exact absurd (congrFun h 0) (by norm_num)
        · exact absurd (congrFun h 1) (by norm_num)
    · constructor
      · intro h; exfalso; rw [h00, h01] at h; exact absurd (congrFun h 1) (by norm_num)
      · rintro (h | h)
        · exact absurd (congrFun h 1) (by norm_num)
        · exact absurd (congrFun h 0) (by norm_num)
  have hfc11 : fiberClass f ⟨![1, 1], by simp [xorPoints]⟩ = S₀ := by
    rw [← hfc00]
    ext x
    simp [mem_fiberClass_iff, f, h00, h11]
  have hJne :
      globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2 (by decide) ![0, 0] ≠
      globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2 (by decide) ![1, 1] := by
    intro h
    have h0 := congrFun (congrFun h 0) 2
    rw [globalCodeword_apply, localCodeword_apply, globalCodeword_apply, localCodeword_apply] at h0
    change codewordSign ((reluSpec xorPureOverlapWidth).evalPrefix xorPureOverlapParams
      ![0, 0] 1 2) = codewordSign ((reluSpec xorPureOverlapWidth).evalPrefix
      xorPureOverlapParams ![1, 1] 1 2) at h0
    rw [h1_00, h1_11, codewordSign_def, codewordSign_def] at h0
    norm_num at h0
  have hov00 : IsOverlapPoint f G ⟨![0, 0], by simp [xorPoints]⟩ := by
    rw [isOverlapPoint_iff_exists_ne]
    refine ⟨globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2 (by decide) ![0,
      0],
      globalCodeword (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2 (by decide) ![1, 1],
      hJne,
      ⟨⟨![0, 0], by simp [xorPoints]⟩,
        (mem_globalCodewordSet_iff _ _ _ _ _ _).mpr ⟨by simp [xorPoints], rfl⟩, rfl⟩,
      ⟨⟨![1, 1], by simp [xorPoints]⟩,
        (mem_globalCodewordSet_iff _ _ _ _ _ _).mpr ⟨by simp [xorPoints], rfl⟩,
        by simp [f, h00, h11]⟩⟩
  have hnot10 : ¬ IsOverlapPoint f G ⟨![1, 0], by simp [xorPoints]⟩ := by
    rw [isOverlapPoint_iff_exists_ne]
    rintro ⟨J₁, J₂, hne, ⟨y₁, hy₁, hy₁eq⟩, ⟨y₂, hy₂, hy₂eq⟩⟩
    have hy1_eq : y₁.1 = ![1, 0] := by
      rcases y₁ with ⟨yv, hy⟩
      simp only [mem_xorPoints_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso; have h := congrFun hy₁eq 0; norm_num [f, h00, h10] at h
      · exfalso; have h := congrFun hy₁eq 0; norm_num [f, h11, h10] at h
      · rfl
      · exfalso; have h := congrFun hy₁eq 0; norm_num [f, h01, h10] at h
    have hy2_eq : y₂.1 = ![1, 0] := by
      rcases y₂ with ⟨yv, hy⟩
      simp only [mem_xorPoints_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso; have h := congrFun hy₂eq 0; norm_num [f, h00, h10] at h
      · exfalso; have h := congrFun hy₂eq 0; norm_num [f, h11, h10] at h
      · rfl
      · exfalso; have h := congrFun hy₂eq 0; norm_num [f, h01, h10] at h
    have hy₁' : y₁.1 ∈ globalCodewordSet (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2
        (by decide) xorPoints J₁ := hy₁
    have hy₂' : y₂.1 ∈ globalCodewordSet (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2
        (by decide) xorPoints J₂ := hy₂
    rw [mem_globalCodewordSet_iff] at hy₁' hy₂'
    exact hne (hy₁'.2.symm.trans (by rw [hy1_eq, hy2_eq] at *; exact hy₂'.2))
  have hnot01 : ¬ IsOverlapPoint f G ⟨![0, 1], by simp [xorPoints]⟩ := by
    rw [isOverlapPoint_iff_exists_ne]
    rintro ⟨J₁, J₂, hne, ⟨y₁, hy₁, hy₁eq⟩, ⟨y₂, hy₂, hy₂eq⟩⟩
    have hy1_eq : y₁.1 = ![0, 1] := by
      rcases y₁ with ⟨yv, hy⟩
      simp only [mem_xorPoints_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso; have h := congrFun hy₁eq 1; norm_num [f, h00, h01] at h
      · exfalso; have h := congrFun hy₁eq 1; norm_num [f, h11, h01] at h
      · exfalso; have h := congrFun hy₁eq 1; norm_num [f, h10, h01] at h
      · rfl
    have hy2_eq : y₂.1 = ![0, 1] := by
      rcases y₂ with ⟨yv, hy⟩
      simp only [mem_xorPoints_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso; have h := congrFun hy₂eq 1; norm_num [f, h00, h01] at h
      · exfalso; have h := congrFun hy₂eq 1; norm_num [f, h11, h01] at h
      · exfalso; have h := congrFun hy₂eq 1; norm_num [f, h10, h01] at h
      · rfl
    have hy₁' : y₁.1 ∈ globalCodewordSet (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2
        (by decide) xorPoints J₁ := hy₁
    have hy₂' : y₂.1 ∈ globalCodewordSet (reluSpec xorPureOverlapWidth) xorPureOverlapParams 2
        (by decide) xorPoints J₂ := hy₂
    rw [mem_globalCodewordSet_iff] at hy₁' hy₂'
    exact hne (hy₁'.2.symm.trans (by rw [hy1_eq, hy2_eq] at *; exact hy₂'.2))
  have hov_eq : overlapDecomposition f G = {S₀} := by
    ext S
    rw [mem_overlapDecomposition_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨xv, hx⟩, rfl, hox⟩
      simp only [mem_xorPoints_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hfc00
      · exact hfc11
      · exact absurd hox hnot10
      · exact absurd hox hnot01
    · rintro rfl
      exact ⟨⟨![0, 0], by simp [xorPoints]⟩, hfc00.symm, hov00⟩
  have hov_ne : (overlapDecomposition f G).Nonempty := by
    rw [hov_eq]
    exact Set.singleton_nonempty S₀
  exact ⟨h00, h11, h10, h01, hr10, hr01, hr00, hr11, hlin, hrank_empty, hov_eq, hov_ne⟩

/-! #### 1d. Impossibility of both decompositions being trivial (`main.tex:685`) -/

/-- Proposition (`\label{xor example}`, part 3, `main.tex:685`): for any ReLU network on `ℝ²`
identifying `(0, 0)` and `(1, 1)` at layer `l ≤ L`, `rankDecomposition` and `overlapDecomposition`
cannot both be empty (by `two_sources_repaired`). -/
theorem xor_not_both_trivial {L : ℕ} (hiddenWidth : Fin L → ℕ)
    (θ : (reluSpec (Fin.cons (α := fun _ ↦ ℕ) 2 hiddenWidth)).Parameters)
    (l : ℕ) (hl : l ≤ L)
    (heq : (reluSpec (Fin.cons (α := fun _ ↦ ℕ) 2 hiddenWidth)).evalPrefix
        θ ![0, 0] ⟨l, by omega⟩ =
      (reluSpec (Fin.cons (α := fun _ ↦ ℕ) 2 hiddenWidth)).evalPrefix
        θ ![1, 1] ⟨l, by omega⟩) :
    let width : Fin (L + 1) → ℕ := Fin.cons (α := fun _ ↦ ℕ) 2 hiddenWidth
    let f : xorPoints → Fin (width ⟨l, by omega⟩) → ℝ :=
      fun x ↦ (reluSpec width).evalPrefix θ x.1 ⟨l, by omega⟩
    let G : ((j : Fin l) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) → Set xorPoints :=
      fun J ↦ {x : xorPoints | x.1 ∈ globalCodewordSet (reluSpec width) θ l hl xorPoints J}
    ¬ (rankDecomposition width θ l hl xorPoints 2 = ∅ ∧ overlapDecomposition f G = ∅) := by
  intro width f G ⟨hR, hO⟩
  let x₀ : xorPoints := ⟨![0, 0], by simp [xorPoints]⟩
  let x₁ : xorPoints := ⟨![1, 1], by simp [xorPoints]⟩
  have hne : x₀ ≠ x₁ := fun h ↦ fin2_vec_ne_00_11 (congrArg Subtype.val h)
  have hmem : fiberClass f x₀ ∈ nonSingletonFiberPartition f :=
    mem_nonSingletonFiberPartition_iff.mpr ⟨x₀, x₁, hne, rfl, heq⟩
  have hsub := two_sources_repaired width θ l hl xorPoints hmem
  rcases hsub with hmemR | hmemO
  · have hmemR' : fiberClass f x₀ ∈ rankDecomposition width θ l hl xorPoints 2 := hmemR
    rw [hR] at hmemR'
    exact hmemR'
  · have hmemO' : fiberClass f x₀ ∈ overlapDecomposition f G := hmemO
    rw [hO] at hmemO'
    exact hmemO'

/-- Scalar-output corollary of `xor_not_both_trivial` (`main.tex:635, 685`): if a ReLU network
with `width 0 = 2` and scalar output `width (Fin.last L) = 1` satisfies
`realize θ ![0, 0] = realize θ ![1, 1]`, its rank and overlap decompositions at layer `L` cannot
both be empty. -/
theorem xor_realize_not_both_trivial {L : ℕ} (hiddenWidth : Fin L → ℕ)
    (θ : (reluSpec (Fin.cons (α := fun _ ↦ ℕ) 2 hiddenWidth)).Parameters)
    (hlast : (Fin.cons (α := fun _ ↦ ℕ) 2 hiddenWidth) (Fin.last L) = 1)
    (heq : (reluSpec (Fin.cons (α := fun _ ↦ ℕ) 2 hiddenWidth)).realize θ ![0, 0]
        ⟨0, by change 0 < Fin.cons (α := fun _ ↦ ℕ) 2 hiddenWidth (Fin.last L); rw [hlast]; omega⟩ =
      (reluSpec (Fin.cons (α := fun _ ↦ ℕ) 2 hiddenWidth)).realize θ ![1, 1]
        ⟨0, by change 0 < Fin.cons (α :=
          fun _ ↦ ℕ) 2 hiddenWidth (Fin.last L); rw [hlast]; omega⟩) :
    let width : Fin (L + 1) → ℕ := Fin.cons (α := fun _ ↦ ℕ) 2 hiddenWidth
    let f : xorPoints → Fin (width (Fin.last L)) → ℝ := fun x ↦ (reluSpec width).realize θ x.1
    let G : ((j : Fin L) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) → Set xorPoints :=
      fun J ↦ {x : xorPoints |
        x.1 ∈ globalCodewordSet (reluSpec width) θ L le_rfl xorPoints J}
    ¬ (rankDecomposition width θ L le_rfl xorPoints 2 = ∅ ∧ overlapDecomposition f G = ∅) := by
  intro width f G
  have hwl : width ⟨L, by omega⟩ = 1 := hlast
  have heval : (reluSpec width).evalPrefix θ ![0, 0] ⟨L, by omega⟩ =
      (reluSpec width).evalPrefix θ ![1, 1] ⟨L, by omega⟩ := by
    ext i
    have hi : i = ⟨0, by change 0 < width ⟨L, by omega⟩; rw [hwl]; omega⟩ := by
      refine Fin.ext ?_
      have hi_lt := i.isLt
      change i.val < width ⟨L, by omega⟩ at hi_lt
      rw [hwl] at hi_lt
      exact Nat.lt_one_iff.mp hi_lt
    rw [hi]
    have h0 : (reluSpec width).realize θ ![0, 0] =
        (reluSpec width).evalPrefix θ ![0, 0] ⟨L, by omega⟩ :=
      MLPSpec.realize_def _ θ _
    have h1 : (reluSpec width).realize θ ![1, 1] =
        (reluSpec width).evalPrefix θ ![1, 1] ⟨L, by omega⟩ :=
      MLPSpec.realize_def _ θ _
    rw [← congrFun h0 _, ← congrFun h1 _]
    exact heq
  have hf : f = fun x ↦
      (reluSpec (Fin.cons (α := fun _ ↦ ℕ) 2 hiddenWidth)).evalPrefix θ x.1 ⟨L, by omega⟩ := by
    funext x
    exact MLPSpec.realize_def _ θ x.1
  have h := xor_not_both_trivial hiddenWidth θ L le_rfl heval
  dsimp only [width, G]
  rw [hf]
  exact h

end XorExpressivity

end Papers.arxiv_2502_01360
