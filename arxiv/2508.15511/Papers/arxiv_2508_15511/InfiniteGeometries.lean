module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Mata, "Infinite convex geometries with
   lower semi-modularity and join semi-distributivity", arXiv:2508.15511,
   https://arxiv.org/abs/2508.15511. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Algebra.Lattice
public import PaperLib.ModelTheory.LinearOrder.DenseOrder
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2508_15511.ConvexGeometry
public import Papers.arxiv_2508_15511.ModelTheory
public import Papers.arxiv_2508_15511.LatticeTheory
public import Papers.arxiv_2508_15511.ChainConstruction
public import Papers.arxiv_2508_15511.ElementaryNonEquiv

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Join
import Mathlib.Basic.Real.Basic
import Mathlib.ModelTheory.Order

/-!
# Infinite Convex Geometries, `(JSD)`/`(LSM)` Failure, and Chain-Union Completion

Formalizes Section 7 (lines 397–420) of Adam Mata, *"Infinite convex geometries with lower
semi-modularity and join semi-distributivity"* (`arXiv:2508.15511`), inside
`namespace Papers.arxiv_2508_15511` using standard Lean axioms: unconditional `(LSM)` for
set-system convex geometries, the 2D Euclidean `(JSD)` counterexample, `(ℚ, max, min)` and
`(ℝ, max, min)` vs `ClosedSet (chainDownsets ℝ)`, `DoubledAtomNat`, Theorem 7.1 (with
constant-chain counterexamples and cofinally proper `Infinite` repairs), properness of the
chain-union subclass, and the `WithTop` completion `ClosedSet infiniteExampleGeometry`.

## Main declarations

- `ClosedSet.covBy_iff_exists_insert_infinite`, `isLowerModularLattice_closedSet_infinite`:
  unconditional `(LSM)` for arbitrary set-system convex geometries.
- `euclideanConvex2DFamily`, `isSetConvexGeometry_euclideanConvex2DFamily`,
  `not_isJoinSemidistributive_closedSet_euclideanConvex2DFamily`:
  2D Euclidean `(JSD)` counterexample.
- `not_covBy_of_denselyOrdered`, `real_models_convexGeometryLatticeTheory`,
  `rat_models_convexGeometryLatticeTheory`, `rat_elementarilyEquivalent_real_lattice`,
  `chainDownsets_real_has_covBy`: `(ℝ, max, min)` and `(ℚ, max, min)` vs
  `ClosedSet (chainDownsets ℝ)`.
- `DoubledAtomNat`, `stronglyCoatomic_doubledAtomNat`, `isJoinSemidistributive_doubledAtomNat`,
  `not_isLowerModularLattice_doubledAtomNat`, `not_orderIso_closedSet_doubledAtomNat`:
  Adaricheva–Nation doubled-atom lattice `((ω + 1)ᵈ × 2)`.
- `theorem71_chain_of_finite_convexGeometries`,
  `theorem71_substructure_chain_of_finite_convexGeometries`,
  `theorem71_constChain_not_infinite`, `theorem71_constSubstructure_not_infinite`,
  `theorem71_proper_chain_of_finite_convexGeometries`,
  `theorem71_proper_substructure_chain_of_finite_convexGeometries`,
  `not_nonempty_equiv_chainUnion_of_not_models_theory`, `not_exists_top_exampleChainDirectLimit`,
  `not_orderIso_closedSet_exampleChainDirectLimit`, `infiniteExampleGeometry`,
  `closedSet_infiniteExampleGeometry_orderIso_withTop`,
  `closedSet_infiniteExampleGeometry_models_convexGeometryLatticeTheory`: chain-union
  preservation, properness, top-lessness, and set-system completion.

## Source correspondence

In `Infinite-convex-geometries-with-lower-semi-modularity-and-join-semi-distributivity.tex`
(`arXiv:2508.15511`), Section 7 (lines 397–420):
- Lines 399–400 (`\cite{AGT}`): `euclideanConvex2DFamily`,
  `not_isJoinSemidistributive_closedSet_euclideanConvex2DFamily`.
- Lines 401–402 (`ℝ` and `ℚ`): `not_covBy_of_denselyOrdered`,
  `rat_elementarilyEquivalent_real_lattice`, `chainDownsets_real_has_covBy`.
- Lines 404–408 (`\cite{KiraJB-2}`): `DoubledAtomNat`, `stronglyCoatomic_doubledAtomNat`,
  `isJoinSemidistributive_doubledAtomNat`, `not_isLowerModularLattice_doubledAtomNat`,
  `not_orderIso_closedSet_doubledAtomNat`.
- Lines 409–419 (Theorem 7.1 & properness): `theorem71_chain_of_finite_convexGeometries`,
  `theorem71_substructure_chain_of_finite_convexGeometries`,
  `theorem71_constChain_not_infinite`, `theorem71_constSubstructure_not_infinite`,
  `theorem71_proper_chain_of_finite_convexGeometries`,
  `theorem71_proper_substructure_chain_of_finite_convexGeometries`,
  `not_nonempty_equiv_chainUnion_of_not_models_theory`,
  `not_orderIso_closedSet_exampleChainDirectLimit`,
  `closedSet_infiniteExampleGeometry_orderIso_withTop`,
  `closedSet_infiniteExampleGeometry_models_convexGeometryLatticeTheory`.

## Formalization Notes

- Section 7 (lines 401–402) describes `(ℝ, min, max)` as an infinite convex geometry with no
  cover among its closed sets. As lattices, `(ℝ, min, max)` and `(ℚ, min, max)` lack covers
  (`not_covBy_of_denselyOrdered`), satisfy `(JSD)` and vacuous `(LSM)`, and are elementarily
  equivalent (`rat_elementarilyEquivalent_real_lattice`); however `(ℝ, min, max)` is incomplete,
  whereas `ClosedSet (chainDownsets (inferInstance : LinearOrder ℝ))` has covers
  `⟨Set.Iio r, ...⟩ ⋖ ⟨Set.Iic r, ...⟩` (`chainDownsets_real_has_covBy`).
- Section 7, Theorem 7.1 (lines 411–419) writes non-strict embeddings
  `G₁ ↪ G₂ ↪ ...` without requiring cofinal properness, yet concludes that the union is an
  infinite convex geometry. Constant chains on `fin2ChainGeom` yield finite 3-element limits
  (`theorem71_constChain_not_infinite`, `theorem71_constSubstructure_not_infinite`), whereas
  cofinal non-surjectivity / strict growth yields `Infinite`
  (`theorem71_proper_chain_of_finite_convexGeometries`,
  `theorem71_proper_substructure_chain_of_finite_convexGeometries`). Moreover, the direct limit
  of a proper chain need not have a top element or be `OrderIso` to any `ClosedSet C`
  (`not_exists_top_exampleChainDirectLimit`, `not_orderIso_closedSet_exampleChainDirectLimit`),
  requiring `WithTop` completion (`closedSet_infiniteExampleGeometry_orderIso_withTop`).
-/

public section

namespace Papers.arxiv_2508_15511

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open FirstOrder.Lattice (latticeOfModel compatibleLatticeOfModel compatibleLatticeOfOps
  structureOfLattice)

/-! ### 1. Unconditional `(LSM)` for Infinite Set-System Convex Geometries -/

section UnconditionalLSM

/-- Cover characterization in `ClosedSet C` for any set-system convex geometry `C`:
`A ⋖ B` iff there exists `x ∉ A` with `(B : Set X) = insert x (A : Set X)`. -/
theorem ClosedSet.covBy_iff_exists_insert_infinite {X : Type*} {C : Set (Set X)}
    (hC : IsSetConvexGeometry C) {A B : ClosedSet C} :
    A ⋖ B ↔ ∃ x : X, x ∉ (A : Set X) ∧ (B : Set X) = insert x (A : Set X) := by
  refine ⟨fun hcov ↦ ?_, fun ⟨x, hxA, hBeq⟩ ↦ ?_⟩
  · obtain ⟨x, hxB, hxA⟩ := Set.exists_of_ssubset hcov.lt
    refine ⟨x, hxA, Set.Subset.antisymm (fun y hyB ↦ ?_) (Set.insert_subset hxB hcov.le)⟩
    by_cases hyA : y ∈ (A : Set X); · exact Set.mem_insert_of_mem x hyA
    by_contra hyx
    have sep (u v : X) (huB : u ∈ (B : Set X)) (_ : v ∈ (B : Set X)) (huA : u ∉ (A : Set X))
        {D : Set X} (hDC : D ∈ C) (hAD : (A : Set X) ⊆ D) (huD : u ∈ D) (hvD : v ∉ D) : False :=
      hcov.2 (c := ⟨(B : Set X) ∩ D, hC.inter_mem B.coe_mem hDC⟩)
        (ClosedSet.lt_iff_ssubset.mpr ⟨Set.subset_inter hcov.le hAD, fun h ↦ huA (h ⟨huB, huD⟩)⟩)
        (ClosedSet.lt_iff_ssubset.mpr ⟨Set.inter_subset_left, fun h ↦ hvD (h ‹_›).2⟩)
    obtain ⟨D, hDC, hAD, ⟨hxD, hyD⟩ | ⟨hxD, hyD⟩⟩ :=
      hC.exists_separating A.coe_mem hxA hyA fun h ↦ hyx (h ▸ Set.mem_insert x (A : Set X))
    exacts [sep x y hxB hyB hxA hDC hAD hxD hyD, sep y x hyB hxB hyA hDC hAD hyD hxD]
  · refine ⟨ClosedSet.lt_iff_ssubset.mpr (hBeq ▸ Set.ssubset_insert hxA), fun D hAD hDB ↦ ?_⟩
    obtain ⟨y, hyD, hyA⟩ := Set.exists_of_ssubset hAD
    rcases Set.mem_insert_iff.mp (hBeq ▸ hDB.le hyD : y ∈ insert x (A : Set X)) with rfl | h
    · exact hDB.not_ge (ClosedSet.le_iff_subset.mpr (hBeq ▸ Set.insert_subset hyD hAD.le))
    · exact hyA h

/-- **Unconditional `(LSM)`**: `ClosedSet C` of every set-system convex geometry `C` satisfies
`(LSM)`. -/
theorem isLowerModularLattice_closedSet_infinite {X : Type*} {C : Set (Set X)}
    [IsGroundedClosureSystem C] (hC : IsSetConvexGeometry C) :
    IsLowerModularLattice (ClosedSet C) where
  inf_covBy_of_covBy_sup {A B} hcov := by
    rw [ClosedSet.covBy_iff_exists_insert_infinite hC] at hcov ⊢
    obtain ⟨p, hpA, hSupEq⟩ := hcov
    refine ⟨p, fun hpAB ↦ hpA hpAB.1, ?_⟩
    have hBSubIns : (B : Set X) ⊆ insert p (A : Set X) := hSupEq ▸ (le_sup_right : B ≤ A ⊔ B)
    have hpB : p ∈ (B : Set X) := by_contra fun hpNotB ↦ hpA <|
      (hSupEq ▸ ClosedSet.le_iff_subset.mp (sup_le le_rfl (ClosedSet.le_iff_subset.mpr fun z hzB ↦
        (Set.mem_insert_iff.mp (hBSubIns hzB)).resolve_left fun hzp ↦ hpNotB (hzp ▸ hzB))))
        (Set.mem_insert p (A : Set X))
    ext z; simp only [ClosedSet.coe_inf, Set.mem_insert_iff, Set.mem_inter_iff]
    exact ⟨fun hzB ↦ (Set.mem_insert_iff.mp (hBSubIns hzB)).elim Or.inl
      fun hzA ↦ Or.inr ⟨hzA, hzB⟩, fun h ↦ h.elim (· ▸ hpB) And.right⟩

end UnconditionalLSM

/-! ### 2. Infinite Euclidean 2D Convex Geometry Failing `(JSD)` -/

section EuclideanCounterexample

/-- The family of all convex subsets of `ℝ × ℝ`. -/
def euclideanConvex2DFamily : Set (Set (ℝ × ℝ)) := {S : Set (ℝ × ℝ) | Convex ℝ S}
/-- Definitional unfolding of `euclideanConvex2DFamily`. -/
theorem euclideanConvex2DFamily_def :
    euclideanConvex2DFamily = {S : Set (ℝ × ℝ) | Convex ℝ S} := by rfl
/-- Membership in `euclideanConvex2DFamily` characterizes convex subsets of `ℝ × ℝ`. -/
@[simp, grind =] theorem mem_euclideanConvex2DFamily_iff {S : Set (ℝ × ℝ)} :
    S ∈ euclideanConvex2DFamily ↔ Convex ℝ S := Iff.rfl
/-- Canonical `IsGroundedClosureSystem` instance on `euclideanConvex2DFamily`. -/
instance instIsGroundedClosureSystemEuclideanConvex2DFamily :
    IsGroundedClosureSystem euclideanConvex2DFamily where
  univ_mem := convex_univ; sInter_mem _ hB := convex_sInter hB; empty_mem := convex_empty

private lemma convexityHull_euclideanConvex2DFamily_eq (S : Set (ℝ × ℝ)) :
    Set.convexityHull euclideanConvex2DFamily S = convexHull ℝ S :=
  Set.Subset.antisymm (Set.convexityHull_min (subset_convexHull ℝ S) (convex_convexHull ℝ S))
    (convexHull_min (Set.subset_convexityHull _ S)
      (instIsGroundedClosureSystemEuclideanConvex2DFamily.isClosureSystem.convexityHull_mem S))

/-- `euclideanConvex2DFamily` is a set-system convex geometry on `ℝ × ℝ`. -/
theorem isSetConvexGeometry_euclideanConvex2DFamily :
    IsSetConvexGeometry euclideanConvex2DFamily := by
  rw [isSetConvexGeometry_iff_isClosureSystem_and_hasAntiExchange]
  refine ⟨instIsGroundedClosureSystemEuclideanConvex2DFamily.isClosureSystem, convex_empty,
    fun K hK p q hpK hqK hpq hqIn hpIn ↦ ?_⟩
  rw [mem_euclideanConvex2DFamily_iff] at hK
  rw [convexityHull_euclideanConvex2DFamily_eq] at hqIn hpIn
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact hpq (convexHull_min (by simp) (convex_singleton q) hqIn)
  · rw [convexHull_insert (𝕜 := ℝ) hKne, hK.convexHull_eq, mem_convexJoin] at hqIn hpIn
    obtain ⟨_, hpa, k₁, hk₁, hqSeg⟩ := hqIn; obtain ⟨_, hqb, k₂, hk₂, hpSeg⟩ := hpIn
    rw [Set.mem_singleton_iff] at hpa hqb
    rw [hpa, segment_eq_image] at hqSeg; rw [hqb, segment_eq_image] at hpSeg
    obtain ⟨t, ht, hqt⟩ := hqSeg; obtain ⟨s, hs, hps⟩ := hpSeg; dsimp only at hqt hps
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h ↦
      hpq (by rw [← h, sub_zero, one_smul, zero_smul, add_zero] at hqt; exact hqt.symm)
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h ↦
      hpK (by rw [h, sub_self, zero_smul, one_smul, zero_add] at hqt; exact hqt ▸ hk₁)
    have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h ↦
      hpq (by rw [← h, sub_zero, one_smul, zero_smul, add_zero] at hps; exact hps)
    have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h ↦
      hqK (by rw [h, sub_self, zero_smul, one_smul, zero_add] at hps; exact hps ▸ hk₂)
    set w : ℝ := (1 - s) * t + s
    have hwPos : 0 < w := add_pos (mul_pos (sub_pos.mpr hs1) ht0) hs0
    have h1 : q = (1 - s) • ((1 - t) • q + t • k₁) + s • k₂ := by rw [hqt, hps]
    have hComb : w • q = ((1 - s) * t) • k₁ + s • k₂ := by
      rw [show w = 1 - (1 - s) * (1 - t) by dsimp [w]; ring, sub_smul, one_smul]
      ext <;> dsimp <;> [have := congrArg Prod.fst h1; have := congrArg Prod.snd h1] <;>
        dsimp at this <;> linarith
    have hqMem : q = (((1 - s) * t) / w) • k₁ + (s / w) • k₂ := by
      calc q = w⁻¹ • (w • q) := (inv_smul_smul₀ hwPos.ne' q).symm
        _ = (((1 - s) * t) / w) • k₁ + (s / w) • k₂ := by
            rw [hComb, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
    exact hqK (hqMem ▸ hK hk₁ hk₂
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hs1.le) ht0.le) hwPos.le)
      (div_nonneg hs0.le hwPos.le) (by rw [← add_div, div_self hwPos.ne']))

private lemma convex_comb_pos {a b x y : ℝ} (h0a : 0 ≤ a) (h0b : 0 ≤ b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < a * x + b * y := by
  rcases eq_or_lt_of_le h0a with rfl | ha
  · rw [zero_add] at hab; subst hab; simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg h0b hy.le)

/-- The closed-set lattice `ClosedSet euclideanConvex2DFamily` fails `(JSD)`. -/
theorem not_isJoinSemidistributive_closedSet_euclideanConvex2DFamily :
    ¬ IsJoinSemidistributive (ClosedSet euclideanConvex2DFamily) := by
  intro hJSD
  have hneg {a b x y : ℝ} (h0a : 0 ≤ a) (h0b : 0 ≤ b) (hab : a + b = 1) (hx : x < 0)
      (hy : y < 0) : a * x + b * y < 0 := by
    linarith [convex_comb_pos h0a h0b hab (neg_pos.mpr hx) (neg_pos.mpr hy)]
  let A : ClosedSet euclideanConvex2DFamily := ⟨{p : ℝ × ℝ | 0 < p.2},
    fun _ ha _ hb _ _ h0a h0b hab ↦ convex_comb_pos h0a h0b hab ha hb⟩
  let B : ClosedSet euclideanConvex2DFamily := ⟨{p : ℝ × ℝ | 0 < p.1 ∧ p.2 < 0},
    fun _ ha _ hb _ _ h0a h0b hab ↦
      ⟨convex_comb_pos h0a h0b hab ha.1 hb.1, hneg h0a h0b hab ha.2 hb.2⟩⟩
  let D : ClosedSet euclideanConvex2DFamily := ⟨{p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0},
    fun _ ha _ hb _ _ h0a h0b hab ↦
      ⟨hneg h0a h0b hab ha.1 hb.1, hneg h0a h0b hab ha.2 hb.2⟩⟩
  have hSupTop (X₀ : ClosedSet euclideanConvex2DFamily) (c : ℝ)
      (hc : ∀ v : ℝ, (c, -(|v| + 1)) ∈ (X₀ : Set (ℝ × ℝ))) : A ⊔ X₀ = ⊤ :=
    eq_top_iff.mpr fun ⟨u, v⟩ _ ↦ by
      have hp : (2 * u - c, 2 * v + |2 * v| + 1) ∈ ((A ⊔ X₀ : ClosedSet _) : Set (ℝ × ℝ)) :=
        (le_sup_left : A ≤ A ⊔ X₀) (show 0 < 2 * v + |2 * v| + 1 by linarith [neg_abs_le (2 * v)])
      have hq : (c, -(|2 * v| + 1)) ∈ ((A ⊔ X₀ : ClosedSet _) : Set (ℝ × ℝ)) :=
        (le_sup_right : X₀ ≤ A ⊔ X₀) (hc (2 * v))
      have hEq : (u, v) = (1 / 2 : ℝ) • (2 * u - c, 2 * v + |2 * v| + 1) +
          (1 / 2 : ℝ) • (c, -(|2 * v| + 1)) := by ext <;> dsimp <;> ring
      exact hEq ▸ (A ⊔ X₀).coe_mem hp hq (by norm_num) (by norm_num) (by norm_num)
  have hAB : A ⊔ B = ⊤ := hSupTop B 1 fun v ↦ ⟨by norm_num, by linarith [abs_nonneg v]⟩
  have hAD : A ⊔ D = ⊤ := hSupTop D (-1) fun v ↦ ⟨by norm_num, by linarith [abs_nonneg v]⟩
  have hBD : B ⊓ D = ⊥ := eq_bot_iff.mpr fun p ⟨hpB, hpD⟩ ↦ by
    change 0 < p.1 ∧ p.2 < 0 at hpB; change p.1 < 0 ∧ p.2 < 0 at hpD; linarith [hpB.1, hpD.1]
  have hRes := hJSD.sup_inf_eq (hAB.trans hAD.symm); rw [hBD, sup_bot_eq, hAB] at hRes
  have hMem : ((0, -1) : ℝ × ℝ) ∈ (A : Set (ℝ × ℝ)) := hRes ▸ Set.mem_univ _
  change 0 < (-1 : ℝ) at hMem; linarith

/-- `ClosedSet euclideanConvex2DFamily` does not model `convexGeometryLatticeTheory`. -/
theorem not_models_convexGeometryLatticeTheory_closedSet_euclideanConvex2DFamily :
    ¬ ClosedSet euclideanConvex2DFamily ⊨ convexGeometryLatticeTheory := fun hMod ↦
  not_isJoinSemidistributive_closedSet_euclideanConvex2DFamily
    ((models_convexGeometryLatticeTheory_iff_of_lattice _).mp hMod).1

end EuclideanCounterexample

/-! ### 3. Chain Lattices `ℝ` and `ℚ`: `(JSD)`, Vacuous `(LSM)`, and `ℚ ≅[Language.lattice] ℝ` -/

section RealAndRatChains

/-- In any densely ordered linear order, there are no covering pairs `x ⋖ y`. -/
theorem not_covBy_of_denselyOrdered {α : Type*} [LinearOrder α] [DenselyOrdered α]
    (x y : α) : ¬ x ⋖ y := fun h ↦ let ⟨_, hxz, hzy⟩ := exists_between h.lt; h.2 hxz hzy
/-- Any lattice with no covering pairs satisfies `(LSM)` vacuously. -/
theorem isLowerModularLattice_of_no_covBy {L : Type*} [Lattice L]
    (h : ∀ x y : L, ¬ x ⋖ y) : IsLowerModularLattice L := ⟨fun {a _} hcov ↦ absurd hcov (h a _)⟩
/-- `ℝ` satisfies `(LSM)` vacuously because it has no covers. -/
theorem isLowerModularLattice_real : IsLowerModularLattice ℝ :=
  isLowerModularLattice_of_no_covBy not_covBy_of_denselyOrdered
/-- `ℚ` satisfies `(LSM)` vacuously because it has no covers. -/
theorem isLowerModularLattice_rat : IsLowerModularLattice ℚ :=
  isLowerModularLattice_of_no_covBy not_covBy_of_denselyOrdered
/-- `(ℝ, max, min)` models `convexGeometryLatticeTheory`. -/
theorem real_models_convexGeometryLatticeTheory :
    @FirstOrder.Language.Theory.Model Language.lattice ℝ
      (structureOfLattice ℝ) convexGeometryLatticeTheory :=
  let _ := compatibleLatticeOfOps ℝ
  (models_convexGeometryLatticeTheory_iff_of_lattice ℝ).mpr
    ⟨isJoinSemidistributive_of_distribLattice ℝ, isLowerModularLattice_real⟩
/-- `(ℚ, max, min)` models `convexGeometryLatticeTheory`. -/
theorem rat_models_convexGeometryLatticeTheory :
    @FirstOrder.Language.Theory.Model Language.lattice ℚ
      (structureOfLattice ℚ) convexGeometryLatticeTheory :=
  let _ := compatibleLatticeOfOps ℚ
  (models_convexGeometryLatticeTheory_iff_of_lattice ℚ).mpr
    ⟨isJoinSemidistributive_of_distribLattice ℚ, isLowerModularLattice_rat⟩

private def latticeTermSize {β : Type*} : Language.lattice.Term β → ℕ
  | .var _ => 1
  | .func (l := 2) .sup ts | .func (l := 2) .inf ts =>
      1 + latticeTermSize (ts 0) + latticeTermSize (ts 1)

/-- Translation of `t₁ ≤ t₂` between `Language.lattice`-terms into a quantifier-free
`Language.order.BoundedFormula`, valid on linear orders via `⊔ = max` and `⊓ = min`. -/
def latticeTermLeToOrder {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.lattice.Term (α ⊕ Fin n)) : Language.order.BoundedFormula α n :=
  match t₁, t₂ with
  | .var x, .var y => (Term.var x : Language.order.Term (α ⊕ Fin n)).le (Term.var y)
  | .func (l := 2) .sup ts, t₂ => latticeTermLeToOrder (ts 0) t₂ ⊓ latticeTermLeToOrder (ts 1) t₂
  | .func (l := 2) .inf ts, t₂ => latticeTermLeToOrder (ts 0) t₂ ⊔ latticeTermLeToOrder (ts 1) t₂
  | .var x, .func (l := 2) .sup ts =>
      latticeTermLeToOrder (.var x) (ts 0) ⊔ latticeTermLeToOrder (.var x) (ts 1)
  | .var x, .func (l := 2) .inf ts =>
      latticeTermLeToOrder (.var x) (ts 0) ⊓ latticeTermLeToOrder (.var x) (ts 1)
termination_by latticeTermSize t₁ + latticeTermSize t₂
decreasing_by all_goals (simp only [latticeTermSize]; omega)

@[simp, grind =] theorem latticeTermLeToOrder_var_var {α : Type*} {n : ℕ} (x y : α ⊕ Fin n) :
    latticeTermLeToOrder (.var x) (.var y) =
      (Term.var x : Language.order.Term (α ⊕ Fin n)).le (Term.var y) := by
  rw [latticeTermLeToOrder]
@[simp, grind =] theorem latticeTermLeToOrder_sup_left {α : Type*} {n : ℕ}
    (ts : Fin 2 → Language.lattice.Term (α ⊕ Fin n)) (t₂ : Language.lattice.Term (α ⊕ Fin n)) :
    latticeTermLeToOrder (.func (l := 2) .sup ts) t₂ =
      latticeTermLeToOrder (ts 0) t₂ ⊓ latticeTermLeToOrder (ts 1) t₂ := by
  rw [latticeTermLeToOrder]
@[simp, grind =] theorem latticeTermLeToOrder_inf_left {α : Type*} {n : ℕ}
    (ts : Fin 2 → Language.lattice.Term (α ⊕ Fin n)) (t₂ : Language.lattice.Term (α ⊕ Fin n)) :
    latticeTermLeToOrder (.func (l := 2) .inf ts) t₂ =
      latticeTermLeToOrder (ts 0) t₂ ⊔ latticeTermLeToOrder (ts 1) t₂ := by
  rw [latticeTermLeToOrder]
@[simp, grind =] theorem latticeTermLeToOrder_var_sup {α : Type*} {n : ℕ} (x : α ⊕ Fin n)
    (ts : Fin 2 → Language.lattice.Term (α ⊕ Fin n)) :
    latticeTermLeToOrder (.var x) (.func (l := 2) .sup ts) =
      latticeTermLeToOrder (.var x) (ts 0) ⊔ latticeTermLeToOrder (.var x) (ts 1) := by
  rw [latticeTermLeToOrder]
@[simp, grind =] theorem latticeTermLeToOrder_var_inf {α : Type*} {n : ℕ} (x : α ⊕ Fin n)
    (ts : Fin 2 → Language.lattice.Term (α ⊕ Fin n)) :
    latticeTermLeToOrder (.var x) (.func (l := 2) .inf ts) =
      latticeTermLeToOrder (.var x) (ts 0) ⊓ latticeTermLeToOrder (.var x) (ts 1) := by
  rw [latticeTermLeToOrder]

/-- Realizing `latticeTermLeToOrder t₁ t₂` in any compatible linear order agrees with `≤`. -/
theorem realize_latticeTermLeToOrder {M : Type*} [LinearOrder M]
    [Language.order.Structure M] [OrderedStructure Language.order M]
    [FirstOrder.Lattice.CompatibleLattice M] {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.lattice.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (latticeTermLeToOrder t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) ≤ t₂.realize (Sum.elim v xs) := by
  match t₁, t₂ with
  | .var x, .var y => simp [Term.realize_le]
  | .func (l := 2) .sup ts, t₂ =>
      rw [latticeTermLeToOrder_sup_left, BoundedFormula.realize_inf, realize_latticeTermLeToOrder,
        realize_latticeTermLeToOrder, (Term.realize_func _ _ _).trans
        (FirstOrder.Lattice.funMap_sup _), sup_le_iff]
  | .func (l := 2) .inf ts, t₂ =>
      rw [latticeTermLeToOrder_inf_left, BoundedFormula.realize_sup, realize_latticeTermLeToOrder,
        realize_latticeTermLeToOrder, (Term.realize_func _ _ _).trans
        (FirstOrder.Lattice.funMap_inf _), inf_le_iff]
  | .var x, .func (l := 2) .sup ts =>
      rw [latticeTermLeToOrder_var_sup, BoundedFormula.realize_sup, realize_latticeTermLeToOrder,
        realize_latticeTermLeToOrder, (Term.realize_func _ _ _).trans
        (FirstOrder.Lattice.funMap_sup _), le_sup_iff]
  | .var x, .func (l := 2) .inf ts =>
      rw [latticeTermLeToOrder_var_inf, BoundedFormula.realize_inf, realize_latticeTermLeToOrder,
        realize_latticeTermLeToOrder, (Term.realize_func _ _ _).trans
        (FirstOrder.Lattice.funMap_inf _), le_inf_iff]
termination_by latticeTermSize t₁ + latticeTermSize t₂
decreasing_by all_goals (simp only [latticeTermSize]; omega)

/-- Syntactic translation of `Language.lattice.BoundedFormula` to
`Language.order.BoundedFormula` preserving realization on every compatible linear order. -/
def latticeToOrderBoundedFormula {α : Type*} :
    ∀ {n : ℕ}, Language.lattice.BoundedFormula α n → Language.order.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => latticeTermLeToOrder t₁ t₂ ⊓ latticeTermLeToOrder t₂ t₁
  | _, .rel r _ => nomatch r
  | _, .imp φ₁ φ₂ => latticeToOrderBoundedFormula φ₁ ⟹ latticeToOrderBoundedFormula φ₂
  | _, .all φ => (latticeToOrderBoundedFormula φ).all

@[simp, grind =] theorem latticeToOrderBoundedFormula_falsum {α : Type*} {n : ℕ} :
    latticeToOrderBoundedFormula (.falsum : Language.lattice.BoundedFormula α n) = .falsum := by
  rw [latticeToOrderBoundedFormula.eq_def]
@[simp, grind =] theorem latticeToOrderBoundedFormula_equal {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.lattice.Term (α ⊕ Fin n)) :
    latticeToOrderBoundedFormula (BoundedFormula.equal t₁ t₂) =
      latticeTermLeToOrder t₁ t₂ ⊓ latticeTermLeToOrder t₂ t₁ := by
  rw [latticeToOrderBoundedFormula.eq_def]
@[simp, grind =] theorem latticeToOrderBoundedFormula_imp {α : Type*} {n : ℕ}
    (φ₁ φ₂ : Language.lattice.BoundedFormula α n) :
    latticeToOrderBoundedFormula (φ₁ ⟹ φ₂) =
      latticeToOrderBoundedFormula φ₁ ⟹ latticeToOrderBoundedFormula φ₂ := by
  rw [latticeToOrderBoundedFormula.eq_def]
@[simp, grind =] theorem latticeToOrderBoundedFormula_all {α : Type*} {n : ℕ}
    (φ : Language.lattice.BoundedFormula α (n + 1)) :
    latticeToOrderBoundedFormula φ.all = (latticeToOrderBoundedFormula φ).all := by
  rw [latticeToOrderBoundedFormula.eq_def]

/-- Syntactic translation of a `Language.lattice.Sentence` into `Language.order.Sentence`. -/
abbrev latticeToOrderSentence (σ : Language.lattice.Sentence) : Language.order.Sentence :=
  latticeToOrderBoundedFormula σ
/-- Definitional unfolding of `latticeToOrderSentence`. -/
theorem latticeToOrderSentence_def (σ : Language.lattice.Sentence) :
    latticeToOrderSentence σ = latticeToOrderBoundedFormula σ := by rfl

/-- Realization equivalence for `latticeToOrderBoundedFormula` in any compatible linear order. -/
theorem realize_latticeToOrderBoundedFormula {M : Type*} [LinearOrder M]
    [Language.order.Structure M] [OrderedStructure Language.order M]
    [FirstOrder.Lattice.CompatibleLattice M] {α : Type*} :
    ∀ {n : ℕ} (φ : Language.lattice.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      (latticeToOrderBoundedFormula φ).Realize v xs ↔ φ.Realize v xs
  | _, .falsum, _, _ => by rw [latticeToOrderBoundedFormula_falsum]; rfl
  | _, .equal t₁ t₂, v, xs => by
      rw [latticeToOrderBoundedFormula_equal, BoundedFormula.realize_inf,
        realize_latticeTermLeToOrder, realize_latticeTermLeToOrder]
      exact le_antisymm_iff.symm.trans (BoundedFormula.realize_bdEqual t₁ t₂).symm
  | _, .rel r _, _, _ => nomatch r
  | _, .imp φ₁ φ₂, v, xs => by
      simp [realize_latticeToOrderBoundedFormula φ₁, realize_latticeToOrderBoundedFormula φ₂]
  | _, .all φ, v, xs => by simp [BoundedFormula.realize_all, realize_latticeToOrderBoundedFormula φ]

/-- Realization equivalence for `latticeToOrderSentence` in any compatible linear order. -/
theorem realize_latticeToOrderSentence {M : Type*} [LinearOrder M]
    [Language.order.Structure M] [OrderedStructure Language.order M]
    [FirstOrder.Lattice.CompatibleLattice M] (σ : Language.lattice.Sentence) :
    M ⊨ latticeToOrderSentence σ ↔ M ⊨ σ :=
  realize_latticeToOrderBoundedFormula σ _ _

/-- Elementary equivalence `(ℚ, max, min) ≅[Language.lattice] (ℝ, max, min)`. -/
theorem rat_elementarilyEquivalent_real_lattice :
    @FirstOrder.Language.ElementarilyEquivalent Language.lattice ℚ ℝ
      (structureOfLattice ℚ) (structureOfLattice ℝ) := by
  let _ := orderStructure ℚ; let _ := orderStructure ℝ
  let _ := compatibleLatticeOfOps ℚ; let _ := compatibleLatticeOfOps ℝ
  rw [elementarilyEquivalent_iff_completeTheory]; ext σ; simp only [Language.mem_completeTheory]
  exact (realize_latticeToOrderSentence σ).symm.trans
    ((Rat.elementaryEmbeddingRealOrder.elementarilyEquivalent.realize_sentence
      (latticeToOrderSentence σ)).trans (realize_latticeToOrderSentence σ))

/-- The family `chainDownsets l` of downsets of any linear order `l` on `α` is a set-system
convex geometry. -/
theorem isSetConvexGeometry_chainDownsets {α : Type*} (l : LinearOrder α) :
    IsSetConvexGeometry (chainDownsets l) := by
  refine ⟨empty_mem_chainDownsets l, fun _ hBC _ _ hba ha _ hSB ↦ hBC hSB hba (ha _ hSB),
    fun A hA x y hxA hyA hxy ↦ ?_⟩
  let _ : LinearOrder α := l
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨{z | l.lt z y}, iio_mem_chainDownsets l y, fun z hz ↦ by_contra fun hn ↦
      hyA (hA (le_of_not_gt hn) hz), .inl ⟨h, lt_irrefl y⟩⟩
  · exact ⟨{z | l.lt z x}, iio_mem_chainDownsets l x, fun z hz ↦ by_contra fun hn ↦
      hxA (hA (le_of_not_gt hn) hz), .inr ⟨lt_irrefl x, h⟩⟩

/-- `chainDownsets (inferInstance : LinearOrder ℝ)` is an infinite set-system convex geometry. -/
theorem isSetConvexGeometry_chainDownsets_real :
    IsSetConvexGeometry (chainDownsets (inferInstance : LinearOrder ℝ)) :=
  isSetConvexGeometry_chainDownsets (inferInstance : LinearOrder ℝ)

/-- Unlike `(ℝ, min, max)`, `ClosedSet (chainDownsets (inferInstance : LinearOrder ℝ))` DOES
have covering pairs `⟨Set.Iio r, ...⟩ ⋖ ⟨Set.Iic r, ...⟩` for every `r : ℝ`. -/
theorem chainDownsets_real_has_covBy (r : ℝ) :
    (⟨Set.Iio r, Set.Iio_def r ▸ iio_mem_chainDownsets _ r⟩ :
        ClosedSet (chainDownsets (inferInstance : LinearOrder ℝ))) ⋖
      ⟨Set.Iic r, Set.Iic_def r ▸ iic_mem_chainDownsets _ r⟩ := by
  rw [ClosedSet.covBy_iff_exists_insert_infinite isSetConvexGeometry_chainDownsets_real]
  refine ⟨r, Set.notMem_Iio.mpr le_rfl, ?_⟩; rw [ClosedSet.coe_mk, ClosedSet.coe_mk]
  ext x; simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_Iio, le_iff_lt_or_eq, or_comm]

end RealAndRatChains

/-! ### 4. Adaricheva–Nation Doubled-Atom Lattice `((ω + 1)ᵈ × 2)` with Atom Doubled -/

section DoubledAtom

/-- The Adaricheva–Nation doubled-atom lattice `((ω + 1)ᵈ × 2)` with its unique atom
`(OrderDual.toDual ⊤, true)` doubled into `⟨none⟩ < ⟨some (OrderDual.toDual ⊤, true)⟩`. -/
@[ext] structure DoubledAtomNat : Type where
  /-- Underlying `Option` value; `none` is the doubled element below `(toDual ⊤, true)`. -/
  val : Option ((WithTop ℕ)ᵒᵈ × Bool)

/-- Base atom `(OrderDual.toDual ⊤, true)` of `(WithTop ℕ)ᵒᵈ × Bool` doubled in `DoubledAtomNat`. -/
abbrev doubledAtomBase : (WithTop ℕ)ᵒᵈ × Bool := (OrderDual.toDual ⊤, true)
/-- Definitional unfolding of `doubledAtomBase`. -/
theorem doubledAtomBase_def : doubledAtomBase = (OrderDual.toDual (⊤ : WithTop ℕ), true) := by rfl
/-- Projection of `DoubledAtomNat` onto `(WithTop ℕ)ᵒᵈ × Bool`. -/
@[expose] def DoubledAtomNat.proj (x : DoubledAtomNat) : (WithTop ℕ)ᵒᵈ × Bool :=
  x.val.getD doubledAtomBase
/-- Definitional unfolding of `DoubledAtomNat.proj`. -/
theorem DoubledAtomNat.proj_def (x : DoubledAtomNat) :
    x.proj = x.val.getD (OrderDual.toDual ⊤, true) := by rfl
@[simp, grind =] theorem DoubledAtomNat.proj_none :
    DoubledAtomNat.proj ⟨none⟩ = (OrderDual.toDual ⊤, true) := by rfl
@[simp, grind =] theorem DoubledAtomNat.proj_some (z : (WithTop ℕ)ᵒᵈ × Bool) :
    DoubledAtomNat.proj ⟨some z⟩ = z := by rfl

private lemma DoubledAtomNat.eq_of_proj_eq {x y : DoubledAtomNat}
    (h : x.proj = y.proj) (hne : x.proj ≠ doubledAtomBase) : x = y := by
  rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩
  · rfl
  · exact absurd DoubledAtomNat.proj_none hne
  · exact absurd (h.trans DoubledAtomNat.proj_none) hne
  · exact congrArg (DoubledAtomNat.mk ∘ some) h

private lemma DoubledAtomNat.eq_some_of_proj {w : DoubledAtomNat} {a : (WithTop ℕ)ᵒᵈ} {b : Bool}
    (h1 : w.proj.1 = a) (h2 : w.proj.2 = b) (hne : w.proj ≠ doubledAtomBase) :
    w = ⟨some (a, b)⟩ :=
  DoubledAtomNat.eq_of_proj_eq (by rw [DoubledAtomNat.proj_some]; exact Prod.ext h1 h2) hne

private lemma DoubledAtomNat.proj_eq_base_iff (x : DoubledAtomNat) :
    x.proj = doubledAtomBase ↔ x = ⟨none⟩ ∨ x = ⟨some doubledAtomBase⟩ := by
  rcases x with ⟨_ | _⟩ <;> simp [DoubledAtomNat.proj_def]

/-- Order on `DoubledAtomNat`: `x.proj ≤ y.proj` excluding `⟨some (toDual ⊤, true)⟩ ≤ ⟨none⟩`. -/
instance instLEDoubledAtomNat : LE DoubledAtomNat where
  le x y := x.proj ≤ y.proj ∧ ¬ (x = ⟨some (OrderDual.toDual ⊤, true)⟩ ∧ y = ⟨none⟩)

/-- Characterization of `≤` on `DoubledAtomNat`. -/
theorem DoubledAtomNat.le_iff {x y : DoubledAtomNat} :
    x ≤ y ↔ x.proj ≤ y.proj ∧ ¬ (x = ⟨some (OrderDual.toDual ⊤, true)⟩ ∧ y = ⟨none⟩) := Iff.rfl

/-- Partial order instance on `DoubledAtomNat`. -/
instance instPartialOrderDoubledAtomNat : PartialOrder DoubledAtomNat where
  __ := instLEDoubledAtomNat
  le_refl x := ⟨le_rfl, fun ⟨h1, h2⟩ ↦ by cases h1.symm.trans h2⟩
  le_trans _ y _ hxy hyz := ⟨hxy.1.trans hyz.1, fun ⟨hx, hz⟩ ↦ by
    subst hx hz
    rcases (DoubledAtomNat.proj_eq_base_iff y).mp (le_antisymm hyz.1 hxy.1) with rfl | rfl
    exacts [hxy.2 ⟨rfl, rfl⟩, hyz.2 ⟨rfl, rfl⟩]⟩
  le_antisymm x y hxy hyx := by
    have hp := le_antisymm hxy.1 hyx.1
    by_cases hbase : x.proj = doubledAtomBase
    · rcases (DoubledAtomNat.proj_eq_base_iff x).mp hbase with rfl | rfl <;>
        rcases (DoubledAtomNat.proj_eq_base_iff y).mp (hp.symm.trans hbase) with rfl | rfl <;>
        simp_all [DoubledAtomNat.le_iff]
    · exact DoubledAtomNat.eq_of_proj_eq hp hbase

/-- Inverse constructor from `(WithTop ℕ)ᵒᵈ × Bool` into `DoubledAtomNat`. -/
@[expose] noncomputable def DoubledAtomNat.ofProj (p : (WithTop ℕ)ᵒᵈ × Bool)
    (useSome : Prop) : DoubledAtomNat :=
  let _ := Classical.propDecidable useSome
  if p = doubledAtomBase then if useSome then ⟨some doubledAtomBase⟩ else ⟨none⟩ else ⟨some p⟩

/-- Definitional unfolding of `DoubledAtomNat.ofProj`. -/
theorem DoubledAtomNat.ofProj_def (p : (WithTop ℕ)ᵒᵈ × Bool) (useSome : Prop) :
    DoubledAtomNat.ofProj p useSome = let _ := Classical.propDecidable useSome
      if p = doubledAtomBase then if useSome then ⟨some doubledAtomBase⟩ else ⟨none⟩
      else ⟨some p⟩ := by rfl

private lemma DoubledAtomNat.ofProj_proj (p : (WithTop ℕ)ᵒᵈ × Bool) (P : Prop) :
    (DoubledAtomNat.ofProj p P).proj = p := by
  classical
  dsimp only [DoubledAtomNat.ofProj]; split_ifs with hp <;> simp [hp]

private lemma DoubledAtomNat.le_ofProj {x : DoubledAtomNat} {p : (WithTop ℕ)ᵒᵈ × Bool} {P : Prop}
    (h1 : x.proj ≤ p) (h2 : p = doubledAtomBase → x = ⟨some doubledAtomBase⟩ → P) :
    x ≤ DoubledAtomNat.ofProj p P := by
  classical
  dsimp only [DoubledAtomNat.ofProj]
  split_ifs with hp hP <;> simp_all [DoubledAtomNat.le_iff, doubledAtomBase]

private lemma DoubledAtomNat.ofProj_le {p : (WithTop ℕ)ᵒᵈ × Bool} {P : Prop} {z : DoubledAtomNat}
    (h1 : p ≤ z.proj) (h2 : p = doubledAtomBase → P → z ≠ ⟨none⟩) :
    DoubledAtomNat.ofProj p P ≤ z := by
  classical
  dsimp only [DoubledAtomNat.ofProj]
  split_ifs with hp hP <;> simp_all [DoubledAtomNat.le_iff, doubledAtomBase]

/-- Complete lattice instance on `DoubledAtomNat`. -/
noncomputable instance instCompleteLatticeDoubledAtomNat : CompleteLattice DoubledAtomNat where
  __ := instPartialOrderDoubledAtomNat
  sup x y := DoubledAtomNat.ofProj (x.proj ⊔ y.proj)
    (x = ⟨some doubledAtomBase⟩ ∨ y = ⟨some doubledAtomBase⟩)
  le_sup_left _ _ := by exact DoubledAtomNat.le_ofProj le_sup_left fun _ h ↦ .inl h
  le_sup_right _ _ := by exact DoubledAtomNat.le_ofProj le_sup_right fun _ h ↦ .inr h
  sup_le _ _ _ hxz hyz := by
    exact DoubledAtomNat.ofProj_le (sup_le hxz.1 hyz.1)
      fun _ hxy hz ↦ hxy.elim (fun hx ↦ hxz.2 ⟨hx, hz⟩) (fun hy ↦ hyz.2 ⟨hy, hz⟩)
  inf x y := DoubledAtomNat.ofProj (x.proj ⊓ y.proj) (x ≠ ⟨none⟩ ∧ y ≠ ⟨none⟩)
  inf_le_left _ _ := by exact DoubledAtomNat.ofProj_le inf_le_left fun _ ⟨h, _⟩ ↦ h
  inf_le_right _ _ := by exact DoubledAtomNat.ofProj_le inf_le_right fun _ ⟨_, h⟩ ↦ h
  le_inf _ _ _ hxy hxz := by
    exact DoubledAtomNat.le_ofProj (le_inf hxy.1 hxz.1)
      fun _ hx ↦ ⟨fun hy ↦ hxy.2 ⟨hx, hy⟩, fun hz ↦ hxz.2 ⟨hx, hz⟩⟩
  sSup S := DoubledAtomNat.ofProj (sSup (DoubledAtomNat.proj '' S)) (⟨some doubledAtomBase⟩ ∈ S)
  isLUB_sSup _ := by
    exact ⟨fun _ hx ↦ DoubledAtomNat.le_ofProj (le_sSup ⟨_, hx, rfl⟩) fun _ h ↦ h ▸ hx,
      fun _ hz ↦ DoubledAtomNat.ofProj_le (sSup_le fun _ ⟨_, hx, h⟩ ↦ h ▸ (hz hx).1)
        fun _ hm hz0 ↦ (hz hm).2 ⟨rfl, hz0⟩⟩
  sInf S := DoubledAtomNat.ofProj (sInf (DoubledAtomNat.proj '' S)) (⟨none⟩ ∉ S)
  isGLB_sInf _ := by
    exact ⟨fun _ hx ↦ DoubledAtomNat.ofProj_le (sInf_le ⟨_, hx, rfl⟩) fun _ hn h ↦ hn (h ▸ hx),
      fun _ hz ↦ DoubledAtomNat.le_ofProj (le_sInf fun _ ⟨_, hx, h⟩ ↦ h ▸ (hz hx).1)
        fun _ hEq ↦ by_contra fun hn ↦ (hz (of_not_not hn)).2 ⟨hEq, rfl⟩⟩
  top := ⟨some (OrderDual.toDual (0 : WithTop ℕ), true)⟩
  le_top x := ⟨⟨WithTop.recTopCoe (C := fun t : WithTop ℕ ↦ (0 : WithTop ℕ) ≤ t) le_top
    (fun _ ↦ WithTop.coe_le_coe.mpr (Nat.zero_le _)) (OrderDual.ofDual x.proj.1),
    Bool.le_true _⟩, fun ⟨_, h⟩ ↦ by cases h⟩
  bot := ⟨some (OrderDual.toDual ⊤, false)⟩
  bot_le x := ⟨⟨le_top (a := OrderDual.ofDual x.proj.1), Bool.false_le _⟩, fun ⟨h1, _⟩ ↦
    absurd (congrArg (Prod.snd ∘ DoubledAtomNat.proj) h1) (by simp)⟩

@[simp, grind =] theorem DoubledAtomNat.proj_sup (x y : DoubledAtomNat) :
    (x ⊔ y).proj = x.proj ⊔ y.proj := DoubledAtomNat.ofProj_proj _ _
@[simp, grind =] theorem DoubledAtomNat.proj_inf (x y : DoubledAtomNat) :
    (x ⊓ y).proj = x.proj ⊓ y.proj := DoubledAtomNat.ofProj_proj _ _
@[simp, grind =] theorem DoubledAtomNat.bot_eq :
    (⊥ : DoubledAtomNat) = ⟨some (OrderDual.toDual ⊤, false)⟩ := rfl
@[simp, grind =] theorem DoubledAtomNat.top_eq :
    (⊤ : DoubledAtomNat) = ⟨some (OrderDual.toDual (0 : WithTop ℕ), true)⟩ := rfl

private lemma DoubledAtomNat.lt_iff_proj_lt_or {x y : DoubledAtomNat} :
    x < y ↔ x.proj < y.proj ∨ (x = ⟨none⟩ ∧ y = ⟨some doubledAtomBase⟩) := by
  rw [lt_iff_le_not_ge, DoubledAtomNat.le_iff, DoubledAtomNat.le_iff]
  refine ⟨fun ⟨⟨hxy, _⟩, hyx⟩ ↦ ?_, ?_⟩
  · rcases lt_or_eq_of_le hxy with hlt | heq; · exact .inl hlt
    have hbase : x.proj = doubledAtomBase := by_contra fun hnb ↦ hyx
      ⟨heq.symm.le, fun ⟨_, hx0⟩ ↦ hnb (by rw [hx0, DoubledAtomNat.proj_none])⟩
    right; rcases (DoubledAtomNat.proj_eq_base_iff x).mp hbase with rfl | rfl <;>
      rcases (DoubledAtomNat.proj_eq_base_iff y).mp (heq.symm.trans hbase) with rfl | rfl <;>
      simp_all
  · rintro (hlt | ⟨rfl, rfl⟩)
    · exact ⟨⟨hlt.le, fun ⟨h1, h2⟩ ↦ hlt.ne (by simp [h1, h2])⟩, fun h ↦ hlt.not_ge h.1⟩
    · exact ⟨⟨le_rfl, fun ⟨h1, _⟩ ↦ by cases h1⟩, fun h ↦ h.2 ⟨rfl, rfl⟩⟩

private lemma DoubledAtomNat.le_base_linear {x y : DoubledAtomNat}
    (hx : x.proj ≤ doubledAtomBase) (hy : y.proj ≤ doubledAtomBase) : x ≤ y ∨ y ≤ x := by
  have hmem (z : DoubledAtomNat) (hz : z.proj ≤ doubledAtomBase) :
      z = ⊥ ∨ z = ⟨none⟩ ∨ z = ⟨some doubledAtomBase⟩ := by
    have h1 : z.proj.1 = OrderDual.toDual ⊤ := le_antisymm hz.1 bot_le
    rcases hz2 : z.proj.2 with _ | _
    · exact .inl (DoubledAtomNat.eq_some_of_proj h1 hz2 (fun h ↦ by simp [h] at hz2))
    · exact .inr ((DoubledAtomNat.proj_eq_base_iff z).mp (Prod.ext h1 hz2))
  rcases hmem x hx with rfl | rfl | rfl <;> rcases hmem y hy with rfl | rfl | rfl
  exacts [.inl le_rfl, .inl bot_le, .inl bot_le, .inr bot_le, .inl le_rfl,
    .inl ⟨le_rfl, fun ⟨h, _⟩ ↦ by cases h⟩, .inr bot_le,
    .inr ⟨le_rfl, fun ⟨h, _⟩ ↦ by cases h⟩, .inl le_rfl]

private lemma doubledAtom_covBy_step (n : ℕ) (b₀ : Bool) :
    (⟨some (OrderDual.toDual ((n + 1 : ℕ) : WithTop ℕ), b₀)⟩ : DoubledAtomNat) ⋖
      ⟨some (OrderDual.toDual (n : WithTop ℕ), b₀)⟩ := by
  refine ⟨DoubledAtomNat.lt_iff_proj_lt_or.mpr (.inl (Prod.lt_iff.mpr (.inl
    ⟨OrderDual.toDual_lt_toDual.mpr (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)), le_rfl⟩))),
    fun w hcw hwv ↦ ?_⟩
  rcases w with ⟨_ | ⟨d, bw⟩⟩
  · exact not_le_of_gt (WithTop.coe_lt_top (n + 1)) (OrderDual.toDual_le_toDual.mp hcw.le.1.1)
  · obtain rfl : bw = b₀ := le_antisymm hwv.le.1.2 hcw.le.1.2
    refine WithTop.recTopCoe (C := fun t ↦ (t : WithTop ℕ) ≤ n + 1 → (n : WithTop ℕ) ≤ t →
        (⟨some (OrderDual.toDual ((n + 1 : ℕ) : WithTop ℕ), bw)⟩ : DoubledAtomNat) <
          ⟨some (OrderDual.toDual t, bw)⟩ →
        (⟨some (OrderDual.toDual t, bw)⟩ : DoubledAtomNat) <
          ⟨some (OrderDual.toDual (n : WithTop ℕ), bw)⟩ → False)
      (fun h1 _ _ _ ↦ not_le_of_gt (WithTop.coe_lt_top (n + 1)) h1)
      (fun k h1 h2 hlt1 hlt2 ↦ by
        have hnk : n ≤ k := WithTop.coe_le_coe.mp h2
        have hkn : k ≤ n + 1 := WithTop.coe_le_coe.mp h1
        rcases (by omega : k = n ∨ k = n + 1) with rfl | rfl
        exacts [hlt2.ne rfl, hlt1.ne rfl])
      (OrderDual.ofDual d) hcw.le.1.1 hwv.le.1.1 hcw hwv

private lemma doubledAtom_covBy_bool (n : ℕ) :
    (⟨some (OrderDual.toDual (n : WithTop ℕ), false)⟩ : DoubledAtomNat) ⋖
      ⟨some (OrderDual.toDual (n : WithTop ℕ), true)⟩ := by
  refine ⟨DoubledAtomNat.lt_iff_proj_lt_or.mpr (.inl (Prod.lt_iff.mpr (.inr ⟨le_rfl, by simp⟩))),
    fun w hcw hwv ↦ ?_⟩
  have h1eq : w.proj.1 = OrderDual.toDual (n : WithTop ℕ) := le_antisymm hwv.le.1.1 hcw.le.1.1
  rcases w with ⟨_ | ⟨d, bw⟩⟩
  · exact WithTop.coe_ne_top (OrderDual.toDual.injective h1eq).symm
  · obtain rfl : d = OrderDual.toDual (n : WithTop ℕ) := h1eq
    rcases bw with _ | _ <;> [exact hcw.ne rfl; exact hwv.ne rfl]

/-- `DoubledAtomNat` is strongly coatomic: every strict interval `[u, v]` contains `c ⋖ v`. -/
theorem stronglyCoatomic_doubledAtomNat :
    ∀ u v : DoubledAtomNat, u < v → ∃ c : DoubledAtomNat, u ≤ c ∧ c ⋖ v := by
  intro u v huv
  rcases v with ⟨_ | ⟨d, b⟩⟩
  · have hproj (w : DoubledAtomNat) (hw : w < ⟨none⟩) : w = ⊥ := by
      rcases DoubledAtomNat.lt_iff_proj_lt_or.mp hw with hlt | ⟨_, hEq⟩
      · have h1 : w.proj.1 = OrderDual.toDual ⊤ := le_antisymm hlt.le.1 bot_le
        have h2 : w.proj.2 = false := Bool.eq_false_of_ne_true fun ht ↦ hlt.ne (Prod.ext h1 ht)
        exact DoubledAtomNat.eq_some_of_proj h1 h2 (fun h ↦ by simp [h] at h2)
      · exact absurd hEq (by simp)
    exact ⟨⊥, (hproj u huv).le, ⟨DoubledAtomNat.lt_iff_proj_lt_or.mpr (.inl (Prod.lt_iff.mpr
      (.inr ⟨by rw [DoubledAtomNat.bot_eq]; exact le_rfl, by simp⟩))),
      fun w hbw hwv ↦ hbw.ne (hproj w hwv).symm⟩⟩
  · refine WithTop.recTopCoe (C := fun t : WithTop ℕ ↦
        ∀ (b : Bool), u < ⟨some (OrderDual.toDual t, b)⟩ →
          ∃ c : DoubledAtomNat, u ≤ c ∧ c ⋖ ⟨some (OrderDual.toDual t, b)⟩)
      (fun b huv ↦ ?_) (fun n b huv ↦ ?_) (OrderDual.ofDual d) b huv
    · rcases b with _ | _
      · exact absurd huv (not_lt_of_ge (bot_le : ⊥ ≤ u))
      · refine ⟨⟨none⟩, ?_, ⟨DoubledAtomNat.lt_iff_proj_lt_or.mpr (.inr ⟨rfl, rfl⟩),
            fun w hnw hwv ↦ ?_⟩⟩
        · rcases DoubledAtomNat.lt_iff_proj_lt_or.mp huv with hlt | ⟨rfl, _⟩
          exacts [⟨hlt.le, fun ⟨hEq, _⟩ ↦ hlt.ne (by simp [hEq])⟩, le_rfl]
        · exact ((DoubledAtomNat.proj_eq_base_iff w).mp (le_antisymm
            ((DoubledAtomNat.lt_iff_proj_lt_or.mp hwv).elim (·.le) fun ⟨h, _⟩ ↦ by simp [h])
            hnw.1.1)).elim hnw.ne.symm hwv.ne
    · have hsucc_le : ∀ {t : WithTop ℕ},
          (n : WithTop ℕ) < t → ((n + 1 : ℕ) : WithTop ℕ) ≤ t := fun {t} ↦
        WithTop.recTopCoe (C := fun t ↦ (n : WithTop ℕ) < t → ((n + 1 : ℕ) : WithTop ℕ) ≤ t)
          (fun _ ↦ le_top) (fun _ hnm ↦ WithTop.coe_le_coe.mpr
            (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hnm))) t
      have hstep (hb : u.proj.2 = b) (huv' : u < ⟨some (OrderDual.toDual (n : WithTop ℕ), b)⟩) :
          u ≤ ⟨some (OrderDual.toDual ((n + 1 : ℕ) : WithTop ℕ), b)⟩ := by
        rcases DoubledAtomNat.lt_iff_proj_lt_or.mp huv' with hlt | ⟨_, hEq⟩
        · have h1lt := (Prod.lt_iff.mp hlt).elim (·.1) fun ⟨_, h2lt⟩ ↦ by simp [hb] at h2lt
          exact ⟨⟨OrderDual.le_toDual.mpr (hsucc_le (OrderDual.lt_toDual.mp h1lt)),
            by simp [hb]⟩, fun ⟨_, h2⟩ ↦ by cases h2⟩
        · exact absurd (congrArg (Prod.fst ∘ DoubledAtomNat.proj) hEq)
            (fun h ↦ WithTop.coe_ne_top (OrderDual.toDual.injective h))
      rcases b with _ | _
      · refine ⟨⟨some (OrderDual.toDual ((n + 1 : ℕ) : WithTop ℕ), false)⟩,
          hstep (Bool.eq_false_of_ne_true fun ht ↦ ?_) huv, doubledAtom_covBy_step n false⟩
        have hle := huv.le.1.2; rw [ht, DoubledAtomNat.proj_some] at hle
        exact absurd (le_antisymm hle (Bool.false_le _)) Bool.false_ne_true.symm
      · by_cases hu2 : u.proj.2 = false
        · exact ⟨⟨some (OrderDual.toDual (n : WithTop ℕ), false)⟩,
            ⟨⟨huv.le.1.1, by simp [hu2]⟩, fun ⟨_, h2⟩ ↦ by cases h2⟩, doubledAtom_covBy_bool n⟩
        · exact ⟨⟨some (OrderDual.toDual ((n + 1 : ℕ) : WithTop ℕ), true)⟩,
            hstep (Bool.eq_true_of_not_eq_false hu2) huv, doubledAtom_covBy_step n true⟩

/-- `DoubledAtomNat` is coatomic (`IsCoatomic`). -/
theorem isCoatomic_doubledAtomNat : IsCoatomic DoubledAtomNat :=
  ⟨fun b ↦ (eq_or_lt_of_le (le_top : b ≤ ⊤)).elim Or.inl fun hlt ↦
    let ⟨c, hbc, hcov⟩ := stronglyCoatomic_doubledAtomNat b ⊤ hlt; Or.inr ⟨c, hcov.isCoatom, hbc⟩⟩

/-- `DoubledAtomNat` satisfies `(JSD)` (`IsJoinSemidistributive`). -/
theorem isJoinSemidistributive_doubledAtomNat : IsJoinSemidistributive DoubledAtomNat := by
  rw [isJoinSemidistributive_iff_sup_inf_eq]; intro x y z hEq
  have hProj : x.proj ⊔ y.proj = x.proj ⊔ z.proj := by
    simpa only [DoubledAtomNat.proj_sup] using congrArg DoubledAtomNat.proj hEq
  have hProjEq : (x ⊔ (y ⊓ z)).proj = (x ⊔ y).proj := by
    simpa only [DoubledAtomNat.proj_sup, DoubledAtomNat.proj_inf] using
      (isJoinSemidistributive_of_distribLattice ((WithTop ℕ)ᵒᵈ × Bool)).sup_inf_eq hProj
  by_cases hbase : (x ⊔ y).proj = doubledAtomBase
  · have hy : y.proj ≤ doubledAtomBase := hbase ▸ DoubledAtomNat.proj_sup x y ▸ le_sup_right
    have hz : z.proj ≤ doubledAtomBase := by
      rw [← hbase, DoubledAtomNat.proj_sup, hProj]; exact le_sup_right
    rcases DoubledAtomNat.le_base_linear hy hz with hyz | hzy
    · rw [inf_eq_left.mpr hyz]
    · rw [inf_eq_right.mpr hzy, hEq]
  · exact DoubledAtomNat.eq_of_proj_eq hProjEq fun h ↦ hbase (hProjEq ▸ h)

/-- `DoubledAtomNat` fails `(LSM)`: `x ⋖ x ⊔ y = ⊤`, while `x ⊓ y = ⊥ < ⟨none⟩ < y`. -/
theorem not_isLowerModularLattice_doubledAtomNat : ¬ IsLowerModularLattice DoubledAtomNat := by
  intro hLSM
  let x : DoubledAtomNat := ⟨some (OrderDual.toDual (0 : WithTop ℕ), false)⟩
  let y : DoubledAtomNat := ⟨some (OrderDual.toDual ⊤, true)⟩
  have hsup : x ⊔ y = ⊤ := DoubledAtomNat.eq_of_proj_eq (by
      simp only [DoubledAtomNat.proj_sup, DoubledAtomNat.top_eq, DoubledAtomNat.proj_some, x, y]
      ext <;> simp [OrderDual.toDual_top]) fun h ↦
    WithTop.coe_ne_top (OrderDual.toDual.injective (congrArg Prod.fst h))
  have hinf : x ⊓ y = ⊥ := DoubledAtomNat.eq_of_proj_eq (by
      simp only [DoubledAtomNat.proj_inf, DoubledAtomNat.bot_eq, DoubledAtomNat.proj_some, x, y]
      ext <;> simp [OrderDual.toDual_top]) fun h ↦ by
    have h2 := congrArg Prod.snd h; simp [x, y] at h2
  have hcov : x ⋖ x ⊔ y := by
    rw [hsup, DoubledAtomNat.top_eq, ← WithTop.coe_zero]; exact doubledAtom_covBy_bool 0
  exact (hinf ▸ hLSM.inf_covBy_of_covBy_sup hcov).2 (c := ⟨none⟩)
    (DoubledAtomNat.lt_iff_proj_lt_or.mpr (.inl (Prod.lt_iff.mpr (.inr
      ⟨by rw [DoubledAtomNat.bot_eq]; exact le_rfl, by rw [DoubledAtomNat.bot_eq]; simp⟩))))
    (DoubledAtomNat.lt_iff_proj_lt_or.mpr (.inr ⟨rfl, rfl⟩))

/-- `DoubledAtomNat` does not model `convexGeometryLatticeTheory`. -/
theorem not_models_convexGeometryLatticeTheory_doubledAtomNat :
    let _ := structureOfLattice DoubledAtomNat
    ¬ DoubledAtomNat ⊨ convexGeometryLatticeTheory := by
  intro _ hMod; let _ := compatibleLatticeOfOps DoubledAtomNat
  exact not_isLowerModularLattice_doubledAtomNat
    ((models_convexGeometryLatticeTheory_iff_of_lattice DoubledAtomNat).mp hMod).2

/-- `DoubledAtomNat` is not order-isomorphic to `ClosedSet C` for any set-system convex
geometry `C` (finite or infinite). -/
theorem not_orderIso_closedSet_doubledAtomNat {X : Type*} {C : Set (Set X)}
    [IsGroundedClosureSystem C] (hC : IsSetConvexGeometry C) :
    IsEmpty (DoubledAtomNat ≃o ClosedSet C) :=
  ⟨fun e ↦ not_isLowerModularLattice_doubledAtomNat
    ((isLowerModularLattice_iff_of_orderIso e).mpr (isLowerModularLattice_closedSet_infinite hC))⟩

end DoubledAtom

/-! ### 5. Theorem 7.1, Properness, Top-lessness, and Set-System Completion -/

section Theorem71AndInfiniteExample

private lemma latticeEmb_le_iff {L₁ L₂ : Type*} [_root_.Lattice L₁] [_root_.Lattice L₂]
    [FirstOrder.Lattice.CompatibleLattice L₁] [FirstOrder.Lattice.CompatibleLattice L₂]
    (f : L₁ ↪[Language.lattice] L₂) {a b : L₁} : f a ≤ f b ↔ a ≤ b := by
  let h := Language.latticeEmbeddingEquiv L₁ L₂ f
  change h.1 a ≤ h.1 b ↔ a ≤ b; rw [← sup_eq_right, ← map_sup, h.2.eq_iff, sup_eq_right]

private lemma latticeEmb_lt_iff {L₁ L₂ : Type*} [_root_.Lattice L₁] [_root_.Lattice L₂]
    [FirstOrder.Lattice.CompatibleLattice L₁] [FirstOrder.Lattice.CompatibleLattice L₂]
    (f : L₁ ↪[Language.lattice] L₂) {a b : L₁} : f a < f b ↔ a < b := by
  simp only [lt_iff_le_not_ge, latticeEmb_le_iff]

/-- Chain-union preservation for finite convex geometries: the direct limit of any `ℕ`-indexed
directed system of closed-set lattices of finite convex geometries models
`convexGeometryLatticeTheory` and satisfies `(JSD)` and `(LSM)`. -/
theorem theorem71_chain_of_finite_convexGeometries
    (X : ℕ → Type*) [∀ i, Finite (X i)] (G : ∀ i, SetConvexGeometry (X i))
    (f : ∀ i j, i ≤ j → (G i).ClosedSet ↪[Language.lattice] (G j).ClosedSet)
    [DirectedSystem (fun i ↦ (G i).ClosedSet) (fun i j hij ↦ f i j hij)] :
    Language.DirectLimit (fun i ↦ (G i).ClosedSet) f ⊨ convexGeometryLatticeTheory ∧
      ∃ (_ : Language.DirectLimit (fun i ↦ (G i).ClosedSet) f ⊨ Theory.lattice),
        let _ := latticeOfModel (Language.DirectLimit (fun i ↦ (G i).ClosedSet) f)
        IsJoinSemidistributive (Language.DirectLimit (fun i ↦ (G i).ClosedSet) f) ∧
          IsLowerModularLattice (Language.DirectLimit (fun i ↦ (G i).ClosedSet) f) :=
  have _ : ∀ i, (G i).ClosedSet ⊨ convexGeometryLatticeTheory :=
    fun i ↦ closedSet_models_convexGeometryLatticeTheory (G i)
  ⟨directLimit_models_convexGeometryLatticeTheory _ f, directLimit_lattice_jsd_lsm _ f⟩

/-- Substructure-chain preservation for finite convex geometries: the union `⨆ i, S i` of any
`ℕ`-chain of substructures, each isomorphic to `G.ClosedSet` for finite `G`, models
`convexGeometryLatticeTheory` and satisfies `(JSD)` and `(LSM)`. -/
theorem theorem71_substructure_chain_of_finite_convexGeometries {M : Type*}
    [Language.lattice.Structure M] (S : ℕ →o Language.lattice.Substructure M)
    (hFin : ∀ i, ∃ (X : Type*) (_ : Finite X) (G : SetConvexGeometry X),
      Nonempty (S i ≃[Language.lattice] G.ClosedSet)) :
    (⨆ i, S i : Language.lattice.Substructure M) ⊨ convexGeometryLatticeTheory ∧
      ∃ (_ : (⨆ i, S i : Language.lattice.Substructure M) ⊨ Theory.lattice),
        let _ := latticeOfModel (⨆ i, S i : Language.lattice.Substructure M)
        IsJoinSemidistributive (⨆ i, S i : Language.lattice.Substructure M) ∧
          IsLowerModularLattice (⨆ i, S i : Language.lattice.Substructure M) :=
  have _ : ∀ i, S i ⊨ convexGeometryLatticeTheory := fun i ↦
    let ⟨_, _, G, ⟨e⟩⟩ := hFin i
    have _ := closedSet_models_convexGeometryLatticeTheory G; StrongHomClass.theory_model e.symm
  ⟨iSup_chain_models_convexGeometryLatticeTheory S, iSup_chain_lattice_jsd_lsm S⟩

/-- Constant-chain counterexample showing that without cofinally proper embeddings, a direct limit
of finite convex-geometry lattices need not be infinite (`fin2ChainGeom` yields cardinality 3). -/
theorem theorem71_constChain_not_infinite :
    let X : ℕ → Type := fun _ ↦ Fin 2
    let G : ∀ i, SetConvexGeometry (X i) := fun _ ↦ fin2ChainGeom
    let f : ∀ i j, i ≤ j → (G i).ClosedSet ↪[Language.lattice] (G j).ClosedSet :=
      fun _ _ _ ↦ Language.Embedding.refl Language.lattice fin2ChainGeom.ClosedSet
    let _ : DirectedSystem (fun i ↦ (G i).ClosedSet) (fun i j hij ↦ f i j hij) :=
      { map_self := fun _ _ ↦ rfl, map_map := fun _ _ _ _ _ _ ↦ rfl }
    (∀ i, Finite (X i)) ∧
      ¬ Infinite (Language.DirectLimit (fun i ↦ (G i).ClosedSet) f) := by
  intro X G f _
  refine ⟨fun _ ↦ inferInstance, fun hInf ↦ ?_⟩
  let g : Language.DirectLimit (fun i ↦ (G i).ClosedSet) f ↪[Language.lattice]
      fin2ChainGeom.ClosedSet :=
    Language.DirectLimit.lift Language.lattice ℕ (fun i ↦ (G i).ClosedSet) f
      (fun _ ↦ Language.Embedding.refl Language.lattice fin2ChainGeom.ClosedSet)
      (fun _ _ _ _ ↦ rfl)
  exact (Finite.of_injective g g.injective).not_infinite hInf

/-- Constant substructure-chain counterexample showing that without strict growth `S i < S j`,
the union `⨆ i, S i` of finite convex-geometry substructures need not be infinite. -/
theorem theorem71_constSubstructure_not_infinite :
    let S : ℕ →o Language.lattice.Substructure fin2ChainGeom.ClosedSet :=
      OrderHom.const ℕ (⊤ : Language.lattice.Substructure fin2ChainGeom.ClosedSet)
    (∀ i, ∃ (X : Type) (_ : Finite X) (G : SetConvexGeometry X),
      Nonempty (S i ≃[Language.lattice] G.ClosedSet)) ∧
      ¬ Infinite (⨆ i, S i : Language.lattice.Substructure fin2ChainGeom.ClosedSet) := by
  intro S
  refine ⟨fun _ ↦ ⟨Fin 2, inferInstance, fin2ChainGeom, ⟨Substructure.topEquiv⟩⟩, fun hInf ↦ ?_⟩
  exact (Finite.of_injective (Subtype.val :
      (⨆ i, S i : Language.lattice.Substructure fin2ChainGeom.ClosedSet) → fin2ChainGeom.ClosedSet)
    Subtype.val_injective).not_infinite hInf

/-- Direct-limit chain theorem under cofinally proper embeddings: the direct limit of an
`ℕ`-indexed directed system of closed-set lattices of finite convex geometries with cofinally
non-surjective embeddings is infinite, models `convexGeometryLatticeTheory`, and satisfies `(JSD)`
and `(LSM)`. -/
theorem theorem71_proper_chain_of_finite_convexGeometries
    (X : ℕ → Type*) [∀ i, Finite (X i)] (G : ∀ i, SetConvexGeometry (X i))
    (f : ∀ i j, i ≤ j → (G i).ClosedSet ↪[Language.lattice] (G j).ClosedSet)
    [DirectedSystem (fun i ↦ (G i).ClosedSet) (fun i j hij ↦ f i j hij)]
    (hProper : ∀ i, ∃ j, ∃ hij : i ≤ j, ¬ Function.Surjective (f i j hij)) :
    Infinite (Language.DirectLimit (fun i ↦ (G i).ClosedSet) f) ∧
      Language.DirectLimit (fun i ↦ (G i).ClosedSet) f ⊨ convexGeometryLatticeTheory ∧
      ∃ (_ : Language.DirectLimit (fun i ↦ (G i).ClosedSet) f ⊨ Theory.lattice),
        let _ := latticeOfModel (Language.DirectLimit (fun i ↦ (G i).ClosedSet) f)
        IsJoinSemidistributive (Language.DirectLimit (fun i ↦ (G i).ClosedSet) f) ∧
          IsLowerModularLattice (Language.DirectLimit (fun i ↦ (G i).ClosedSet) f) := by
  refine ⟨?_, theorem71_chain_of_finite_convexGeometries X G f⟩
  by_contra hNotInf
  rw [not_infinite_iff_finite] at hNotInf
  let _ := hNotInf
  let step : ℕ → ℕ := fun i ↦ (hProper i).choose
  have hStep : ∀ i, ∃ hij : i ≤ step i, ¬ Function.Surjective (f i (step i) hij) :=
    fun i ↦ (hProper i).choose_spec
  let seq : ℕ → ℕ := Nat.rec 0 (fun _ k ↦ step k)
  have hGrow : ∀ n : ℕ, n + 1 ≤ Nat.card (G (seq n)).ClosedSet := fun n ↦ by
    induction n with
    | zero =>
      have : Nonempty (G (seq 0)).ClosedSet := ⟨⊥⟩
      exact Nat.card_pos
    | succ n ih =>
      obtain ⟨hij, hns⟩ := hStep (seq n)
      obtain ⟨y, hy⟩ : ∃ y, y ∉ Set.range (f (seq n) (step (seq n)) hij) := by
        simpa [Set.mem_range, Function.Surjective] using hns
      let _ : Fintype (G (seq n)).ClosedSet := Fintype.ofFinite _
      let _ : Fintype (G (seq (n + 1))).ClosedSet := Fintype.ofFinite _
      have hLt : Fintype.card (G (seq n)).ClosedSet < Fintype.card (G (seq (n + 1))).ClosedSet :=
        Fintype.card_lt_of_injective_of_notMem (f (seq n) (step (seq n)) hij)
          (f (seq n) (step (seq n)) hij).injective hy
      simpa only [Nat.card_eq_fintype_card] using Nat.succ_le_of_lt (Nat.lt_of_le_of_lt
        (by simpa only [Nat.card_eq_fintype_card] using ih) hLt)
  let N := Nat.card (Language.DirectLimit (fun i ↦ (G i).ClosedSet) f)
  have hLe : Nat.card (G (seq N)).ClosedSet ≤ N :=
    Nat.card_le_card_of_injective
      (Language.DirectLimit.of Language.lattice ℕ (fun i ↦ (G i).ClosedSet) f (seq N))
      (Language.DirectLimit.of Language.lattice ℕ (fun i ↦ (G i).ClosedSet) f (seq N)).injective
  have := (hGrow N).trans hLe
  omega

/-- Substructure-chain theorem under cofinal strict growth: if
`S : ℕ →o Language.lattice.Substructure M` is a cofinally strictly increasing chain of finite
convex-geometry lattices, then `⨆ i, S i` is infinite, models `convexGeometryLatticeTheory`, and
satisfies `(JSD)` and `(LSM)`. -/
theorem theorem71_proper_substructure_chain_of_finite_convexGeometries {M : Type*}
    [Language.lattice.Structure M] (S : ℕ →o Language.lattice.Substructure M)
    (hFin : ∀ i, ∃ (X : Type*) (_ : Finite X) (G : SetConvexGeometry X),
      Nonempty (S i ≃[Language.lattice] G.ClosedSet))
    (hProper : ∀ i, ∃ j, i ≤ j ∧ S i < S j) :
    Infinite (⨆ i, S i : Language.lattice.Substructure M) ∧
      (⨆ i, S i : Language.lattice.Substructure M) ⊨ convexGeometryLatticeTheory ∧
      ∃ (_ : (⨆ i, S i : Language.lattice.Substructure M) ⊨ Theory.lattice),
        let _ := latticeOfModel (⨆ i, S i : Language.lattice.Substructure M)
        IsJoinSemidistributive (⨆ i, S i : Language.lattice.Substructure M) ∧
          IsLowerModularLattice (⨆ i, S i : Language.lattice.Substructure M) := by
  refine ⟨?_, theorem71_substructure_chain_of_finite_convexGeometries S hFin⟩
  let step : ℕ → ℕ := fun i ↦ (hProper i).choose
  have hStep : ∀ i, i ≤ step i ∧ S i < S (step i) := fun i ↦ (hProper i).choose_spec
  let seq : ℕ → ℕ := Nat.rec 0 (fun _ k ↦ step k)
  have hSeqMono : StrictMono (fun n ↦ S (seq n)) :=
    strictMono_nat_of_lt_succ fun n ↦ (hStep (seq n)).2
  let pts : ∀ n : ℕ, M :=
    fun n ↦ (IsConcreteLE.exists_of_lt (hSeqMono (Nat.lt_succ_self n))).choose
  have hPtsMem : ∀ n, pts n ∈ S (seq (n + 1)) ∧ pts n ∉ S (seq n) :=
    fun n ↦ (IsConcreteLE.exists_of_lt (hSeqMono (Nat.lt_succ_self n))).choose_spec
  let g : ℕ → (⨆ i, S i : Language.lattice.Substructure M) :=
    fun n ↦ ⟨pts n, le_iSup S (seq (n + 1)) (hPtsMem n).1⟩
  refine Infinite.of_injective g fun m n hmn ↦ ?_
  have hEq : pts m = pts n := congrArg Subtype.val hmn
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hMem : pts m ∈ S (seq n) := (hSeqMono.monotone (Nat.succ_le_of_lt h)) (hPtsMem m).1
    exact (hPtsMem n).2 (hEq ▸ hMem)
  · have hMem : pts n ∈ S (seq m) := (hSeqMono.monotone (Nat.succ_le_of_lt h)) (hPtsMem n).1
    exact (hPtsMem m).2 (hEq.symm ▸ hMem)

/-- The direct limit `exampleChainDirectLimit` models `convexGeometryLatticeTheory`. -/
theorem exampleChainDirectLimit_models_convexGeometryLatticeTheory :
    exampleChainDirectLimit ⊨ convexGeometryLatticeTheory :=
  have _ : ∀ i, ClosedSet (exampleChainFamily i) ⊨ convexGeometryLatticeTheory := fun i ↦
    closedSet_models_convexGeometryLatticeTheory ⟨_, isSetConvexGeometry_exampleChainFamily i⟩
  directLimit_models_convexGeometryLatticeTheory _ exampleChainEmb

/-- `exampleChainDirectLimit` is a lattice satisfying `(JSD)` and `(LSM)`. -/
theorem exampleChainDirectLimit_jsd_lsm :
    ∃ (_ : exampleChainDirectLimit ⊨ Theory.lattice),
      let _ := latticeOfModel exampleChainDirectLimit
      IsJoinSemidistributive exampleChainDirectLimit ∧
        IsLowerModularLattice exampleChainDirectLimit :=
  have _ := exampleChainDirectLimit_models_convexGeometryLatticeTheory
  (models_convexGeometryLatticeTheory_iff exampleChainDirectLimit).mp inferInstance

/-- `exampleChainDirectLimit` has a genuine covering pair `⊥ ⋖ {0}` (unlike `ℝ` and `ℚ`). -/
theorem exampleChainDirectLimit_has_covBy :
    have _ := exampleChainDirectLimit_models_lattice
    let _ := latticeOfModel exampleChainDirectLimit
    (exampleChainDirectLimitOf 0 ⊥ : exampleChainDirectLimit) ⋖
      exampleChainDirectLimitOf 0 ⟨{0}, mem_exampleG1_iff.mpr (Or.inr (Or.inl rfl))⟩ := by
  have _ := exampleChainDirectLimit_models_lattice
  let _ := latticeOfModel exampleChainDirectLimit
  let _ := compatibleLatticeOfModel exampleChainDirectLimit
  let s₀ : ClosedSet exampleG1 := ⟨{0}, mem_exampleG1_iff.mpr (Or.inr (Or.inl rfl))⟩
  have hBotLt : (⊥ : ClosedSet exampleG1) < s₀ := ClosedSet.lt_iff_ssubset.mpr
    ⟨Set.empty_subset _, fun h ↦ absurd (h (Set.mem_singleton 0)) (Set.notMem_empty 0)⟩
  refine ⟨(latticeEmb_lt_iff (exampleChainDirectLimitOf 0)).mpr hBotLt, fun w haw hwb ↦ ?_⟩
  obtain ⟨j, W, rfl⟩ := Language.DirectLimit.exists_of w
  have hLift (A : ClosedSet exampleG1) : exampleChainDirectLimitOf 0 A =
      exampleChainDirectLimitOf j (exampleChainEmb 0 j (Nat.zero_le j) A) := by
    simp_rw [exampleChainDirectLimitOf_apply, Language.DirectLimit.of_f]
  rw [← exampleChainDirectLimitOf_apply] at haw hwb
  rw [hLift ⊥, latticeEmb_lt_iff] at haw; rw [hLift s₀, latticeEmb_lt_iff] at hwb
  obtain ⟨x, hxW, _⟩ := Set.exists_of_ssubset (ClosedSet.lt_iff_ssubset.mp haw)
  have hxS := (ClosedSet.lt_iff_ssubset.mp hwb).le hxW
  rw [exampleChainEmb_apply] at hxS; obtain ⟨y, hy, rfl⟩ := hxS
  rcases Set.mem_singleton_iff.mp hy with rfl
  exact (ClosedSet.lt_iff_ssubset.mp hwb).not_subset <| by
    rw [exampleChainEmb_apply]; exact Set.image_subset_iff.mpr fun z hz ↦ hz ▸ hxW

/-- Properness of the chain-union subclass: no structure refuting `convexGeometryLatticeTheory` is
`Language.lattice`-isomorphic to any direct limit of finite convex geometries. -/
theorem not_nonempty_equiv_chainUnion_of_not_models_theory
    {L : Type*} [Language.lattice.Structure L] (hNot : ¬ L ⊨ convexGeometryLatticeTheory)
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (X : ι → Type*) [∀ i, Finite (X i)] (G : ∀ i, SetConvexGeometry (X i))
    (f : ∀ i j, i ≤ j → (G i).ClosedSet ↪[Language.lattice] (G j).ClosedSet)
    [DirectedSystem (fun i ↦ (G i).ClosedSet) (fun i j hij ↦ f i j hij)] :
    IsEmpty (L ≃[Language.lattice] Language.DirectLimit (fun i ↦ (G i).ClosedSet) f) :=
  ⟨fun e ↦ hNot <|
    have _ : ∀ i, (G i).ClosedSet ⊨ convexGeometryLatticeTheory :=
      fun i ↦ closedSet_models_convexGeometryLatticeTheory (G i)
    have _ := directLimit_models_convexGeometryLatticeTheory _ f
    StrongHomClass.theory_model e.symm⟩

/-- Substructure-chain version of `not_nonempty_equiv_chainUnion_of_not_models_theory`. -/
theorem not_nonempty_equiv_substructureChain_of_not_models_theory
    {L : Type*} [Language.lattice.Structure L] (hNot : ¬ L ⊨ convexGeometryLatticeTheory)
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {M : Type*}
    [Language.lattice.Structure M] (S : ι →o Language.lattice.Substructure M)
    (hFin : ∀ i, ∃ (X : Type*) (_ : Finite X) (G : SetConvexGeometry X),
      Nonempty (S i ≃[Language.lattice] G.ClosedSet)) :
    IsEmpty (L ≃[Language.lattice] (⨆ i, S i : Language.lattice.Substructure M)) :=
  ⟨fun e ↦ hNot <|
    have _ : ∀ i, S i ⊨ convexGeometryLatticeTheory := fun i ↦
      let ⟨_, _, G, ⟨eᵢ⟩⟩ := hFin i
      have _ := closedSet_models_convexGeometryLatticeTheory G; StrongHomClass.theory_model eᵢ.symm
    have _ := iSup_chain_models_convexGeometryLatticeTheory S
    StrongHomClass.theory_model e.symm⟩

/-- `ClosedSet euclideanConvex2DFamily` is not isomorphic to any chain union of finite convex
geometries. -/
theorem not_equiv_chainUnion_euclideanConvex2DFamily
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (X : ι → Type*) [∀ i, Finite (X i)] (G : ∀ i, SetConvexGeometry (X i))
    (f : ∀ i j, i ≤ j → (G i).ClosedSet ↪[Language.lattice] (G j).ClosedSet)
    [DirectedSystem (fun i ↦ (G i).ClosedSet) (fun i j hij ↦ f i j hij)] :
    IsEmpty (ClosedSet euclideanConvex2DFamily ≃[Language.lattice]
      Language.DirectLimit (fun i ↦ (G i).ClosedSet) f) :=
  not_nonempty_equiv_chainUnion_of_not_models_theory
    not_models_convexGeometryLatticeTheory_closedSet_euclideanConvex2DFamily X G f

/-- `DoubledAtomNat` is not isomorphic to any chain union of finite convex geometries. -/
theorem not_equiv_chainUnion_doubledAtomNat
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (X : ι → Type*) [∀ i, Finite (X i)] (G : ∀ i, SetConvexGeometry (X i))
    (f : ∀ i j, i ≤ j → (G i).ClosedSet ↪[Language.lattice] (G j).ClosedSet)
    [DirectedSystem (fun i ↦ (G i).ClosedSet) (fun i j hij ↦ f i j hij)] :
    let _ := structureOfLattice DoubledAtomNat
    IsEmpty (DoubledAtomNat ≃[Language.lattice]
      Language.DirectLimit (fun i ↦ (G i).ClosedSet) f) := by
  intro _; exact not_nonempty_equiv_chainUnion_of_not_models_theory
    not_models_convexGeometryLatticeTheory_doubledAtomNat X G f

/-- `exampleChainDirectLimit` has NO top element, so it is not directly isomorphic to any
`ClosedSet C`. -/
theorem not_exists_top_exampleChainDirectLimit :
    have _ := exampleChainDirectLimit_models_lattice
    let _ := latticeOfModel exampleChainDirectLimit
    ¬ ∃ t : exampleChainDirectLimit, ∀ z, z ≤ t := by
  intro _ _ ⟨t, ht⟩; let _ := compatibleLatticeOfModel exampleChainDirectLimit
  obtain ⟨i, A, rfl⟩ := Language.DirectLimit.exists_of t
  have hLe : exampleChainDirectLimitOf (i + 1) ⊤ ≤
      exampleChainDirectLimitOf (i + 1) (exampleChainEmb i (i + 1) (Nat.le_succ i) A) := by
    simp_rw [exampleChainDirectLimitOf_apply, Language.DirectLimit.of_f]
    simpa only [exampleChainDirectLimitOf_apply] using ht (exampleChainDirectLimitOf (i + 1) ⊤)
  rw [latticeEmb_le_iff] at hLe
  exact (exampleChainEmb_top_lt_top (Nat.lt_succ_self i)).not_ge (hLe.trans <| by
    rw [ClosedSet.le_iff_subset, exampleChainEmb_apply, exampleChainEmb_apply]
    exact Set.image_mono (Set.subset_univ _))

/-- Because `exampleChainDirectLimit` lacks a top element, it is not order-isomorphic to
`C.ClosedSet` for any set-system convex geometry `C`. -/
theorem not_orderIso_closedSet_exampleChainDirectLimit {X : Type*} (C : SetConvexGeometry X) :
    have _ := exampleChainDirectLimit_models_lattice
    let _ := latticeOfModel exampleChainDirectLimit
    IsEmpty (exampleChainDirectLimit ≃o C.ClosedSet) := by
  intro _ _
  exact ⟨fun e ↦ not_exists_top_exampleChainDirectLimit
    ⟨e.symm ⊤, fun z ↦ e.le_symm_apply.mpr le_top⟩⟩

/-- Rank function extending `exampleChainRank` uniformly to `ℕ`. -/
def infiniteExampleRank (i x : ℕ) : ℕ :=
  if i = 0 then x else if i = 1 then (if x = 0 then 1 else if x = 1 then 0 else x)
  else if x = i + 1 then 0 else x + 1
/-- Definitional unfolding of `infiniteExampleRank`. -/
theorem infiniteExampleRank_def (i x : ℕ) : infiniteExampleRank i x =
    if i = 0 then x else if i = 1 then (if x = 0 then 1 else if x = 1 then 0 else x)
    else if x = i + 1 then 0 else x + 1 := by rfl
/-- For every `i : ℕ`, `infiniteExampleRank i` is injective. -/
theorem infiniteExampleRank_injective (i : ℕ) :
    Function.Injective (infiniteExampleRank i) := fun _ _ hxy ↦ by
  simp only [infiniteExampleRank] at hxy; split_ifs at hxy <;> omega
/-- Countable family of linear orders on `ℕ` extending `exampleChainOrders`. -/
@[instance_reducible] def infiniteExampleOrders (i : ℕ) : LinearOrder ℕ :=
  LinearOrder.lift' (infiniteExampleRank i) (infiniteExampleRank_injective i)
/-- Definitional unfolding of `infiniteExampleOrders`. -/
theorem infiniteExampleOrders_def (i : ℕ) : infiniteExampleOrders i =
    LinearOrder.lift' (infiniteExampleRank i) (infiniteExampleRank_injective i) := by rfl
/-- Order characterization of `infiniteExampleOrders i`. -/
theorem infiniteExampleOrders_le_iff (i x y : ℕ) :
    (infiniteExampleOrders i).le x y ↔ infiniteExampleRank i x ≤ infiniteExampleRank i y := .rfl
/-- Strict order characterization of `infiniteExampleOrders i`. -/
theorem infiniteExampleOrders_lt_iff (i x y : ℕ) :
    (infiniteExampleOrders i).lt x y ↔ infiniteExampleRank i x < infiniteExampleRank i y := .rfl
/-- Infinite set-system convex geometry on `ℕ` generated by `infiniteExampleOrders`. -/
def infiniteExampleGeometry : Set (Set ℕ) := chainsGeneratedFamily infiniteExampleOrders
/-- Definitional unfolding of `infiniteExampleGeometry`. -/
theorem infiniteExampleGeometry_def :
    infiniteExampleGeometry = chainsGeneratedFamily infiniteExampleOrders := by rfl
/-- Canonical `IsGroundedClosureSystem` instance for `infiniteExampleGeometry`. -/
instance instIsGroundedClosureSystemInfiniteExampleGeometry :
    IsGroundedClosureSystem infiniteExampleGeometry :=
  instIsGroundedClosureSystemChainsGeneratedFamily infiniteExampleOrders
/-- `infiniteExampleGeometry` is an infinite set-system convex geometry on `ℕ`. -/
theorem isSetConvexGeometry_infiniteExampleGeometry :
    IsSetConvexGeometry infiniteExampleGeometry :=
  isSetConvexGeometry_chainsGeneratedFamily infiniteExampleOrders
/-- `ClosedSet infiniteExampleGeometry` has a genuine covering pair `⊥ ⋖ ⟨{0}, ...⟩`. -/
theorem infiniteExampleGeometry_has_covBy :
    ∃ (h0 : ({0} : Set ℕ) ∈ infiniteExampleGeometry),
      (⊥ : ClosedSet infiniteExampleGeometry) ⋖ ⟨{0}, h0⟩ := by
  have h0 : ({0} : Set ℕ) ∈ infiniteExampleGeometry :=
    chainDownsets_subset_chainsGeneratedFamily infiniteExampleOrders 0
      (by simpa [infiniteExampleOrders_le_iff, infiniteExampleRank] using
        iic_mem_chainDownsets (infiniteExampleOrders 0) 0)
  refine ⟨h0, (ClosedSet.covBy_iff_exists_insert_infinite
    isSetConvexGeometry_infiniteExampleGeometry).mpr ⟨0, Set.notMem_empty 0, ?_⟩⟩
  change ({0} : Set ℕ) = insert 0 ∅; simp

private lemma closedSet_sup_image_eq' {α β : Type*} {C₁ : Set (Set α)} {C₂ : Set (Set β)}
    [IsGroundedClosureSystem C₁] [IsGroundedClosureSystem C₂] {f : α → β}
    (hf : Function.Injective f) (hImg : ∀ {A : Set α}, A ∈ C₁ → f '' A ∈ C₂)
    (hR : Set.range f ∈ C₂) (hP : ∀ {V : Set β}, V ∈ C₂ → V ⊆ Set.range f → ∃ A ∈ C₁, f '' A = V)
    (A B : ClosedSet C₁) :
    ((⟨f '' A, hImg A.coe_mem⟩ ⊔ ⟨f '' B, hImg B.coe_mem⟩ : ClosedSet C₂) : Set β) =
      f '' ((A ⊔ B : ClosedSet C₁) : Set α) := by
  let iA : ClosedSet C₂ := ⟨f '' A, hImg A.coe_mem⟩
  let iB : ClosedSet C₂ := ⟨f '' B, hImg B.coe_mem⟩
  obtain ⟨D, hD, hDeq⟩ := hP (iA ⊔ iB).coe_mem (sup_le (a := iA) (b := iB)
    (c := (⟨Set.range f, hR⟩ : ClosedSet C₂)) (Set.image_subset_range f _)
    (Set.image_subset_range f _))
  have hm (X₀ : ClosedSet C₁)
      (h : (⟨f '' (X₀ : Set α), hImg X₀.coe_mem⟩ : ClosedSet C₂) ≤ iA ⊔ iB) : (X₀ : Set α) ⊆ D :=
    fun _ hx ↦ let ⟨_, hyD, hyx⟩ := hDeq ▸ ClosedSet.le_iff_subset.mp h ⟨_, hx, rfl⟩; hf hyx ▸ hyD
  exact Set.Subset.antisymm (sup_le (a := iA) (b := iB)
      (c := (⟨f '' (A ⊔ B : ClosedSet C₁), hImg (A ⊔ B).coe_mem⟩ : ClosedSet C₂))
      (Set.image_mono (le_sup_left : A ≤ A ⊔ B)) (Set.image_mono (le_sup_right : B ≤ A ⊔ B)))
    (hDeq ▸ Set.image_mono (sup_le (a := A) (b := B)
      (c := (⟨D, hD⟩ : ClosedSet C₁)) (hm A le_sup_left) (hm B le_sup_right)))

private lemma val_image_mem_infiniteExampleGeometry (n : ℕ) {A : Set (Fin (n + 3))}
    (hA : A ∈ exampleChainFamily n) : Fin.val '' A ∈ infiniteExampleGeometry := by
  rw [exampleChainFamily_def] at hA; obtain ⟨B, hB, rfl⟩ := hA
  have hB' := Set.insert_subset
    (Set.mem_iUnion.mpr ⟨(0 : Fin (n + 2)), univ_mem_chainDownsets _⟩) hB
  rw [show (Fin.val '' ⋂₀ B : Set ℕ) = ⋂₀ ((Fin.val '' ·) '' insert Set.univ B) by
    ext y; refine ⟨fun ⟨x, hx, he⟩ _ ⟨S, hS, hE⟩ ↦ hE ▸ ⟨x, hS.elim (· ▸ trivial)
      (Set.mem_sInter.mp hx _), he⟩, fun hy ↦ ?_⟩
    obtain ⟨x, _, rfl⟩ := hy _ ⟨Set.univ, Set.mem_insert _ _, rfl⟩
    exact ⟨x, fun S hS ↦ let ⟨z, hz, he⟩ := hy _ ⟨S, .inr hS, rfl⟩; Fin.ext he ▸ hz, rfl⟩]
  refine (isSetConvexGeometry_infiniteExampleGeometry).sInter_mem fun _ ⟨S, hS, hE⟩ ↦ ?_
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hB' hS); rw [← hE]
  refine chainDownsets_subset_chainsGeneratedFamily infiniteExampleOrders k.val ?_
  rintro a b hba ⟨x, hxS, rfl⟩; rw [infiniteExampleOrders_le_iff] at hba
  have hbLt : b < n + 3 := by
    have := k.isLt; have := x.isLt
    simp only [infiniteExampleRank] at hba; split_ifs at hba <;> omega
  refine ⟨⟨b, hbLt⟩, hk ?_ hxS, rfl⟩
  rw [exampleChainOrders_le_iff, exampleChainRank_def, exampleChainRank_def]
  simpa only [infiniteExampleRank] using hba

private lemma val_preimage_mem_exampleChainFamily (n : ℕ) {V : Set ℕ}
    (hV : V ∈ infiniteExampleGeometry) (hSub : V ⊆ Set.range (Fin.val : Fin (n + 3) → ℕ)) :
    ∃ A ∈ exampleChainFamily n, Fin.val '' A = V := by
  obtain ⟨B, hB, rfl⟩ := hV
  refine ⟨Fin.val ⁻¹' ⋂₀ B, ?_, Set.image_preimage_eq_iff.mpr hSub⟩
  rw [show (Fin.val ⁻¹' ⋂₀ B : Set (Fin (n + 3))) = ⋂₀ ((Fin.val ⁻¹' ·) '' B) by ext; simp]
  refine (isSetConvexGeometry_exampleChainFamily n).sInter_mem fun _ ⟨S, hSB, hE⟩ ↦ ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hB hSB); rw [← hE, exampleChainFamily_def]
  by_cases hiLt : i < n + 2
  · refine chainDownsets_subset_chainsGeneratedFamily _ ⟨i, hiLt⟩ fun a b hba ha ↦ hi ?_ ha
    rw [exampleChainOrders_le_iff, exampleChainRank_def, exampleChainRank_def] at hba
    simpa only [infiniteExampleOrders_le_iff, infiniteExampleRank] using hba
  · refine chainDownsets_subset_chainsGeneratedFamily _ 0 fun a b hba ha ↦ hi ?_ ha
    rw [exampleChainOrders_le_iff, exampleChainRank_def, exampleChainRank_def] at hba
    have := a.isLt; have := b.isLt; simp only [Fin.val_zero, ↓reduceIte] at hba
    rw [infiniteExampleOrders_le_iff]; simp only [infiniteExampleRank]; split_ifs <;> omega

private noncomputable def infiniteExampleEmbed (n : ℕ) :
    ClosedSet (exampleChainFamily n) ↪[Language.lattice] ClosedSet infiniteExampleGeometry :=
  have hRange : Set.range (Fin.val : Fin (n + 3) → ℕ) ∈ infiniteExampleGeometry := by
    rw [show Set.range (Fin.val : Fin (n + 3) → ℕ) =
        {z : ℕ | (infiniteExampleOrders 0).le z (n + 2)} from Set.ext fun z ↦
      ⟨fun ⟨⟨k, hk⟩, h⟩ ↦ h ▸ show k ≤ n + 2 by omega,
       fun h ↦ ⟨⟨z, by change z ≤ n + 2 at h; omega⟩, rfl⟩⟩]
    exact chainDownsets_subset_chainsGeneratedFamily infiniteExampleOrders 0
      (iic_mem_chainDownsets _ _)
  (Language.latticeEmbeddingEquiv _ _).symm
    ⟨{ toFun := fun A ↦ ⟨Fin.val '' A, val_image_mem_infiniteExampleGeometry n A.coe_mem⟩
       map_sup' := fun A B ↦ ClosedSet.ext <| (closedSet_sup_image_eq' Fin.val_injective
         (fun h ↦ val_image_mem_infiniteExampleGeometry n h) hRange
         (fun hV hSub ↦ val_preimage_mem_exampleChainFamily n hV hSub) A B).symm
       map_inf' := fun _ _ ↦ ClosedSet.ext (Set.image_inter Fin.val_injective) },
     fun _ _ h ↦ ClosedSet.ext <|
       Set.image_injective.mpr Fin.val_injective (congrArg SetLike.coe h)⟩

private lemma infiniteExampleEmbed_apply (n : ℕ) (A : ClosedSet (exampleChainFamily n)) :
    (infiniteExampleEmbed n A : Set ℕ) = Fin.val '' (A : Set (Fin (n + 3))) := rfl

private noncomputable def infiniteExampleLimEmbed :
    exampleChainDirectLimit ↪[Language.lattice] ClosedSet infiniteExampleGeometry :=
  Language.DirectLimit.lift Language.lattice ℕ (fun i ↦ ClosedSet (exampleChainFamily i))
    exampleChainEmb infiniteExampleEmbed fun _ _ _ _ ↦ SetLike.coe_injective <| by
      simp [infiniteExampleEmbed_apply, exampleChainEmb_apply, Set.image_image]

private lemma infiniteExampleLimEmbed_lt_top (z : exampleChainDirectLimit) :
    infiniteExampleLimEmbed z < ⊤ := by
  obtain ⟨n, A, rfl⟩ := Language.DirectLimit.exists_of z
  refine lt_top_iff_ne_top.mpr fun hEq ↦ ?_
  have hMem : n + 3 ∈ ((⊤ : ClosedSet infiniteExampleGeometry) : Set ℕ) := Set.mem_univ _
  rw [← hEq, infiniteExampleLimEmbed, Language.DirectLimit.lift_of,
    infiniteExampleEmbed_apply] at hMem
  obtain ⟨x, -, hx⟩ := hMem; exact absurd hx x.isLt.ne

private lemma exists_infiniteExampleLimEmbed_eq_of_ne_top
    {B : ClosedSet infiniteExampleGeometry} (hB : B ≠ ⊤) :
    ∃ z : exampleChainDirectLimit, infiniteExampleLimEmbed z = B := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m ∉ (B : Set ℕ) := by
    by_contra! hall; exact hB (ClosedSet.ext (Set.eq_univ_iff_forall.mpr hall))
  obtain ⟨D, hD, hBeq⟩ := B.coe_mem
  have hmNot : ¬ ∀ S ∈ D, m ∈ S := fun hall ↦ hm (hBeq ▸ Set.mem_sInter.mpr hall)
  push Not at hmNot; obtain ⟨S, hSD, hmS⟩ := hmNot; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hD hSD)
  let n := infiniteExampleRank i m + i
  have hSub : (B : Set ℕ) ⊆ Set.range (Fin.val : Fin (n + 3) → ℕ) := fun x hxB ↦ by
    have hlt : infiniteExampleRank i x < infiniteExampleRank i m := by
      by_contra! hle
      exact hmS (hi ((infiniteExampleOrders_le_iff i m x).mpr hle)
        (Set.mem_sInter.mp (hBeq ▸ hxB) S hSD))
    exact ⟨⟨x, by rw [infiniteExampleRank_def i x] at hlt; dsimp only [n]
                  split_ifs at hlt <;> omega⟩, rfl⟩
  obtain ⟨A, hA, hAeq⟩ := val_preimage_mem_exampleChainFamily n B.coe_mem hSub
  refine ⟨exampleChainDirectLimitOf n ⟨A, hA⟩, SetLike.coe_injective ?_⟩
  rw [exampleChainDirectLimitOf_apply, infiniteExampleLimEmbed, Language.DirectLimit.lift_of,
    infiniteExampleEmbed_apply]; exact hAeq

/-- **Set-system completion of `exampleChainDirectLimit`**: `ClosedSet infiniteExampleGeometry` is
order-isomorphic to `WithTop exampleChainDirectLimit`. -/
theorem closedSet_infiniteExampleGeometry_orderIso_withTop :
    have _ := exampleChainDirectLimit_models_lattice
    let _ := latticeOfModel exampleChainDirectLimit
    Nonempty (ClosedSet infiniteExampleGeometry ≃o WithTop exampleChainDirectLimit) := by
  have _ := exampleChainDirectLimit_models_lattice
  let _ := latticeOfModel exampleChainDirectLimit
  let _ := compatibleLatticeOfModel exampleChainDirectLimit
  let f : WithTop exampleChainDirectLimit → ClosedSet infiniteExampleGeometry :=
    WithTop.recTopCoe ⊤ infiniteExampleLimEmbed
  have hfInj : Function.Injective f := fun a b h ↦ by
    induction a using WithTop.recTopCoe <;> induction b using WithTop.recTopCoe
    · rfl
    · exact absurd h.symm (infiniteExampleLimEmbed_lt_top _).ne
    · exact absurd h (infiniteExampleLimEmbed_lt_top _).ne
    · exact congrArg WithTop.some (infiniteExampleLimEmbed.injective h)
  have hfSurj : Function.Surjective f := fun B ↦ by
    classical
    exact if hB : B = ⊤ then ⟨⊤, hB.symm⟩
      else let ⟨z, hz⟩ := exists_infiniteExampleLimEmbed_eq_of_ne_top hB; ⟨↑z, hz⟩
  refine ⟨OrderIso.symm
    { toEquiv := Equiv.ofBijective f ⟨hfInj, hfSurj⟩, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  induction a using WithTop.recTopCoe <;> induction b using WithTop.recTopCoe
  · simp [f]
  · change (⊤ : ClosedSet _) ≤ infiniteExampleLimEmbed _ ↔ (⊤ : WithTop _) ≤ ↑_
    simp only [top_le_iff]
    exact ⟨fun h ↦ absurd h (infiniteExampleLimEmbed_lt_top _).ne, fun h ↦ by cases h⟩
  · change infiniteExampleLimEmbed _ ≤ (⊤ : ClosedSet _) ↔ (↑_ : WithTop _) ≤ ⊤; simp
  · change infiniteExampleLimEmbed _ ≤ infiniteExampleLimEmbed _ ↔ (↑_ : WithTop _) ≤ ↑_
    rw [WithTop.coe_le_coe, latticeEmb_le_iff]

private lemma isJoinSemidistributive_withTop {L : Type*} [Lattice L]
    (hL : IsJoinSemidistributive L) : IsJoinSemidistributive (WithTop L) := fun x y z h ↦ by
  induction x using WithTop.recTopCoe <;> induction y using WithTop.recTopCoe <;>
    induction z using WithTop.recTopCoe <;> simp_all [← WithTop.coe_inf, ← WithTop.coe_sup]
  simpa [h] using hL h

/-- `ClosedSet infiniteExampleGeometry` models `convexGeometryLatticeTheory` (`(JSD)` + `(LSM)`),
exhibiting an infinite set-system convex geometry whose closed-set lattice is the `WithTop`
completion of `exampleChainDirectLimit`. -/
theorem closedSet_infiniteExampleGeometry_models_convexGeometryLatticeTheory :
    ClosedSet infiniteExampleGeometry ⊨ convexGeometryLatticeTheory := by
  have _ := exampleChainDirectLimit_models_lattice
  let _ := latticeOfModel exampleChainDirectLimit
  obtain ⟨e⟩ := closedSet_infiniteExampleGeometry_orderIso_withTop
  obtain ⟨_, hJSD, _⟩ := exampleChainDirectLimit_jsd_lsm
  exact (models_convexGeometryLatticeTheory_iff_of_lattice _).mpr
    ⟨(isJoinSemidistributive_iff_of_orderIso e).mpr (isJoinSemidistributive_withTop hJSD),
     isLowerModularLattice_closedSet_infinite isSetConvexGeometry_infiniteExampleGeometry⟩

end Theorem71AndInfiniteExample

end Papers.arxiv_2508_15511
