module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Takayuki Watanabe, "On the
   topology of the limit sets of non-autonomous iterated function systems", arXiv:2510.23255,
   https://arxiv.org/abs/2510.23255v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.LiminfLimsup
public import Papers.arxiv_2510_23255.CechSumi
public import Papers.arxiv_2510_23255.RandomFractalCubes

/-!
# Planar $H_1$ Rank Growth and Random Fractal Rectangle Homology Phase Diagram

Formalization of Theorem 6.16 and the homological parts of Theorem 6.22
(`\label{th:randomSqDim2}`, $q \ge 2$ vanishing and items 1, 1a, 1b, 2) of `arXiv:2510.23255v2`,
proved under standard Lean axioms:
- `HasTwoByTwoBlock`, `one_le_finrank_nerveComplex_one_of_twoByTwoBlock`,
  `ae_liminf_log_finrank_orientedHomology_one_div_ge`: Theorem 6.16 (`th:H1growthInf`).
- `ae_subsingleton_cechHomology_ge_two`: almost-sure vanishing $\check{H}_q(J; \mathbb{Z}) = 0$
  for all $q \ge 2$ (`th:randomSqDim2`, `res:ex`).
- `randomFractalCubeCechHomologyZeroEquivInt`: $\check{H}_0(J; \mathbb{Z}) \simeq_{\mathbb{Z}}
  \mathbb{Z}$ for $r = 1$ (`th:randomSqDim2` item 1).
- `subsingleton_nerveComplex_one_two_by_two_of_noCorner`,
  `ae_subsingleton_cechHomology_one_two_by_two`: almost-sure vanishing
  $\check{H}_1(J; \mathbb{Z}) = 0$ for $n_1 = n_2 = 2, r = 1$ (`th:randomSqDim2` item 1a).
- `ae_tendsto_log_finrank_orientedHomology_one_div`,
  `ae_tendsto_log_finrank_orientedHomology_one_div_codimOne`,
  `ae_tendsto_log_finrank_orientedHomology_zero_and_one_div`: almost-sure exact exponential growth
  rate $\lim_{k \to \infty} \frac{1}{k} \log \mathrm{rank}\, H_1(\mathcal{N}_{0,k}; \mathbb{Z}) =
  \log(n_0 n_1 - r)$ (`th:randomSqDim2` items 1b and 2).

## Source correspondence

- `arXivVer2.tex` (`arXiv:2510.23255v2`):
  `\label{res:ex}` (`L350–387`), `\label{th:H1growthInf}` (`L2011–2107`),
  `\label{th:randomSqDim2}` (`L2316–2447`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_23255

open Filter Topology MeasureTheory PreAbstractSimplicialComplex AlgebraicTopology
open scoped NNReal ENNReal

/-! ### 1. Single-step `2 × 2` cycle witness and deterministic `H_1` rank bounds -/

/-- Event that a planar subset `S ⊆ CubeIndex n` ($n_0, n_1 \ge 2$) retains the bottom-left
`2 × 2` subgrid `{(0, 0), (1, 0), (1, 1), (0, 1)}` (`L2026–2027`). -/
abbrev HasTwoByTwoBlock {n : Fin 2 → ℕ} (hn : ∀ s, 2 ≤ n s) (S : Set (CubeIndex n)) : Prop :=
  (mkPlanarIdx ⟨0, by have := hn 0; omega⟩ ⟨0, by have := hn 1; omega⟩ ∈ S) ∧
  (mkPlanarIdx ⟨1, by have := hn 0; omega⟩ ⟨0, by have := hn 1; omega⟩ ∈ S) ∧
  (mkPlanarIdx ⟨1, by have := hn 0; omega⟩ ⟨1, by have := hn 1; omega⟩ ∈ S) ∧
  (mkPlanarIdx ⟨0, by have := hn 0; omega⟩ ⟨1, by have := hn 1; omega⟩ ∈ S)

private lemma exists_codimRSubset_hasTwoByTwoBlock {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr_lt : r < min (n 0) (n 1)) (hgt2 : 2 < n 0 ∨ 2 < n 1)
    (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∃ s : ↥(CodimRSubsets n r), HasTwoByTwoBlock hn s.1.1 := by
  classical
  let i00 : CubeIndex n := mkPlanarIdx ⟨0, by have := hn 0; omega⟩ ⟨0, by have := hn 1; omega⟩
  let i10 : CubeIndex n := mkPlanarIdx ⟨1, by have := hn 0; omega⟩ ⟨0, by have := hn 1; omega⟩
  let i11 : CubeIndex n := mkPlanarIdx ⟨1, by have := hn 0; omega⟩ ⟨1, by have := hn 1; omega⟩
  let i01 : CubeIndex n := mkPlanarIdx ⟨0, by have := hn 0; omega⟩ ⟨1, by have := hn 1; omega⟩
  let A : Finset (CubeIndex n) := {i00, i10, i11, i01}
  have hA_le : A.card ≤ 4 := by
    calc A.card ≤ ({i10, i11, i01} : Finset _).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({i11, i01} : Finset _).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({i01} : Finset _).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  have hr4 : r + 4 ≤ ∏ k : Fin 2, n k := by
    rw [Fin.prod_univ_two]
    have h0 := hn 0; have h1 := hn 1
    have hr0 : r < n 0 := lt_of_lt_of_le hr_lt (min_le_left _ _)
    have hr1 : r < n 1 := lt_of_lt_of_le hr_lt (min_le_right _ _)
    rcases hgt2 with hn0_gt | hn1_gt <;> nlinarith
  obtain ⟨s, -, hs_in⟩ := exists_codimRSubset_keep_avoid hn hr ∅ A (Finset.disjoint_empty_left _)
    (Nat.zero_le r) (by omega)
  exact ⟨s,
    ⟨hs_in i00 (by simp [A]),
     hs_in i10 (by simp [A]),
     hs_in i11 (by simp [A]),
     hs_in i01 (by simp [A])⟩⟩

private lemma pair_stageWordSingle_mem_nerveComplex_of_cubeAdjacent_planar {n : Fin 2 → ℕ}
    (hn : ∀ s, 2 ≤ n s) {ω : ℕ → NonemptySubsets (CubeIndex n)}
    (hcard : ∀ s : ℕ, ((Set.univ : Set (CubeIndex n)) \ (ω s).1).ncard < min (n 0) (n 1))
    (j : ℕ) {a b : ↥(ω j).1} (hab : CubeAdjacent a.1 b.1) :
    ({stageWordSingle (I := fun s ↦ ↥(ω s).1) j a,
      stageWordSingle (I := fun s ↦ ↥(ω s).1) j b} : Finset _) ∈
      (fractalCubeNIFS hn ω).nerveComplex j (j + 1) := by
  let Φ := fractalCubeNIFS hn ω
  have hprod0 : (∏ ℓ ∈ Finset.univ.erase (0 : Fin 2), n ℓ) = n 1 := by
    have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [he, Finset.prod_singleton]
  have hprod1 : (∏ ℓ ∈ Finset.univ.erase (1 : Fin 2), n ℓ) = n 0 := by
    have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he, Finset.prod_singleton]
  obtain ⟨pH, hpH⟩ := exists_coreLine_subset_fractalCubeLimitSet hn
    (ω := fun s ↦ ω (j + 1 + s)) 0
    (fun s ↦ by rw [hprod0]; exact lt_of_lt_of_le (hcard (j + 1 + s)) (min_le_right _ _))
  obtain ⟨pV, hpV⟩ := exists_coreLine_subset_fractalCubeLimitSet hn
    (ω := fun s ↦ ω (j + 1 + s)) 1
    (fun s ↦ by rw [hprod1]; exact lt_of_lt_of_le (hcard (j + 1 + s)) (min_le_left _ _))
  have hshift := shiftedLimitSet_fractalCubeNIFS_eq hn ω (j + 1)
  rw [Φ.pair_mem_nerveComplex_iff, Φ.stagePiece_def, Φ.stagePiece_def,
    Φ.stageMap_stageWordSingle, Φ.stageMap_stageWordSingle,
    fractalCubeNIFS_map, fractalCubeNIFS_map]
  obtain ⟨r, hstep, heq_other⟩ := hab
  rcases fin2_eq_zero_or_one r with rfl | rfl
  · let z0 : UnitCube 2 := Function.update pH 0 ⟨0, by norm_num⟩
    let z1 : UnitCube 2 := Function.update pH 0 ⟨1, by norm_num⟩
    have hz0 : z0 ∈ Φ.shiftedLimitSet (j + 1) := by
      rw [hshift]; exact hpH fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
    have hz1 : z1 ∈ Φ.shiftedLimitSet (j + 1) := by
      rw [hshift]; exact hpH fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
    have heq1 := heq_other 1 (by decide)
    rcases hstep with h1 | h2
    · refine ⟨fractalCubeMap n a.1 z1, ⟨z1, hz1, rfl⟩, ⟨z0, hz0, funext fun s ↦ ?_⟩⟩
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · apply Subtype.ext; simp only [coe_fractalCubeMap_apply, z1, z0, Function.update_self]
        have h1' : (b.1 0 : ℝ) = (a.1 0 : ℝ) + 1 := by exact_mod_cast h1.symm
        rw [h1']; ring
      · simp [fractalCubeMap_apply, z1, z0, heq1]
    · refine ⟨fractalCubeMap n b.1 z1, ⟨z0, hz0, funext fun s ↦ ?_⟩, ⟨z1, hz1, rfl⟩⟩
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · apply Subtype.ext; simp only [coe_fractalCubeMap_apply, z1, z0, Function.update_self]
        have h2' : (a.1 0 : ℝ) = (b.1 0 : ℝ) + 1 := by exact_mod_cast h2.symm
        rw [h2']; ring
      · simp [fractalCubeMap_apply, z1, z0, heq1]
  · let z0 : UnitCube 2 := Function.update pV 1 ⟨0, by norm_num⟩
    let z1 : UnitCube 2 := Function.update pV 1 ⟨1, by norm_num⟩
    have hz0 : z0 ∈ Φ.shiftedLimitSet (j + 1) := by
      rw [hshift]; exact hpV fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
    have hz1 : z1 ∈ Φ.shiftedLimitSet (j + 1) := by
      rw [hshift]; exact hpV fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
    have heq0 := heq_other 0 (by decide)
    rcases hstep with h1 | h2
    · refine ⟨fractalCubeMap n a.1 z1, ⟨z1, hz1, rfl⟩, ⟨z0, hz0, funext fun s ↦ ?_⟩⟩
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · simp [fractalCubeMap_apply, z1, z0, heq0]
      · apply Subtype.ext; simp only [coe_fractalCubeMap_apply, z1, z0, Function.update_self]
        have h1' : (b.1 1 : ℝ) = (a.1 1 : ℝ) + 1 := by exact_mod_cast h1.symm
        rw [h1']; ring
    · refine ⟨fractalCubeMap n b.1 z1, ⟨z0, hz0, funext fun s ↦ ?_⟩, ⟨z1, hz1, rfl⟩⟩
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · simp [fractalCubeMap_apply, z1, z0, heq0]
      · apply Subtype.ext; simp only [coe_fractalCubeMap_apply, z1, z0, Function.update_self]
        have h2' : (a.1 1 : ℝ) = (b.1 1 : ℝ) + 1 := by exact_mod_cast h2.symm
        rw [h2']; ring

private lemma perm_fin_two_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  rcases fin2_eq_zero_or_one (σ 0) with h0 | h0
  · left
    refine Equiv.ext fun i ↦ ?_
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · exact h0
    · rcases fin2_eq_zero_or_one (σ 1) with h1 | h1
      · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
      · exact h1
  · right
    refine Equiv.ext fun i ↦ ?_
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · exact h0
    · change σ 1 = 0
      rcases fin2_eq_zero_or_one (σ 1) with h1 | h1
      · exact h1
      · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)

/-- Under `SatisfiesNoCorner` and `#(I \ I^{(s)}) < min(n_0, n_1)`, if `HasTwoByTwoBlock` holds at
stage `j`, then `1 ≤ Module.finrank ℤ H_1(N_{j, j+1}; ℤ)` (`L2026–2027`). -/
theorem one_le_finrank_nerveComplex_one_of_twoByTwoBlock {n : Fin 2 → ℕ} (hn : ∀ s, 2 ≤ n s)
    {ω : ℕ → NonemptySubsets (CubeIndex n)}
    (hcard : ∀ s : ℕ, ((Set.univ : Set (CubeIndex n)) \ (ω s).1).ncard < min (n 0) (n 1))
    (hnc : SatisfiesNoCorner hn ω) {j : ℕ} (hblk : HasTwoByTwoBlock hn (ω j).1) :
    1 ≤ Module.finrank ℤ
      (((fractalCubeNIFS hn ω).nerveComplex j (j + 1)).toPreAbstractSimplicialComplex
        |>.OrientedHomology ℤ 1) := by
  classical
  let Φ := fractalCubeNIFS hn ω
  let K := (Φ.nerveComplex j (j + 1)).toPreAbstractSimplicialComplex
  rcases hblk with ⟨h00, h10, h11, h01⟩
  let a00 : ↥(ω j).1 := ⟨mkPlanarIdx ⟨0, by have := hn 0; omega⟩ ⟨0, by have := hn 1; omega⟩, h00⟩
  let a10 : ↥(ω j).1 := ⟨mkPlanarIdx ⟨1, by have := hn 0; omega⟩ ⟨0, by have := hn 1; omega⟩, h10⟩
  let a11 : ↥(ω j).1 := ⟨mkPlanarIdx ⟨1, by have := hn 0; omega⟩ ⟨1, by have := hn 1; omega⟩, h11⟩
  let a01 : ↥(ω j).1 := ⟨mkPlanarIdx ⟨0, by have := hn 0; omega⟩ ⟨1, by have := hn 1; omega⟩, h01⟩
  let w00 := stageWordSingle (I := fun s ↦ ↥(ω s).1) j a00
  let w10 := stageWordSingle (I := fun s ↦ ↥(ω s).1) j a10
  let w11 := stageWordSingle (I := fun s ↦ ↥(ω s).1) j a11
  let w01 := stageWordSingle (I := fun s ↦ ↥(ω s).1) j a01
  have hw00_ne_w10 : w00 ≠ w10 := fun h ↦ by
    have ha := stageWordSingle_injective j h
    have h0 := Fin.ext_iff.mp (congrFun (congrArg Subtype.val ha) 0)
    simp [a00, a10] at h0
  have hw10_ne_w00 : w10 ≠ w00 := hw00_ne_w10.symm
  have hw10_ne_w11 : w10 ≠ w11 := fun h ↦ by
    have ha := stageWordSingle_injective j h
    have h1 := Fin.ext_iff.mp (congrFun (congrArg Subtype.val ha) 1)
    simp [a10, a11] at h1
  have hw11_ne_w01 : w11 ≠ w01 := fun h ↦ by
    have ha := stageWordSingle_injective j h
    have h0 := Fin.ext_iff.mp (congrFun (congrArg Subtype.val ha) 0)
    simp [a11, a01] at h0
  have hw01_ne_w00 : w01 ≠ w00 := fun h ↦ by
    have ha := stageWordSingle_injective j h
    have h1 := Fin.ext_iff.mp (congrFun (congrArg Subtype.val ha) 1)
    simp [a01, a00] at h1
  have hw00_ne_w11 : w00 ≠ w11 := fun h ↦ by
    have ha := stageWordSingle_injective j h
    have h0 := Fin.ext_iff.mp (congrFun (congrArg Subtype.val ha) 0)
    simp [a00, a11] at h0
  have hw10_ne_w01 : w10 ≠ w01 := fun h ↦ by
    have ha := stageWordSingle_injective j h
    have h0 := Fin.ext_iff.mp (congrFun (congrArg Subtype.val ha) 0)
    simp [a10, a01] at h0
  have he1 : ({w00, w10} : Finset _) ∈ K :=
    pair_stageWordSingle_mem_nerveComplex_of_cubeAdjacent_planar hn hcard j
      ⟨0, Or.inl (by simp [a00, a10]), fun s hs ↦ by
        rcases fin2_eq_zero_or_one s with rfl | rfl
        · exact (hs rfl).elim
        · simp [a00, a10]⟩
  have he2 : ({w10, w11} : Finset _) ∈ K :=
    pair_stageWordSingle_mem_nerveComplex_of_cubeAdjacent_planar hn hcard j
      ⟨1, Or.inl (by simp [a10, a11]), fun s hs ↦ by
        rcases fin2_eq_zero_or_one s with rfl | rfl
        · simp [a10, a11]
        · exact (hs rfl).elim⟩
  have he3 : ({w11, w01} : Finset _) ∈ K :=
    pair_stageWordSingle_mem_nerveComplex_of_cubeAdjacent_planar hn hcard j
      ⟨0, Or.inr (by simp [a11, a01]), fun s hs ↦ by
        rcases fin2_eq_zero_or_one s with rfl | rfl
        · exact (hs rfl).elim
        · simp [a11, a01]⟩
  have he4 : ({w01, w00} : Finset _) ∈ K :=
    pair_stageWordSingle_mem_nerveComplex_of_cubeAdjacent_planar hn hcard j
      ⟨1, Or.inr (by simp [a01, a00]), fun s hs ↦ by
        rcases fin2_eq_zero_or_one s with rfl | rfl
        · simp [a01, a00]
        · exact (hs rfl).elim⟩
  have himg : ∀ {u v : StageWord (fun s ↦ ↥(ω s).1) j (j + 1)},
      ({u, v} : Finset _) ∈ K → Finset.univ.image ![u, v] ∈ K := fun {u v} h ↦ by
    have hi : Finset.univ.image ![u, v] = {u, v} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
    exact hi ▸ h
  let z : K.OrientedChain ℤ 1 :=
    K.orientedTupleChain ℤ ![w00, w10] 1 + K.orientedTupleChain ℤ ![w10, w11] 1 +
      K.orientedTupleChain ℤ ![w11, w01] 1 + K.orientedTupleChain ℤ ![w01, w00] 1
  have hz_ker : z ∈ LinearMap.ker (K.orientedOutBoundary ℤ 1) := by
    rw [LinearMap.mem_ker, K.orientedOutBoundary_succ]
    dsimp only [z]
    rw [map_add, map_add, map_add,
      K.orientedBoundary_orientedTupleChain ℤ (himg he1),
      K.orientedBoundary_orientedTupleChain ℤ (himg he2),
      K.orientedBoundary_orientedTupleChain ℤ (himg he3),
      K.orientedBoundary_orientedTupleChain ℤ (himg he4),
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have c10 : (![w00, w10] ∘ (0 : Fin 2).succAbove) = ![w10] := by
      ext k; rw [Fin.eq_zero k]; rfl
    have c11 : (![w00, w10] ∘ (1 : Fin 2).succAbove) = ![w00] := by
      ext k; rw [Fin.eq_zero k]; rfl
    have c20 : (![w10, w11] ∘ (0 : Fin 2).succAbove) = ![w11] := by
      ext k; rw [Fin.eq_zero k]; rfl
    have c21 : (![w10, w11] ∘ (1 : Fin 2).succAbove) = ![w10] := by
      ext k; rw [Fin.eq_zero k]; rfl
    have c30 : (![w11, w01] ∘ (0 : Fin 2).succAbove) = ![w01] := by
      ext k; rw [Fin.eq_zero k]; rfl
    have c31 : (![w11, w01] ∘ (1 : Fin 2).succAbove) = ![w11] := by
      ext k; rw [Fin.eq_zero k]; rfl
    have c40 : (![w01, w00] ∘ (0 : Fin 2).succAbove) = ![w00] := by
      ext k; rw [Fin.eq_zero k]; rfl
    have c41 : (![w01, w00] ∘ (1 : Fin 2).succAbove) = ![w01] := by
      ext k; rw [Fin.eq_zero k]; rfl
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      c10, c11, c20, c21, c30, c31, c40, c41]
    abel
  -- Signed coefficient extractor on `{w00, w10}`:
  let evalEdge : K.OrientedChain ℤ 1 →ₗ[ℤ] ℤ :=
    liftOrientedChain
      (fun s ↦ AddMonoidHom.mk'
        (fun g ↦ if s 0 = w00 ∧ s 1 = w10 then g else if s 0 = w10 ∧ s 1 = w00 then -g else 0)
        (fun a b ↦ by split_ifs <;> ring))
      (fun s σ g ↦ by
        rcases perm_fin_two_eq_one_or_swap σ with rfl | rfl
        · simp
        · have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
            Equiv.Perm.sign_swap (by decide)
          rw [hsign]
          simp only [Units.val_neg, Units.val_one, neg_one_smul, AddMonoidHom.mk'_apply,
            OrderedSimplex.coe_perm, Function.comp_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_right]
          by_cases h1 : s 1 = w00 ∧ s 0 = w10
          · rcases h1 with ⟨hs1, hs0⟩
            simp [hs1, hs0, hw10_ne_w00]
          · by_cases h2 : s 0 = w00 ∧ s 1 = w10
            · rcases h2 with ⟨hs0, hs1⟩
              simp [hs0, hs1, hw10_ne_w00]
            · have h2' : ¬ (s 1 = w10 ∧ s 0 = w00) := fun hc ↦ h2 ⟨hc.2, hc.1⟩
              have h1' : ¬ (s 0 = w10 ∧ s 1 = w00) := fun hc ↦ h1 ⟨hc.2, hc.1⟩
              simp [h1, h2, h1', h2'])
  have heval_tuple : ∀ {u v : StageWord (fun s ↦ ↥(ω s).1) j (j + 1)} (huv : u ≠ v)
      (hmem : ({u, v} : Finset _) ∈ K),
      evalEdge (K.orientedTupleChain ℤ ![u, v] 1) =
        if u = w00 ∧ v = w10 then 1 else if u = w10 ∧ v = w00 then -1 else 0 := by
    intro u v huv hmem
    have hinj : Function.Injective ![u, v] := fun i₁ i₂ h ↦ by
      rcases fin2_eq_zero_or_one i₁ with rfl | rfl <;>
        rcases fin2_eq_zero_or_one i₂ with rfl | rfl
      · rfl
      · exact (huv h).elim
      · exact (huv h.symm).elim
      · rfl
    have hmap : Finset.univ.map ⟨![u, v], hinj⟩ ∈ K := by
      rw [Finset.map_eq_image]; exact himg hmem
    let s : K.OrderedSimplex 1 := ⟨![u, v], hinj, hmap⟩
    change evalEdge (K.orientedTupleChain ℤ s 1) = _
    rw [orientedTupleChain_coe_orderedSimplex]
    dsimp only [evalEdge]
    rw [liftOrientedChain_apply, AddMonoidHom.mk'_apply]
    rfl
  have heval_z : evalEdge z = 1 := by
    dsimp only [z]
    rw [map_add, map_add, map_add,
      heval_tuple hw00_ne_w10 he1, heval_tuple hw10_ne_w11 he2,
      heval_tuple hw11_ne_w01 he3, heval_tuple hw01_ne_w00 he4]
    simp [hw10_ne_w00, hw00_ne_w11.symm, hw10_ne_w01.symm, hw01_ne_w00]
  have hnt : Nontrivial (K.OrientedHomology ℤ 1) := by
    refine ⟨Submodule.Quotient.mk ⟨z, hz_ker⟩, 0, fun h0 ↦ ?_⟩
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range] at h0
    rcases h0 with ⟨y, hy⟩
    have _ : IsEmpty (K.OrderedSimplex 2) := ⟨fun s ↦ by
      have hle := card_le_two_of_mem_nerveComplex_of_noCorner hn hnc s.faceFinset_mem
      rw [s.card_faceFinset] at hle; omega⟩
    have _ : Subsingleton (K.OrientedChain ℤ 2) := (Submodule.mkQ_surjective _).subsingleton
    rw [Subsingleton.elim y 0, map_zero] at hy
    have hz0 : z = 0 := hy.symm
    rw [hz0, map_zero] at heval_z
    exact zero_ne_one heval_z
  have _ : Module.Free ℤ (K.OrientedHomology ℤ 1) :=
    moduleFree_nerveComplex_orientedHomology_of_noCorner hn hnc j (j + 1) 1
  have _ : Finite (StageWord (fun s ↦ ↥(ω s).1) j (j + 1)) :=
    inferInstanceAs (Finite (∀ r : Fin (j + 1 - j), ↥(ω (j + r.1)).1))
  have _ : Finite K.vertices := Set.toFinite _
  have _ : IsNoetherian ℤ (K.OrientedChain ℤ 1) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ _
  have _ : Module.Finite ℤ (LinearMap.ker (K.orientedOutBoundary ℤ 1)) := inferInstance
  have _ : Module.Finite ℤ (K.OrientedHomology ℤ 1) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  let b := Module.Free.chooseBasis ℤ (K.OrientedHomology ℤ 1)
  have _ : Nonempty (Module.Free.ChooseBasisIndex ℤ (K.OrientedHomology ℤ 1)) := b.index_nonempty
  rw [Module.finrank_eq_card_chooseBasisIndex]
  exact Fintype.card_pos

private lemma finrank_nerveComplex_one_mono_right {n : Fin 2 → ℕ} (hn : ∀ s, 2 ≤ n s)
    {ω : ℕ → NonemptySubsets (CubeIndex n)}
    (hcard : ∀ s : ℕ, ((Set.univ : Set (CubeIndex n)) \ (ω s).1).ncard < min (n 0) (n 1))
    (hnc : SatisfiesNoCorner hn ω) {a b : ℕ} (hab : a ≤ b) :
    Module.finrank ℤ
        (((fractalCubeNIFS hn ω).nerveComplex 0 a).toPreAbstractSimplicialComplex
          |>.OrientedHomology ℤ 1) ≤
      Module.finrank ℤ
        (((fractalCubeNIFS hn ω).nerveComplex 0 b).toPreAbstractSimplicialComplex
          |>.OrientedHomology ℤ 1) := by
  classical
  let Φ := fractalCubeNIFS hn ω
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  subst hd; clear hab
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    refine ih.trans ?_
    let E := (Φ.nerveComplex 0 (a + d + 1)).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1
    let Q := (Φ.nerveComplex 0 (a + d)).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1
    have _ : Module.Free ℤ Q :=
      moduleFree_nerveComplex_orientedHomology_of_noCorner hn hnc 0 (a + d) 1
    have _ : Finite (StageWord (fun s ↦ ↥(ω s).1) 0 (a + d + 1)) :=
      inferInstanceAs (Finite (∀ r : Fin (a + d + 1 - 0), ↥(ω (0 + r.1)).1))
    have _ : Finite (Φ.nerveComplex 0 (a + d + 1)).toPreAbstractSimplicialComplex.vertices :=
      Set.toFinite _
    have _ : IsNoetherian ℤ
        ((Φ.nerveComplex 0 (a + d + 1)).toPreAbstractSimplicialComplex.OrientedChain ℤ 1) :=
      isNoetherian_of_isNoetherianRing_of_finite ℤ _
    have _ : Module.Finite ℤ E :=
      Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    let f : E →ₗ[ℤ] Q := orientedHomologyMap (Φ.nerveProj (Nat.zero_le (a + d))) ℤ 1
    have hf : Function.Surjective f :=
      nerveProj_orientedHomology_one_surjective_of_noCorner hn hcard hnc (Nat.zero_le (a + d)) ℤ
    obtain ⟨sec, hsec⟩ :=
      LinearMap.exists_rightInverse_of_surjective f (LinearMap.range_eq_top.mpr hf)
    have hsec_inj : Function.Injective sec :=
      Function.LeftInverse.injective (LinearMap.congr_fun hsec)
    exact LinearMap.finrank_le_finrank_of_injective hsec_inj

private lemma finrank_nerveComplex_one_step_mul_le {n : Fin 2 → ℕ} (hn : ∀ s, 2 ≤ n s)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (hnc : SatisfiesNoCorner hn ω)
    {j ℓ : ℕ} (hjℓ : j + 1 ≤ ℓ) :
    Nat.card ↥(ω j).1 *
        Module.finrank ℤ
          (((fractalCubeNIFS hn ω).nerveComplex (j + 1) ℓ).toPreAbstractSimplicialComplex
            |>.OrientedHomology ℤ 1) ≤
      Module.finrank ℤ
        (((fractalCubeNIFS hn ω).nerveComplex j ℓ).toPreAbstractSimplicialComplex
          |>.OrientedHomology ℤ 1) := by
  classical
  let Φ := fractalCubeNIFS hn ω
  have _ : Finite (StageWord (fun s ↦ ↥(ω s).1) j ℓ) :=
    inferInstanceAs (Finite (∀ r : Fin (ℓ - j), ↥(ω (j + r.1)).1))
  have _ : Finite (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex.vertices := Set.toFinite _
  have _ : IsNoetherian ℤ ((Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex.OrientedChain ℤ 1) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ _
  have _ : Module.Finite ℤ
      ((Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have _ : Module.Free ℤ
      ((Φ.nerveComplex (j + 1) ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) :=
    moduleFree_nerveComplex_orientedHomology_of_noCorner hn hnc (j + 1) ℓ 1
  have _ : Subsingleton (Φ.SubcomplexRelHomology (Nat.le_succ j) hjℓ ℤ 2) :=
    subsingleton_orientedRelHomology_of_card_le (Φ.subcomplexMjkl_le (Nat.le_succ j) hjℓ) ℤ
      fun σ hσ ↦ (card_le_two_of_mem_nerveComplex_of_noCorner hn hnc hσ).trans (by omega)
  let ι₁ := Φ.subcomplexInclusionHomologyMap (Nat.le_succ j) hjℓ ℤ 1
  have hinj : Function.Injective ι₁ := by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨z, rfl⟩ := (Φ.subcomplexPair_exact_connecting_inclusion (Nat.le_succ j) hjℓ ℤ 1 x).mp hx
    rw [Subsingleton.elim z 0, map_zero]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hm := Φ.finrank_subcomplexMjkl_orientedHomology (Nat.le_succ j) hjℓ 1
  have hcard1 : Nat.card (StageWord (fun s ↦ ↥(ω s).1) j (j + 1)) = Nat.card ↥(ω j).1 :=
    Nat.card_congr (stageWordOneEquiv (fun s ↦ ↥(ω s).1) j)
  rw [hcard1] at hm
  rwa [hm] at hle

private lemma finrank_nerveComplex_one_le_sq_card {n : Fin 2 → ℕ}
    (hn : ∀ s, 2 ≤ n s) (ω : ℕ → NonemptySubsets (CubeIndex n)) (j k : ℕ) :
    Module.finrank ℤ
        (((fractalCubeNIFS hn ω).nerveComplex j k).toPreAbstractSimplicialComplex
          |>.OrientedHomology ℤ 1) ≤
      Nat.card (StageWord (fun s ↦ ↥(ω s).1) j k) ^ 2 := by
  classical
  let K := ((fractalCubeNIFS hn ω).nerveComplex j k).toPreAbstractSimplicialComplex
  let W := StageWord (fun s ↦ ↥(ω s).1) j k
  let _ : LinearOrder W := IsWellOrder.linearOrder WellOrderingRel
  have _ : Finite W := inferInstanceAs (Finite (∀ r : Fin (k - j), ↥(ω (j + r.1)).1))
  let _ : Fintype W := Fintype.ofFinite W
  have _ : Finite K.vertices := Set.toFinite _
  let _ : Fintype (K.FaceCell 1) := Fintype.ofFinite _
  have _ : IsNoetherian ℤ (K.OrientedChain ℤ 1) := isNoetherian_of_isNoetherianRing_of_finite ℤ _
  have _ : Module.Finite ℤ (LinearMap.ker (K.orientedOutBoundary ℤ 1)) := inferInstance
  have hq : Module.finrank ℤ (K.OrientedHomology ℤ 1) ≤
      Module.finrank ℤ (LinearMap.ker (K.orientedOutBoundary ℤ 1)) :=
    Submodule.finrank_quotient_le _
  have hker : Module.finrank ℤ (LinearMap.ker (K.orientedOutBoundary ℤ 1)) ≤
      Module.finrank ℤ (K.OrientedChain ℤ 1) :=
    Submodule.finrank_le _
  have hchain : Module.finrank ℤ (K.OrientedChain ℤ 1) = Nat.card (K.FaceCell 1) := by
    rw [(K.orientedChainEquivFaceCell ℤ 1).finrank_eq, Module.finrank_finsupp_self,
      Nat.card_eq_fintype_card]
  have hcell : Nat.card (K.FaceCell 1) ≤ Nat.card W ^ 2 := by
    let toPair : K.FaceCell 1 → W × W := fun c ↦
      (c.1.1.orderEmbOfFin c.2 0, c.1.1.orderEmbOfFin c.2 1)
    have hinj : Function.Injective toPair := fun c₁ c₂ h ↦ by
      have h0 : c₁.1.1.orderEmbOfFin c₁.2 0 = c₂.1.1.orderEmbOfFin c₂.2 0 := congrArg Prod.fst h
      have h1 : c₁.1.1.orderEmbOfFin c₁.2 1 = c₂.1.1.orderEmbOfFin c₂.2 1 := congrArg Prod.snd h
      have hset : ∀ c : K.FaceCell 1,
          c.1.1 = {c.1.1.orderEmbOfFin c.2 0, c.1.1.orderEmbOfFin c.2 1} := fun c ↦ by
        have hne : c.1.1.orderEmbOfFin c.2 0 ≠ c.1.1.orderEmbOfFin c.2 1 :=
          fun hc ↦ Fin.zero_ne_one ((c.1.1.orderEmbOfFin c.2).injective hc)
        refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
          (by rw [c.2, Finset.card_pair hne])).symm
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact Finset.orderEmbOfFin_mem c.1.1 c.2 0
        · rw [Finset.mem_singleton.mp hx1]; exact Finset.orderEmbOfFin_mem c.1.1 c.2 1
      exact Subtype.ext (Subtype.ext ((hset c₁).trans (by rw [h0, h1, ← hset c₂])))
    calc Nat.card (K.FaceCell 1) ≤ Nat.card (W × W) := Nat.card_le_card_of_injective toPair hinj
      _ = Nat.card W ^ 2 := by rw [Nat.card_prod, sq]
  change Module.finrank ℤ (K.OrientedHomology ℤ 1) ≤ Nat.card W ^ 2
  omega

/-! ### 2. Theorem 6.16 (`th:H1growthInf`): almost-sure asymptotic lower bound on $H_1$ rank -/

/-- Explicit samplewise lower-bound form of Theorem 6.16 (`th:H1growthInf`, `L2086–2094`), shared
with Theorem 6.22 (`th:randomSqDim2` items 1b & 2): almost surely there is a sequence
`tau : ℕ → ℕ` with `tau k / k → 1` and `(n 0 * n 1 - r) ^ tau k ≤ rk H_1(N_{0, k}; ℤ)` eventually.
-/
theorem ae_exists_tau_le_finrank_orientedHomology_one {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr1 : 1 ≤ r) (hr_lt : r < min (n 0) (n 1))
    (hgt2 : 2 < n 0 ∨ 2 < n 1) (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      SatisfiesNoCorner hn (fun j ↦ (ω j).1) ∧
      ∃ tau : ℕ → ℕ,
        Tendsto (fun k : ℕ ↦ (tau k : ℝ) / (k : ℝ)) atTop (𝓝 1) ∧
        ∀ᶠ k in atTop,
          (n 0 * n 1 - r) ^ tau k ≤
            Module.finrank ℤ
              (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
                |>.OrientedHomology ℤ 1) := by
  classical
  obtain ⟨s_cyc, hs_cyc⟩ := exists_codimRSubset_hasTwoByTwoBlock hn hr_lt hgt2 hr
  let hit : (Fin 1 → ↥(CodimRSubsets n r)) → Prop := fun g ↦ HasTwoByTwoBlock hn (g 0).1.1
  let g₀ : Fin 1 → ↥(CodimRSubsets n r) := ![s_cyc]
  have hhit₀ : hit g₀ := hs_cyc
  have hae_nc := ae_satisfiesNoCorner hn hr1 hr
  have hae_ren := ae_tendsto_lastBlockHitCount_mul_div_atTop (codimRUniformMeasure hn hr)
    (le_refl 1) (hit := hit) hhit₀
    (fun idx ↦ codimRUniformMeasure_singleton_pos hn hr (g₀ idx))
  refine (hae_nc.and hae_ren).mono fun ω ⟨hnc, hev_pos, htend_raw⟩ ↦ ⟨hnc, ?_⟩
  let tau (k : ℕ) : ℕ := lastBlockHitCount 1 hit ω (k / 1) - 1
  have htend_tau : Tendsto (fun k : ℕ ↦ (tau k : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
    have h1k : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub := htend_raw.sub h1k
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hev_pos] with k hk_pos
    simp only [one_mul, Nat.div_one]
    dsimp only [tau]
    rw [Nat.div_one] at hk_pos ⊢
    rw [Nat.cast_sub hk_pos, Nat.cast_one, sub_div]
  refine ⟨tau, htend_tau, ?_⟩
  filter_upwards [hev_pos, eventually_ge_atTop 1] with k hk_pos _
  have hcard_lt : ∀ s : ℕ,
      ((Set.univ : Set (CubeIndex n)) \ ((ω s).1).1).ncard < min (n 0) (n 1) := fun s ↦ by
    rw [ncard_compl_codimRSubsets (ω s)]; exact hr_lt
  have htau_lt_k : tau k + 1 ≤ k := by
    have hle := lastBlockHitCount_le 1 hit ω (k / 1)
    dsimp only [tau]; omega
  have hblk_tau : HasTwoByTwoBlock hn ((ω (tau k)).1).1 := by
    have hh := hit_of_pos_lastBlockHitCount hk_pos
    simpa [hit, tau] using hh
  have hrk1 : 1 ≤ Module.finrank ℤ
      (((randomFractalCubeNIFS hn ω).nerveComplex (tau k)
        (tau k + 1)).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) :=
    one_le_finrank_nerveComplex_one_of_twoByTwoBlock hn hcard_lt hnc hblk_tau
  have hamp : ∀ m : ℕ, m ≤ tau k →
      (n 0 * n 1 - r) ^ m *
        Module.finrank ℤ
          (((randomFractalCubeNIFS hn ω).nerveComplex m (tau k + 1)).toPreAbstractSimplicialComplex
            |>.OrientedHomology ℤ 1) ≤
      Module.finrank ℤ
        (((randomFractalCubeNIFS hn ω).nerveComplex 0 (tau k + 1)).toPreAbstractSimplicialComplex
          |>.OrientedHomology ℤ 1) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hstep := finrank_nerveComplex_one_step_mul_le hn hnc (j := m) (ℓ := tau k + 1) (by omega)
      have hcard_m : Nat.card ↥((ω m).1).1 = n 0 * n 1 - r := by
        rw [natCard_elem_codimRSubsets (ω m), Fin.prod_univ_two]
      rw [hcard_m] at hstep
      calc (n 0 * n 1 - r) ^ (m + 1) *
            Module.finrank ℤ
              (((randomFractalCubeNIFS hn ω).nerveComplex (m + 1)
                (tau k + 1)).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1)
          = (n 0 * n 1 - r) ^ m *
              ((n 0 * n 1 - r) *
                Module.finrank ℤ
                  (((randomFractalCubeNIFS hn ω).nerveComplex (m + 1)
                    (tau k + 1)).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1)) := by
              rw [pow_succ, mul_assoc]
        _ ≤ (n 0 * n 1 - r) ^ m *
              Module.finrank ℤ
                (((randomFractalCubeNIFS hn ω).nerveComplex m
                  (tau k + 1)).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) :=
              Nat.mul_le_mul_left _ hstep
        _ ≤ _ := ih (by omega)
  have hmono := finrank_nerveComplex_one_mono_right hn hcard_lt hnc htau_lt_k
  calc (n 0 * n 1 - r) ^ tau k
      ≤ (n 0 * n 1 - r) ^ tau k *
          Module.finrank ℤ
            (((randomFractalCubeNIFS hn ω).nerveComplex (tau k)
              (tau k + 1)).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) :=
        Nat.le_mul_of_pos_right _ hrk1
    _ ≤ Module.finrank ℤ
          (((randomFractalCubeNIFS hn ω).nerveComplex 0
            (tau k + 1)).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) :=
        hamp (tau k) le_rfl
    _ ≤ _ := hmono

/-- **Theorem 6.16 (`th:H1growthInf`, `L2011–2107`)**: for $d = 2$, $1 \le r < \min\{n_0, n_1\}$,
and $2 < n_0 \lor 2 < n_1$, almost surely under `codimRProductMeasure hn hr`,
$$\liminf_{k \to \infty} \frac{1}{k} \log \mathrm{rank}\, H_1(\mathcal{N}_{0, k}; \mathbb{Z}) \ge
  \log(n_0 n_1 - r).$$ -/
theorem ae_liminf_log_finrank_orientedHomology_one_div_ge {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr1 : 1 ≤ r) (hr_lt : r < min (n 0) (n 1))
    (hgt2 : 2 < n 0 ∨ 2 < n 1) (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      Real.log ((n 0 * n 1 - r : ℕ) : ℝ) ≤
        Filter.liminf
          (fun k : ℕ ↦
            Real.log
              (Module.finrank ℤ
                (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
                  |>.OrientedHomology ℤ 1) : ℝ) / (k : ℝ))
          atTop := by
  refine (ae_exists_tau_le_finrank_orientedHomology_one hn hr1 hr_lt hgt2 hr).mono
    fun ω ⟨_, tau, htend_tau, hev_ge⟩ ↦ ?_
  let B_nat := n 0 * n 1 - r
  have hB_ge2 : 2 ≤ B_nat := by
    dsimp only [B_nat]
    have h0 := hn 0; have h1 := hn 1
    have hr0 : r + 1 ≤ n 0 := lt_of_lt_of_le hr_lt (min_le_left _ _)
    have hmul : r + 2 ≤ n 0 * n 1 := by nlinarith
    omega
  let B : ℝ := (B_nat : ℝ)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg (by dsimp only [B]; exact_mod_cast (by omega))
  let l (k : ℕ) : ℝ := ((tau k : ℝ) / (k : ℝ)) * Real.log B
  let u (k : ℕ) : ℝ :=
    Real.log
      (Module.finrank ℤ
        (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
          |>.OrientedHomology ℤ 1) : ℝ) / (k : ℝ)
  have hl_tend : Tendsto l atTop (𝓝 (Real.log B)) := by
    simpa only [l, one_mul] using htend_tau.mul_const (Real.log B)
  have hlu : ∀ᶠ k in atTop, l k ≤ u k := by
    filter_upwards [hev_ge, eventually_ge_atTop 1] with k hk_ge hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hpow_pos : (0 : ℝ) < B ^ tau k := pow_pos hB_pos _
    have hge_r : B ^ tau k ≤
        (Module.finrank ℤ
          (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
            |>.OrientedHomology ℤ 1) : ℝ) := by
      dsimp only [B, B_nat]; exact_mod_cast hk_ge
    have hlog := Real.log_le_log hpow_pos hge_r
    rw [Real.log_pow] at hlog
    dsimp only [l, u]
    calc ((tau k : ℝ) / (k : ℝ)) * Real.log B
        = ((tau k : ℝ) * Real.log B) / (k : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hlog hk_pos.le
  have hu_bdd : ∀ᶠ k in atTop, u k ≤ 2 * Real.log B := by
    filter_upwards [eventually_ge_atTop 1] with k hk1
    let rk := Module.finrank ℤ
      (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
        |>.OrientedHomology ℤ 1)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    by_cases hrk0 : rk = 0
    · dsimp only [u]; change Real.log (rk : ℝ) / (k : ℝ) ≤ _
      rw [hrk0, Nat.cast_zero, Real.log_zero, zero_div]; linarith
    · have hrk_pos : (0 : ℝ) < (rk : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrk0)
      have hsq := finrank_nerveComplex_one_le_sq_card hn (fun s ↦ (ω s).1) 0 k
      have hcard_w : Nat.card (StageWord (fun s ↦ ↥((ω s).1).1) 0 k) = B_nat ^ k := by
        let _ : ∀ s, Fintype ↥((ω s).1).1 := fun _ ↦ Fintype.ofFinite _
        change Nat.card (∀ idx : Fin (k - 0), ↥((ω (0 + idx.1)).1).1) = _
        rw [Nat.card_eq_fintype_card, Fintype.card_pi]
        have hterm : ∀ idx : Fin (k - 0), Fintype.card ↥((ω (0 + idx.1)).1).1 = B_nat :=
          fun idx ↦ by
            rw [← Nat.card_eq_fintype_card, natCard_elem_codimRSubsets (ω (0 + idx.1)),
              Fin.prod_univ_two]
        simp_rw [hterm]
        rw [Finset.prod_const, Finset.card_fin, Nat.sub_zero]
      rw [hcard_w, ← pow_mul] at hsq
      have hsq_r : (rk : ℝ) ≤ B ^ (k * 2) := by dsimp only [B]; exact_mod_cast hsq
      have hlog := Real.log_le_log hrk_pos hsq_r
      rw [Real.log_pow] at hlog
      dsimp only [u]; change Real.log (rk : ℝ) / (k : ℝ) ≤ _
      calc Real.log (rk : ℝ) / (k : ℝ)
          ≤ (((k * 2 : ℕ) : ℝ) * Real.log B) / (k : ℝ) :=
            div_le_div_of_nonneg_right hlog hk_pos.le
        _ = 2 * Real.log B := by push_cast; field_simp [hk_pos.ne']
  have hl_bdd : atTop.IsBoundedUnder (· ≥ ·) l := hl_tend.isBoundedUnder_ge
  have hu_cobdd : atTop.IsCoboundedUnder (· ≥ ·) u :=
    isCoboundedUnder_ge_of_eventually_le atTop hu_bdd
  exact hl_tend.liminf_eq.symm.trans_le (liminf_le_liminf hlu hl_bdd hu_cobdd)

/-! ### 3. Theorem 6.22 (`th:randomSqDim2`): full planar homology & component phase diagram -/

/-- **Theorem 6.22 (`th:randomSqDim2`, `L2319`, `q ≥ 2` vanishing)**: for $d = 2$ and
$1 \le r \le n_0 n_1 - 1$, almost surely under `codimRProductMeasure hn hr`,
$\check{H}_q(J(\omega); \mathbb{Z}) = 0$ for every $q \ge 2$. -/
theorem ae_subsingleton_cechHomology_ge_two {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr1 : 1 ≤ r) (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      ∀ q : ℕ, 2 ≤ q →
        Subsingleton (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ q) := by
  refine (ae_satisfiesNoCorner hn hr1 hr).mono fun ω hnc q hq ↦ ?_
  classical
  let Φ := randomFractalCubeNIFS hn ω
  refine (Φ.cechSumiHomologyIntEquivCechHomology q).toEquiv.subsingleton_congr.mp ?_
  refine ⟨fun x y ↦ Subtype.ext (funext fun m ↦ ?_)⟩
  have _ : Subsingleton
      ((Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.OrientedHomology ℤ q) :=
    subsingleton_orientedHomology_nerveComplex_of_noCorner hn hnc 0 (m + 1) ℤ hq
  exact Subsingleton.elim _ _

/-- **Theorem 6.22, Item 1 (`th:randomSqDim2`, `L2322`)**: for $d = 2$ and $r = 1$, every sample
`ω : ℕ → ↥(CodimRSubsets n 1)` has $\check{H}_0(J(\omega); \mathbb{Z}) \simeq_{\mathbb{Z}}
\mathbb{Z}$. -/
def randomFractalCubeCechHomologyZeroEquivInt {n : Fin 2 → ℕ} (hn : ∀ s, 2 ≤ n s)
    (ω : ℕ → ↥(CodimRSubsets n 1)) :
    CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 0 ≃ₗ[ℤ] ℤ := by
  have hconn := (randomFractalCube_isConnected_locallyConnected_of_lt hn (by decide : 1 < 2) ω).1
  have _ : ConnectedSpace ↥(randomFractalCubeLimitSet hn ω) :=
    isConnected_iff_connectedSpace.mp hconn
  exact cechHomologyZeroConnectedEquiv ↥(randomFractalCubeLimitSet hn ω) ℤ

private lemma subsingleton_single_step_two_by_two_codimOne
    {ω : ℕ → NonemptySubsets (CubeIndex ![2, 2])}
    (hcard : ∀ s : ℕ, ((Set.univ : Set (CubeIndex ![2, 2])) \ (ω s).1).ncard = 1)
    (hnc : SatisfiesNoCorner (n := ![2, 2]) (fun s ↦ by fin_cases s <;> decide) ω) (k : ℕ) :
    Subsingleton
      (((fractalCubeNIFS (fun s ↦ by fin_cases s <;> decide) ω).nerveComplex k
        (k + 1)).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) := by
  classical
  let hn : ∀ s : Fin 2, 2 ≤ (![2, 2] : Fin 2 → ℕ) s := fun s ↦ by fin_cases s <;> decide
  let Φ := fractalCubeNIFS hn ω
  let K := (Φ.nerveComplex k (k + 1)).toPreAbstractSimplicialComplex
  -- Embed discrete subcomplex `M_disc` on the same 3 vertices into `K` and apply Euler:
  let M_disc : PreAbstractSimplicialComplex (StageWord (fun s ↦ ↥(ω s).1) k (k + 1)) :=
    { faces := {σ | ∃ v : StageWord (fun s ↦ ↥(ω s).1) k (k + 1), σ = {v}}
      isRelLowerSet_faces := fun {_} ⟨v, hσ⟩ ↦
        ⟨hσ ▸ Finset.singleton_nonempty v, fun τ hτσ hτne ↦
          ⟨v, Finset.eq_singleton_iff_nonempty_unique_mem.mpr
            ⟨hτne, fun x hx ↦ Finset.mem_singleton.mp (hσ ▸ hτσ hx)⟩⟩⟩ }
  have hMK : M_disc ≤ K := fun σ ⟨v, hσ⟩ ↦ hσ ▸ (Φ.nerveComplex k (k + 1)).singleton_mem v
  have hV : M_disc.vertices = K.vertices := Set.Subset.antisymm (vertices_mono hMK)
    fun v _ ↦ ⟨v, rfl⟩
  have hdim : ∀ σ ∈ K, σ.card ≤ 2 :=
    fun _ hσ ↦ card_le_two_of_mem_nerveComplex_of_noCorner hn hnc hσ
  have _ : Finite (StageWord (fun s ↦ ↥(ω s).1) k (k + 1)) :=
    inferInstanceAs (Finite (∀ r : Fin (k + 1 - k), ↥(ω (k + r.1)).1))
  have _ : Finite K.vertices := Set.toFinite _
  have heuler := euler_finrank_orientedPair_of_vertices_eq_of_card_le_two hMK hV hdim
  -- `M_disc` has no 1-simplices, so `rk H_1(M_disc) = 0`, and 3 isolated components (`rk H_0 = 3`):
  have hM1 : Module.finrank ℤ (M_disc.OrientedHomology ℤ 1) = 0 := by
    have _ : Subsingleton (M_disc.OrientedHomology ℤ 1) :=
      subsingleton_orientedHomology_of_card_le ℤ fun σ ⟨v, hσ⟩ ↦ by rw [hσ]; simp
    exact Module.finrank_zero_of_subsingleton
  have hcard_ωk : Nat.card ↥(ω k).1 = 3 := by
    let _ : Fintype ↥(ω k).1 := Fintype.ofFinite _
    have hdisj : Disjoint (ω k).1 ((Set.univ : Set (CubeIndex ![2, 2])) \ (ω k).1) :=
      disjoint_sdiff_self_right
    have hunion : (ω k).1 ∪ ((Set.univ : Set (CubeIndex ![2, 2])) \ (ω k).1) = Set.univ := by
      ext x
      exact ⟨fun _ ↦ trivial, fun _ ↦ (em (x ∈ (ω k).1)).imp id fun h ↦ ⟨trivial, h⟩⟩
    have hsum := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    have huniv : (Set.univ : Set (CubeIndex ![2, 2])).ncard = 4 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide
    rw [hunion, huniv, hcard k, Set.ncard_eq_toFinset_card'] at hsum
    have hnat : Nat.card ↥(ω k).1 = (ω k).1.toFinset.card := by
      rw [Nat.card_eq_fintype_card]; simp
    omega
  have hM0 : Module.finrank ℤ (M_disc.OrientedHomology ℤ 0) = 3 := by
    have _ : Finite M_disc.vertices := by rwa [hV]
    let _ : Fintype M_disc.SimplicialComponents := Fintype.ofFinite _
    rw [(M_disc.orientedHomologyZeroEquiv ℤ).finrank_eq, Module.finrank_finsupp_self,
      ← Nat.card_eq_fintype_card]
    have hbij : Function.Bijective
        (fun w : StageWord (fun s ↦ ↥(ω s).1) k (k + 1) ↦
          (Quot.mk M_disc.EdgePathRel ⟨w, ⟨w, rfl⟩⟩ : M_disc.SimplicialComponents)) := by
      refine ⟨fun w₁ w₂ hc ↦ ?_,
        fun c ↦ by rcases Quot.exists_rep c with ⟨⟨w, _⟩, rfl⟩; exact ⟨w, rfl⟩⟩
      have hrel := simplicialComponents_mk_eq_iff.mp hc
      rw [edgePathRel_def] at hrel
      have heq_vert : ∀ u : M_disc.vertices,
          Relation.ReflTransGen (fun a b : M_disc.vertices ↦ ({a.1, b.1} : Finset _) ∈ M_disc)
            ⟨w₁, ⟨w₁, rfl⟩⟩ u → u.1 = w₁ := by
        intro u hp; induction hp with
        | refl => rfl
        | @tail a b _ hab ih =>
          rcases hab with ⟨v, hv⟩
          have ha : a.1 = v := Finset.mem_singleton.mp (hv ▸ Finset.mem_insert_self _ _)
          have hb : b.1 = v :=
            Finset.mem_singleton.mp (hv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          exact hb.trans (ha.symm.trans ih)
      exact (heq_vert _ hrel).symm
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij),
      Nat.card_congr (stageWordOneEquiv (fun s ↦ ↥(ω s).1) k), hcard_ωk]
  -- `K` is connected (`r = 1 < 2`), so `rk H_0(K) = 1`:
  have hK_conn : K.IsConnectedComplex :=
    isConnectedComplex_nerveComplex_succ_fractalCubeNIFS hn
      (fun j ↦ by rw [hcard j]; decide) k
  have hK0 : Module.finrank ℤ (K.OrientedHomology ℤ 0) = 1 := by
    rw [(hK_conn.orientedHomologyZeroEquiv ℤ).finrank_eq, Module.finrank_self]
  -- `RelativeCrossEdgeSet hn ω k (k + 1)` matches `{e | (e ∈ K ∧ e ∉ M_disc) ∧ e.card = 2}`:
  have hrel2 : Module.finrank ℤ (OrientedRelHomology K M_disc hMK ℤ 1) = 2 := by
    rw [finrank_orientedRelHomology_one_of_vertices_eq_of_card_le_two hMK hV hdim]
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun e ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩)).trans
      (natCard_relativeCrossEdgeSet_two_by_two_codimOne hn hcard hnc (le_refl (k + 1)))
    · rw [mem_relativeCrossEdgeSet_iff hn hnc (le_refl (k + 1))]
      refine ⟨⟨he.1.1, fun heM ↦ he.1.2 ?_⟩, he.2⟩
      rw [Φ.mem_subcomplexMjkl_iff] at heM
      rcases heM with ⟨u, τ, hτ, rfl⟩
      have hcard0 : ∀ v ∈ τ, v = stageWordNil _ (k + 1) :=
        fun v _ ↦ Subsingleton.elim _ _
      obtain ⟨v₀, hv₀⟩ := (Φ.mem_nerveComplex_iff.mp hτ).1
      refine ⟨xiVertex (Nat.le_succ k) (le_refl (k + 1)) u (stageWordNil _ (k + 1)), ?_⟩
      ext x; simp only [Finset.mem_image, Finset.mem_singleton]
      exact ⟨fun ⟨v, _, hvx⟩ ↦ hvx ▸ by rw [hcard0 v ‹_›],
        fun hx ↦ ⟨v₀, hv₀, hx ▸ by rw [hcard0 v₀ hv₀]⟩⟩
    · have hmem := (mem_relativeCrossEdgeSet_iff hn hnc (le_refl (k + 1))).mp he
      refine ⟨⟨hmem.1.1, fun ⟨v, hv⟩ ↦ ?_⟩, hmem.2⟩
      have hc := hmem.2; rw [hv, Finset.card_singleton] at hc; omega
  have hrkK1 : Module.finrank ℤ (K.OrientedHomology ℤ 1) = 0 := by
    rw [hM1, hrel2, hM0, hK0] at heuler; omega
  have _ : Module.Free ℤ (K.OrientedHomology ℤ 1) :=
    moduleFree_nerveComplex_orientedHomology_of_noCorner hn hnc k (k + 1) 1
  have _ : IsNoetherian ℤ (K.OrientedChain ℤ 1) := isNoetherian_of_isNoetherianRing_of_finite ℤ _
  have _ : Module.Finite ℤ (K.OrientedHomology ℤ 1) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  let b := Module.Free.chooseBasis ℤ (K.OrientedHomology ℤ 1)
  rw [Module.finrank_eq_card_chooseBasisIndex, Fintype.card_eq_zero_iff] at hrkK1
  have _ : IsEmpty (Module.Free.ChooseBasisIndex ℤ (K.OrientedHomology ℤ 1)) := hrkK1
  exact b.repr.toEquiv.subsingleton

/-- Deterministic backward-induction core of Theorem 6.22, Item 1a (`L2350–2374`): for
$n = ![2, 2]$, `#(I \ I^{(s)}) = 1` at every stage, and `SatisfiesNoCorner`, every nerve
$\mathcal{N}_{j, \ell}$ ($j < \ell$) satisfies `Subsingleton H_1(N_{j, ℓ}; ℤ)`. -/
theorem subsingleton_nerveComplex_one_two_by_two_of_noCorner
    {ω : ℕ → NonemptySubsets (CubeIndex ![2, 2])}
    (hcard : ∀ s : ℕ, ((Set.univ : Set (CubeIndex ![2, 2])) \ (ω s).1).ncard = 1)
    (hnc : SatisfiesNoCorner (n := ![2, 2]) (fun s ↦ by fin_cases s <;> decide) ω)
    {j ℓ : ℕ} (hjℓ : j < ℓ) :
    Subsingleton
      (((fractalCubeNIFS (fun s ↦ by fin_cases s <;> decide) ω).nerveComplex j
        ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) := by
  classical
  let hn : ∀ s : Fin 2, 2 ≤ (![2, 2] : Fin 2 → ℕ) s := fun s ↦ by fin_cases s <;> decide
  let Φ := fractalCubeNIFS hn ω
  have hsucc : ∀ s : ℕ, (Φ.nerveComplex s (s + 1)).toPreAbstractSimplicialComplex
      |>.IsConnectedComplex :=
    isConnectedComplex_nerveComplex_succ_fractalCubeNIFS hn fun s ↦ by rw [hcard s]; decide
  have hrkH0 : ∀ m : ℕ, m < ℓ →
      Module.finrank ℤ
        ((Φ.nerveComplex m ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0) = 1 := by
    intro m hm
    have hsub_all : ∀ q : ℕ, Subsingleton (Φ.NerveComponents m (m + (q + 1))) := by
      intro q
      induction q with
      | zero => exact (isConnectedComplex_iff _).mp (hsucc m) |>.2
      | succ q ih =>
        have _ := ih
        exact (Φ.nerveComponentsProj_bijective_of_isConnectedComplex
          (Nat.le_add_right m (q + 1)) (hsucc (m + (q + 1)))).1.subsingleton
    have hconn : (Φ.nerveComplex m ℓ).toPreAbstractSimplicialComplex.IsConnectedComplex := by
      have _ : Nonempty (StageWord (fun s ↦ ↥(ω s).1) m ℓ) :=
        inferInstanceAs (Nonempty (∀ r : Fin (ℓ - m), ↥(ω (m + r.1)).1))
      have hsub_fn : ∀ b : ℕ, b = m + ((ℓ - (m + 1)) + 1) →
          Subsingleton (Φ.NerveComponents m b) := by
        rintro _ rfl; exact hsub_all (ℓ - (m + 1))
      have hsub_mℓ : Subsingleton (Φ.NerveComponents m ℓ) := hsub_fn ℓ (by omega)
      exact (isConnectedComplex_iff _).mpr
        ⟨⟨Classical.arbitrary _, (Φ.nerveComplex m ℓ).singleton_mem _⟩, hsub_mℓ⟩
    rw [(hconn.orientedHomologyZeroEquiv ℤ).finrank_eq, Module.finrank_self]
  have hcard_3 : ∀ s : ℕ, Nat.card ↥(ω s).1 = 3 := fun s ↦ by
    let _ : Fintype ↥(ω s).1 := Fintype.ofFinite _
    have hdisj : Disjoint (ω s).1 ((Set.univ : Set (CubeIndex ![2, 2])) \ (ω s).1) :=
      disjoint_sdiff_self_right
    have hunion : (ω s).1 ∪ ((Set.univ : Set (CubeIndex ![2, 2])) \ (ω s).1) = Set.univ := by
      ext x
      exact ⟨fun _ ↦ trivial, fun _ ↦ (em (x ∈ (ω s).1)).imp id fun h ↦ ⟨trivial, h⟩⟩
    have hsum := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    have huniv : (Set.univ : Set (CubeIndex ![2, 2])).ncard = 4 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]; decide
    rw [hunion, huniv, hcard s, Set.ncard_eq_toFinset_card'] at hsum
    have hnat : Nat.card ↥(ω s).1 = (ω s).1.toFinset.card := by
      rw [Nat.card_eq_fintype_card]; simp
    omega
  -- Induct on `d = ℓ - 1 - j`:
  suffices hfin0 : ∀ d : ℕ, d ≤ ℓ - 1 →
      Module.finrank ℤ
        ((Φ.nerveComplex (ℓ - 1 - d) ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) = 0 by
    have hrk0 := hfin0 (ℓ - 1 - j) (Nat.sub_le _ _)
    rw [show ℓ - 1 - (ℓ - 1 - j) = j by omega] at hrk0
    let K := (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex
    have _ : Module.Free ℤ (K.OrientedHomology ℤ 1) :=
      moduleFree_nerveComplex_orientedHomology_of_noCorner hn hnc j ℓ 1
    have _ : Finite (StageWord (fun s ↦ ↥(ω s).1) j ℓ) :=
      inferInstanceAs (Finite (∀ r : Fin (ℓ - j), ↥(ω (j + r.1)).1))
    have _ : Finite K.vertices := Set.toFinite _
    have _ : IsNoetherian ℤ (K.OrientedChain ℤ 1) := isNoetherian_of_isNoetherianRing_of_finite ℤ _
    have _ : Module.Finite ℤ (K.OrientedHomology ℤ 1) :=
      Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    let b := Module.Free.chooseBasis ℤ (K.OrientedHomology ℤ 1)
    rw [Module.finrank_eq_card_chooseBasisIndex, Fintype.card_eq_zero_iff] at hrk0
    have _ : IsEmpty (Module.Free.ChooseBasisIndex ℤ (K.OrientedHomology ℤ 1)) := hrk0
    exact b.repr.toEquiv.subsingleton
  intro d
  induction d with
  | zero =>
    intro _
    rw [Nat.sub_zero]
    have hsub_fn : ∀ a b : ℕ, a = ℓ - 1 → b = (ℓ - 1) + 1 →
        Subsingleton ((Φ.nerveComplex a b).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) :=
      by rintro _ _ rfl rfl; exact subsingleton_single_step_two_by_two_codimOne hcard hnc (ℓ - 1)
    have _ : Subsingleton
        ((Φ.nerveComplex (ℓ - 1) ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) :=
      hsub_fn (ℓ - 1) ℓ rfl (by omega)
    exact Module.finrank_zero_of_subsingleton
  | succ d ih =>
    intro hd
    let m := ℓ - 1 - (d + 1)
    have hm_succ : m + 1 = ℓ - 1 - d := by omega
    have hm_le : m + 1 ≤ ℓ := by omega
    have hrec := finrank_nerveComplex_one_sub_zero_recurrence hn hnc hm_le
    dsimp only at hrec
    change (Module.finrank ℤ
        ((Φ.nerveComplex m ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) : ℤ) -
      (Module.finrank ℤ
        ((Φ.nerveComplex m ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0) : ℤ) =
      (Nat.card ↥(ω m).1 : ℤ) *
        ((Module.finrank ℤ
            ((Φ.nerveComplex (m + 1) ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) : ℤ) -
          (Module.finrank ℤ
            ((Φ.nerveComplex (m + 1) ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0) :
              ℤ)) +
      (Nat.card ↥(RelativeCrossEdgeSet hn ω m ℓ) : ℤ) at hrec
    rw [hcard_3 m, natCard_relativeCrossEdgeSet_two_by_two_codimOne hn hcard hnc hm_le,
      hrkH0 m (by omega), hrkH0 (m + 1) (by omega), hm_succ, ih (by omega)] at hrec
    change Module.finrank ℤ
      ((Φ.nerveComplex m ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) = 0
    omega

/-- **Theorem 6.22, Item 1a (`th:randomSqDim2`, `L2324`, `L2349–2375`)**: for $n = ![2, 2]$ and
$r = 1$, almost surely under `codimRProductMeasure`, $\check{H}_1(J(\omega); \mathbb{Z}) = 0$. -/
theorem ae_subsingleton_cechHomology_one_two_by_two
    (hn : ∀ s : Fin 2, 2 ≤ (![2, 2] : Fin 2 → ℕ) s := fun s ↦ by fin_cases s <;> decide)
    (hr : 1 ≤ (∏ k : Fin 2, (![2, 2] : Fin 2 → ℕ) k) - 1 := by decide) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      Subsingleton (CechHomology ↥(randomFractalCubeLimitSet hn ω) ℤ 1) := by
  refine (ae_satisfiesNoCorner hn (le_refl 1) hr).mono fun ω hnc ↦ ?_
  classical
  let Φ := randomFractalCubeNIFS hn ω
  refine (Φ.cechSumiHomologyIntEquivCechHomology 1).toEquiv.subsingleton_congr.mp ?_
  refine ⟨fun x y ↦ Subtype.ext (funext fun m ↦ ?_)⟩
  have _ : Subsingleton
      ((Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) :=
    subsingleton_nerveComplex_one_two_by_two_of_noCorner
      (fun s ↦ ncard_compl_codimRSubsets (ω s)) hnc (Nat.succ_pos m)
  exact Subsingleton.elim _ _

private lemma tendsto_log_linear_div_atTop :
    Tendsto (fun k : ℕ ↦ Real.log ((2 * k + 2 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
  have hlog_le_sqrt : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 2 * Real.sqrt x := fun x hx1 ↦ by
    have hx0 : 0 ≤ x := by linarith
    have hx_pos : 0 < x := by linarith
    have hexp1 : Real.sqrt x + 1 ≤ Real.exp (Real.sqrt x) := by
      linarith [Real.add_one_le_exp (Real.sqrt x)]
    have hx_le : x ≤ Real.exp (2 * Real.sqrt x) := by
      calc x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0).symm
        _ ≤ (Real.sqrt x + 1) * (Real.sqrt x + 1) := by nlinarith [Real.sqrt_nonneg x]
        _ ≤ Real.exp (Real.sqrt x) * Real.exp (Real.sqrt x) :=
            mul_le_mul hexp1 hexp1 (by positivity) (Real.exp_nonneg _)
        _ = Real.exp (2 * Real.sqrt x) := by rw [← Real.exp_add, two_mul]
    exact (Real.log_le_log hx_pos hx_le).trans_eq (Real.log_exp _)
  have htend_inv_sqrt : Tendsto (fun k : ℕ ↦ (4 : ℝ) / Real.sqrt (k : ℝ)) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((4 / ε) ^ 2)
    refine ⟨max M 1, fun k hk ↦ ?_⟩
    have hk1 : 1 ≤ k := (le_max_right M 1).trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (by norm_num) hsqrt_pos),
      div_lt_iff₀ hsqrt_pos]
    have hgt : (4 / ε) ^ 2 < (k : ℝ) :=
      hM.trans_le (by exact_mod_cast (le_max_left M 1).trans hk)
    have hlt_sqrt : 4 / ε < Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 / ε)]
      exact Real.sqrt_lt_sqrt (by positivity) hgt
    have := (div_lt_iff₀ hε).mp hlt_sqrt
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_inv_sqrt ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k _
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * k + 2)))
      (Nat.cast_nonneg k)
  · filter_upwards [eventually_ge_atTop 2] with k hk2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hle4k : ((2 * k + 2 : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by
      exact_mod_cast (by omega : 2 * k + 2 ≤ 4 * k)
    have hsqrt_le : Real.sqrt ((2 * k + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      calc Real.sqrt ((2 * k + 2 : ℕ) : ℝ)
          ≤ Real.sqrt (4 * (k : ℝ)) := Real.sqrt_le_sqrt hle4k
        _ = Real.sqrt 4 * Real.sqrt (k : ℝ) := Real.sqrt_mul (by norm_num) (k : ℝ)
        _ = 2 * Real.sqrt (k : ℝ) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlog : Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ 4 * Real.sqrt (k : ℝ) := by
      have h1 := hlog_le_sqrt ((2 * k + 2 : ℕ) : ℝ) (by exact_mod_cast (by omega : 1 ≤ 2 * k + 2))
      linarith
    calc Real.log ((2 * k + 2 : ℕ) : ℝ) / (k : ℝ)
        ≤ (4 * Real.sqrt (k : ℝ)) / (k : ℝ) := div_le_div_of_nonneg_right hlog hk_pos.le
      _ = 4 / Real.sqrt (k : ℝ) := by
          have hk_sq : (k : ℝ) = Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
            (Real.mul_self_sqrt hk_pos.le).symm
          rw [div_eq_div_iff hk_pos.ne' hsqrt_pos.ne']
          nlinarith [hk_sq]

/-- **Theorem 6.22, Items 1b & 2 (`th:randomSqDim2`, `L2325–2332`, `L2377–2446`)**: for $d = 2$,
$1 \le r < \min\{n_0, n_1\}$, and $2 < n_0 \lor 2 < n_1$, almost surely under
`codimRProductMeasure hn hr`,
$$\lim_{k \to \infty} \frac{1}{k} \log \mathrm{rank}\, H_1(\mathcal{N}_{0, k}; \mathbb{Z}) =
  \log(n_0 n_1 - r).$$ -/
theorem ae_tendsto_log_finrank_orientedHomology_one_div {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr1 : 1 ≤ r) (hr_lt : r < min (n 0) (n 1))
    (hgt2 : 2 < n 0 ∨ 2 < n 1) (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      Tendsto
        (fun k : ℕ ↦
          Real.log
            (Module.finrank ℤ
              (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
                |>.OrientedHomology ℤ 1) : ℝ) / (k : ℝ))
        atTop (𝓝 (Real.log ((n 0 * n 1 - r : ℕ) : ℝ))) := by
  classical
  refine (ae_exists_tau_le_finrank_orientedHomology_one hn hr1 hr_lt hgt2 hr).mono
    fun ω ⟨hnc, tau, htend_tau, hev_ge⟩ ↦ ?_
  let B_nat := n 0 * n 1 - r
  have hn0_le_B : n 0 ≤ B_nat := by
    dsimp only [B_nat]
    have h0 := hn 0; have h1 := hn 1
    have hr1_le : r + 1 ≤ n 1 := lt_of_lt_of_le hr_lt (min_le_right _ _)
    have hmul : r + n 0 ≤ n 0 * n 1 := by nlinarith
    omega
  have hn1_le_B : n 1 ≤ B_nat := by
    dsimp only [B_nat]
    have h0 := hn 0; have h1 := hn 1
    have hr0_le : r + 1 ≤ n 0 := lt_of_lt_of_le hr_lt (min_le_left _ _)
    have hmul : r + n 1 ≤ n 0 * n 1 := by nlinarith
    omega
  have hB_ge2 : 2 ≤ B_nat := (hn 0).trans hn0_le_B
  let B : ℝ := (B_nat : ℝ)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg (by dsimp only [B]; exact_mod_cast (by omega))
  -- Lower squeeze sequence:
  have hlo_lim : Tendsto (fun k : ℕ ↦ ((tau k : ℝ) / (k : ℝ)) * Real.log B)
      atTop (𝓝 (Real.log B)) := by
    simpa only [one_mul] using htend_tau.mul_const (Real.log B)
  -- Upper squeeze sequence `(log (2k + 2) + (k + 1) log B) / k → log B`:
  have hhi_lim : Tendsto
      (fun k : ℕ ↦ Real.log ((2 * k + 2 : ℕ) : ℝ) / (k : ℝ) +
        (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * Real.log B)
      atTop (𝓝 (Real.log B)) := by
    have hk1_tend : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
      have h1k : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h := tendsto_const_nhds (x := (1 : ℝ)).add h1k
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk1
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      push_cast; rw [add_div, div_self hk_ne]
    simpa using tendsto_log_linear_div_atTop.add (hk1_tend.mul_const (Real.log B))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hev_ge, eventually_ge_atTop 1] with k hk_ge hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hpow_pos : (0 : ℝ) < B ^ tau k := pow_pos hB_pos _
    have hge_r : B ^ tau k ≤
        (Module.finrank ℤ
          (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
            |>.OrientedHomology ℤ 1) : ℝ) := by
      dsimp only [B, B_nat]; exact_mod_cast hk_ge
    have hlog := Real.log_le_log hpow_pos hge_r
    rw [Real.log_pow] at hlog
    calc ((tau k : ℝ) / (k : ℝ)) * Real.log B
        = ((tau k : ℝ) * Real.log B) / (k : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hlog hk_pos.le
  · filter_upwards [eventually_ge_atTop 1] with k hk1
    let Φ := randomFractalCubeNIFS hn ω
    -- Inductively bound `R(j, k) := rk H_1(N_{j, k}) - rk H_0(N_{j, k})` (`L2420–2436`):
    let R (j : ℕ) : ℤ :=
      (Module.finrank ℤ
          ((Φ.nerveComplex j k).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) : ℤ) -
        (Module.finrank ℤ
          ((Φ.nerveComplex j k).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0) : ℤ)
    have hR_bound : ∀ d : ℕ, d ≤ k - 1 →
        R (k - 1 - d) ≤
          (B_nat : ℤ) ^ d * R (k - 1) + 2 * (d : ℤ) * (B_nat : ℤ) ^ (d + 2) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        let j := k - 1 - (d + 1)
        have hj_succ : j + 1 = k - 1 - d := by omega
        have hj_le : j + 1 ≤ k := by omega
        have hrec := finrank_nerveComplex_one_sub_zero_recurrence hn hnc hj_le
        have hcard_j : Nat.card ↥((ω j).1).1 = B_nat := by
          rw [natCard_elem_codimRSubsets (ω j), Fin.prod_univ_two]
        have hcross_le : Nat.card ↥(RelativeCrossEdgeSet hn (fun s ↦ (ω s).1) j k) ≤
            2 * B_nat ^ (d + 3) := by
          have h1 := natCard_relativeCrossEdgeSet_le hn hnc (j := j) (ℓ := k)
          have hkj : k - j = d + 2 := by omega
          rw [hkj] at h1
          have hp0 : (n 0 - 1) * n 1 ^ (d + 2) ≤ B_nat * B_nat ^ (d + 2) :=
            Nat.mul_le_mul ((Nat.sub_le _ _).trans hn0_le_B) (Nat.pow_le_pow_left hn1_le_B _)
          have hp1 : n 0 ^ (d + 2) * (n 1 - 1) ≤ B_nat ^ (d + 2) * B_nat :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hn0_le_B _) ((Nat.sub_le _ _).trans hn1_le_B)
          calc Nat.card ↥(RelativeCrossEdgeSet hn (fun s ↦ (ω s).1) j k)
              ≤ B_nat * B_nat ^ (d + 2) + B_nat ^ (d + 2) * B_nat :=
                h1.trans (Nat.add_le_add hp0 hp1)
            _ = 2 * B_nat ^ (d + 3) := by rw [pow_succ _ (d + 2)]; ring
        have hrec' : R j = (B_nat : ℤ) * R (k - 1 - d) +
            (Nat.card ↥(RelativeCrossEdgeSet hn (fun s ↦ (ω s).1) j k) : ℤ) := by
          rw [← hcard_j, ← hj_succ]; exact hrec
        have hih := mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity : (0 : ℤ) ≤ B_nat)
        have hcross_z : (Nat.card ↥(RelativeCrossEdgeSet hn (fun s ↦ (ω s).1) j k) : ℤ) ≤
            2 * (B_nat : ℤ) ^ (d + 3) := by exact_mod_cast hcross_le
        calc R j = (B_nat : ℤ) * R (k - 1 - d) +
                (Nat.card ↥(RelativeCrossEdgeSet hn (fun s ↦ (ω s).1) j k) : ℤ) := hrec'
          _ ≤ (B_nat : ℤ) *
                ((B_nat : ℤ) ^ d * R (k - 1) + 2 * (d : ℤ) * (B_nat : ℤ) ^ (d + 2)) +
              2 * (B_nat : ℤ) ^ (d + 3) := add_le_add hih hcross_z
          _ = (B_nat : ℤ) ^ (d + 1) * R (k - 1) +
                2 * ((d + 1 : ℕ) : ℤ) * (B_nat : ℤ) ^ (d + 3) := by
              push_cast; ring
    have hR0 := hR_bound (k - 1) le_rfl
    rw [Nat.sub_self, show k - 1 + 2 = k + 1 by omega] at hR0
    -- Bound `R(k - 1) ≤ B_nat ^ 2` and `rk H_0(N_{0, k}) ≤ B_nat ^ k`:
    have hrk_last : Module.finrank ℤ
        ((Φ.nerveComplex (k - 1) k).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) ≤
        B_nat ^ 2 := by
      have hsq := finrank_nerveComplex_one_le_sq_card hn (fun s ↦ (ω s).1) (k - 1) k
      have h1 : k - (k - 1) = 1 := by omega
      let _ : Fintype ↥((ω (k - 1)).1).1 := Fintype.ofFinite _
      have hcw : Nat.card (StageWord (fun s ↦ ↥((ω s).1).1) (k - 1) k) = B_nat := by
        rw [Nat.card_congr (stageWordShiftZeroEquiv _ (k - 1) k).symm, h1,
          Nat.card_congr (stageWordOneEquiv _ 0),
          natCard_elem_codimRSubsets (ω (k - 1 + 0)), Fin.prod_univ_two]
      rwa [hcw] at hsq
    have hrk_H0 : Module.finrank ℤ
        ((Φ.nerveComplex 0 k).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0) ≤ B_nat ^ k := by
      let K0 := (Φ.nerveComplex 0 k).toPreAbstractSimplicialComplex
      have _ : Finite (StageWord (fun s ↦ ↥((ω s).1).1) 0 k) :=
        inferInstanceAs (Finite (∀ r : Fin (k - 0), ↥((ω (0 + r.1)).1).1))
      let _ : ∀ s, Fintype ↥((ω s).1).1 := fun _ ↦ Fintype.ofFinite _
      have _ : Finite K0.vertices := Set.toFinite _
      let _ : Fintype K0.SimplicialComponents := Fintype.ofFinite _
      rw [(K0.orientedHomologyZeroEquiv ℤ).finrank_eq, Module.finrank_finsupp_self,
        ← Nat.card_eq_fintype_card]
      have hsurj : Function.Surjective
          (fun w : StageWord (fun s ↦ ↥((ω s).1).1) 0 k ↦ Φ.nerveComponentOf 0 k w) := by
        intro c; rcases Quot.exists_rep c with ⟨v, rfl⟩
        refine ⟨v.1, ?_⟩; dsimp only
        rw [Φ.nerveComponentOf_def]
        exact congrArg (Quot.mk _) (Φ.nerveVertex_def 0 k v.1)
      calc Nat.card (Φ.NerveComponents 0 k)
          ≤ Nat.card (StageWord (fun s ↦ ↥((ω s).1).1) 0 k) :=
            Nat.card_le_card_of_surjective _ hsurj
        _ = B_nat ^ k := by
            change Nat.card (∀ idx : Fin (k - 0), ↥((ω (0 + idx.1)).1).1) = _
            rw [Nat.card_eq_fintype_card, Fintype.card_pi]
            have ht : ∀ idx : Fin (k - 0), Fintype.card ↥((ω (0 + idx.1)).1).1 = B_nat :=
              fun idx ↦ by
                rw [← Nat.card_eq_fintype_card, natCard_elem_codimRSubsets (ω (0 + idx.1)),
                  Fin.prod_univ_two]
            simp_rw [ht]
            rw [Finset.prod_const, Finset.card_fin, Nat.sub_zero]
    let rk1 := Module.finrank ℤ
      ((Φ.nerveComplex 0 k).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1)
    have hrk1_le : rk1 ≤ (2 * k + 2) * B_nat ^ (k + 1) := by
      have hRl_le : R (k - 1) ≤ (B_nat : ℤ) ^ 2 := by
        dsimp only [R]
        have : (Module.finrank ℤ
            ((Φ.nerveComplex (k - 1) k).toPreAbstractSimplicialComplex.OrientedHomology ℤ 1) : ℤ) ≤
          (B_nat : ℤ) ^ 2 := by exact_mod_cast hrk_last
        linarith [Nat.cast_nonneg (α := ℤ)
          (Module.finrank ℤ
            ((Φ.nerveComplex (k - 1) k).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0))]
      have hpow_mul : (B_nat : ℤ) ^ (k - 1) * R (k - 1) ≤ (B_nat : ℤ) ^ (k + 1) := by
        calc (B_nat : ℤ) ^ (k - 1) * R (k - 1)
            ≤ (B_nat : ℤ) ^ (k - 1) * (B_nat : ℤ) ^ 2 :=
              mul_le_mul_of_nonneg_left hRl_le (by positivity)
          _ = (B_nat : ℤ) ^ (k + 1) := by rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
      have hH0_z : (Module.finrank ℤ
          ((Φ.nerveComplex 0 k).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0) : ℤ) ≤
          (B_nat : ℤ) ^ (k + 1) := by
        have h1 : B_nat ^ k ≤ B_nat ^ (k + 1) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
        exact_mod_cast hrk_H0.trans h1
      have htot_z : (rk1 : ℤ) ≤ ((2 * k + 2 : ℕ) : ℤ) * (B_nat : ℤ) ^ (k + 1) := by
        have hR0_def : (rk1 : ℤ) = R 0 +
            (Module.finrank ℤ
              ((Φ.nerveComplex 0 k).toPreAbstractSimplicialComplex.OrientedHomology ℤ 0) : ℤ) := by
          dsimp only [R, rk1]; ring
        have hk_sub : ((k - 1 : ℕ) : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.sub_le k 1
        have hterm2 : 2 * ((k - 1 : ℕ) : ℤ) * (B_nat : ℤ) ^ (k + 1) ≤
            2 * (k : ℤ) * (B_nat : ℤ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        push_cast
        linarith
      exact_mod_cast htot_z
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    by_cases hrk1_0 : rk1 = 0
    · change Real.log (rk1 : ℝ) / (k : ℝ) ≤ _
      rw [hrk1_0, Nat.cast_zero, Real.log_zero, zero_div]
      exact add_nonneg
        (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * k + 2))) hk_pos.le)
        (mul_nonneg (div_nonneg (by positivity) hk_pos.le) hlogB_nn)
    · have hrk1_pos : (0 : ℝ) < (rk1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrk1_0)
      have hrk1_r : (rk1 : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) * B ^ (k + 1) := by
        dsimp only [B]; exact_mod_cast hrk1_le
      have hlog := Real.log_le_log hrk1_pos hrk1_r
      rw [Real.log_mul (by positivity) (pow_pos hB_pos _).ne', Real.log_pow] at hlog
      change Real.log (rk1 : ℝ) / (k : ℝ) ≤ _
      calc Real.log (rk1 : ℝ) / (k : ℝ)
          ≤ (Real.log ((2 * k + 2 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.log B) / (k : ℝ) :=
            div_le_div_of_nonneg_right hlog hk_pos.le
        _ = Real.log ((2 * k + 2 : ℕ) : ℝ) / (k : ℝ) +
              (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * Real.log B := by ring

/-- **Theorem 6.22, Item 1b (`th:randomSqDim2`, `L2325–2327`)**: explicit $r = 1$, $(n_0, n_1) \ne
(2, 2)$ specialization of `ae_tendsto_log_finrank_orientedHomology_one_div`. -/
theorem ae_tendsto_log_finrank_orientedHomology_one_div_codimOne {n : Fin 2 → ℕ}
    (hn : ∀ s, 2 ≤ n s) (hne : n ≠ ![2, 2])
    (hr : 1 ≤ (∏ k : Fin 2, n k) - 1) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      Tendsto
        (fun k : ℕ ↦
          Real.log
            (Module.finrank ℤ
              (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
                |>.OrientedHomology ℤ 1) : ℝ) / (k : ℝ))
        atTop (𝓝 (Real.log ((n 0 * n 1 - 1 : ℕ) : ℝ))) := by
  have hgt2 : 2 < n 0 ∨ 2 < n 1 := by
    by_contra hnot; push Not at hnot
    have h0 : n 0 = 2 := le_antisymm hnot.1 (hn 0)
    have h1 : n 1 = 2 := le_antisymm hnot.2 (hn 1)
    exact hne (funext fun s ↦ by rcases fin2_eq_zero_or_one s with rfl | rfl <;> simp [h0, h1])
  exact ae_tendsto_log_finrank_orientedHomology_one_div hn (le_refl 1)
    (lt_min (by have := hn 0; omega) (by have := hn 1; omega)) hgt2 hr

/-- **Theorem 6.22, Item 2 (`th:randomSqDim2`, `L2329–2332`)**: for $2 \le r < \min\{n_0, n_1\}$,
almost surely under `codimRProductMeasure hn hr`, both $q = 0$ and $q = 1$ satisfy
$\lim_{k \to \infty} \frac{1}{k} \log \mathrm{rank}\, H_q(\mathcal{N}_{0, k}; \mathbb{Z}) =
\log(n_0 n_1 - r)$. -/
theorem ae_tendsto_log_finrank_orientedHomology_zero_and_one_div {n : Fin 2 → ℕ} {r : ℕ}
    (hn : ∀ s, 2 ≤ n s) (hr2 : 2 ≤ r) (hr_lt : r < min (n 0) (n 1))
    (hr : r ≤ (∏ k : Fin 2, n k) - 1) :
    ∀ᵐ ω ∂codimRProductMeasure hn hr,
      ∀ q ∈ ({0, 1} : Set ℕ),
        Tendsto
          (fun k : ℕ ↦
            Real.log
              (Module.finrank ℤ
                (((randomFractalCubeNIFS hn ω).nerveComplex 0 k).toPreAbstractSimplicialComplex
                  |>.OrientedHomology ℤ q) : ℝ) / (k : ℝ))
          atTop (𝓝 (Real.log ((n 0 * n 1 - r : ℕ) : ℝ))) := by
  have hgt2 : 2 < n 0 := lt_of_le_of_lt hr2 (lt_of_lt_of_le hr_lt (min_le_left _ _))
  have hae0 := ae_tendsto_log_finrank_orientedHomology_zero_div hn hr2 hr_lt hr
  have hae1 := ae_tendsto_log_finrank_orientedHomology_one_div hn (by omega) hr_lt (Or.inl hgt2) hr
  refine (hae0.and hae1).mono fun ω ⟨h0, h1⟩ q hq ↦ ?_
  rcases hq with rfl | hq1
  · exact h0
  · rw [Set.mem_singleton_iff.mp hq1]; exact h1

end Papers.arxiv_2510_23255
