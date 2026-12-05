module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Haag, "Circularity and Symmetries of
   $p$ and $p^{2}$-polygons", arXiv:2511.15834, https://arxiv.org/abs/2511.15834. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_15834/README.md.
-/

public import Papers.arxiv_2511_15834.PrimePolygons
public import Papers.arxiv_2511_15834.PrimeSquareCircular

import Mathlib.Tactic.NormNum

/-!
# Concrete Examples, Enumeration Tables, Representative Sets, and Errata

Formalization under standard Lean axioms of the concrete polygon examples, numerical tables,
complete representative sets, and source discrepancies in Rolf Haag, *Circularity and Symmetries
of $p$
and $p^{2}$-polygons*:
1. Computable/decidable helpers for symmetry axes and rotational equivalence.
2. Part I examples: the uniaxial $9$-polygon `(0 1 3 7 5 4 2 6 8)` (edge steps
   `[1, 2, 4, 7, 8, 7, 4, 2, 1]`), the $3$-circular $9$-polygon `(0 5 4 6 2 1 3 8 7)`, and an
   explicit $5$-circular $25$-polygon proving `PCircularPolygonClass 5` nonempty.
3. Table 1 (`p = 5, 7, 11, 13`) and the $p = 13$ erratum (`|X_0(13)| = 18400104 ≠ 1840010`).
4. Complete set of `4` representatives for `InscribedPolygonClass 5`.
5. Table 2 (`p^2 = 9, 25, 49, 121`), scientific-notation bounds, the rounding note for
   `|X_1(49)|` (`5.204698... * 10^30` vs printed `5.21 * 10^30`), and the Section 10.5 erratum
   at `p = 3` (`|X_{c+}(9)| = 8 ≠ 18 = |C_3(9)|`).
6. Complete representative sets for `RegularPolygonClass 9` (`3`), `PAxialPolygonClass 3` (`3`),
   and `PCircularPolygonClass 3` (`2`), plus the Section 10.5 rotational equivalence triple.

## Main declarations

- **Helpers**: `InscribedPolygon.numSymmetryAxes_eq_card_filter`,
  `InscribedPolygon.rotEquiv_iff_exists_r_adj`.
- **Examples**: `exampleNinePerm`, `exampleNinePolygon`, `exampleNinePolygon_def`,
  `exampleNinePolygon_edgeStep`, `exampleNinePolygon_numSymmetryAxes`, `nineCircularExample`,
  `nineCircularExample_isPCircular`, `twentyFiveCircularExample`,
  `twentyFiveCircularExample_isPCircular`, `nonempty_pCircularPolygonClass_five`.
- **Tables & errata**: `table1_five`, `table1_seven`, `table1_eleven`, `table1_thirteen`,
  `table1_p13_erratum`, `table2_nine`, `table2_twentyFive`, `table2_fortyNine`,
  `table2_oneTwentyOne`, `table2_p3_circular_union_erratum`.
- **Representative sets**: `fivePolygonReps*`, `nineRegularReps*`, `nineThreeAxialReps*`,
  `nineThreeAxialLine518B`, `nineThreeAxialLine518C`, `nineThreeAxial_line518_rotEquiv`,
  `nineThreeCircularReps*`.

## Source correspondence

Corresponds to `p_und_pQuadrat_merged_for_Arxiv.tex` Part I
(Sections 2–3), Part II (Section 8 Table 1, Section 9.1), and Part III (Sections 10.5, 11, 12).

## Formalization Notes

1. Table 1 prints `|X_0(13)| = 1840010` instead of `18400104` (`table1_p13_erratum`).
2. Section 10.5 prints `|X_{c+}(9)| = 18`, conflating `|C_3(9)| = 18` with the class count `8`
   (`table2_p3_circular_union_erratum`).
3. Table 2 prints `5.21 * 10^30` for `|X_1(49)|`, whereas `5.20 * 10^30 < |X_1(49)| < 5.21 * 10^30`
   (`table2_fortyNine`).
-/

public section

namespace Papers.arxiv_2511_15834

open scoped Papers.arxiv_2511_15834

/-! ### 1. Computable and Decidable Symmetry Helpers -/

section Helpers

namespace InscribedPolygon

/-- For `NeZero n`, `P.numSymmetryAxes` equals the cardinality of the computable filter of
reflection indices `s : ZMod n` preserving adjacency in `P.graph`. -/
theorem numSymmetryAxes_eq_card_filter {n : ℕ} [NeZero n] (P : InscribedPolygon n)
    [DecidableRel P.graph.Adj] :
    P.numSymmetryAxes =
      (Finset.univ.filter fun s : ZMod n ↦
        ∀ u v : ZMod n, P.graph.Adj (s - u) (s - v) ↔ P.graph.Adj u v).card := by
  have hmem : ∀ s : ZMod n, s ∈ P.symmetryAxes ↔
      ∀ u v : ZMod n, P.graph.Adj (s - u) (s - v) ↔ P.graph.Adj u v := fun s ↦ by
    have hinv : (DihedralGroup.sr s)⁻¹ = DihedralGroup.sr s :=
      inv_eq_of_mul_eq_one_left (by simp)
    rw [mem_symmetryAxes_iff]
    refine ⟨fun h u v ↦ ?_, fun h ↦ ext_adj fun u v ↦ ?_⟩
    · have hadj : (DihedralGroup.sr s • P).graph.Adj u v ↔ P.graph.Adj u v := by rw [h]
      simpa only [adj_smul_iff, hinv, sr_smul_zmod] using hadj
    · simpa only [adj_smul_iff, hinv, sr_smul_zmod] using h u v
  have hset : P.symmetryAxes =
      ↑(Finset.univ.filter fun s : ZMod n ↦
        ∀ u v : ZMod n, P.graph.Adj (s - u) (s - v) ↔ P.graph.Adj u v) := by
    ext s; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact hmem s
  rw [numSymmetryAxes_def, hset, Set.ncard_coe_finset]

/-- Rotational equivalence `P₁.RotEquiv P₂` expressed directly via shifts of adjacency in
`P₁.graph` and `P₂.graph`. -/
theorem rotEquiv_iff_exists_r_adj {n : ℕ} (P₁ P₂ : InscribedPolygon n) :
    P₁.RotEquiv P₂ ↔
      ∃ r : ZMod n, ∀ u v : ZMod n, P₁.graph.Adj (u + r) (v + r) ↔ P₂.graph.Adj u v := by
  rw [rotEquiv_iff_exists_r]
  refine exists_congr fun r ↦ ?_
  have hinv : (DihedralGroup.r r)⁻¹ = DihedralGroup.r (-r) :=
    inv_eq_of_mul_eq_one_left (by simp)
  refine ⟨fun h u v ↦ ?_, fun h ↦ ext_adj fun u v ↦ ?_⟩
  · have hadj : (DihedralGroup.r r • P₁).graph.Adj u v ↔ P₂.graph.Adj u v := by rw [h]
    simpa only [adj_smul_iff, hinv, r_smul_zmod, sub_neg_eq_add] using hadj
  · simpa only [adj_smul_iff, hinv, r_smul_zmod, sub_neg_eq_add] using h u v

end InscribedPolygon

private def mkCycleEquiv {n : ℕ} (f g : ZMod n → ZMod n)
    (hl : ∀ x, g (f x) = x) (hr : ∀ x, f (g x) = x) : ZMod n ≃ ZMod n :=
  ⟨f, g, hl, hr⟩

private def listGetZMod {n : ℕ} (xs : List ℕ) (x : ZMod n) : ZMod n :=
  (xs.getD x.val 0 : ℕ)

private def listIdxZMod {n : ℕ} (xs : List ℕ) (y : ZMod n) : ZMod n :=
  (xs.findIdx (· == y.val) : ℕ)

private def cyclePerm {n : ℕ} (xs : List ℕ)
    (hl : ∀ x : ZMod n, listIdxZMod xs (listGetZMod xs x) = x)
    (hr : ∀ x : ZMod n, listGetZMod xs (listIdxZMod xs x) = x) : ZMod n ≃ ZMod n :=
  mkCycleEquiv (listGetZMod xs) (listIdxZMod xs) hl hr

private lemma zmodCycleGraph_adj_succ {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) :
    (zmodCycleGraph n).Adj i (i + 1) :=
  (zmodCycleGraph_adj_of_three_le hn).mpr (Or.inr (by ring))

private lemma ofEquiv_sr_smul_eq_self_iff {n : ℕ} (hn : 3 ≤ n)
    (σ : ZMod n ≃ ZMod n) (s : ZMod n) :
    DihedralGroup.sr s • InscribedPolygon.ofEquiv hn σ = InscribedPolygon.ofEquiv hn σ ↔
      ∀ i : ZMod n,
        σ.symm (s - σ i) - σ.symm (s - σ (i + 1)) = 1 ∨
          σ.symm (s - σ (i + 1)) - σ.symm (s - σ i) = 1 := by
  have hinv : (DihedralGroup.sr s)⁻¹ = DihedralGroup.sr s :=
    inv_eq_of_mul_eq_one_left (by simp)
  constructor
  · intro h i
    have hadj : (DihedralGroup.sr s • InscribedPolygon.ofEquiv hn σ).graph.Adj
        (σ i) (σ (i + 1)) ↔
        (InscribedPolygon.ofEquiv hn σ).graph.Adj (σ i) (σ (i + 1)) := by rw [h]
    rw [InscribedPolygon.adj_smul_iff, hinv, sr_smul_zmod, sr_smul_zmod,
      InscribedPolygon.adj_ofEquiv_iff, InscribedPolygon.adj_ofEquiv_apply_iff,
      zmodCycleGraph_adj_of_three_le hn] at hadj
    exact hadj.mpr (zmodCycleGraph_adj_succ hn i)
  · intro h
    have hfor : ∀ u v : ZMod n, (InscribedPolygon.ofEquiv hn σ).graph.Adj u v →
        (InscribedPolygon.ofEquiv hn σ).graph.Adj (s - u) (s - v) := by
      intro u v huv
      rw [InscribedPolygon.adj_ofEquiv_iff, zmodCycleGraph_adj_of_three_le hn] at huv ⊢
      rcases huv with huv | huv
      · have h0 := h (σ.symm v)
        rw [σ.apply_symm_apply,
          show σ (σ.symm v + 1) = u from σ.symm.injective (by rw [σ.symm_apply_apply, ← huv]; ring)]
          at h0
        exact h0.symm
      · have h0 := h (σ.symm u)
        rw [σ.apply_symm_apply,
          show σ (σ.symm u + 1) = v from σ.symm.injective (by rw [σ.symm_apply_apply, ← huv]; ring)]
          at h0
        exact h0
    refine InscribedPolygon.ext_adj fun u v ↦ ?_
    rw [InscribedPolygon.adj_smul_iff, hinv, sr_smul_zmod, sr_smul_zmod]
    exact ⟨fun h1 ↦ by simpa only [sub_sub_cancel] using hfor (s - u) (s - v) h1, hfor u v⟩

private lemma ofEquiv_numSymmetryAxes_eq_card_filter {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (σ : ZMod n ≃ ZMod n) :
    (InscribedPolygon.ofEquiv hn σ).numSymmetryAxes =
      (Finset.univ.filter fun s : ZMod n ↦
        ∀ i : ZMod n,
          σ.symm (s - σ i) - σ.symm (s - σ (i + 1)) = 1 ∨
            σ.symm (s - σ (i + 1)) - σ.symm (s - σ i) = 1).card := by
  have hset : (InscribedPolygon.ofEquiv hn σ).symmetryAxes =
      ↑(Finset.univ.filter fun s : ZMod n ↦
        ∀ i : ZMod n,
          σ.symm (s - σ i) - σ.symm (s - σ (i + 1)) = 1 ∨
            σ.symm (s - σ (i + 1)) - σ.symm (s - σ i) = 1) := by
    ext s; simp only [InscribedPolygon.mem_symmetryAxes_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]; exact ofEquiv_sr_smul_eq_self_iff hn σ s
  rw [InscribedPolygon.numSymmetryAxes_def, hset, Set.ncard_coe_finset]

private lemma not_rotEquiv_ofEquiv_of {n : ℕ} (hn : 3 ≤ n)
    (σ₁ σ₂ : ZMod n ≃ ZMod n)
    (h : ¬ ∃ r : ZMod n, ∀ i : ZMod n,
      σ₁.symm (σ₂ i + r) - σ₁.symm (σ₂ (i + 1) + r) = 1 ∨
        σ₁.symm (σ₂ (i + 1) + r) - σ₁.symm (σ₂ i + r) = 1) :
    ¬ (InscribedPolygon.ofEquiv hn σ₁).RotEquiv (InscribedPolygon.ofEquiv hn σ₂) := by
  intro hrot; rw [InscribedPolygon.rotEquiv_iff_exists_r_adj] at hrot
  obtain ⟨r, hr⟩ := hrot; refine h ⟨r, fun i ↦ ?_⟩
  have hadj := (hr (σ₂ i) (σ₂ (i + 1))).mpr
    ((InscribedPolygon.adj_ofEquiv_apply_iff hn σ₂).mpr (zmodCycleGraph_adj_succ hn i))
  rwa [InscribedPolygon.adj_ofEquiv_iff, zmodCycleGraph_adj_of_three_le hn] at hadj

private lemma r_p_smul_ofEquiv_of_shift {p : ℕ} (hp3 : 3 ≤ p) (σ : ZMod (p ^ 2) ≃ ZMod (p ^ 2))
    (k : ZMod (p ^ 2))
    (hsh : ∀ x : ZMod (p ^ 2), σ (x - k) = σ x - (p : ZMod (p ^ 2))) :
    have hn : 3 ≤ p ^ 2 := le_trans hp3 (by rw [sq]; exact Nat.le_mul_self p)
    DihedralGroup.r (p : ZMod (p ^ 2)) • InscribedPolygon.ofEquiv hn σ =
      InscribedPolygon.ofEquiv hn σ := by
  intro hn; rw [eq_comm, InscribedPolygon.smul_ofEquiv, InscribedPolygon.ofEquiv_eq_iff]
  refine ⟨DihedralGroup.r k, fun x ↦ ?_⟩
  simp only [Equiv.trans_apply, dihedralEquivZMod_apply, r_smul_zmod]; exact (hsh x).symm

end Helpers

/-! ### 2. Concrete Polygon Examples from Part I -/

section ConcreteExamples

/-- Vertex-cycle parametrization of the `9`-polygon `(0 1 3 7 5 4 2 6 8)`. -/
def exampleNinePerm : ZMod 9 ≃ ZMod 9 :=
  cyclePerm [0, 1, 3, 7, 5, 4, 2, 6, 8] (by decide) (by decide)

/-- The concrete `9`-polygon `(0 1 3 7 5 4 2 6 8)`. -/
def exampleNinePolygon : InscribedPolygon 9 :=
  InscribedPolygon.ofEquiv (by decide) exampleNinePerm

/-- Definitional characterization of `exampleNinePolygon`. -/
theorem exampleNinePolygon_def :
    exampleNinePolygon = InscribedPolygon.ofEquiv (by decide) exampleNinePerm := by rfl

/-- The directed edge steps of `exampleNinePolygon` are `[1, 2, 4, 7, 8, 7, 4, 2, 1]`. -/
theorem exampleNinePolygon_edgeStep :
    List.ofFn (fun i : Fin 9 ↦ InscribedPolygon.edgeStep exampleNinePerm (i.val : ZMod 9)) =
      [1, 2, 4, 7, 8, 7, 4, 2, 1] := by
  simp_rw [InscribedPolygon.edgeStep_apply]; decide

/-- The `9`-polygon `exampleNinePolygon` has `1` symmetry axis (`sr 0`). -/
theorem exampleNinePolygon_numSymmetryAxes : exampleNinePolygon.numSymmetryAxes = 1 := by
  rw [exampleNinePolygon_def, ofEquiv_numSymmetryAxes_eq_card_filter]; decide

/-- The concrete `3`-circular `9`-polygon `(0 5 4 6 2 1 3 8 7)`. -/
def nineCircularExample : InscribedPolygon 9 :=
  InscribedPolygon.ofEquiv (by decide)
    (cyclePerm [0, 5, 4, 6, 2, 1, 3, 8, 7] (by decide) (by decide))

/-- `nineCircularExample` is `3`-circular (`0` symmetry axes and invariant under `r 3`). -/
theorem nineCircularExample_isPCircular :
    InscribedPolygon.IsPCircular (p := 3) nineCircularExample := by
  rw [InscribedPolygon.isPCircular_def]; dsimp only [nineCircularExample]
  refine ⟨?_, r_p_smul_ofEquiv_of_shift (by decide : 3 ≤ 3) _ (-3 : ZMod 9) (by decide)⟩
  rw [ofEquiv_numSymmetryAxes_eq_card_filter]; decide

private def twentyFiveCircularFun (x : ZMod 25) : ZMod 25 :=
  x + if ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5) x = 1 then 5 else 0

private def twentyFiveCircularInv (x : ZMod 25) : ZMod 25 :=
  x - if ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5) x = 1 then 5 else 0

private lemma castHom_twentyFive_five :
    ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5) (5 : ZMod 25) = 0 := by decide

private lemma twentyFiveCircular_cast_add (x : ZMod 25) :
    ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5) (twentyFiveCircularFun x) =
      ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5) x := by
  dsimp only [twentyFiveCircularFun]
  split_ifs <;> [rw [map_add, castHom_twentyFive_five, add_zero]; rw [add_zero]]

private lemma twentyFiveCircular_cast_sub (x : ZMod 25) :
    ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5) (twentyFiveCircularInv x) =
      ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5) x := by
  dsimp only [twentyFiveCircularInv]
  split_ifs <;> [rw [map_sub, castHom_twentyFive_five, sub_zero]; rw [sub_zero]]

private def twentyFiveCircularPerm : ZMod 25 ≃ ZMod 25 :=
  ⟨twentyFiveCircularFun, twentyFiveCircularInv,
    fun x ↦ by
      dsimp only [twentyFiveCircularInv]; rw [twentyFiveCircular_cast_add]
      dsimp only [twentyFiveCircularFun]; split_ifs <;> ring,
    fun x ↦ by
      dsimp only [twentyFiveCircularFun]; rw [twentyFiveCircular_cast_sub]
      dsimp only [twentyFiveCircularInv]; split_ifs <;> ring⟩

/-- Explicit `5`-circular `25`-polygon defined by shifting vertices `≡ 1 (mod 5)` by `+5`. -/
def twentyFiveCircularExample : InscribedPolygon 25 :=
  InscribedPolygon.ofEquiv (by decide) twentyFiveCircularPerm

/-- `twentyFiveCircularExample` is `5`-circular (`0` symmetry axes and invariant under `r 5`). -/
theorem twentyFiveCircularExample_isPCircular :
    InscribedPolygon.IsPCircular (p := 5) twentyFiveCircularExample := by
  rw [InscribedPolygon.isPCircular_def]; dsimp only [twentyFiveCircularExample]
  refine ⟨?_, ?_⟩
  · by_contra hne
    let P := InscribedPolygon.ofEquiv (by decide : 3 ≤ 25) twentyFiveCircularPerm
    rw [InscribedPolygon.numSymmetryAxes_def] at hne
    obtain ⟨s, hs⟩ := Set.nonempty_of_ncard_ne_zero hne
    rw [InscribedPolygon.mem_symmetryAxes_iff] at hs
    have hinv : (DihedralGroup.sr s)⁻¹ = DihedralGroup.sr s :=
      inv_eq_of_mul_eq_one_left (by simp)
    have hadj06 : P.graph.Adj 0 6 := by
      have h0 : twentyFiveCircularPerm 0 = 0 := by decide
      have h1 : twentyFiveCircularPerm 1 = 6 := by decide
      rw [← h0, ← h1, InscribedPolygon.adj_ofEquiv_apply_iff]
      exact zmodCycleGraph_adj_succ (by decide : 3 ≤ 25) 0
    have hadj26 : P.graph.Adj 2 6 := by
      have h2 : twentyFiveCircularPerm 2 = 2 := by decide
      have h1 : twentyFiveCircularPerm 1 = 6 := by decide
      rw [← h2, ← h1, InscribedPolygon.adj_ofEquiv_apply_iff]
      exact (zmodCycleGraph_adj_succ (by decide : 3 ≤ 25) 1).symm
    have hs06 : P.graph.Adj (s - 0) (s - 6) := by
      simpa only [hinv, sr_smul_zmod] using
        (InscribedPolygon.adj_smul_iff (DihedralGroup.sr s) P (u := 0) (v := 6)).mp
          (by rw [hs]; exact hadj06)
    have hs26 : P.graph.Adj (s - 2) (s - 6) := by
      simpa only [hinv, sr_smul_zmod] using
        (InscribedPolygon.adj_smul_iff (DihedralGroup.sr s) P (u := 2) (v := 6)).mp
          (by rw [hs]; exact hadj26)
    rw [InscribedPolygon.adj_ofEquiv_iff, zmodCycleGraph_adj_of_three_le (by decide)] at hs06 hs26
    have hfalse : ∀ t : ZMod 25,
        ¬ ((twentyFiveCircularPerm.symm (t - 0) - twentyFiveCircularPerm.symm (t - 6) = 1 ∨
            twentyFiveCircularPerm.symm (t - 6) - twentyFiveCircularPerm.symm (t - 0) = 1) ∧
          (twentyFiveCircularPerm.symm (t - 2) - twentyFiveCircularPerm.symm (t - 6) = 1 ∨
            twentyFiveCircularPerm.symm (t - 6) - twentyFiveCircularPerm.symm (t - 2) = 1)) := by
      decide
    exact hfalse s ⟨hs06, hs26⟩
  · refine r_p_smul_ofEquiv_of_shift (by decide : 3 ≤ 5) twentyFiveCircularPerm 5 fun x ↦ ?_
    change twentyFiveCircularFun (x - 5) = twentyFiveCircularFun x - 5
    dsimp only [twentyFiveCircularFun]; rw [map_sub, castHom_twentyFive_five, sub_zero]; ring

/-- The concrete witness `twentyFiveCircularExample` shows `PCircularPolygonClass 5` is
nonempty. -/
theorem nonempty_pCircularPolygonClass_five : Nonempty (PCircularPolygonClass 5) :=
  ⟨⟨twentyFiveCircularExample.toClass,
    by rw [InscribedPolygonClass.isPCircular_toClass]; exact twentyFiveCircularExample_isPCircular⟩⟩

end ConcreteExamples

/-! ### 3. Exact Verification of Table 1 (`p = 5, 7, 11, 13`) and `p = 13` Erratum -/

section TableOne

private lemma table1_eval {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    Nat.card (InscribedPolygonClass p) = ((p - 1).factorial + (p - 1) ^ 2) / (2 * p) ∧
      Nat.card (RegularPolygonClass p) = (p - 1) / 2 ∧
      Nat.card (UniAxialPolygonClass p) =
        ((p - 1) / 2) * (2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial - 1) ∧
      Nat.card (ZeroAxisPolygonClass p) =
        ((p - 1) ^ 2 + (p - 1).factorial -
          p * (p - 1) * 2 ^ ((p - 3) / 2) * ((p - 3) / 2).factorial) / (2 * p) :=
  ⟨card_inscribedPolygonClass_prime hp hp5, card_regularPolygonClass_prime hp hp5,
    card_uniAxialPolygonClass_prime hp hp5, card_zeroAxisPolygonClass_prime hp hp5⟩

/-- Exact prime-polygon counts at `p = 5`: `4, 2, 2, 0`. -/
theorem table1_five :
    Nat.card (InscribedPolygonClass 5) = 4 ∧ Nat.card (RegularPolygonClass 5) = 2 ∧
      Nat.card (UniAxialPolygonClass 5) = 2 ∧ Nat.card (ZeroAxisPolygonClass 5) = 0 := by
  have h := table1_eval (by decide : Nat.Prime 5) (by decide)
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; norm_num [Nat.factorial]

/-- Exact prime-polygon counts at `p = 7`: `54, 3, 21, 30`. -/
theorem table1_seven :
    Nat.card (InscribedPolygonClass 7) = 54 ∧ Nat.card (RegularPolygonClass 7) = 3 ∧
      Nat.card (UniAxialPolygonClass 7) = 21 ∧ Nat.card (ZeroAxisPolygonClass 7) = 30 := by
  have h := table1_eval (by decide : Nat.Prime 7) (by decide)
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; norm_num [Nat.factorial]

/-- Exact prime-polygon counts at `p = 11`: `164950, 5, 1915, 163030`. -/
theorem table1_eleven :
    Nat.card (InscribedPolygonClass 11) = 164950 ∧ Nat.card (RegularPolygonClass 11) = 5 ∧
      Nat.card (UniAxialPolygonClass 11) = 1915 ∧
      Nat.card (ZeroAxisPolygonClass 11) = 163030 := by
  have h := table1_eval (by decide : Nat.Prime 11) (by decide)
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; norm_num [Nat.factorial]

/-- Exact prime-polygon counts at `p = 13`: `18423144, 6, 23034, 18400104`. -/
theorem table1_thirteen :
    Nat.card (InscribedPolygonClass 13) = 18423144 ∧ Nat.card (RegularPolygonClass 13) = 6 ∧
      Nat.card (UniAxialPolygonClass 13) = 23034 ∧
      Nat.card (ZeroAxisPolygonClass 13) = 18400104 := by
  have h := table1_eval (by decide : Nat.Prime 13) (by decide)
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; norm_num [Nat.factorial]

/-- Erratum repair at `p = 13`: the exact asymmetric class count is `18400104`, not `1840010`. -/
theorem table1_p13_erratum :
    Nat.card (ZeroAxisPolygonClass 13) = 18400104 ∧
      Nat.card (ZeroAxisPolygonClass 13) ≠ 1840010 := by
  refine ⟨table1_thirteen.2.2.2, ?_⟩; rw [table1_thirteen.2.2.2]; decide

end TableOne

/-! ### 4. Complete Representatives of `InscribedPolygonClass 5` -/

section FivePolygonReps

/-- The `4` canonical representatives of `InscribedPolygonClass 5`: `(0 1 2 3 4)`, `(0 2 4 1 3)`,
`(0 1 2 4 3)`, and `(0 1 3 4 2)`. -/
def fivePolygonReps : Fin 4 → InscribedPolygon 5
  | 0 => InscribedPolygon.ofEquiv (by decide) (cyclePerm [0, 1, 2, 3, 4] (by decide) (by decide))
  | 1 => InscribedPolygon.ofEquiv (by decide) (cyclePerm [0, 2, 4, 1, 3] (by decide) (by decide))
  | 2 => InscribedPolygon.ofEquiv (by decide) (cyclePerm [0, 1, 2, 4, 3] (by decide) (by decide))
  | 3 => InscribedPolygon.ofEquiv (by decide) (cyclePerm [0, 1, 3, 4, 2] (by decide) (by decide))

/-- Symmetry-axis counts of `fivePolygonReps`: `5, 5, 1, 1`. -/
theorem fivePolygonReps_numSymmetryAxes :
    (fivePolygonReps 0).numSymmetryAxes = 5 ∧ (fivePolygonReps 1).numSymmetryAxes = 5 ∧
      (fivePolygonReps 2).numSymmetryAxes = 1 ∧ (fivePolygonReps 3).numSymmetryAxes = 1 := by
  dsimp only [fivePolygonReps]
  rw [ofEquiv_numSymmetryAxes_eq_card_filter, ofEquiv_numSymmetryAxes_eq_card_filter,
    ofEquiv_numSymmetryAxes_eq_card_filter, ofEquiv_numSymmetryAxes_eq_card_filter]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- The `4` polygons in `fivePolygonReps` represent pairwise distinct rotational classes. -/
theorem fivePolygonReps_injective_toClass :
    Function.Injective (fun i ↦ (fivePolygonReps i).toClass) := by
  intro i j h; rw [InscribedPolygon.toClass_eq_iff] at h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso; dsimp only [fivePolygonReps] at h
    exact not_rotEquiv_ofEquiv_of (by decide : 3 ≤ 5) _ _ (by decide) h

/-- `fivePolygonReps` maps `Fin 4` bijectively onto `InscribedPolygonClass 5`. -/
theorem fivePolygonReps_bijective :
    Function.Bijective (fun i ↦ (fivePolygonReps i).toClass) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fivePolygonReps_injective_toClass, ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, table1_five.1]

end FivePolygonReps

/-! ### 5. Table 2 Verification (`p^2 = 9, 25, 49, 121`) and Section 10.5 Erratum -/

section TableTwo

private lemma factorial_add_ten (n : ℕ) :
    (n + 10).factorial =
      (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) *
        (n + 6) * (n + 7) * (n + 8) * (n + 9) * (n + 10) * n.factorial := by
  simp only [Nat.factorial_succ]; ring

private lemma factorial_step10 {n a b a' b' e d : ℕ}
    (h : a * 10 ^ e ≤ n.factorial ∧ n.factorial ≤ b * 10 ^ e)
    (hlo : a' * 10 ^ d ≤
      ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) *
        (n + 6) * (n + 7) * (n + 8) * (n + 9) * (n + 10)) * a)
    (hhi : ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) *
        (n + 6) * (n + 7) * (n + 8) * (n + 9) * (n + 10)) * b ≤ b' * 10 ^ d) :
    a' * 10 ^ (d + e) ≤ (n + 10).factorial ∧ (n + 10).factorial ≤ b' * 10 ^ (d + e) := by
  rw [factorial_add_ten, pow_add]
  refine ⟨?_, ?_⟩
  · calc a' * (10 ^ d * 10 ^ e) = (a' * 10 ^ d) * 10 ^ e := by ring
      _ ≤ _ * 10 ^ e := Nat.mul_le_mul_right _ hlo
      _ = _ * (a * 10 ^ e) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h.1
  · calc _ ≤ _ * (b * 10 ^ e) := Nat.mul_le_mul_left _ h.2
      _ = (_ * b) * 10 ^ e := by ring
      _ ≤ (b' * 10 ^ d) * 10 ^ e := Nat.mul_le_mul_right _ hhi
      _ = b' * (10 ^ d * 10 ^ e) := by ring

private lemma factorial_twenty_exact : Nat.factorial 20 = 2432902008176640000 := by
  have h10 : Nat.factorial 10 = 3628800 := by decide
  rw [show (20 : ℕ) = 10 + 10 by rfl, factorial_add_ten, h10]

private lemma factorial_twentyFour_exact : Nat.factorial 24 = 620448401733239439360000 := by
  have h24 : Nat.factorial 24 = 24 * 23 * 22 * 21 * Nat.factorial 20 := by
    simp only [Nat.factorial_succ]; ring
  rw [h24, factorial_twenty_exact]

private lemma factorial_twentyFive_exact : Nat.factorial 25 = 15511210043330985984000000 := by
  rw [show (25 : ℕ) = 24 + 1 by rfl, Nat.factorial_succ, factorial_twentyFour_exact]

private lemma factorial_step_mul {m c a b a' b' e d : ℕ}
    (h : a * 10 ^ e ≤ m.factorial ∧ m.factorial ≤ b * 10 ^ e)
    (hlo : a' * 10 ^ d ≤ c * a) (hhi : c * b ≤ b' * 10 ^ d) :
    a' * 10 ^ (d + e) ≤ (c * m.factorial) ∧ (c * m.factorial) ≤ b' * 10 ^ (d + e) := by
  rw [pow_add]
  refine ⟨?_, ?_⟩
  · calc a' * (10 ^ d * 10 ^ e) = (a' * 10 ^ d) * 10 ^ e := by ring
      _ ≤ (c * a) * 10 ^ e := Nat.mul_le_mul_right _ hlo
      _ = c * (a * 10 ^ e) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h.1
  · calc c * m.factorial ≤ c * (b * 10 ^ e) := Nat.mul_le_mul_left _ h.2
      _ = (c * b) * 10 ^ e := by ring
      _ ≤ (b' * 10 ^ d) * 10 ^ e := Nat.mul_le_mul_right _ hhi
      _ = b' * (10 ^ d * 10 ^ e) := by ring

private lemma factorial_forty_bounds :
    81591525 * 10 ^ 40 ≤ Nat.factorial 40 ∧ Nat.factorial 40 ≤ 81591532 * 10 ^ 40 := by
  have h20 : 24329020 * 10 ^ 11 ≤ Nat.factorial 20 ∧
      Nat.factorial 20 ≤ 24329021 * 10 ^ 11 := by
    rw [factorial_twenty_exact]; constructor <;> norm_num
  have h30 := factorial_step10 (n := 20) (a' := 26525285) (b' := 26525287) (d := 14)
    h20 (by norm_num) (by norm_num)
  exact factorial_step10 h30 (by norm_num) (by norm_num)

private lemma factorial_fortyNine_bounds :
    60828183 * 10 ^ 55 ≤ Nat.factorial 49 ∧ Nat.factorial 49 ≤ 60828190 * 10 ^ 55 := by
  have h49 : Nat.factorial 49 =
      49 * 48 * 47 * 46 * 45 * 44 * 43 * 42 * 41 * Nat.factorial 40 := by
    simp only [Nat.factorial_succ]; ring
  rw [h49, show 49 * 48 * 47 * 46 * 45 * 44 * 43 * 42 * 41 = 745520860465920 by norm_num]
  exact factorial_step_mul factorial_forty_bounds (by norm_num) (by norm_num)

private lemma factorial_sixty_bounds :
    83209865 * 10 ^ 74 ≤ Nat.factorial 60 ∧ Nat.factorial 60 ≤ 83209877 * 10 ^ 74 :=
  factorial_step10
    (factorial_step10 (n := 40) (a' := 30414091) (b' := 30414095) (d := 17)
      factorial_forty_bounds (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

private lemma factorial_oneTwentyOne_bounds :
    80942966 * 10 ^ 193 ≤ Nat.factorial 121 ∧ Nat.factorial 121 ≤ 80943005 * 10 ^ 193 := by
  have h70 := factorial_step10 (n := 60) (a' := 11978570) (b' := 11978573) (d := 19)
    factorial_sixty_bounds (by norm_num) (by norm_num)
  have h80 := factorial_step10 (n := 70) (a' := 71569447) (b' := 71569465) (d := 18)
    h70 (by norm_num) (by norm_num)
  have h90 := factorial_step10 (n := 80) (a' := 14857157) (b' := 14857162) (d := 20)
    h80 (by norm_num) (by norm_num)
  have h100 := factorial_step10 (n := 90) (a' := 93326198) (b' := 93326231) (d := 19)
    h90 (by norm_num) (by norm_num)
  have h110 := factorial_step10 (n := 100) (a' := 15882452) (b' := 15882459) (d := 21)
    h100 (by norm_num) (by norm_num)
  have h120 := factorial_step10 (n := 110) (a' := 66895014) (b' := 66895045) (d := 20)
    h110 (by norm_num) (by norm_num)
  rw [show (121 : ℕ) = 120 + 1 by rfl, Nat.factorial_succ]
  exact factorial_step_mul h120 (by norm_num) (by norm_num)

private lemma card_inscribed_prime_sq_interval {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    {extra loF hiF eF loX hiX eX : ℕ}
    (hex : p ^ 4 * (p - 1) ^ 2 + (p - 1) ^ 2 * p.factorial * p ^ p = extra)
    (hF : loF * 10 ^ eF ≤ (p ^ 2).factorial ∧ (p ^ 2).factorial ≤ hiF * 10 ^ eF)
    (hex_lt : extra < 1 * 10 ^ eF)
    (hlo : loX * 10 ^ eX * (2 * p ^ 4) ≤ loF * 10 ^ eF)
    (hhi : (hiF + 1) * 10 ^ eF < hiX * 10 ^ eX * (2 * p ^ 4)) :
    loX * 10 ^ eX ≤ Nat.card (InscribedPolygonClass (p ^ 2)) ∧
      Nat.card (InscribedPolygonClass (p ^ 2)) < hiX * 10 ^ eX := by
  have hpos : 0 < 2 * p ^ 4 := by positivity
  rw [card_inscribedPolygonClass_prime_sq hp hp3, hex]
  refine ⟨(Nat.le_div_iff_mul_le hpos).mpr (hlo.trans (hF.1.trans (Nat.le_add_left _ _))),
    (Nat.div_lt_iff_lt_mul hpos).mpr ?_⟩
  calc extra + (p ^ 2).factorial
      < 1 * 10 ^ eF + hiF * 10 ^ eF := Nat.add_lt_add_of_lt_of_le hex_lt hF.2
    _ = (hiF + 1) * 10 ^ eF := by ring
    _ < hiX * 10 ^ eX * (2 * p ^ 4) := hhi

private lemma card_asymmetricNonCircular_interval {p midX hiX e : ℕ} (hp : Nat.Prime p)
    (loX : ℕ) (hX_lo : midX ≤ Nat.card (InscribedPolygonClass (p ^ 2)))
    (hX_hi : Nat.card (InscribedPolygonClass (p ^ 2)) < hiX)
    (hrest : Nat.card (SymmetricPolygonClass (p ^ 2)) + Nat.card (PCircularPolygonClass p) ≤
      1 * 10 ^ e)
    (hstep : loX + 1 * 10 ^ e ≤ midX) :
    loX ≤ Nat.card (AsymmetricNonCircularClass p) ∧
      Nat.card (AsymmetricNonCircularClass p) < hiX := by
  have hpart := card_asymmetricNonCircularClass_add_prime_sq hp
  refine ⟨Nat.le_of_add_le_add_right (b := Nat.card (SymmetricPolygonClass (p ^ 2)) +
      Nat.card (PCircularPolygonClass p)) ?_,
    lt_of_le_of_lt (by rw [← hpart, add_assoc]; exact Nat.le_add_right _ _) hX_hi⟩
  calc loX + (Nat.card (SymmetricPolygonClass (p ^ 2)) + Nat.card (PCircularPolygonClass p))
      ≤ loX + 1 * 10 ^ e := Nat.add_le_add_left hrest _
    _ ≤ midX := hstep
    _ ≤ Nat.card (InscribedPolygonClass (p ^ 2)) := hX_lo
    _ = Nat.card (AsymmetricNonCircularClass p) +
          (Nat.card (SymmetricPolygonClass (p ^ 2)) + Nat.card (PCircularPolygonClass p)) := by
        rw [← hpart, add_assoc]

/-- Exact prime-square polygon counts at `p^2 = 9`: `2246, 3, 3, 186, 2, 2052`. -/
theorem table2_nine :
    Nat.card (InscribedPolygonClass (3 ^ 2)) = 2246 ∧
      Nat.card (RegularPolygonClass (3 ^ 2)) = 3 ∧
      Nat.card (PAxialPolygonClass 3) = 3 ∧
      Nat.card (UniAxialPolygonClass (3 ^ 2)) = 186 ∧
      Nat.card (PCircularPolygonClass 3) = 2 ∧
      Nat.card (AsymmetricNonCircularClass 3) = 2052 := by
  have hp : Nat.Prime 3 := by decide
  rw [card_inscribedPolygonClass_prime_sq hp (le_refl 3),
    card_regularPolygonClass_prime_sq hp (le_refl 3),
    card_pAxialPolygonClass_prime_sq hp (le_refl 3),
    card_uniAxialPolygonClass_prime_sq hp (le_refl 3),
    card_pCircularPolygonClass_prime_sq hp (le_refl 3),
    card_asymmetricNonCircularClass_prime_sq hp (le_refl 3)]
  norm_num [Nat.factorial]

/-- Exact and scientific-notation prime-square polygon counts at `p^2 = 25`. -/
theorem table2_twentyFive :
    Nat.card (InscribedPolygonClass (5 ^ 2)) = 12408968034664788792008 ∧
      124 * 10 ^ 20 ≤ Nat.card (InscribedPolygonClass (5 ^ 2)) ∧
      Nat.card (InscribedPolygonClass (5 ^ 2)) < 125 * 10 ^ 20 ∧
      Nat.card (RegularPolygonClass (5 ^ 2)) = 10 ∧
      Nat.card (PAxialPolygonClass 5) = 390 ∧
      Nat.card (UniAxialPolygonClass (5 ^ 2)) = 980995276400 ∧
      Nat.card (PCircularPolygonClass 5) = 5608 ∧
      Nat.card (AsymmetricNonCircularClass 5) = 12408968033683793509600 ∧
      124 * 10 ^ 20 ≤ Nat.card (AsymmetricNonCircularClass 5) ∧
      Nat.card (AsymmetricNonCircularClass 5) < 125 * 10 ^ 20 := by
  have hp : Nat.Prime 5 := by decide
  have hX : Nat.card (InscribedPolygonClass (5 ^ 2)) = 12408968034664788792008 := by
    rw [card_inscribedPolygonClass_prime_sq hp (by decide), show (5 ^ 2 : ℕ) = 25 by decide,
      factorial_twentyFive_exact]; norm_num [Nat.factorial]
  have hReg : Nat.card (RegularPolygonClass (5 ^ 2)) = 10 := by
    rw [card_regularPolygonClass_prime_sq hp (by decide)]
  have hAx : Nat.card (PAxialPolygonClass 5) = 390 := by
    rw [card_pAxialPolygonClass_prime_sq hp (by decide)]; norm_num [Nat.factorial]
  have hUni : Nat.card (UniAxialPolygonClass (5 ^ 2)) = 980995276400 := by
    rw [card_uniAxialPolygonClass_prime_sq hp (by decide)]; norm_num [Nat.factorial]
  have hCirc : Nat.card (PCircularPolygonClass 5) = 5608 := by
    rw [card_pCircularPolygonClass_prime_sq hp (by decide)]; norm_num [Nat.factorial]
  have hAsy : Nat.card (AsymmetricNonCircularClass 5) = 12408968033683793509600 := by
    have hpart := card_asymmetricNonCircularClass_add_prime_sq hp
    have hsym := card_uniAxial_add_card_pAxialOrRegular_prime_sq hp
    have hpr := card_pAxial_add_card_regular_prime_sq hp
    omega
  refine ⟨hX, ?_, ?_, hReg, hAx, hUni, hCirc, hAsy, ?_, ?_⟩ <;> simp only [hX, hAsy] <;> norm_num

/-- Prime-square polygon counts and scientific-notation bounds at `p^2 = 49`, including the
exact count `|X_1(49)|` (`5.204698... * 10^30`, strictly in `[5.20 * 10^30, 5.21 * 10^30)`). -/
theorem table2_fortyNine :
    1265 * 10 ^ 56 ≤ Nat.card (InscribedPolygonClass (7 ^ 2)) ∧
      Nat.card (InscribedPolygonClass (7 ^ 2)) < 127 * 10 ^ 57 ∧
      Nat.card (RegularPolygonClass (7 ^ 2)) = 21 ∧
      Nat.card (PAxialPolygonClass 7) = 49371 ∧
      Nat.card (UniAxialPolygonClass (7 ^ 2)) = 5204698426366666226930810830608 ∧
      520 * 10 ^ 28 ≤ Nat.card (UniAxialPolygonClass (7 ^ 2)) ∧
      Nat.card (UniAxialPolygonClass (7 ^ 2)) < 521 * 10 ^ 28 ∧
      Nat.card (PCircularPolygonClass 7) = 36253746 ∧
      1265 * 10 ^ 56 ≤ Nat.card (AsymmetricNonCircularClass 7) ∧
      Nat.card (AsymmetricNonCircularClass 7) < 127 * 10 ^ 57 := by
  have hp : Nat.Prime 7 := by decide
  have h49 : 60828183 * 10 ^ 55 ≤ (7 ^ 2 : ℕ).factorial ∧
      (7 ^ 2 : ℕ).factorial ≤ 60828190 * 10 ^ 55 := by
    rw [show (7 ^ 2 : ℕ) = 49 by decide]; exact factorial_fortyNine_bounds
  have hX := card_inscribed_prime_sq_interval hp (by decide)
    (show 7 ^ 4 * (7 - 1) ^ 2 + (7 - 1) ^ 2 * Nat.factorial 7 * 7 ^ 7 = 149423728356 by
      norm_num [Nat.factorial])
    h49 (by norm_num)
    (by calc 1266 * 10 ^ 56 * (2 * 7 ^ 4) = (1266 * 4802 * 10) * 10 ^ 55 := by ring
          _ ≤ 60828183 * 10 ^ 55 := Nat.mul_le_mul_right _ (by norm_num))
    (by calc (60828190 + 1) * 10 ^ 55 < (1267 * 4802 * 10) * 10 ^ 55 :=
            Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
          _ = 1267 * 10 ^ 56 * (2 * 7 ^ 4) := by ring)
  have hReg : Nat.card (RegularPolygonClass (7 ^ 2)) = 21 := by
    rw [card_regularPolygonClass_prime_sq hp (by decide)]
  have hAx : Nat.card (PAxialPolygonClass 7) = 49371 := by
    rw [card_pAxialPolygonClass_prime_sq hp (by decide)]; norm_num [Nat.factorial]
  have hUni : Nat.card (UniAxialPolygonClass (7 ^ 2)) = 5204698426366666226930810830608 := by
    rw [card_uniAxialPolygonClass_prime_sq hp (by decide),
      show ((7 ^ 2 - 1) / 2 : ℕ) = 24 by decide, factorial_twentyFour_exact]
    norm_num [Nat.factorial]
  have hCirc : Nat.card (PCircularPolygonClass 7) = 36253746 := by
    rw [card_pCircularPolygonClass_prime_sq hp (by decide)]; norm_num [Nat.factorial]
  have hsym := card_uniAxial_add_card_pAxialOrRegular_prime_sq hp
  have hpr := card_pAxial_add_card_regular_prime_sq hp
  have hrest_le : Nat.card (SymmetricPolygonClass (7 ^ 2)) +
      Nat.card (PCircularPolygonClass 7) ≤ 1 * 10 ^ 56 := by
    rw [← hsym, ← hpr, hUni, hAx, hReg, hCirc]; norm_num
  have hX_hi' : Nat.card (InscribedPolygonClass (7 ^ 2)) < 127 * 10 ^ 57 :=
    lt_of_lt_of_le hX.2 (by norm_num)
  have hAsy := card_asymmetricNonCircular_interval hp (1265 * 10 ^ 56) hX.1 hX_hi' hrest_le
    (by norm_num)
  refine ⟨le_trans (by norm_num) hX.1, hX_hi', hReg, hAx, hUni, ?_, ?_, hCirc, hAsy.1, hAsy.2⟩ <;>
    simp only [hUni] <;> norm_num

/-- Prime-square polygon counts at `p^2 = 121`: exact values for `|X_{121}(121)|`,
`|X_{11}(121)|`, and `|X_c(121)|`, together with scientific-notation bounds. -/
theorem table2_oneTwentyOne :
    276 * 10 ^ 194 ≤ Nat.card (InscribedPolygonClass (11 ^ 2)) ∧
      Nat.card (InscribedPolygonClass (11 ^ 2)) < 277 * 10 ^ 194 ∧
      Nat.card (RegularPolygonClass (11 ^ 2)) = 55 ∧
      Nat.card (PAxialPolygonClass 11) = 3092179145 ∧
      4795 * 10 ^ 96 ≤ Nat.card (UniAxialPolygonClass (11 ^ 2)) ∧
      Nat.card (UniAxialPolygonClass (11 ^ 2)) < 480 * 10 ^ 97 ∧
      Nat.card (PCircularPolygonClass 11) = 42782599813324850 ∧
      4275 * 10 ^ 13 ≤ Nat.card (PCircularPolygonClass 11) ∧
      Nat.card (PCircularPolygonClass 11) < 428 * 10 ^ 14 ∧
      276 * 10 ^ 194 ≤ Nat.card (AsymmetricNonCircularClass 11) ∧
      Nat.card (AsymmetricNonCircularClass 11) < 277 * 10 ^ 194 := by
  have hp : Nat.Prime 11 := by decide
  have h121 : 80942966 * 10 ^ 193 ≤ (11 ^ 2 : ℕ).factorial ∧
      (11 ^ 2 : ℕ).factorial ≤ 80943005 * 10 ^ 193 := by
    rw [show (11 ^ 2 : ℕ) = 121 by decide]; exact factorial_oneTwentyOne_bounds
  have h60 := factorial_sixty_bounds
  have hX := card_inscribed_prime_sq_interval hp (by decide)
    (show 11 ^ 4 * (11 - 1) ^ 2 + (11 - 1) ^ 2 * Nat.factorial 11 * 11 ^ 11 =
        1138872889344517944100 by norm_num [Nat.factorial])
    h121 (by norm_num)
    (by calc 2764 * 10 ^ 193 * (2 * 11 ^ 4) = (2764 * 29282) * 10 ^ 193 := by ring
          _ ≤ 80942966 * 10 ^ 193 := Nat.mul_le_mul_right _ (by norm_num))
    (by calc (80943005 + 1) * 10 ^ 193 < (2765 * 29282) * 10 ^ 193 :=
            Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
          _ = 2765 * 10 ^ 193 * (2 * 11 ^ 4) := by ring)
  have hReg : Nat.card (RegularPolygonClass (11 ^ 2)) = 55 := by
    rw [card_regularPolygonClass_prime_sq hp (by decide)]
  have hAx : Nat.card (PAxialPolygonClass 11) = 3092179145 := by
    rw [card_pAxialPolygonClass_prime_sq hp (by decide)]; norm_num [Nat.factorial]
  have hSym_lo : 4796 * 10 ^ 96 ≤ Nat.card (SymmetricPolygonClass (11 ^ 2)) := by
    rw [card_symmetricPolygonClass_prime_sq_eq_pow hp (by decide),
      show ((11 ^ 2 - 1) / 2 : ℕ) = 60 by decide, show ((11 ^ 2 - 3) / 2 : ℕ) = 59 by decide,
      show (2 ^ 59 : ℕ) = 576460752303423488 by norm_num]
    calc 4796 * 10 ^ 96 = (4796 * 10 ^ 22) * 10 ^ 74 := by ring
      _ ≤ (83209865 * 576460752303423488) * 10 ^ 74 := Nat.mul_le_mul_right _ (by norm_num)
      _ = (83209865 * 10 ^ 74) * 576460752303423488 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h60.1
  have hSym_hi : Nat.card (SymmetricPolygonClass (11 ^ 2)) < 4797 * 10 ^ 96 := by
    rw [card_symmetricPolygonClass_prime_sq_eq_pow hp (by decide),
      show ((11 ^ 2 - 1) / 2 : ℕ) = 60 by decide, show ((11 ^ 2 - 3) / 2 : ℕ) = 59 by decide,
      show (2 ^ 59 : ℕ) = 576460752303423488 by norm_num]
    calc Nat.factorial 60 * 576460752303423488
        ≤ (83209877 * 10 ^ 74) * 576460752303423488 := Nat.mul_le_mul_right _ h60.2
      _ = (83209877 * 576460752303423488) * 10 ^ 74 := by ring
      _ < (4797 * 10 ^ 22) * 10 ^ 74 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 4797 * 10 ^ 96 := by ring
  have hCirc : Nat.card (PCircularPolygonClass 11) = 42782599813324850 := by
    rw [card_pCircularPolygonClass_prime_sq hp (by decide)]; norm_num [Nat.factorial]
  have hsym := card_uniAxial_add_card_pAxialOrRegular_prime_sq hp
  have hpr := card_pAxial_add_card_regular_prime_sq hp
  have hPR_le : Nat.card (PAxialOrRegularClass 11) ≤ 1 * 10 ^ 96 := by
    rw [← hpr, hAx, hReg]; norm_num
  have hUni_lo : 4795 * 10 ^ 96 ≤ Nat.card (UniAxialPolygonClass (11 ^ 2)) := by
    refine Nat.le_of_add_le_add_right (b := Nat.card (PAxialOrRegularClass 11)) ?_
    calc 4795 * 10 ^ 96 + Nat.card (PAxialOrRegularClass 11)
        ≤ 4795 * 10 ^ 96 + 1 * 10 ^ 96 := Nat.add_le_add_left hPR_le _
      _ = 4796 * 10 ^ 96 := by ring
      _ ≤ Nat.card (SymmetricPolygonClass (11 ^ 2)) := hSym_lo
      _ = Nat.card (UniAxialPolygonClass (11 ^ 2)) + Nat.card (PAxialOrRegularClass 11) := hsym.symm
  have hUni_hi : Nat.card (UniAxialPolygonClass (11 ^ 2)) < 480 * 10 ^ 97 :=
    lt_trans ((by rw [← hsym]; exact Nat.le_add_right _ _ :
      Nat.card (UniAxialPolygonClass (11 ^ 2)) ≤
        Nat.card (SymmetricPolygonClass (11 ^ 2))).trans_lt hSym_hi) (by norm_num)
  have hX_hi' : Nat.card (InscribedPolygonClass (11 ^ 2)) < 277 * 10 ^ 194 :=
    lt_of_lt_of_le hX.2 (by norm_num)
  have hrest_le : Nat.card (SymmetricPolygonClass (11 ^ 2)) +
      Nat.card (PCircularPolygonClass 11) ≤ 1 * 10 ^ 193 := by
    calc Nat.card (SymmetricPolygonClass (11 ^ 2)) + Nat.card (PCircularPolygonClass 11)
        ≤ 4797 * 10 ^ 96 + 42782599813324850 := by
          rw [hCirc]; exact Nat.add_le_add_right hSym_hi.le _
      _ ≤ 1 * 10 ^ 193 := by norm_num
  have hAsy := card_asymmetricNonCircular_interval hp (276 * 10 ^ 194) hX.1 hX_hi' hrest_le
    (by norm_num)
  refine ⟨le_trans (by norm_num) hX.1, hX_hi', hReg, hAx, hUni_lo, hUni_hi, hCirc,
    ?_, ?_, hAsy.1, hAsy.2⟩ <;> simp only [hCirc] <;> norm_num

/-- Erratum repair at `p = 3`: the rotational equivalence-class count
`|{ C : InscribedPolygonClass 9 // C.IsPCircular ∨ 3 ≤ C.numSymmetryAxes }|` equals `8` (`≠ 18`),
whereas `18` is the polygon count `|C_3(9)|`. -/
theorem table2_p3_circular_union_erratum :
    Nat.card { C : InscribedPolygonClass (3 ^ 2) //
        C.IsPCircular ∨ 3 ≤ C.numSymmetryAxes } = 8 ∧
      Nat.card { C : InscribedPolygonClass (3 ^ 2) //
        C.IsPCircular ∨ 3 ≤ C.numSymmetryAxes } ≠ 18 ∧
      Nat.card { P : InscribedPolygon (3 ^ 2) //
        DihedralGroup.r (3 : ZMod (3 ^ 2)) • P = P } = 18 := by
  have h := card_pCircular_or_pAxialOrRegular_three_sq
  refine ⟨h.2.2, ?_, h.1⟩; rw [h.2.2]; decide

end TableTwo

/-! ### 6. Complete Representatives of `9`-Polygon Classes -/

section NinePolygonReps

/-- The `3` canonical representatives of `RegularPolygonClass 9`: `(0 1 2 3 4 5 6 7 8)`,
`(0 4 8 3 7 2 6 1 5)`, and `(0 2 4 6 8 1 3 5 7)`. -/
def nineRegularReps : Fin 3 → InscribedPolygon 9
  | 0 => InscribedPolygon.ofEquiv (by decide)
      (cyclePerm [0, 1, 2, 3, 4, 5, 6, 7, 8] (by decide) (by decide))
  | 1 => InscribedPolygon.ofEquiv (by decide)
      (cyclePerm [0, 4, 8, 3, 7, 2, 6, 1, 5] (by decide) (by decide))
  | 2 => InscribedPolygon.ofEquiv (by decide)
      (cyclePerm [0, 2, 4, 6, 8, 1, 3, 5, 7] (by decide) (by decide))

/-- Each polygon in `nineRegularReps` has `9` symmetry axes. -/
theorem nineRegularReps_numSymmetryAxes (i : Fin 3) :
    (nineRegularReps i).numSymmetryAxes = 9 := by
  fin_cases i <;> dsimp only [nineRegularReps] <;>
    rw [ofEquiv_numSymmetryAxes_eq_card_filter] <;> decide

/-- The `3` polygons in `nineRegularReps` belong to pairwise distinct rotational classes. -/
theorem nineRegularReps_injective_toClass :
    Function.Injective (fun i ↦ (nineRegularReps i).toClass) := by
  intro i j h; rw [InscribedPolygon.toClass_eq_iff] at h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso; dsimp only [nineRegularReps] at h
    exact not_rotEquiv_ofEquiv_of (by decide : 3 ≤ 9) _ _ (by decide) h

/-- `nineRegularReps` maps `Fin 3` bijectively onto `RegularPolygonClass 9`. -/
theorem nineRegularReps_bijective :
    Function.Bijective
      (fun i ↦ (⟨(nineRegularReps i).toClass, by
        rw [InscribedPolygonClass.numSymmetryAxes_toClass]
        exact nineRegularReps_numSymmetryAxes i⟩ : RegularPolygonClass 9)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h ↦ ?_, ?_⟩
  · exact nineRegularReps_injective_toClass (congrArg Subtype.val h)
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, show (9 : ℕ) = 3 ^ 2 by rfl, table2_nine.2.1]

/-- The `3` canonical representatives of `PAxialPolygonClass 3`: `(0 8 4 3 2 7 6 5 1)`,
`(0 8 1 3 2 4 6 5 7)`, and `(0 2 7 3 5 1 6 8 4)`. -/
def nineThreeAxialReps : Fin 3 → InscribedPolygon 9
  | 0 => InscribedPolygon.ofEquiv (by decide)
      (cyclePerm [0, 8, 4, 3, 2, 7, 6, 5, 1] (by decide) (by decide))
  | 1 => InscribedPolygon.ofEquiv (by decide)
      (cyclePerm [0, 8, 1, 3, 2, 4, 6, 5, 7] (by decide) (by decide))
  | 2 => InscribedPolygon.ofEquiv (by decide)
      (cyclePerm [0, 2, 7, 3, 5, 1, 6, 8, 4] (by decide) (by decide))

/-- Each polygon in `nineThreeAxialReps` has `3` symmetry axes. -/
theorem nineThreeAxialReps_numSymmetryAxes (i : Fin 3) :
    (nineThreeAxialReps i).numSymmetryAxes = 3 := by
  fin_cases i <;> dsimp only [nineThreeAxialReps] <;>
    rw [ofEquiv_numSymmetryAxes_eq_card_filter] <;> decide

/-- The `3` polygons in `nineThreeAxialReps` belong to pairwise distinct rotational classes. -/
theorem nineThreeAxialReps_injective_toClass :
    Function.Injective (fun i ↦ (nineThreeAxialReps i).toClass) := by
  intro i j h; rw [InscribedPolygon.toClass_eq_iff] at h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso; dsimp only [nineThreeAxialReps] at h
    exact not_rotEquiv_ofEquiv_of (by decide : 3 ≤ 9) _ _ (by decide) h

/-- `nineThreeAxialReps` maps `Fin 3` bijectively onto `PAxialPolygonClass 3`. -/
theorem nineThreeAxialReps_bijective :
    Function.Bijective
      (fun i ↦ (⟨(nineThreeAxialReps i).toClass, by
        rw [InscribedPolygonClass.numSymmetryAxes_toClass]
        exact nineThreeAxialReps_numSymmetryAxes i⟩ : PAxialPolygonClass 3)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h ↦ ?_, ?_⟩
  · exact nineThreeAxialReps_injective_toClass (congrArg Subtype.val h)
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, table2_nine.2.2.1]

/-- Second cycle `(0 5 1 3 8 4 6 2 7)` in the equivalence triple of `nineThreeAxialReps 2`. -/
def nineThreeAxialLine518B : InscribedPolygon 9 :=
  InscribedPolygon.ofEquiv (by decide)
    (cyclePerm [0, 5, 1, 3, 8, 4, 6, 2, 7] (by decide) (by decide))

/-- Third cycle `(0 5 7 3 8 1 6 2 4)` in the equivalence triple of `nineThreeAxialReps 2`. -/
def nineThreeAxialLine518C : InscribedPolygon 9 :=
  InscribedPolygon.ofEquiv (by decide)
    (cyclePerm [0, 5, 7, 3, 8, 1, 6, 2, 4] (by decide) (by decide))

/-- The three `3`-axial `9`-polygons `(0 2 7 3 5 1 6 8 4)`, `(0 5 1 3 8 4 6 2 7)`, and
`(0 5 7 3 8 1 6 2 4)` are rotationally equivalent and share the same class. -/
theorem nineThreeAxial_line518_rotEquiv :
    (nineThreeAxialReps 2).RotEquiv nineThreeAxialLine518B ∧
      (nineThreeAxialReps 2).RotEquiv nineThreeAxialLine518C ∧
      (nineThreeAxialReps 2).toClass = nineThreeAxialLine518B.toClass ∧
      (nineThreeAxialReps 2).toClass = nineThreeAxialLine518C.toClass := by
  have h12 : (nineThreeAxialReps 2).RotEquiv nineThreeAxialLine518B := by
    rw [InscribedPolygon.rotEquiv_iff_exists_r]
    refine ⟨(-1 : ZMod 9), ?_⟩
    dsimp only [nineThreeAxialReps, nineThreeAxialLine518B]
    rw [InscribedPolygon.smul_ofEquiv, InscribedPolygon.ofEquiv_eq_iff]
    refine ⟨DihedralGroup.r (2 : ZMod 9), fun x ↦ ?_⟩
    simp only [Equiv.trans_apply, dihedralEquivZMod_apply, r_smul_zmod, sub_neg_eq_add]
    revert x; decide
  have h13 : (nineThreeAxialReps 2).RotEquiv nineThreeAxialLine518C := by
    rw [InscribedPolygon.rotEquiv_iff_exists_r]
    refine ⟨(-2 : ZMod 9), ?_⟩
    dsimp only [nineThreeAxialReps, nineThreeAxialLine518C]
    rw [InscribedPolygon.smul_ofEquiv, InscribedPolygon.ofEquiv_eq_iff]
    refine ⟨DihedralGroup.r (-2 : ZMod 9), fun x ↦ ?_⟩
    simp only [Equiv.trans_apply, dihedralEquivZMod_apply, r_smul_zmod, sub_neg_eq_add]
    revert x; decide
  exact ⟨h12, h13, InscribedPolygon.toClass_eq_iff.mpr h12,
    InscribedPolygon.toClass_eq_iff.mpr h13⟩

/-- The `2` canonical representatives of `PCircularPolygonClass 3`: `(0 5 4 6 2 1 3 8 7)` and
`(0 1 8 3 4 2 6 7 5)`. -/
def nineThreeCircularReps : Fin 2 → InscribedPolygon 9
  | 0 => nineCircularExample
  | 1 => InscribedPolygon.ofEquiv (by decide)
      (cyclePerm [0, 1, 8, 3, 4, 2, 6, 7, 5] (by decide) (by decide))

/-- Both polygons in `nineThreeCircularReps` are `3`-circular. -/
theorem nineThreeCircularReps_isPCircular (i : Fin 2) :
    InscribedPolygon.IsPCircular (p := 3) (nineThreeCircularReps i) := by
  fin_cases i
  · exact nineCircularExample_isPCircular
  · rw [InscribedPolygon.isPCircular_def]; dsimp only [nineThreeCircularReps]
    refine ⟨?_, r_p_smul_ofEquiv_of_shift (by decide : 3 ≤ 3) _ (3 : ZMod 9) (by decide)⟩
    rw [ofEquiv_numSymmetryAxes_eq_card_filter]; decide

/-- The `2` polygons in `nineThreeCircularReps` belong to distinct rotational classes. -/
theorem nineThreeCircularReps_injective_toClass :
    Function.Injective (fun i ↦ (nineThreeCircularReps i).toClass) := by
  intro i j h; rw [InscribedPolygon.toClass_eq_iff] at h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso; dsimp only [nineThreeCircularReps, nineCircularExample] at h
    exact not_rotEquiv_ofEquiv_of (by decide : 3 ≤ 9) _ _ (by decide) h

/-- `nineThreeCircularReps` maps `Fin 2` bijectively onto `PCircularPolygonClass 3`. -/
theorem nineThreeCircularReps_bijective :
    Function.Bijective
      (fun i ↦ (⟨(nineThreeCircularReps i).toClass, by
        rw [InscribedPolygonClass.isPCircular_toClass]
        exact nineThreeCircularReps_isPCircular i⟩ : PCircularPolygonClass 3)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h ↦ ?_, ?_⟩
  · exact nineThreeCircularReps_injective_toClass (congrArg Subtype.val h)
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, table2_nine.2.2.2.2.1]

end NinePolygonReps

end Papers.arxiv_2511_15834
