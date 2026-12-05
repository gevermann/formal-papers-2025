module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Vojtěch Kaluža, "Extending Bilipschitz Mappings between Separated Nets",
arXiv:2507.22007 (Annales Fennici Mathematici 51(1), 2026, 237-260,
DOI: 10.54330/afm.181562), https://arxiv.org/abs/2507.22007. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2507_22007.Defs

import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.AlgebraicTopology.Singular.CubeComplement
import TauCeti.AlgebraicTopology.Singular.JordanBrouwer
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
import TauCeti.Geometry.Euclidean.Inversion
import TauCeti.Topology.Compactification.OnePoint.Map
import TauCeti.Topology.ConnectedComponents

/-!
# Well-Separated Hyperplane Extensions and Slab Regions

This module establishes the two technical separation and gluing lemmas needed to assemble
individual hyperplane extensions into a periodic grid of separating regions in `ℝ^d` (`d ≥ 2`):

1. **Far-apart bi-Lipschitz amalgamation** (`far_apart_bilipschitz`): given an `L`-bi-Lipschitz map
   `f` on `ℤ^d` and `J`-bi-Lipschitz extensions `F i` onto well-separated horizontal hyperplanes
   `ℝ^{d-1} × {T i + 1 / 2}` (each `K`-bi-Lipschitz on its hyperplane, with `1 ≤ L < K ≤ J` and
   `T ≥ K √d (1 + J L) / (K - L)`), the amalgamated map `Fbar` on `ℤ^d ∪ (ℝ^{d-1} × (T ℤ + 1/2))`
   is `J`-bi-Lipschitz overall and `K`-bi-Lipschitz on the union of hyperplanes.
2. **Hyperplane-complement topology**: via one-point compactification `OnePoint ℝ^{d-1} ≃ₜ S^{d-1}`
   and `OnePoint ℝ^d ≃ₜ S^d` together with the Jordan–Brouwer separation theorem and the
   path-connectedness of disc complements in spheres, any bi-Lipschitz image of a horizontal
   hyperplane `ℝ^{d-1} × {c}` in `ℝ^d` (`d ≥ 2`) is closed, separates `ℝ^d` into two connected
   components, and every connected component of its complement is open with frontier equal to the
   image hyperplane.
3. **Well-separating slab decomposition** (`well_separating`): if `F` is bi-Lipschitz on
   `ℤ^d ∪ (ℝ^{d-1} × (T ℤ + 1/2))` and preserves connected-component separation across each image
   hyperplane `F(ℝ^{d-1} × {T i + 1/2})`, then the slabs between consecutive image hyperplanes form
   a unique pairwise disjoint family `(V i)_{i ∈ ℤ}` of open connected sets with prescribed
   frontiers containing the corresponding lattice slab images.

## Main declarations

- `Papers.arxiv_2507_22007.far_apart_bilipschitz`
- `Papers.arxiv_2507_22007.isClosed_image_horizSlice_of_biLipschitzOn`
- `Papers.arxiv_2507_22007.natCard_connectedComponents_compl_biLipschitzOn_horizSlice`
- `Papers.arxiv_2507_22007.isOpen_connectedComponentIn_compl_biLipschitzOn_horizSlice`
- `Papers.arxiv_2507_22007.frontier_connectedComponentIn_compl_biLipschitzOn_horizSlice`
- `Papers.arxiv_2507_22007.closure_connectedComponentIn_compl_biLipschitzOn_horizSlice`
- `Papers.arxiv_2507_22007.well_separating`
- `Papers.arxiv_2507_22007.well_separating_e2_same_component_counterexample`

## Source correspondence

- `ddim_p.tex` (`arXiv:2507.22007`):
  - `\label{lemma:far_apart_bilipschitz}`: `far_apart_bilipschitz`.
  - `\label{lemma:well_separating}`: `well_separating`,
    `well_separating_e2_same_component_counterexample`.

## Formalization Notes

- In the proof of `\label{lemma:well_separating}` in `ddim_p.tex`
  (`arXiv:2507.22007`), the test points `(T i + 1) e_2` and `T i e_2` written with `e_2` should
  be `(T i + 1) e_d` and `T i e_d` (represented here by `pairLast hd 0 (T * i + 1)` and
  `pairLast hd 0 (T * i)`). For `d ≥ 3`, `(T i + 1) e_2` and `T i e_2` both have vanishing last
  coordinate and hence lie in the same connected component of `ℝ^d \ (ℝ^{d-1} × {T i + 1/2})`
  for every `i ∈ ℤ`, as verified in `well_separating_e2_same_component_counterexample`.
-/

public section

open CoarseSpace (euclideanIntLattice mem_euclideanIntLattice_iff)
open CategoryTheory Filter Function Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2507_22007

section Helpers

private lemma disjoint_intLattice_horizSlice_halfShift {d : ℕ} (hd : 0 < d) (T : ℕ) (i : ℤ) :
    Disjoint (euclideanIntLattice d) (horizSlice hd {(T : ℝ) * i + 1 / 2}) := by
  refine Set.disjoint_left.mpr fun x hx hslice ↦ ?_
  rw [mem_euclideanIntLattice_iff] at hx
  rw [mem_horizSlice_iff, mem_singleton_iff, lastCoord_def] at hslice
  rcases hx ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ with ⟨n, hn⟩
  have heq : (2 * (n - (T : ℤ) * i) : ℤ) = 1 := by
    exact_mod_cast (by push_cast; linarith [hn, hslice] :
      ((2 * (n - (T : ℤ) * i) : ℤ) : ℝ) = 1)
  omega

end Helpers

section FarApartBilipschitz

/-- Amalgamates a family of `J`-bi-Lipschitz hyperplane extensions `F i` of an `L`-bi-Lipschitz
lattice map `f` onto well-separated horizontal hyperplanes `ℝ^{d-1} × {T i + 1/2}` (`i ∈ ℤ`),
preserving `K`-bi-Lipschitzness on the union of all hyperplanes and `J`-bi-Lipschitzness on the
union of `ℤ^d` and the hyperplanes. -/
theorem far_apart_bilipschitz {d : ℕ} (hd : 2 ≤ d)
    {L K J : ℝ≥0} (hL : 1 ≤ L) (hLK : L < K) (hKJ : K ≤ J)
    {T : ℕ} (hT : (K : ℝ) * Real.sqrt d * (1 + (J : ℝ) * L) / ((K : ℝ) - L) ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : BiLipschitzOnWith L L f (euclideanIntLattice d))
    (F : ℤ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hF_bi : ∀ i : ℤ, BiLipschitzOnWith J J (F i)
      (euclideanIntLattice d ∪ horizSlice (by omega : 0 < d) {(T : ℝ) * i + 1 / 2}))
    (hF_ext : ∀ i : ℤ, Set.EqOn (F i) f (euclideanIntLattice d))
    (hF_slice : ∀ i : ℤ, BiLipschitzOnWith K K (F i)
      (horizSlice (by omega : 0 < d) {(T : ℝ) * i + 1 / 2})) :
    ∃ Fbar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ i : ℤ, Set.EqOn Fbar (F i)
        (euclideanIntLattice d ∪ horizSlice (by omega : 0 < d) {(T : ℝ) * i + 1 / 2})) ∧
      BiLipschitzOnWith J J Fbar
        (euclideanIntLattice d ∪ horizSlice (by omega : 0 < d) (periodicGrid T)) ∧
      BiLipschitzOnWith K K Fbar
        (horizSlice (by omega : 0 < d) (periodicGrid T)) := by
  classical
  have hd0 : 0 < d := by omega
  have hKL_pos : (0 : ℝ) < (K : ℝ) - L := sub_pos.mpr hLK
  have hK_pos : (0 : ℝ) < K := (zero_lt_one.trans_le hL).trans hLK
  have hL_pos : (0 : ℝ) < L := zero_lt_one.trans_le hL
  have hsqrt_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
  have hT_pos : (0 : ℝ) < T := by
    have hnum_pos : (0 : ℝ) < (K : ℝ) * Real.sqrt d * (1 + (J : ℝ) * L) := by positivity
    exact (div_pos hnum_pos hKL_pos).trans_le hT
  have hT_mul : (K : ℝ) * Real.sqrt d * (1 + (J : ℝ) * L) ≤ (T : ℝ) * ((K : ℝ) - L) :=
    (div_le_iff₀ hKL_pos).mp hT
  let H : ℤ → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ horizSlice hd0 {(T : ℝ) * i + 1 / 2}
  let idx : EuclideanSpace ℝ (Fin d) → ℤ := fun x ↦
    if h : ∃ i : ℤ, lastCoord hd0 x = (T : ℝ) * i + 1 / 2 then h.choose else 0
  let Fbar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ if x ∈ euclideanIntLattice d then f x else F (idx x) x
  have hidx_eq : ∀ {i : ℤ} {x : EuclideanSpace ℝ (Fin d)}, x ∈ H i → idx x = i := by
    intro i x hx
    have hex : ∃ k : ℤ, lastCoord hd0 x = (T : ℝ) * k + 1 / 2 := ⟨i, hx⟩
    have hspec : lastCoord hd0 x = (T : ℝ) * hex.choose + 1 / 2 := hex.choose_spec
    have hx_eq : lastCoord hd0 x = (T : ℝ) * i + 1 / 2 := hx
    have hmul : (T : ℝ) * hex.choose = (T : ℝ) * i := by linarith
    have hcast : (hex.choose : ℝ) = i := mul_left_cancel₀ hT_pos.ne' hmul
    change (if h : ∃ k : ℤ, lastCoord hd0 x = (T : ℝ) * k + 1 / 2 then h.choose else 0) = i
    split_ifs
    exact Int.cast_injective hcast
  have hFbar_eqOn : ∀ i : ℤ, Set.EqOn Fbar (F i) (euclideanIntLattice d ∪ H i) := by
    intro i x hx
    rcases hx with hxL | hxH
    · simp only [Fbar, hxL, ↓reduceIte]
      exact (hF_ext i hxL).symm
    · have hnotL : x ∉ euclideanIntLattice d :=
        Set.disjoint_right.mp (disjoint_intLattice_horizSlice_halfShift hd0 T i) hxH
      simp only [Fbar, hnotL, ↓reduceIte, hidx_eq hxH]
  have hFbar_grid : BiLipschitzOnWith K K Fbar (horizSlice hd0 (periodicGrid T)) := by
    refine biLipschitzOnWith_iff_dist.mpr fun x hx y hy ↦ ?_
    rw [mem_horizSlice_iff, mem_periodicGrid_iff] at hx hy
    rcases hx with ⟨i, hi⟩
    rcases hy with ⟨j, hj⟩
    have hxH : x ∈ H i := hi
    have hyH : y ∈ H j := hj
    rcases eq_or_ne i j with rfl | hij
    · have hFx : Fbar x = F i x := hFbar_eqOn i (Or.inr hxH)
      have hFy : Fbar y = F i y := hFbar_eqOn i (Or.inr hyH)
      rw [hFx, hFy]
      exact biLipschitzOnWith_iff_dist.mp (hF_slice i) x hxH y hyH
    · have hij_abs : (1 : ℝ) ≤ |(i : ℝ) - j| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij)
      have hT_le_dist : (T : ℝ) ≤ dist x y := by
        have h1 : (T : ℝ) ≤ |(T : ℝ) * i + 1 / 2 - ((T : ℝ) * j + 1 / 2)| := by
          have heq : (T : ℝ) * i + 1 / 2 - ((T : ℝ) * j + 1 / 2) = (T : ℝ) * ((i : ℝ) - j) := by
            ring
          rw [heq, abs_mul, abs_of_pos hT_pos]
          nlinarith
        have h2 : lastCoord hd0 x = (T : ℝ) * i + 1 / 2 := hi
        have h3 : lastCoord hd0 y = (T : ℝ) * j + 1 / 2 := hj
        exact h1.trans (by rw [← h2, ← h3]; exact abs_lastCoord_sub_le hd0 x y)
      obtain ⟨x', hx'L, hx'd⟩ := exists_mem_intLattice_dist_le x
      obtain ⟨y', hy'L, hy'd⟩ := exists_mem_intLattice_dist_le y
      have hx'd' : dist x' x ≤ Real.sqrt d / 2 := by simpa [dist_comm] using hx'd
      have hFbar_x : Fbar x = F i x := hFbar_eqOn i (Or.inr hxH)
      have hFbar_y : Fbar y = F j y := hFbar_eqOn j (Or.inr hyH)
      have hFi_x' : F i x' = f x' := hF_ext i hx'L
      have hFj_y' : F j y' = f y' := hF_ext j hy'L
      have htri_x : dist (F i x) (F i x') ≤ (J : ℝ) * (Real.sqrt d / 2) := by
        have hstep := (biLipschitzOnWith_iff_dist.mp (hF_bi i) x (Or.inr hxH) x' (Or.inl hx'L)).2
        exact hstep.trans (mul_le_mul_of_nonneg_left hx'd (NNReal.coe_nonneg J))
      have htri_y : dist (F j y') (F j y) ≤ (J : ℝ) * (Real.sqrt d / 2) := by
        have hstep := (biLipschitzOnWith_iff_dist.mp (hF_bi j) y' (Or.inl hy'L) y (Or.inr hyH)).2
        rw [dist_comm y' y] at hstep
        exact hstep.trans (mul_le_mul_of_nonneg_left hy'd (NNReal.coe_nonneg J))
      have hL_add_J : (L : ℝ) + J ≤ (K : ℝ) * (1 + (J : ℝ) * L) := by
        have hKL_mul : (1 : ℝ) ≤ (K : ℝ) * L :=
          one_le_mul_of_one_le_of_one_le (hL.trans hLK.le) hL
        have hJKL : (J : ℝ) ≤ (K : ℝ) * ((J : ℝ) * L) := by
          have h1 : (J : ℝ) * 1 ≤ (J : ℝ) * ((K : ℝ) * L) :=
            mul_le_mul_of_nonneg_left hKL_mul (NNReal.coe_nonneg J)
          linarith
        linarith [show (L : ℝ) ≤ K from hLK.le]
      have hK_err : ((L : ℝ) + J) * Real.sqrt d ≤ ((K : ℝ) - L) * dist x y := by
        calc ((L : ℝ) + J) * Real.sqrt d
          _ ≤ (K : ℝ) * (1 + (J : ℝ) * L) * Real.sqrt d :=
            mul_le_mul_of_nonneg_right hL_add_J hsqrt_pos.le
          _ = (K : ℝ) * Real.sqrt d * (1 + (J : ℝ) * L) := by ring
          _ ≤ (T : ℝ) * ((K : ℝ) - L) := hT_mul
          _ ≤ dist x y * ((K : ℝ) - L) := mul_le_mul_of_nonneg_right hT_le_dist hKL_pos.le
          _ = ((K : ℝ) - L) * dist x y := by ring
      constructor
      · have hdist_xy : dist x y ≤ Real.sqrt d + dist x' y' := by
          have htri := dist_triangle4 x x' y' y
          have hy'y : dist y' y = dist y y' := dist_comm y' y
          linarith
        have hx'y'_le : dist x' y' ≤ (L : ℝ) * dist (f x') (f y') :=
          (biLipschitzOnWith_iff_dist.mp hf x' hx'L y' hy'L).1
        have hf_tri : dist (f x') (f y') ≤ dist (Fbar x) (Fbar y) + (J : ℝ) * Real.sqrt d := by
          have htri := dist_triangle4 (F i x') (F i x) (F j y) (F j y')
          rw [hFi_x', hFj_y', ← hFbar_x, ← hFbar_y] at htri
          have hsym_x : dist (f x') (Fbar x) = dist (F i x) (F i x') := by
            rw [← hFi_x', ← hFbar_x, dist_comm]
          have hsym_y : dist (Fbar y) (f y') = dist (F j y') (F j y) := by
            rw [← hFj_y', ← hFbar_y, dist_comm]
          linarith
        have hcombined : dist x y ≤ (L : ℝ) * dist (Fbar x) (Fbar y) +
            Real.sqrt d * (1 + (J : ℝ) * L) := by
          have h1 : (L : ℝ) * dist (f x') (f y') ≤
              (L : ℝ) * (dist (Fbar x) (Fbar y) + (J : ℝ) * Real.sqrt d) :=
            mul_le_mul_of_nonneg_left hf_tri hL_pos.le
          nlinarith
        have hKL_ge_K : (K : ℝ) ≤ (K : ℝ) * L :=
          le_mul_of_one_le_right hK_pos.le (hL : (1 : ℝ) ≤ L)
        have hmul_K : (K : ℝ) * dist x y ≤
            (K : ℝ) * (L : ℝ) * dist (Fbar x) (Fbar y) + ((K : ℝ) - L) * dist x y := by
          have h1 : (K : ℝ) * dist x y ≤
              (K : ℝ) * ((L : ℝ) * dist (Fbar x) (Fbar y) + Real.sqrt d * (1 + (J : ℝ) * L)) :=
            mul_le_mul_of_nonneg_left hcombined hK_pos.le
          have h2 : (K : ℝ) * Real.sqrt d * (1 + (J : ℝ) * L) ≤ ((K : ℝ) - L) * dist x y := by
            calc (K : ℝ) * Real.sqrt d * (1 + (J : ℝ) * L)
              _ ≤ (T : ℝ) * ((K : ℝ) - L) := hT_mul
              _ ≤ dist x y * ((K : ℝ) - L) := mul_le_mul_of_nonneg_right hT_le_dist hKL_pos.le
              _ = ((K : ℝ) - L) * dist x y := by ring
          linarith
        have hmul_L : (L : ℝ) * dist x y ≤ (L : ℝ) * ((K : ℝ) * dist (Fbar x) (Fbar y)) := by
          nlinarith [dist_nonneg (x := Fbar x) (y := Fbar y)]
        exact le_of_mul_le_mul_left hmul_L hL_pos
      · have hfx'y' : dist (f x') (f y') ≤ (L : ℝ) * (dist x y + Real.sqrt d) := by
          have hf_step := (biLipschitzOnWith_iff_dist.mp hf x' hx'L y' hy'L).2
          have hxy' : dist x' y' ≤ dist x y + Real.sqrt d := by
            have htri := dist_triangle4 x' x y y'
            linarith
          exact hf_step.trans (mul_le_mul_of_nonneg_left hxy' (NNReal.coe_nonneg L))
        have hdist_le :
            dist (Fbar x) (Fbar y) ≤ (L : ℝ) * dist x y + ((L : ℝ) + J) * Real.sqrt d := by
          rw [hFbar_x, hFbar_y]
          have htri := dist_triangle4 (F i x) (F i x') (F j y') (F j y)
          rw [hFi_x', hFj_y'] at htri
          have hmid : dist (F i x) (f x') + dist (f x') (f y') + dist (f y') (F j y) ≤
              (L : ℝ) * dist x y + ((L : ℝ) + J) * Real.sqrt d := by
            have htri_x' : dist (F i x) (f x') ≤ (J : ℝ) * (Real.sqrt d / 2) := by
              rw [← hFi_x']; exact htri_x
            have htri_y' : dist (f y') (F j y) ≤ (J : ℝ) * (Real.sqrt d / 2) := by
              rw [← hFj_y']; exact htri_y
            linarith
          exact htri.trans hmid
        calc dist (Fbar x) (Fbar y)
          _ ≤ (L : ℝ) * dist x y + ((L : ℝ) + J) * Real.sqrt d := hdist_le
          _ ≤ (L : ℝ) * dist x y + ((K : ℝ) - L) * dist x y := by linarith
          _ = (K : ℝ) * dist x y := by ring
  refine ⟨Fbar, hFbar_eqOn, ?_, hFbar_grid⟩
  refine biLipschitzOnWith_iff_dist.mpr fun x hx y hy ↦ ?_
  rcases hx with hxL | hxG <;> rcases hy with hyL | hyG
  · exact biLipschitzOnWith_iff_dist.mp
      ((hf.mono_consts (hLK.le.trans hKJ) (hLK.le.trans hKJ)).congr fun z hz ↦
        ((hFbar_eqOn 0 (Or.inl hz)).trans (hF_ext 0 hz)).symm) x hxL y hyL
  · rw [mem_horizSlice_iff, mem_periodicGrid_iff] at hyG
    rcases hyG with ⟨j, hj⟩
    have hbi := biLipschitzOnWith_iff_dist.mp (hF_bi j) x (Or.inl hxL) y (Or.inr hj)
    rwa [← hFbar_eqOn j (Or.inl hxL), ← hFbar_eqOn j (Or.inr hj)] at hbi
  · rw [mem_horizSlice_iff, mem_periodicGrid_iff] at hxG
    rcases hxG with ⟨i, hi⟩
    have hbi := biLipschitzOnWith_iff_dist.mp (hF_bi i) x (Or.inr hi) y (Or.inl hyL)
    rwa [← hFbar_eqOn i (Or.inr hi), ← hFbar_eqOn i (Or.inl hyL)] at hbi
  · exact biLipschitzOnWith_iff_dist.mp
      (hFbar_grid.mono_consts hKJ hKJ) x hxG y hyG

end FarApartBilipschitz

section HyperplaneComplement

private lemma biLipschitzWith_comp_pairLast {d : ℕ} (hd : 0 < d) {K₁ K₂ : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hF : BiLipschitzOnWith K₁ K₂ F (horizSlice hd {c})) :
    BiLipschitzWith K₁ K₂ (fun u : EuclideanSpace ℝ (Fin (d - 1)) ↦ F (pairLast hd u c)) := by
  refine biLipschitzWith_iff_dist.mpr fun u v ↦ ?_
  have hu : pairLast hd u c ∈ horizSlice hd {c} := by simp [mem_horizSlice_iff]
  have hv : pairLast hd v c ∈ horizSlice hd {c} := by simp [mem_horizSlice_iff]
  simpa only [dist_pairLast_same_last hd u v c] using
    biLipschitzOnWith_iff_dist.mp hF (pairLast hd u c) hu (pairLast hd v c) hv

private lemma range_comp_pairLast {d : ℕ} (hd : 0 < d)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Set.range (fun u : EuclideanSpace ℝ (Fin (d - 1)) ↦ F (pairLast hd u c)) =
      F '' horizSlice hd {c} := by
  ext z
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    exact ⟨pairLast hd u c, by simp [mem_horizSlice_iff], rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨horizProj x, ?_⟩
    have hx_eq : lastCoord hd x = c := hx
    dsimp only
    rw [← hx_eq, pairLast_horizProj_lastCoord]

private lemma isClosedEmbedding_comp_pairLast {d : ℕ} (hd : 0 < d) {K₁ K₂ : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hF : BiLipschitzOnWith K₁ K₂ F (horizSlice hd {c})) :
    Topology.IsClosedEmbedding
      (fun u : EuclideanSpace ℝ (Fin (d - 1)) ↦ F (pairLast hd u c)) := by
  have hg := biLipschitzWith_comp_pairLast hd hF
  exact ⟨hg.isEmbedding, hg.isUniformInducing.isComplete_range.isClosed⟩

/-- The image of a horizontal hyperplane `ℝ^{d-1} × {c}` under a map bi-Lipschitz on it is closed
in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_image_horizSlice_of_biLipschitzOn {d : ℕ} (hd : 2 ≤ d)
    {K₁ K₂ : ℝ≥0} {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hF : BiLipschitzOnWith K₁ K₂ F (horizSlice (by omega : 0 < d) {c})) :
    IsClosed (F '' horizSlice (by omega : 0 < d) {c}) := by
  have hd0 : 0 < d := by omega
  rw [← range_comp_pairLast hd0 F c]
  exact (isClosedEmbedding_comp_pairLast hd0 hF).isClosed_range

private noncomputable def onePointSphereLower {d : ℕ} (hd : 0 < d) :
    OnePoint (EuclideanSpace ℝ (Fin (d - 1))) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp [Nat.sub_add_cancel hd])

private noncomputable def onePointSphereAmbient (d : ℕ) :
    OnePoint (EuclideanSpace ℝ (Fin d)) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
  onePointEquivSphereOfFinrankEq (by simp)

private lemma compl_range_onePointMap_eq {X Y : Type*} (g : X → Y) :
    (Set.range (OnePoint.map g))ᶜ = ((↑) : Y → OnePoint Y) '' (Set.range g)ᶜ := by
  rw [TauCeti.range_onePointMap]
  ext z
  induction z using OnePoint.rec with
  | infty => simp
  | coe y => simp

/-- If `F` is bi-Lipschitz on the horizontal hyperplane `ℝ^{d-1} × {c}` in `ℝ^d` (`d ≥ 2`), then
the complement `(F '' (ℝ^{d-1} × {c}))ᶜ` has exactly two connected components. -/
theorem natCard_connectedComponents_compl_biLipschitzOn_horizSlice {d : ℕ} (hd : 2 ≤ d)
    {K₁ K₂ : ℝ≥0} {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hF : BiLipschitzOnWith K₁ K₂ F (horizSlice (by omega : 0 < d) {c})) :
    Nat.card (ConnectedComponents ↥(F '' horizSlice (by omega : 0 < d) {c})ᶜ) = 2 := by
  have hd0 : 0 < d := by omega
  let g : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ F (pairLast hd0 u c)
  have hg_ce := isClosedEmbedding_comp_pairLast hd0 hF
  let Φ₁ := onePointSphereLower hd0
  let Φ₂ := onePointSphereAmbient d
  let h : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    Φ₂ ∘ OnePoint.map g ∘ Φ₁.symm
  have hh_cont : Continuous h :=
    Φ₂.continuous.comp ((TauCeti.continuous_onePointMap_of_isProperMap hg_ce.isProperMap).comp
      Φ₁.symm.continuous)
  have hh_inj : Function.Injective h :=
    Φ₂.injective.comp ((TauCeti.onePointMap_injective_iff.mpr hg_ce.injective).comp
      Φ₁.symm.injective)
  have hrange_h : Set.range h = Φ₂ '' Set.range (OnePoint.map g) := by
    rw [Set.range_comp, Set.range_comp, Φ₁.symm.range_coe, Set.image_univ]
  have hcompl_h : (Set.range h)ᶜ = (Φ₂ ∘ ((↑) : EuclideanSpace ℝ (Fin d) →
      OnePoint (EuclideanSpace ℝ (Fin d)))) '' (F '' horizSlice hd0 {c})ᶜ := by
    rw [hrange_h, ← Φ₂.image_compl, compl_range_onePointMap_eq,
      range_comp_pairLast hd0 F c, Set.image_comp]
  let ψ : EuclideanSpace ℝ (Fin d) → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    Φ₂ ∘ ((↑) : EuclideanSpace ℝ (Fin d) → OnePoint (EuclideanSpace ℝ (Fin d)))
  have hψ_emb : Topology.IsEmbedding ψ :=
    Φ₂.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
  let e : ↥(F '' horizSlice hd0 {c})ᶜ ≃ₜ ↥(Set.range h)ᶜ :=
    (hψ_emb.homeomorphImage (F '' horizSlice hd0 {c})ᶜ).trans
      (Homeomorph.setCongr hcompl_h.symm)
  have hcard_sphere :
      Nat.card (ConnectedComponents ↥(Set.range h)ᶜ) = 2 :=
    TauCeti.natCard_connectedComponents_sphere_compl_range_eq_two (by simp) hh_cont hh_inj
  rw [← hcard_sphere]
  exact Nat.card_congr
    { toFun := e.continuous.connectedComponentsMap
      invFun := e.symm.continuous.connectedComponentsMap
      left_inv := fun x ↦ by
        obtain ⟨x', rfl⟩ := ConnectedComponents.surjective_coe x
        simp
      right_inv := fun z ↦ by
        obtain ⟨z', rfl⟩ := ConnectedComponents.surjective_coe z
        simp }

/-- Every connected component of `(F '' (ℝ^{d-1} × {c}))ᶜ` is open in `ℝ^d` when `F` is
bi-Lipschitz on `ℝ^{d-1} × {c}` (`d ≥ 2`). -/
theorem isOpen_connectedComponentIn_compl_biLipschitzOn_horizSlice {d : ℕ} (hd : 2 ≤ d)
    {K₁ K₂ : ℝ≥0} {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hF : BiLipschitzOnWith K₁ K₂ F (horizSlice (by omega : 0 < d) {c}))
    (y : EuclideanSpace ℝ (Fin d)) :
    IsOpen (connectedComponentIn (F '' horizSlice (by omega : 0 < d) {c})ᶜ y) :=
  (isClosed_image_horizSlice_of_biLipschitzOn hd hF).isOpen_compl.connectedComponentIn

private noncomputable def closedBallToOnePointComplBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u₀ : E) (δ : ℝ) :
    closedBall (0 : E) 1 → OnePoint E :=
  fun v ↦ @ite _ ((v : E) = 0) (Classical.propDecidable _) OnePoint.infty
    ↑(u₀ + δ • EuclideanGeometry.inversion (0 : E) 1 (v : E))

private lemma closedBallToOnePointComplBall_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] (u₀ : E) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (closedBallToOnePointComplBall u₀ δ) := by
  classical
  refine continuous_iff_continuousAt.2 fun v ↦ ?_
  by_cases hv : (v : E) = 0
  · have hv_eq : closedBallToOnePointComplBall u₀ δ v = OnePoint.infty := by
      simp [closedBallToOnePointComplBall, hv]
    rw [ContinuousAt, hv_eq, OnePoint.nhds_infty_eq]
    intro U hU
    simp only [Filter.mem_map, Filter.mem_sup, Filter.mem_pure] at hU
    rcases hU with ⟨hUcoclosed, hUinfty⟩
    rw [coclosedCompact_eq_cocompact, Metric.mem_cocompact_iff_closedBall_compl_subset (0 : E)]
      at hUcoclosed
    obtain ⟨R, hR⟩ := hUcoclosed
    let r : ℝ := δ / (max R 0 + ‖u₀‖ + 1)
    have hr_pos : 0 < r := div_pos hδ (by positivity)
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds v hr_pos) fun w hw ↦ ?_
    rw [mem_preimage]
    by_cases hw0 : (w : E) = 0
    · have hw_eq : closedBallToOnePointComplBall u₀ δ w = OnePoint.infty := by
        simp [closedBallToOnePointComplBall, hw0]
      rw [hw_eq]
      exact hUinfty
    · have hw_eq : closedBallToOnePointComplBall u₀ δ w =
          ↑(u₀ + δ • EuclideanGeometry.inversion (0 : E) 1 (w : E)) := by
        simp [closedBallToOnePointComplBall, hw0]
      rw [hw_eq]
      apply hR
      have hw_norm : ‖(w : E)‖ < r := by
        simpa [Subtype.dist_eq, dist_eq_norm, hv] using hw
      have hinv_norm : ‖u₀ + δ • EuclideanGeometry.inversion (0 : E) 1 (w : E)‖ > R := by
        have hw_pos : 0 < ‖(w : E)‖ := norm_pos_iff.mpr hw0
        have h1 : ‖δ • EuclideanGeometry.inversion (0 : E) 1 (w : E)‖ = δ / ‖(w : E)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hδ.le, EuclideanGeometry.norm_inversion_zero_one,
            div_eq_mul_inv]
        have h2 : max R 0 + ‖u₀‖ + 1 < δ / ‖(w : E)‖ := by
          rw [lt_div_iff₀ hw_pos]
          have hlt : ‖(w : E)‖ * (max R 0 + ‖u₀‖ + 1) < r * (max R 0 + ‖u₀‖ + 1) :=
            mul_lt_mul_of_pos_right hw_norm (by positivity)
          have heq : r * (max R 0 + ‖u₀‖ + 1) = δ := by
            dsimp only [r]
            field_simp
          linarith
        have htri' : ‖δ • EuclideanGeometry.inversion (0 : E) 1 (w : E)‖ - ‖u₀‖ ≤
            ‖u₀ + δ • EuclideanGeometry.inversion (0 : E) 1 (w : E)‖ := by
          have htri := norm_add_le (u₀ + δ • EuclideanGeometry.inversion (0 : E) 1 (w : E)) (-u₀)
          simp only [add_neg_cancel_comm, norm_neg] at htri
          linarith
        linarith [le_max_left R 0]
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      exact hinv_norm
  · have hopen : IsOpen {w : closedBall (0 : E) 1 | (w : E) ≠ 0} :=
      isOpen_compl_singleton.preimage continuous_subtype_val
    have heq : closedBallToOnePointComplBall u₀ δ =ᶠ[𝓝 v]
        fun w : closedBall (0 : E) 1 ↦
          ↑(u₀ + δ • EuclideanGeometry.inversion (0 : E) 1 (w : E)) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hv) fun w (hw : (w : E) ≠ 0) ↦ by
        simp [closedBallToOnePointComplBall, hw]
    refine ContinuousAt.congr ?_ heq.symm
    have hcont_inv : ContinuousAt (EuclideanGeometry.inversion (0 : E) 1) (v : E) :=
      (EuclideanGeometry.contDiffAt_inversion (n := 0) hv).continuousAt
    exact OnePoint.continuous_coe.continuousAt.comp
      ((continuousAt_const.add (continuousAt_const.smul (hcont_inv.comp
        continuous_subtype_val.continuousAt))))

private lemma closedBallToOnePointComplBall_injective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u₀ : E) {δ : ℝ} (hδ : 0 < δ) :
    Function.Injective (closedBallToOnePointComplBall u₀ δ) := by
  classical
  intro v₁ v₂ h
  by_cases hv₁ : (v₁ : E) = 0 <;> by_cases hv₂ : (v₂ : E) = 0
  · exact Subtype.ext (hv₁.trans hv₂.symm)
  · simp [closedBallToOnePointComplBall, hv₁, hv₂] at h
  · simp [closedBallToOnePointComplBall, hv₁, hv₂] at h
  · have h1' : (↑(u₀ + δ • EuclideanGeometry.inversion (0 : E) 1 (v₁ : E)) : OnePoint E) =
        ↑(u₀ + δ • EuclideanGeometry.inversion (0 : E) 1 (v₂ : E)) := by
      simpa [closedBallToOnePointComplBall, hv₁, hv₂] using h
    have h1 := smul_right_injective E hδ.ne' (add_left_cancel (OnePoint.coe_injective h1'))
    have h2 : (v₁ : E) = (v₂ : E) := by
      have := congrArg (EuclideanGeometry.inversion (0 : E) 1) h1
      simpa [EuclideanGeometry.inversion_inversion] using this
    exact Subtype.ext h2

private lemma range_closedBallToOnePointComplBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u₀ : E) {δ : ℝ} (hδ : 0 < δ) :
    Set.range (closedBallToOnePointComplBall u₀ δ) =
      (((↑) : E → OnePoint E) '' Metric.ball u₀ δ)ᶜ := by
  classical
  ext z
  induction z using OnePoint.rec with
  | infty =>
    simp only [Set.mem_range, Set.mem_compl_iff, OnePoint.infty_notMem_image_coe, not_false_eq_true,
      iff_true]
    refine ⟨0, ?_⟩
    simp [closedBallToOnePointComplBall]
  | coe u =>
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_image, OnePoint.coe_eq_coe,
      exists_eq_right]
    constructor
    · rintro ⟨v, hv⟩ hu
      by_cases hv0 : (v : E) = 0
      · simp [closedBallToOnePointComplBall, hv0] at hv
      · have hv_eq : u₀ + δ • EuclideanGeometry.inversion (0 : E) 1 (v : E) = u := by
          have hv' : (↑(u₀ + δ • EuclideanGeometry.inversion (0 : E) 1 (v : E)) : OnePoint E) =
              ↑u := by
            simpa [closedBallToOnePointComplBall, hv0] using hv
          exact OnePoint.coe_injective hv'
        have hv_norm : ‖(v : E)‖ ≤ 1 := by simpa using mem_closedBall_zero_iff.mp v.2
        have hv_pos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr hv0
        have hdist : dist u u₀ = δ / ‖(v : E)‖ := by
          rw [← hv_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
            EuclideanGeometry.norm_inversion_zero_one, div_eq_mul_inv]
        have hle : δ ≤ dist u u₀ := by
          rw [hdist]
          exact le_div_self hδ.le hv_pos hv_norm
        exact hle.not_gt hu
    · intro hu
      rw [Metric.mem_ball, not_lt] at hu
      have hne : u - u₀ ≠ 0 := by
        intro h0
        have : dist u u₀ = 0 := by rw [dist_eq_norm, h0, norm_zero]
        linarith
      let w : E := δ⁻¹ • (u - u₀)
      have hw0 : w ≠ 0 := smul_ne_zero (inv_ne_zero hδ.ne') hne
      let v : E := EuclideanGeometry.inversion (0 : E) 1 w
      have hv0 : v ≠ 0 := (EuclideanGeometry.inversion_eq_center one_ne_zero).not.mpr hw0
      have hv_norm : ‖v‖ ≤ 1 := by
        rw [EuclideanGeometry.norm_inversion_zero_one, norm_smul, Real.norm_of_nonneg
          (inv_nonneg.mpr hδ.le), ← dist_eq_norm, mul_inv, inv_inv, mul_comm, inv_mul_eq_div]
        exact div_le_one_of_le₀ hu dist_nonneg
      refine ⟨⟨v, mem_closedBall_zero_iff.mpr hv_norm⟩, ?_⟩
      have hv_eq : closedBallToOnePointComplBall u₀ δ ⟨v, mem_closedBall_zero_iff.mpr hv_norm⟩ =
          ↑(u₀ + δ • EuclideanGeometry.inversion (0 : E) 1 v) := by
        simp [closedBallToOnePointComplBall, hv0]
      rw [hv_eq]
      congr 1
      dsimp only [v]
      rw [EuclideanGeometry.inversion_inversion (0 : E) one_ne_zero w]
      simp [w, smul_smul, mul_inv_cancel₀ hδ.ne']

/-- Every connected component of `(F '' (ℝ^{d-1} × {c}))ᶜ` has frontier equal to
`F '' (ℝ^{d-1} × {c})` when `F` is bi-Lipschitz on `ℝ^{d-1} × {c}` (`d ≥ 2`). -/
theorem frontier_connectedComponentIn_compl_biLipschitzOn_horizSlice {d : ℕ} (hd : 2 ≤ d)
    {K₁ K₂ : ℝ≥0} {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hF : BiLipschitzOnWith K₁ K₂ F (horizSlice (by omega : 0 < d) {c}))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ F '' horizSlice (by omega : 0 < d) {c}) :
    frontier (connectedComponentIn (F '' horizSlice (by omega : 0 < d) {c})ᶜ y) =
      F '' horizSlice (by omega : 0 < d) {c} := by
  have hd0 : 0 < d := by omega
  let H : Set (EuclideanSpace ℝ (Fin d)) := F '' horizSlice hd0 {c}
  let U : Set (EuclideanSpace ℝ (Fin d)) := connectedComponentIn Hᶜ y
  have hH_closed : IsClosed H := isClosed_image_horizSlice_of_biLipschitzOn hd hF
  have hHc_open : IsOpen Hᶜ := hH_closed.isOpen_compl
  have hU_open : IsOpen U := hHc_open.connectedComponentIn
  have hfr_sub : frontier U ⊆ H := by
    simpa [H, U] using TauCeti.frontier_connectedComponentIn_subset_compl hHc_open y
  refine Set.Subset.antisymm hfr_sub ?_
  rintro _ ⟨x₀, hx₀, rfl⟩
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hxU ↦ ?_⟩
  · by_contra hno
    push Not at hno
    have hU_disj_ball : Disjoint U (Metric.ball (F x₀) ε) :=
      Set.disjoint_left.mpr fun z hzU hzB ↦ (hno z hzU).not_gt (by simpa [dist_comm] using hzB)
    let g : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) :=
      fun u ↦ F (pairLast hd0 u c)
    have hg := biLipschitzWith_comp_pairLast hd0 hF
    have hg_ce := isClosedEmbedding_comp_pairLast hd0 hF
    let u₀ : EuclideanSpace ℝ (Fin (d - 1)) := horizProj x₀
    have hgx₀ : g u₀ = F x₀ := by
      have hx₀_eq : lastCoord hd0 x₀ = c := hx₀
      dsimp only [g, u₀]
      rw [← hx₀_eq, pairLast_horizProj_lastCoord]
    let δ : ℝ := ε / ((K₂ : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hball_sub : g '' Metric.ball u₀ δ ⊆ Metric.ball (F x₀) ε := by
      rintro _ ⟨u, hu, rfl⟩
      rw [Metric.mem_ball, ← hgx₀]
      have hdist : dist (g u) (g u₀) ≤ (K₂ : ℝ) * dist u u₀ := hg.lipschitzWith.dist_le_mul u u₀
      have hlt : (K₂ : ℝ) * dist u u₀ < ε := by
        have hu' : dist u u₀ < δ := hu
        have h1 : (K₂ : ℝ) * dist u u₀ ≤ (K₂ : ℝ) * δ :=
          mul_le_mul_of_nonneg_left hu'.le (NNReal.coe_nonneg K₂)
        have h2 : (K₂ : ℝ) * δ < ε := by
          dsimp only [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (K₂ : ℝ) + 1)]
          nlinarith
        exact h1.trans_lt h2
      exact hdist.trans_lt hlt
    let Φ₁ := onePointSphereLower hd0
    let Φ₂ := onePointSphereAmbient d
    let k : closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
      Φ₂ ∘ OnePoint.map g ∘ closedBallToOnePointComplBall u₀ δ
    have hk_cont : Continuous k :=
      Φ₂.continuous.comp ((TauCeti.continuous_onePointMap_of_isProperMap hg_ce.isProperMap).comp
        (closedBallToOnePointComplBall_continuous u₀ hδ))
    have hk_inj : Function.Injective k :=
      Φ₂.injective.comp ((TauCeti.onePointMap_injective_iff.mpr hg_ce.injective).comp
        (closedBallToOnePointComplBall_injective u₀ hδ))
    let ψ : EuclideanSpace ℝ (Fin d) → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
      Φ₂ ∘ ((↑) : EuclideanSpace ℝ (Fin d) → OnePoint (EuclideanSpace ℝ (Fin d)))
    have hψ_emb : Topology.IsEmbedding ψ :=
      Φ₂.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
    have hrange_k : (Set.range k)ᶜ = ψ '' (Hᶜ ∪ g '' Metric.ball u₀ δ) := by
      have hH_eq : H = Set.range g := (range_comp_pairLast hd0 F c).symm
      rw [hH_eq]
      have h1 : Set.range k =
          Φ₂ '' (OnePoint.map g '' (((↑) : EuclideanSpace ℝ (Fin (d - 1)) →
            OnePoint (EuclideanSpace ℝ (Fin (d - 1)))) '' Metric.ball u₀ δ)ᶜ) := by
        rw [Set.range_comp, Set.range_comp, range_closedBallToOnePointComplBall u₀ hδ]
      rw [h1, ← Φ₂.image_compl]
      have h2 : (OnePoint.map g '' (((↑) : EuclideanSpace ℝ (Fin (d - 1)) →
          OnePoint (EuclideanSpace ℝ (Fin (d - 1)))) '' Metric.ball u₀ δ)ᶜ)ᶜ =
          ((↑) : EuclideanSpace ℝ (Fin d) → OnePoint (EuclideanSpace ℝ (Fin d))) ''
            ((Set.range g)ᶜ ∪ g '' Metric.ball u₀ δ) := by
        ext p
        induction p using OnePoint.rec with
        | infty =>
          simp only [Set.mem_compl_iff, Set.mem_image, OnePoint.coe_ne_infty, and_false,
            exists_false, iff_false, not_not]
          refine ⟨OnePoint.infty, ?_, rfl⟩
          simp
        | coe w =>
          simp only [Set.mem_compl_iff, Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right]
          constructor
          · intro hw
            by_cases hwr : w ∈ Set.range g
            · obtain ⟨u, rfl⟩ := hwr
              refine Or.inr ⟨u, ?_, rfl⟩
              by_contra hu
              apply hw
              refine ⟨↑u, ?_, rfl⟩
              simpa [OnePoint.coe_eq_coe] using hu
            · exact Or.inl hwr
          · rintro (hw | ⟨u, hu, rfl⟩)
            · rintro ⟨q, -, hq⟩
              induction q using OnePoint.rec with
              | infty => simp at hq
              | coe u =>
                simp only [OnePoint.map_some, OnePoint.coe_eq_coe] at hq
                exact hw ⟨u, hq⟩
            · rintro ⟨q, hq_mem, hq⟩
              induction q using OnePoint.rec with
              | infty => simp at hq
              | coe u' =>
                simp only [OnePoint.map_some, OnePoint.coe_eq_coe] at hq
                rw [hg_ce.injective hq] at hq_mem
                exact hq_mem ⟨u, hu, rfl⟩
      rw [h2, Set.image_comp]
    have hkne : (Set.range k)ᶜ.Nonempty := ⟨ψ (F x₀), hrange_k ▸ ⟨F x₀, Or.inr ⟨u₀,
      Metric.mem_ball_self hδ, hgx₀⟩, rfl⟩⟩
    have hpath_k : IsPathConnected (Set.range k)ᶜ :=
      TauCeti.isPathConnected_sphere_compl_range_closedBall hk_cont hk_inj hkne
    have hconn_S : _root_.IsPreconnected (Hᶜ ∪ g '' Metric.ball u₀ δ) := by
      have hconn_im : _root_.IsPreconnected (ψ '' (Hᶜ ∪ g '' Metric.ball u₀ δ)) :=
        hrange_k ▸ hpath_k.isConnected.isPreconnected
      simpa only [Set.preimage_image_eq _ hψ_emb.injective] using
        hψ_emb.isPreconnected_image.mp hconn_im
    let W : Set (EuclideanSpace ℝ (Fin d)) := Hᶜ \ U
    have hW_open : IsOpen W := by
      have hW_eq : W = ⋃ z ∈ Hᶜ \ U, connectedComponentIn Hᶜ z := by
        ext w
        refine ⟨fun hw ↦ Set.mem_biUnion hw (mem_connectedComponentIn hw.1), fun hw ↦ ?_⟩
        rw [Set.mem_iUnion₂] at hw
        obtain ⟨z, hz, hwz⟩ := hw
        refine ⟨connectedComponentIn_subset Hᶜ z hwz, fun hwU ↦ hz.2 ?_⟩
        have hcomp : connectedComponentIn Hᶜ z = U :=
          (connectedComponentIn_eq hwz).trans (connectedComponentIn_eq hwU).symm
        exact hcomp ▸ mem_connectedComponentIn hz.1
      rw [hW_eq]
      exact isOpen_biUnion fun z _ ↦ hHc_open.connectedComponentIn
    let O : Set (EuclideanSpace ℝ (Fin d)) := W ∪ Metric.ball (F x₀) ε
    have hO_open : IsOpen O := hW_open.union Metric.isOpen_ball
    have hdisj_UO : Disjoint U O := by
      rw [Set.disjoint_union_right]
      exact ⟨Set.disjoint_left.mpr fun _ hzU hzW ↦ hzW.2 hzU, hU_disj_ball⟩
    have hcov : Hᶜ ∪ g '' Metric.ball u₀ δ ⊆ U ∪ O := by
      rintro z (hz | hz)
      · by_cases hzU : z ∈ U
        · exact Or.inl hzU
        · exact Or.inr (Or.inl ⟨hz, hzU⟩)
      · exact Or.inr (Or.inr (hball_sub hz))
    have hmeet_U : ((Hᶜ ∪ g '' Metric.ball u₀ δ) ∩ U).Nonempty :=
      ⟨y, Or.inl hy, mem_connectedComponentIn hy⟩
    have hmeet_O : ((Hᶜ ∪ g '' Metric.ball u₀ δ) ∩ O).Nonempty :=
      ⟨F x₀, Or.inr ⟨u₀, Metric.mem_ball_self hδ, hgx₀⟩, Or.inr (Metric.mem_ball_self hε)⟩
    obtain ⟨z, -, hzU, hzO⟩ := hconn_S U O hU_open hO_open hcov hmeet_U hmeet_O
    exact Set.disjoint_left.mp hdisj_UO hzU hzO
  · exact connectedComponentIn_subset Hᶜ y (interior_subset hxU) ⟨x₀, hx₀, rfl⟩

/-- The closure of any connected component `U` of `(F '' (ℝ^{d-1} × {c}))ᶜ` is
`U ∪ F '' (ℝ^{d-1} × {c})` when `F` is bi-Lipschitz on `ℝ^{d-1} × {c}` (`d ≥ 2`). -/
theorem closure_connectedComponentIn_compl_biLipschitzOn_horizSlice {d : ℕ} (hd : 2 ≤ d)
    {K₁ K₂ : ℝ≥0} {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hF : BiLipschitzOnWith K₁ K₂ F (horizSlice (by omega : 0 < d) {c}))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ F '' horizSlice (by omega : 0 < d) {c}) :
    closure (connectedComponentIn (F '' horizSlice (by omega : 0 < d) {c})ᶜ y) =
      connectedComponentIn (F '' horizSlice (by omega : 0 < d) {c})ᶜ y ∪
        F '' horizSlice (by omega : 0 < d) {c} := by
  have hopen := isOpen_connectedComponentIn_compl_biLipschitzOn_horizSlice hd hF y
  have hfr := frontier_connectedComponentIn_compl_biLipschitzOn_horizSlice hd hF hy
  rw [frontier, hopen.interior_eq] at hfr
  have hcl : closure (connectedComponentIn (F '' horizSlice (by omega : 0 < d) {c})ᶜ y) =
      connectedComponentIn (F '' horizSlice (by omega : 0 < d) {c})ᶜ y ∪
        (closure (connectedComponentIn (F '' horizSlice (by omega : 0 < d) {c})ᶜ y) \
          connectedComponentIn (F '' horizSlice (by omega : 0 < d) {c})ᶜ y) :=
    (Set.union_sdiff_cancel subset_closure).symm
  rw [hcl, hfr]

end HyperplaneComplement

section WellSeparating

/-- If `F` is bi-Lipschitz on `ℤ^d ∪ (ℝ^{d-1} × (T ℤ + 1/2))` (`d ≥ 2`, `T ≥ 1`), each image
hyperplane `F(ℝ^{d-1} × {T i + 1/2})` separates `ℝ^d` into two connected components, and `F`
preserves connected-component separation of `ℤ^d` across every hyperplane, then the open slabs
`V i` between `F(ℝ^{d-1} × {T (i - 1) + 1/2})` and `F(ℝ^{d-1} × {T i + 1/2})` are uniquely
determined, connected, pairwise disjoint, and contain the images of the corresponding lattice
slabs. -/
theorem well_separating {d T : ℕ} (hd : 2 ≤ d) (hT : 1 ≤ T)
    {K₁ K₂ : ℝ≥0} {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : BiLipschitzOnWith K₁ K₂ F
      (euclideanIntLattice d ∪ horizSlice (by omega : 0 < d) (periodicGrid T)))
    (hcomp_num : ∀ i : ℤ,
      Nat.card (ConnectedComponents
        ↥(F '' horizSlice (by omega : 0 < d) {(T : ℝ) * i + 1 / 2})ᶜ) = 2)
    (hsep : ∀ i : ℤ, ∀ x ∈ euclideanIntLattice d, ∀ y ∈ euclideanIntLattice d,
      SameComponentIn (horizSlice (by omega : 0 < d) {(T : ℝ) * i + 1 / 2})ᶜ x y ↔
      SameComponentIn (F '' horizSlice (by omega : 0 < d) {(T : ℝ) * i + 1 / 2})ᶜ
        (F x) (F y)) :
    ∃ V : ℤ → Set (EuclideanSpace ℝ (Fin d)),
      (∀ i : ℤ, IsOpen (V i) ∧ IsConnected (V i) ∧
        frontier (V i) =
          F '' horizSlice (by omega : 0 < d)
            {(T : ℝ) * ((i - 1 : ℤ) : ℝ) + 1 / 2, (T : ℝ) * i + 1 / 2} ∧
        ∀ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W → IsConnected W →
          frontier W =
            F '' horizSlice (by omega : 0 < d)
              {(T : ℝ) * ((i - 1 : ℤ) : ℝ) + 1 / 2, (T : ℝ) * i + 1 / 2} →
          W = V i) ∧
      (Pairwise fun i j ↦ Disjoint (V i) (V j)) ∧
      (∀ i : ℤ,
        F '' (euclideanIntLattice d ∩
          horizSlice (by omega : 0 < d)
            (Set.Icc ((T : ℝ) * ((i - 1 : ℤ) : ℝ) + 1 / 2) ((T : ℝ) * i + 1 / 2)))
          ⊆ V i) := by
  classical
  have hd0 : 0 < d := by omega
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  let L : ℤ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ horizSlice hd0 {(T : ℝ) * i + 1 / 2}
  let H : ℤ → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ F '' L i
  have hL_sub : ∀ i : ℤ, L i ⊆ euclideanIntLattice d ∪ horizSlice hd0 (periodicGrid T) := by
    intro i x hx
    exact Or.inr ⟨i, hx⟩
  have hF_slice : ∀ i : ℤ, BiLipschitzOnWith K₁ K₂ F (L i) := fun i ↦ hF.mono (hL_sub i)
  have hH_closed : ∀ i : ℤ, IsClosed (H i) :=
    fun i ↦ isClosed_image_horizSlice_of_biLipschitzOn hd (hF_slice i)
  have hH_ne : ∀ i : ℤ, (H i).Nonempty := fun i ↦
    ⟨F (pairLast hd0 0 ((T : ℝ) * i + 1 / 2)),
      pairLast hd0 0 ((T : ℝ) * i + 1 / 2), by simp [L, mem_horizSlice_iff], rfl⟩
  let pPos : ℤ → EuclideanSpace ℝ (Fin d) := fun i ↦ pairLast hd0 0 ((T : ℝ) * i + 1)
  let pNeg : ℤ → EuclideanSpace ℝ (Fin d) := fun i ↦ pairLast hd0 0 ((T : ℝ) * i)
  have hpPos_lat : ∀ i : ℤ, pPos i ∈ euclideanIntLattice d := fun i ↦ by
    rw [pairLast_mem_intLattice_iff]
    exact ⟨fun _ ↦ ⟨0, by simp⟩, T * i + 1, by push_cast; rfl⟩
  have hpNeg_lat : ∀ i : ℤ, pNeg i ∈ euclideanIntLattice d := fun i ↦ by
    rw [pairLast_mem_intLattice_iff]
    exact ⟨fun _ ↦ ⟨0, by simp⟩, T * i, by push_cast; rfl⟩
  have hlat_not_H :
      ∀ (i : ℤ) {x : EuclideanSpace ℝ (Fin d)}, x ∈ euclideanIntLattice d → F x ∉ H i := by
    rintro i x hx ⟨z, hz, hzx⟩
    have heq := hF.injOn (Or.inl hx) (hL_sub i hz) hzx.symm
    exact Set.disjoint_left.mp (disjoint_intLattice_horizSlice_halfShift hd0 T i) hx (heq ▸ hz)
  have hpPos_not_H : ∀ i : ℤ, F (pPos i) ∉ H i := fun i ↦ hlat_not_H i (hpPos_lat i)
  have hpNeg_not_H : ∀ i : ℤ, F (pNeg i) ∉ H i := fun i ↦ hlat_not_H i (hpNeg_lat i)
  let UPos : ℤ → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ connectedComponentIn (H i)ᶜ (F (pPos i))
  let UNeg : ℤ → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ connectedComponentIn (H i)ᶜ (F (pNeg i))
  have hUPos_open : ∀ i : ℤ, IsOpen (UPos i) :=
    fun i ↦ isOpen_connectedComponentIn_compl_biLipschitzOn_horizSlice hd (hF_slice i) _
  have hUNeg_open : ∀ i : ℤ, IsOpen (UNeg i) :=
    fun i ↦ isOpen_connectedComponentIn_compl_biLipschitzOn_horizSlice hd (hF_slice i) _
  have hUPos_conn : ∀ i : ℤ, _root_.IsConnected (UPos i) :=
    fun i ↦ isConnected_connectedComponentIn_iff.2 (hpPos_not_H i)
  have hUNeg_conn : ∀ i : ℤ, _root_.IsConnected (UNeg i) :=
    fun i ↦ isConnected_connectedComponentIn_iff.2 (hpNeg_not_H i)
  have hUPos_fr : ∀ i : ℤ, frontier (UPos i) = H i :=
    fun i ↦ frontier_connectedComponentIn_compl_biLipschitzOn_horizSlice hd (hF_slice i)
      (hpPos_not_H i)
  have hUNeg_fr : ∀ i : ℤ, frontier (UNeg i) = H i :=
    fun i ↦ frontier_connectedComponentIn_compl_biLipschitzOn_horizSlice hd (hF_slice i)
      (hpNeg_not_H i)
  have hUPos_cl : ∀ i : ℤ, closure (UPos i) = UPos i ∪ H i :=
    fun i ↦ closure_connectedComponentIn_compl_biLipschitzOn_horizSlice hd (hF_slice i)
      (hpPos_not_H i)
  have hUNeg_cl : ∀ i : ℤ, closure (UNeg i) = UNeg i ∪ H i :=
    fun i ↦ closure_connectedComponentIn_compl_biLipschitzOn_horizSlice hd (hF_slice i)
      (hpNeg_not_H i)
  have hdisj_U : ∀ i : ℤ, Disjoint (UPos i) (UNeg i) := by
    intro i
    refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    have hcomp : connectedComponentIn (H i)ᶜ (F (pPos i)) =
        connectedComponentIn (H i)ᶜ (F (pNeg i)) :=
      (connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm
    have hsame : SameComponentIn (H i)ᶜ (F (pPos i)) (F (pNeg i)) :=
      ⟨hpPos_not_H i, hpNeg_not_H i, hcomp ▸ mem_connectedComponentIn (hpNeg_not_H i)⟩
    have hsameL := (hsep i (pPos i) (hpPos_lat i) (pNeg i) (hpNeg_lat i)).mpr hsame
    rw [sameComponentIn_compl_horizSlice_singleton_iff] at hsameL
    simp only [pPos, pNeg, lastCoord_pairLast] at hsameL
    rcases hsameL with ⟨hlt, -⟩ | ⟨-, hgt⟩ <;> linarith
  have hunion_U : ∀ i : ℤ, UPos i ∪ UNeg i = (H i)ᶜ := by
    intro i
    refine Set.Subset.antisymm
      (Set.union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))
      fun z hz ↦ ?_
    let a : ConnectedComponents ↥(H i)ᶜ :=
      ConnectedComponents.mk ⟨F (pPos i), hpPos_not_H i⟩
    let b : ConnectedComponents ↥(H i)ᶜ :=
      ConnectedComponents.mk ⟨F (pNeg i), hpNeg_not_H i⟩
    have hab : a ≠ b := by
      intro h
      have h' : connectedComponentIn (H i)ᶜ (F (pPos i)) =
          connectedComponentIn (H i)ᶜ (F (pNeg i)) :=
        (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hpPos_not_H i)
          (hpNeg_not_H i)).mp h
      have hpPos_in : F (pPos i) ∈ UNeg i := by
        change F (pPos i) ∈ connectedComponentIn (H i)ᶜ (F (pNeg i))
        rw [← h']
        exact mem_connectedComponentIn (hpPos_not_H i)
      exact Set.disjoint_left.mp (hdisj_U i) (mem_connectedComponentIn (hpPos_not_H i)) hpPos_in
    have hcard : Nat.card (ConnectedComponents ↥(H i)ᶜ) = 2 := hcomp_num i
    obtain ⟨c₁, c₂, _, hc_eq⟩ := Nat.card_eq_two_iff.mp hcard
    have ha_mem : a ∈ ({c₁, c₂} : Set (ConnectedComponents ↥(H i)ᶜ)) := hc_eq.symm ▸ Set.mem_univ a
    have hb_mem : b ∈ ({c₁, c₂} : Set (ConnectedComponents ↥(H i)ᶜ)) := hc_eq.symm ▸ Set.mem_univ b
    let zc : ConnectedComponents ↥(H i)ᶜ := ConnectedComponents.mk ⟨z, hz⟩
    have hzc_mem : zc ∈ ({c₁, c₂} : Set (ConnectedComponents ↥(H i)ᶜ)) :=
      hc_eq.symm ▸ Set.mem_univ zc
    rcases ha_mem with ha1 | ha2 <;> rcases hb_mem with hb1 | hb2 <;>
        rcases hzc_mem with hz1 | hz2
    · exact absurd (ha1.trans hb1.symm) hab
    · exact absurd (ha1.trans hb1.symm) hab
    · have hza : connectedComponentIn (H i)ᶜ z = connectedComponentIn (H i)ᶜ (F (pPos i)) :=
        (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hz (hpPos_not_H i)).mp
          (hz1.trans ha1.symm)
      exact Or.inl (show z ∈ connectedComponentIn (H i)ᶜ (F (pPos i)) by
        rw [← hza]; exact mem_connectedComponentIn hz)
    · have hzb : connectedComponentIn (H i)ᶜ z = connectedComponentIn (H i)ᶜ (F (pNeg i)) :=
        (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hz (hpNeg_not_H i)).mp
          (hz2.trans hb2.symm)
      exact Or.inr (show z ∈ connectedComponentIn (H i)ᶜ (F (pNeg i)) by
        rw [← hzb]; exact mem_connectedComponentIn hz)
    · have hzb : connectedComponentIn (H i)ᶜ z = connectedComponentIn (H i)ᶜ (F (pNeg i)) :=
        (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hz (hpNeg_not_H i)).mp
          (hz1.trans hb1.symm)
      exact Or.inr (show z ∈ connectedComponentIn (H i)ᶜ (F (pNeg i)) by
        rw [← hzb]; exact mem_connectedComponentIn hz)
    · have hza : connectedComponentIn (H i)ᶜ z = connectedComponentIn (H i)ᶜ (F (pPos i)) :=
        (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hz (hpPos_not_H i)).mp
          (hz2.trans ha2.symm)
      exact Or.inl (show z ∈ connectedComponentIn (H i)ᶜ (F (pPos i)) by
        rw [← hza]; exact mem_connectedComponentIn hz)
    · exact absurd (ha2.trans hb2.symm) hab
    · exact absurd (ha2.trans hb2.symm) hab
  have hmem_UPos_of_lt : ∀ {i : ℤ} {x : EuclideanSpace ℝ (Fin d)},
      x ∈ euclideanIntLattice d → (T : ℝ) * i + 1 / 2 < lastCoord hd0 x → F x ∈ UPos i := by
    intro i x hx hxgt
    have hsameL : SameComponentIn (L i)ᶜ (pPos i) x := by
      rw [sameComponentIn_compl_horizSlice_singleton_iff]
      refine Or.inr ⟨?_, hxgt⟩
      simp only [pPos, lastCoord_pairLast]
      linarith
    exact ((hsep i (pPos i) (hpPos_lat i) x hx).mp hsameL).2.2
  have hmem_UNeg_of_lt : ∀ {i : ℤ} {x : EuclideanSpace ℝ (Fin d)},
      x ∈ euclideanIntLattice d → lastCoord hd0 x < (T : ℝ) * i + 1 / 2 → F x ∈ UNeg i := by
    intro i x hx hxlt
    have hsameL : SameComponentIn (L i)ᶜ (pNeg i) x := by
      rw [sameComponentIn_compl_horizSlice_singleton_iff]
      refine Or.inl ⟨?_, hxlt⟩
      simp only [pNeg, lastCoord_pairLast]
      linarith
    exact ((hsep i (pNeg i) (hpNeg_lat i) x hx).mp hsameL).2.2
  have hH_disj : ∀ {i j : ℤ}, i ≠ j → Disjoint (H i) (H j) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy : x = y := hF.injOn (hL_sub i hx) (hL_sub j hy) hyx.symm
    have hx_eq : lastCoord hd0 x = (T : ℝ) * i + 1 / 2 := hx
    have hy_eq : lastCoord hd0 y = (T : ℝ) * j + 1 / 2 := hy
    have hmul : (T : ℝ) * i = (T : ℝ) * j := by linarith [congrArg (lastCoord hd0) hxy]
    exact hij (Int.cast_injective (mul_left_cancel₀ hT_pos.ne' hmul))
  have hH_conn : ∀ j : ℤ, _root_.IsConnected (H j) := by
    intro j
    have hL_conn : _root_.IsConnected (L j) := by
      refine ⟨⟨pairLast hd0 0 ((T : ℝ) * j + 1 / 2), by simp [L, mem_horizSlice_iff]⟩, ?_⟩
      have hconv : Convex ℝ (L j) := fun x hx y hy a b ha hb hab ↦ by
        simp only [L, mem_horizSlice_iff, mem_singleton_iff] at hx hy ⊢
        change (a • x + b • y) ⟨d - 1, Nat.sub_lt hd0 Nat.zero_lt_one⟩ = (T : ℝ) * j + 1 / 2
        have hx' : x ⟨d - 1, Nat.sub_lt hd0 Nat.zero_lt_one⟩ = (T : ℝ) * j + 1 / 2 := hx
        have hy' : y ⟨d - 1, Nat.sub_lt hd0 Nat.zero_lt_one⟩ = (T : ℝ) * j + 1 / 2 := hy
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx', hy']
        linear_combination ((T : ℝ) * j + 1 / 2) * hab
      exact hconv.isPreconnected
    exact hL_conn.image F (hF.continuousOn.mono (hL_sub j))
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hH_sub_UPos : ∀ {i j : ℤ}, i < j → H j ⊆ UPos i := by
    intro i j hij
    have hsub : H j ⊆ (H i)ᶜ := (hH_disj hij.ne.symm).subset_compl_right
    rw [← hunion_U i] at hsub
    rcases (hH_conn j).isPreconnected.subset_or_subset (hUPos_open i) (hUNeg_open i)
      (hdisj_U i) hsub with hpos | hneg
    · exact hpos
    · exfalso
      have hdisj_pos : Disjoint (UPos i) (H j) :=
        Set.disjoint_left.mpr fun z hzU hzH ↦ Set.disjoint_left.mp (hdisj_U i) hzU (hneg hzH)
      have hU_sub : UPos i ⊆ (H j)ᶜ := hdisj_pos.subset_compl_right
      have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      have hT_diff : (T : ℝ) ≤ (T : ℝ) * j - (T : ℝ) * i := by nlinarith
      have h1 : (T : ℝ) * i + 1 / 2 < (T : ℝ) * j := by linarith
      have h2 : (T : ℝ) * i + 1 / 2 < (T : ℝ) * j + 1 := by linarith
      have hp1 : F (pNeg j) ∈ UPos i := hmem_UPos_of_lt (hpNeg_lat j) (by simpa [pNeg] using h1)
      have hp2 : F (pPos j) ∈ UPos i := hmem_UPos_of_lt (hpPos_lat j) (by simpa [pPos] using h2)
      have hsameH : SameComponentIn (H j)ᶜ (F (pNeg j)) (F (pPos j)) :=
        ⟨hpNeg_not_H j, hpPos_not_H j,
          (hUPos_conn i).isPreconnected.subset_connectedComponentIn hp1 hU_sub hp2⟩
      have hsameL := (hsep j (pNeg j) (hpNeg_lat j) (pPos j) (hpPos_lat j)).mpr hsameH
      rw [sameComponentIn_compl_horizSlice_singleton_iff] at hsameL
      simp only [pNeg, pPos, lastCoord_pairLast] at hsameL
      rcases hsameL with ⟨-, hlt⟩ | ⟨hgt, -⟩ <;> linarith
  have hH_sub_UNeg : ∀ {i j : ℤ}, j < i → H j ⊆ UNeg i := by
    intro i j hij
    have hsub : H j ⊆ (H i)ᶜ := (hH_disj hij.ne).subset_compl_right
    rw [← hunion_U i] at hsub
    rcases (hH_conn j).isPreconnected.subset_or_subset (hUPos_open i) (hUNeg_open i)
      (hdisj_U i) hsub with hpos | hneg
    · exfalso
      have hdisj_neg : Disjoint (UNeg i) (H j) :=
        Set.disjoint_left.mpr fun z hzU hzH ↦ Set.disjoint_left.mp (hdisj_U i) (hpos hzH) hzU
      have hU_sub : UNeg i ⊆ (H j)ᶜ := hdisj_neg.subset_compl_right
      have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij
      have hT_diff : (T : ℝ) ≤ (T : ℝ) * i - (T : ℝ) * j := by nlinarith
      have h1 : (T : ℝ) * j < (T : ℝ) * i + 1 / 2 := by linarith
      have h2 : (T : ℝ) * j + 1 < (T : ℝ) * i + 1 / 2 := by linarith
      have hp1 : F (pNeg j) ∈ UNeg i := hmem_UNeg_of_lt (hpNeg_lat j) (by simpa [pNeg] using h1)
      have hp2 : F (pPos j) ∈ UNeg i := hmem_UNeg_of_lt (hpPos_lat j) (by simpa [pPos] using h2)
      have hsameH : SameComponentIn (H j)ᶜ (F (pNeg j)) (F (pPos j)) :=
        ⟨hpNeg_not_H j, hpPos_not_H j,
          (hUNeg_conn i).isPreconnected.subset_connectedComponentIn hp1 hU_sub hp2⟩
      have hsameL := (hsep j (pNeg j) (hpNeg_lat j) (pPos j) (hpPos_lat j)).mpr hsameH
      rw [sameComponentIn_compl_horizSlice_singleton_iff] at hsameL
      simp only [pNeg, pPos, lastCoord_pairLast] at hsameL
      rcases hsameL with ⟨-, hlt⟩ | ⟨hgt, -⟩ <;> linarith
    · exact hneg
  have hUNeg_mono : ∀ {i j : ℤ}, i < j → closure (UNeg i) ⊆ UNeg j := by
    intro i j hij
    have hsub : UNeg i ⊆ (H j)ᶜ := by
      intro z hzU hzH
      exact Set.disjoint_left.mp (hdisj_U i) (hH_sub_UPos hij hzH) hzU
    have hcl_sub : closure (UNeg i) ⊆ (H j)ᶜ := by
      rw [hUNeg_cl i]
      exact Set.union_subset hsub (hH_disj hij.ne).subset_compl_right
    have hcl_conn : _root_.IsPreconnected (closure (UNeg i)) :=
      (hUNeg_conn i).isPreconnected.closure
    have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hT_diff : (T : ℝ) ≤ (T : ℝ) * j - (T : ℝ) * i := by nlinarith
    have hp : (closure (UNeg i) ∩ UNeg j).Nonempty :=
      ⟨F (pNeg i), subset_closure (mem_connectedComponentIn (hpNeg_not_H i)),
        hmem_UNeg_of_lt (hpNeg_lat i) (by simp only [pNeg, lastCoord_pairLast]; linarith)⟩
    rw [← hunion_U j] at hcl_sub
    exact hcl_conn.subset_right_of_subset_union (hUPos_open j) (hUNeg_open j)
      (hdisj_U j) hcl_sub hp
  have hUPos_mono : ∀ {i j : ℤ}, i < j → closure (UPos j) ⊆ UPos i := by
    intro i j hij
    have hsub : UPos j ⊆ (H i)ᶜ := by
      intro z hzU hzH
      exact Set.disjoint_left.mp (hdisj_U j) hzU (hH_sub_UNeg hij hzH)
    have hcl_sub : closure (UPos j) ⊆ (H i)ᶜ := by
      rw [hUPos_cl j]
      exact Set.union_subset hsub (hH_disj hij.ne.symm).subset_compl_right
    have hcl_conn : _root_.IsPreconnected (closure (UPos j)) :=
      (hUPos_conn j).isPreconnected.closure
    have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hT_diff : (T : ℝ) ≤ (T : ℝ) * j - (T : ℝ) * i := by nlinarith
    have hp : (closure (UPos j) ∩ UPos i).Nonempty :=
      ⟨F (pPos j), subset_closure (mem_connectedComponentIn (hpPos_not_H j)),
        hmem_UPos_of_lt (hpPos_lat j) (by simp only [pPos, lastCoord_pairLast]; linarith)⟩
    rw [← hunion_U i] at hcl_sub
    exact hcl_conn.subset_left_of_subset_union (hUPos_open i) (hUNeg_open i)
      (hdisj_U i) hcl_sub hp
  have hunion_univ : ∀ i : ℤ, UPos (i - 1) ∪ UNeg i = Set.univ := by
    intro i
    refine Set.eq_univ_of_forall fun z ↦ ?_
    by_cases hz : z ∈ UPos (i - 1)
    · exact Or.inl hz
    · have hz' : z ∈ (UPos (i - 1))ᶜ := hz
      have hcompl_eq : (UPos (i - 1))ᶜ = closure (UNeg (i - 1)) := by
        rw [hUNeg_cl (i - 1)]
        ext w
        by_cases hw : w ∈ H (i - 1)
        · simp only [Set.mem_compl_iff, Set.mem_union, hw, or_true, iff_true]
          exact fun hmem ↦ connectedComponentIn_subset (H (i - 1))ᶜ _ hmem hw
        · have hw' : w ∈ (H (i - 1))ᶜ := hw
          rw [← hunion_U (i - 1)] at hw'
          rcases hw' with hwP | hwN
          · simp [hw, hwP, Set.disjoint_left.mp (hdisj_U (i - 1)) hwP]
          · simp [hw, hwN, Set.disjoint_right.mp (hdisj_U (i - 1)) hwN]
      rw [hcompl_eq] at hz'
      exact Or.inr (hUNeg_mono (by omega : i - 1 < i) hz')
  let V : ℤ → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ UPos (i - 1) ∩ UNeg i
  have hV_open : ∀ i : ℤ, IsOpen (V i) := fun i ↦ (hUPos_open (i - 1)).inter (hUNeg_open i)
  have hV_ne : ∀ i : ℤ, (V i).Nonempty := fun i ↦ by
    refine ⟨F (pNeg i), ?_, mem_connectedComponentIn (hpNeg_not_H i)⟩
    exact hmem_UPos_of_lt (hpNeg_lat i) (by
      simp only [pNeg, lastCoord_pairLast]
      push_cast
      linarith)
  have hV_conn : ∀ i : ℤ, _root_.IsConnected (V i) := by
    intro i
    refine ⟨hV_ne i, ?_⟩
    let Y := TopCat.of (EuclideanSpace ℝ (Fin d))
    let R := ModuleCat.of ℤ ℤ
    let P := (TauCeti.reducedSingularHomologyFunctor R 0).obj (TopCat.of ↥(V i))
    have hA_path : IsPathConnected (UPos (i - 1)) :=
      (hUPos_open (i - 1)).isConnected_iff_isPathConnected.mp (hUPos_conn (i - 1))
    have hB_path : IsPathConnected (UNeg i) :=
      (hUNeg_open i).isConnected_iff_isPathConnected.mp (hUNeg_conn i)
    have : PathConnectedSpace ↥(UPos (i - 1)) :=
      isPathConnected_iff_pathConnectedSpace.mp hA_path
    have : PathConnectedSpace ↥(UNeg i) :=
      isPathConnected_iff_pathConnectedSpace.mp hB_path
    have hA_zero : Limits.IsZero
        ((TauCeti.reducedSingularHomologyFunctor R 0).obj (TopCat.of ↥(UPos (i - 1)))) :=
      TauCeti.isZero_reducedSingularHomologyFunctor_zero R _
    have hB_zero : Limits.IsZero
        ((TauCeti.reducedSingularHomologyFunctor R 0).obj (TopCat.of ↥(UNeg i))) :=
      TauCeti.isZero_reducedSingularHomologyFunctor_zero R _
    have hUniv_zero : Limits.IsZero ((TauCeti.reducedSingularHomologyFunctor R 1).obj
        (TopCat.of ↥(Set.univ : Set Y))) := by
      have he : ↥(Set.univ : Set Y) ≃ₜ EuclideanSpace ℝ (Fin d) :=
        Homeomorph.Set.univ (EuclideanSpace ℝ (Fin d))
      have : ContractibleSpace ↥(Set.univ : Set Y) := he.contractibleSpace
      exact TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace R _ 1
    have hid_zero : 𝟙 P = 0 :=
      TopCat.eq_zero_of_comp_reducedSingularHomologyFunctor_map_inclusion R
        (Y := Y) (A := UPos (i - 1)) (B := UNeg i) (D := V i) (E := Set.univ)
        (hUPos_open (i - 1)) (hUNeg_open i) Set.inter_subset_left Set.inter_subset_right
        Subset.rfl (hunion_univ i) hUniv_zero (𝟙 P) (hA_zero.eq_of_tgt _ _)
        (hB_zero.eq_of_tgt _ _)
    have hP_zero : Limits.IsZero P := (Limits.IsZero.iff_id_eq_zero P).mpr hid_zero
    have : Nonempty ↥(V i) := (hV_ne i).to_subtype
    have hpath_space : PathConnectedSpace ↥(V i) :=
      TauCeti.pathConnectedSpace_of_isZero_reducedSingularHomologyFunctor_zero hP_zero
    exact (isPathConnected_iff_pathConnectedSpace.mpr hpath_space).isConnected.isPreconnected
  have hV_fr : ∀ i : ℤ, frontier (V i) =
      F '' horizSlice hd0 {(T : ℝ) * ((i - 1 : ℤ) : ℝ) + 1 / 2, (T : ℝ) * i + 1 / 2} := by
    intro i
    have hslice_eq :
        F '' horizSlice hd0 {(T : ℝ) * ((i - 1 : ℤ) : ℝ) + 1 / 2, (T : ℝ) * i + 1 / 2} =
          H (i - 1) ∪ H i := by
      rw [← Set.image_union]
      congr 1
    rw [hslice_eq]
    refine Set.Subset.antisymm ?_ ?_
    · refine (frontier_inter_subset (UPos (i - 1)) (UNeg i)).trans ?_
      rw [hUPos_fr (i - 1), hUNeg_fr i]
      exact Set.union_subset (Set.inter_subset_left.trans Set.subset_union_left)
        (Set.inter_subset_right.trans Set.subset_union_right)
    · rintro z (hz | hz)
      · have hz_clP : z ∈ closure (UPos (i - 1)) := (hUPos_fr (i - 1) ▸ hz).1
        have hz_N : z ∈ UNeg i := hH_sub_UNeg (by omega : i - 1 < i) hz
        have hz_clV : z ∈ closure (V i) :=
          (hUNeg_open i).closure_inter ⟨hz_clP, hz_N⟩
        have hz_notV : z ∉ V i := fun hzV ↦
          (connectedComponentIn_subset (H (i - 1))ᶜ _ hzV.1) hz
        exact ⟨hz_clV, by rwa [(hV_open i).interior_eq]⟩
      · have hz_clN : z ∈ closure (UNeg i) := (hUNeg_fr i ▸ hz).1
        have hz_P : z ∈ UPos (i - 1) := hH_sub_UPos (by omega : i - 1 < i) hz
        have hz_clV : z ∈ closure (V i) := by
          have hmem : z ∈ closure (UNeg i ∩ UPos (i - 1)) :=
            (hUPos_open (i - 1)).closure_inter ⟨hz_clN, hz_P⟩
          rwa [Set.inter_comm] at hmem
        have hz_notV : z ∉ V i := fun hzV ↦
          (connectedComponentIn_subset (H i)ᶜ _ hzV.2) hz
        exact ⟨hz_clV, by rwa [(hV_open i).interior_eq]⟩
  have hV_uniq : ∀ i : ℤ, ∀ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W → _root_.IsConnected W →
      frontier W =
        F '' horizSlice hd0 {(T : ℝ) * ((i - 1 : ℤ) : ℝ) + 1 / 2, (T : ℝ) * i + 1 / 2} →
      W = V i := by
    intro i W hW_open hW_conn hW_fr
    have hfr_eq : frontier W = H (i - 1) ∪ H i := by
      rw [hW_fr, ← Set.image_union]
      congr 1
    have hW_sub_compl : W ⊆ (H (i - 1) ∪ H i)ᶜ := by
      intro z hzW hzH
      rw [← hfr_eq] at hzH
      exact hzH.2 ((hW_open.interior_eq).symm ▸ hzW)
    have hcompl_union : (H (i - 1) ∪ H i)ᶜ = UNeg (i - 1) ∪ (V i ∪ UPos i) := by
      rw [Set.compl_union, ← hunion_U (i - 1), ← hunion_U i]
      ext z
      refine ⟨?_, ?_⟩
      · rintro ⟨hzP1 | hzN1, hzP0 | hzN0⟩
        · exact Or.inr (Or.inr hzP0)
        · exact Or.inr (Or.inl ⟨hzP1, hzN0⟩)
        · exfalso
          exact Set.disjoint_left.mp (hdisj_U i) hzP0 (hUNeg_mono (by omega : i - 1 < i)
            (subset_closure hzN1))
        · exact Or.inl hzN1
      · rintro (hzN1 | ⟨hzP1, hzN0⟩ | hzP0)
        · exact ⟨Or.inr hzN1, Or.inr (hUNeg_mono (by omega : i - 1 < i) (subset_closure hzN1))⟩
        · exact ⟨Or.inl hzP1, Or.inr hzN0⟩
        · exact ⟨Or.inl (hUPos_mono (by omega : i - 1 < i) (subset_closure hzP0)), Or.inl hzP0⟩
    rw [hcompl_union] at hW_sub_compl
    have hdisj_1 : Disjoint (UNeg (i - 1)) (V i ∪ UPos i) := by
      rw [Set.disjoint_union_right]
      refine ⟨(hdisj_U (i - 1)).symm.mono_right Set.inter_subset_left, ?_⟩
      exact Set.disjoint_left.mpr fun z hzN1 hzP0 ↦
        Set.disjoint_left.mp (hdisj_U i) hzP0
          (hUNeg_mono (by omega : i - 1 < i) (subset_closure hzN1))
    have hdisj_2 : Disjoint (V i) (UPos i) :=
      (hdisj_U i).symm.mono_left Set.inter_subset_right
    rcases hW_conn.isPreconnected.subset_or_subset (hUNeg_open (i - 1))
        ((hV_open i).union (hUPos_open i)) hdisj_1 hW_sub_compl with hW_neg | hW_rest
    · exfalso
      have hcl_sub : closure W ⊆ closure (UNeg (i - 1)) := closure_mono hW_neg
      obtain ⟨z, hz⟩ := hH_ne i
      have hz_fr : z ∈ frontier W := hfr_eq ▸ Or.inr hz
      have hz_cl : z ∈ closure (UNeg (i - 1)) := hcl_sub hz_fr.1
      rw [hUNeg_cl (i - 1)] at hz_cl
      rcases hz_cl with hzN1 | hzH1
      · exact Set.disjoint_left.mp (hdisj_U (i - 1))
          (hH_sub_UPos (by omega : i - 1 < i) hz) hzN1
      · exact Set.disjoint_left.mp (hH_disj (by omega : i - 1 ≠ i)) hzH1 hz
    · rcases hW_conn.isPreconnected.subset_or_subset (hV_open i) (hUPos_open i)
          hdisj_2 hW_rest with hW_V | hW_pos
      · refine hW_V.antisymm fun z hzV ↦ ?_
        have hdisj_W : Disjoint W (closure W)ᶜ :=
          Set.disjoint_right.mpr fun _ hwcl hwW ↦ hwcl (subset_closure hwW)
        have hcov_V : V i ⊆ W ∪ (closure W)ᶜ := by
          intro w hwV
          by_cases hwcl : w ∈ closure W
          · refine Or.inl ?_
            by_contra hwW
            have hwfr : w ∈ frontier W := ⟨hwcl, by rwa [hW_open.interior_eq]⟩
            rw [hfr_eq] at hwfr
            rcases hwfr with hw1 | hw0
            · exact (connectedComponentIn_subset (H (i - 1))ᶜ _ hwV.1) hw1
            · exact (connectedComponentIn_subset (H i)ᶜ _ hwV.2) hw0
          · exact Or.inr hwcl
        have hV_sub_W : V i ⊆ W :=
          (hV_conn i).isPreconnected.subset_left_of_subset_union hW_open
            isClosed_closure.isOpen_compl hdisj_W hcov_V
            (hW_conn.nonempty.mono (Set.subset_inter (fun _ hw ↦ hW_V hw) fun _ hw ↦ hw))
        exact hV_sub_W hzV
      · exfalso
        have hcl_sub : closure W ⊆ closure (UPos i) := closure_mono hW_pos
        obtain ⟨z, hz⟩ := hH_ne (i - 1)
        have hz_fr : z ∈ frontier W := hfr_eq ▸ Or.inl hz
        have hz_cl : z ∈ closure (UPos i) := hcl_sub hz_fr.1
        rw [hUPos_cl i] at hz_cl
        rcases hz_cl with hzP0 | hzH0
        · exact Set.disjoint_left.mp (hdisj_U i) hzP0
            (hH_sub_UNeg (by omega : i - 1 < i) hz)
        · exact Set.disjoint_left.mp (hH_disj (by omega : i - 1 ≠ i)) hz hzH0
  refine ⟨V, fun i ↦ ⟨hV_open i, hV_conn i, hV_fr i, hV_uniq i⟩, ?_, ?_⟩
  · have hV_disj_lt : ∀ {i j : ℤ}, i < j → Disjoint (V i) (V j) := by
      intro i j hij
      have hle : i ≤ j - 1 := by omega
      rcases hle.eq_or_lt with h_eq | hilt
      · rw [h_eq]
        exact (hdisj_U (j - 1)).symm.mono Set.inter_subset_right Set.inter_subset_left
      · have hUPos_sub : UPos (j - 1) ⊆ UPos i :=
          subset_closure.trans (hUPos_mono hilt)
        have hdisj_i : Disjoint (V i) (UPos i) :=
          (hdisj_U i).symm.mono_left Set.inter_subset_right
        exact hdisj_i.mono_right (Set.inter_subset_left.trans hUPos_sub)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hV_disj_lt hlt
    · exact (hV_disj_lt hgt).symm
  · rintro i _ ⟨x, ⟨hxL, hxs⟩, rfl⟩
    rw [mem_horizSlice_iff, Set.mem_Icc] at hxs
    have hne1 : lastCoord hd0 x ≠ (T : ℝ) * ((i - 1 : ℤ) : ℝ) + 1 / 2 := by
      intro heq
      exact Set.disjoint_left.mp (disjoint_intLattice_horizSlice_halfShift hd0 T (i - 1)) hxL heq
    have hne2 : lastCoord hd0 x ≠ (T : ℝ) * i + 1 / 2 := by
      intro heq
      exact Set.disjoint_left.mp (disjoint_intLattice_horizSlice_halfShift hd0 T i) hxL heq
    have hgt : (T : ℝ) * ((i - 1 : ℤ) : ℝ) + 1 / 2 < lastCoord hd0 x :=
      lt_of_le_of_ne hxs.1 hne1.symm
    have hlt : lastCoord hd0 x < (T : ℝ) * i + 1 / 2 :=
      lt_of_le_of_ne hxs.2 hne2
    exact ⟨hmem_UPos_of_lt hxL (by push_cast at hgt ⊢; exact hgt),
      hmem_UNeg_of_lt hxL hlt⟩

/-- For `d ≥ 3`, `T : ℕ`, and any `i : ℤ`, the points `((T * i + 1 : ℝ)) • e₂` and
`(T * i : ℝ) • e₂` (with `e₂` indexed at `1 : Fin d`) both have vanishing last coordinate and
therefore lie in the same connected component of `ℝ^d \ (ℝ^{d-1} × {T i + 1/2})`, showing why
the test points in the proof of `\label{lemma:well_separating}` must use `e_d` rather than `e_2`
in dimensions `d ≥ 3`. -/
theorem well_separating_e2_same_component_counterexample {d T : ℕ} (hd : 3 ≤ d) (i : ℤ) :
    let hd0 : 0 < d := by omega
    let e₂ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ 1
    SameComponentIn (horizSlice hd0 {(T : ℝ) * i + 1 / 2})ᶜ
      (((T : ℝ) * i + 1) • e₂) (((T : ℝ) * i) • e₂) := by
  intro hd0 e₂
  rw [sameComponentIn_compl_horizSlice_singleton_iff]
  have hlast : ∀ c : ℝ, lastCoord hd0 (c • e₂) = 0 := fun c ↦ by
    rw [lastCoord_def, PiLp.smul_apply, smul_eq_mul]
    have hne : (⟨d - 1, Nat.sub_lt hd0 Nat.zero_lt_one⟩ : Fin d) ≠ ⟨1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [e₂, EuclideanSpace.single, hne]
  rw [hlast, hlast]
  have hne : (0 : ℝ) ≠ (T : ℝ) * i + 1 / 2 := by
    intro h
    have heq : (2 * ((T : ℤ) * i) : ℤ) = -1 := by
      exact_mod_cast (by push_cast; linarith : ((2 * ((T : ℤ) * i) : ℤ) : ℝ) = -1)
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl ⟨hlt, hlt⟩
  · exact Or.inr ⟨hgt, hgt⟩

end WellSeparating

end Papers.arxiv_2507_22007
