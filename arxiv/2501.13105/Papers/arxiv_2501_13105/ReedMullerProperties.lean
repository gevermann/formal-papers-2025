module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ly, Emina Soljanin, V. Lalitha, "On
   the Service Rate Region of Reed-Muller Codes", arXiv:2501.13105,
   https://arxiv.org/abs/2501.13105. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ServiceRate.Region
public import Papers.arxiv_2501_13105.Ordering

import TauCeti.InformationTheory.Coding.Duality

/-!
# Reed–Muller Code Parameters, Geometry, and RM(2, 4) Section III Witnesses

Formalization of Section III (Reed–Muller Codes Preliminaries) of
`RM-TIT.tex`: code parameters and Euclidean duality for
$\mathrm{RM}(r, m)$, minimum-weight flat characterization, generation by $(m - r)$-flat
incidence vectors, flat intersection incidence identities, and the concrete $\mathrm{RM}(2, 4)$
generator matrix, flat intersection, and Reed-decoding recovery-set witnesses.

## Main declarations

* `Papers.arxiv_2501_13105.finrank_reindex_reedMullerCode_zmod_two`,
  `Papers.arxiv_2501_13105.hammingMinDist_reindex_reedMullerCode_zmod_two`,
  `Papers.arxiv_2501_13105.euclideanDual_reedMullerCode_zmod_two`,
  `Papers.arxiv_2501_13105.euclideanDual_reindex_reedMullerCode_zmod_two`,
  `Papers.arxiv_2501_13105.reedMullerCode_params_and_dual`: dimension, minimum distance $2^{m - r}$,
  and Euclidean dual $\mathrm{RM}(m - r - 1, m)$ for `r + 1 ≤ m`, both on `Fin m → ZMod 2` and on
  the `rmPointEquiv m`-reindexed space `Fin (2 ^ m) → ZMod 2`.
* `Papers.arxiv_2501_13105.reedMullerCode_minWeight_iff_flat`,
  `Papers.arxiv_2501_13105.reindex_reedMullerCode_minWeight_iff_flat`: classification of
  minimum-weight codewords of $\mathrm{RM}(r, m)$ as incidence vectors of nonempty $(m - r)$-flats.
* `Papers.arxiv_2501_13105.reedMullerCode_eq_span_minWeight_flats`,
  `Papers.arxiv_2501_13105.reindex_reedMullerCode_eq_span_minWeight_flats`: generation of
  $\mathrm{RM}(r, m)$ by the incidence vectors of all nonempty $(m - r)$-flats.
* `Papers.arxiv_2501_13105.flatIndicator_affineSubspace_mul_eq_inter`,
  `Papers.arxiv_2501_13105.flatIndicator_affineSubspace_inter`,
  `Papers.arxiv_2501_13105.flatIndicator_rmColsOfSet_affineSubspace_mul_eq_inter`,
  `Papers.arxiv_2501_13105.flatIndicator_rmColsOfSet_affineSubspace_inter`: Hadamard product of a
  flat incidence vector with any set (or another flat) incidence vector yields the intersection
  incidence vector.
* `Papers.arxiv_2501_13105.rmGenMatrix_two_four`,
  `Papers.arxiv_2501_13105.rmTwoFour_flat_example_codeword_mem`,
  `Papers.arxiv_2501_13105.rmTwoFour_flat_intersection_example`,
  `Papers.arxiv_2501_13105.rmPointEquiv_four_fifteen_mem_coordOneFlat`,
  `Papers.arxiv_2501_13105.rmTwoFour_recoverySets_a12`,
  `Papers.arxiv_2501_13105.rmTwoFour_firstTwelve_isRecoverySet_not_minimal`: concrete
  $\mathrm{RM}(2, 4)$ $11 \times 16$ generator matrix, flat codeword and intersection witnesses, and
  minimal vs. non-minimal recovery sets for $a_{12}$ (`j₁₀`).

## Source correspondence

* `RM-TIT.tex` (Section III):
  - `G_{RM(2,4)}`: `Papers.arxiv_2501_13105.rmGenMatrix_two_four`.
  - Code parameters and dual: `Papers.arxiv_2501_13105.reedMullerCode_params_and_dual`,
    `Papers.arxiv_2501_13105.finrank_reindex_reedMullerCode_zmod_two`,
    `Papers.arxiv_2501_13105.hammingMinDist_reindex_reedMullerCode_zmod_two`,
    `Papers.arxiv_2501_13105.euclideanDual_reedMullerCode_zmod_two`,
    `Papers.arxiv_2501_13105.euclideanDual_reindex_reedMullerCode_zmod_two`.
  - Geometric interpretation example: `Papers.arxiv_2501_13105.rmTwoFour_flat_example_codeword_mem`.
  - Theorem 1: `Papers.arxiv_2501_13105.reedMullerCode_minWeight_iff_flat`,
    `Papers.arxiv_2501_13105.reindex_reedMullerCode_minWeight_iff_flat`.
  - Theorem 2: `Papers.arxiv_2501_13105.reedMullerCode_eq_span_minWeight_flats`,
    `Papers.arxiv_2501_13105.reindex_reedMullerCode_eq_span_minWeight_flats`.
  - Lemma 2: `Papers.arxiv_2501_13105.flatIndicator_affineSubspace_mul_eq_inter`,
    `Papers.arxiv_2501_13105.flatIndicator_affineSubspace_inter`,
    `Papers.arxiv_2501_13105.flatIndicator_rmColsOfSet_affineSubspace_mul_eq_inter`,
    `Papers.arxiv_2501_13105.flatIndicator_rmColsOfSet_affineSubspace_inter`.
  - Example 2: `Papers.arxiv_2501_13105.rmTwoFour_flat_intersection_example`,
    `Papers.arxiv_2501_13105.rmPointEquiv_four_fifteen_mem_coordOneFlat`.
  - Reed decoding recovery-set equations: `Papers.arxiv_2501_13105.rmTwoFour_recoverySets_a12`,
    `Papers.arxiv_2501_13105.rmTwoFour_firstTwelve_isRecoverySet_not_minimal`.
-/

@[expose] public section

open Finset Matrix Submodule TauCeti
open scoped BigOperators Matrix

namespace Papers.arxiv_2501_13105

/-! ### 1. Reed–Muller parameters, duality, minimum weight, and flat generation -/

section ParametersAndFlats

private lemma mem_reindex_rmPointEquiv_iff {m : ℕ}
    {C : LinearCode (ZMod 2) (Fin m → ZMod 2)} {c : Fin (2 ^ m) → ZMod 2} :
    c ∈ reindex C (rmPointEquiv m) ↔ c ∘ (rmPointEquiv m).symm ∈ C := by
  rw [mem_reindex]
  refine ⟨fun ⟨x, hx, hxc⟩ ↦ ?_, fun hc ↦ ⟨_, hc, fun p ↦ by simp⟩⟩
  rwa [show c ∘ (rmPointEquiv m).symm = x from funext fun v ↦ by
    rw [Function.comp_apply, ← hxc ((rmPointEquiv m).symm v), Equiv.apply_symm_apply]]

private lemma flatIndicator_rmColsOfSet {F : Type*} [Semiring F] {m : ℕ}
    (S : Set (Fin m → ZMod 2)) :
    flatIndicator F (rmColsOfSet S : Set (Fin (2 ^ m))) =
      flatIndicator F S ∘ rmPointEquiv m := by
  ext p
  rw [Function.comp_apply]
  by_cases hp : rmPointEquiv m p ∈ S
  · have hmem : p ∈ (rmColsOfSet S : Set (Fin (2 ^ m))) := by
      simpa [mem_rmColsOfSet_iff] using hp
    rw [flatIndicator_of_mem hmem, flatIndicator_of_mem hp]
  · have hnot : p ∉ (rmColsOfSet S : Set (Fin (2 ^ m))) := by
      simpa [mem_rmColsOfSet_iff] using hp
    rw [flatIndicator_of_notMem hnot, flatIndicator_of_notMem hp]

/-- Dimension of the `rmPointEquiv m`-reindexed binary Reed–Muller code
`reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m)`. -/
theorem finrank_reindex_reedMullerCode_zmod_two (r m : ℕ) :
    Module.finrank (ZMod 2) (reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m)) =
      rmDim r m := by
  rw [finrank_reindex, finrank_reedMullerCode_zmod_two]

/-- Minimum Hamming distance of `reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m)`
equals `2 ^ (m - r)` for `r ≤ m`. -/
theorem hammingMinDist_reindex_reedMullerCode_zmod_two {r m : ℕ} (hrm : r ≤ m) :
    Set.hammingMinDist
        (reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m) :
          Set (Fin (2 ^ m) → ZMod 2)) =
      2 ^ (m - r) := by
  rw [hammingMinDist_reindex, hammingMinDist_reedMullerCode_zmod_two hrm]

/-- For `r + 1 ≤ m`, the Euclidean dual of `reedMullerCode (ZMod 2) (r : ℤ) m` is
`reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m`. -/
theorem euclideanDual_reedMullerCode_zmod_two {r m : ℕ} (hrm : r + 1 ≤ m) :
    Submodule.euclideanDual (reedMullerCode (ZMod 2) (r : ℤ) m) =
      reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m := by
  rw [euclideanDual_reedMullerCode, ZMod.card]
  have hcast : (m : ℤ) * (((2 : ℕ) : ℤ) - 1) - 1 - (r : ℤ) = ((m - r - 1 : ℕ) : ℤ) := by
    norm_num
    omega
  rw [hcast]

/-- For `r + 1 ≤ m`, the Euclidean dual of the reindexed code
`reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m)` is
`reindex (reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m) (rmPointEquiv m)`. -/
theorem euclideanDual_reindex_reedMullerCode_zmod_two {r m : ℕ} (hrm : r + 1 ≤ m) :
    Submodule.euclideanDual (reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m)) =
      reindex (reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m) (rmPointEquiv m) := by
  rw [euclideanDual_reindex, euclideanDual_reedMullerCode_zmod_two hrm]

/-- **Parameters and Euclidean dual of binary Reed–Muller codes**: for `r + 1 ≤ m`, bundles
dimension `rmDim r m`, minimum distance `2 ^ (m - r)`, and Euclidean dual
`reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m` on both `Fin m → ZMod 2` and the
`rmPointEquiv m`-reindexed coordinate space `Fin (2 ^ m) → ZMod 2`. -/
theorem reedMullerCode_params_and_dual {r m : ℕ} (hrm : r + 1 ≤ m) :
    Module.finrank (ZMod 2) (reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m)) =
        rmDim r m ∧
      Set.hammingMinDist
          (reedMullerCode (ZMod 2) (r : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2)) =
        2 ^ (m - r) ∧
      Set.hammingMinDist
          (reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m) :
            Set (Fin (2 ^ m) → ZMod 2)) =
        2 ^ (m - r) ∧
      Submodule.euclideanDual (reedMullerCode (ZMod 2) (r : ℤ) m) =
        reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m ∧
      Submodule.euclideanDual (reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m)) =
        reindex (reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m) (rmPointEquiv m) :=
  ⟨finrank_reindex_reedMullerCode_zmod_two r m,
    hammingMinDist_reedMullerCode_zmod_two (Nat.le_of_succ_le hrm),
    hammingMinDist_reindex_reedMullerCode_zmod_two (Nat.le_of_succ_le hrm),
    euclideanDual_reedMullerCode_zmod_two hrm,
    euclideanDual_reindex_reedMullerCode_zmod_two hrm⟩

/-- **Minimum-weight codewords and $(m - r)$-flats**: for `r ≤ m`, a word
`c : (Fin m → ZMod 2) → ZMod 2` lies in `reedMullerCode (ZMod 2) (r : ℤ) m` with Hamming weight
`2 ^ (m - r)` iff `c` is the incidence vector of a nonempty `(m - r)`-flat in
`Fin m → ZMod 2`. -/
theorem reedMullerCode_minWeight_iff_flat {r m : ℕ} (hrm : r ≤ m)
    (c : (Fin m → ZMod 2) → ZMod 2) :
    (c ∈ reedMullerCode (ZMod 2) (r : ℤ) m ∧ hammingNorm c = 2 ^ (m - r)) ↔
      ∃ L : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
        (L : Set (Fin m → ZMod 2)).Nonempty ∧
          Module.finrank (ZMod 2) L.direction = m - r ∧
          c = flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2)) :=
  mem_reedMullerCode_and_hammingNorm_eq_iff hrm c

/-- **Minimum-weight codewords and $(m - r)$-flats (reindexed `Fin (2 ^ m)` form)**: for `r ≤ m`,
a word `c : Fin (2 ^ m) → ZMod 2` lies in
`reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m)` with Hamming weight `2 ^ (m - r)` iff
`c` is the incidence vector of `rmColsOfSet L` for a nonempty `(m - r)`-flat `L`. -/
theorem reindex_reedMullerCode_minWeight_iff_flat {r m : ℕ} (hrm : r ≤ m)
    (c : Fin (2 ^ m) → ZMod 2) :
    (c ∈ reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m) ∧
        hammingNorm c = 2 ^ (m - r)) ↔
      ∃ L : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
        (L : Set (Fin m → ZMod 2)).Nonempty ∧
          Module.finrank (ZMod 2) L.direction = m - r ∧
          c = flatIndicator (ZMod 2)
            (rmColsOfSet (L : Set (Fin m → ZMod 2)) : Set (Fin (2 ^ m))) := by
  rw [mem_reindex_rmPointEquiv_iff, ← Equiv.hammingNorm_comp (rmPointEquiv m).symm c,
    reedMullerCode_minWeight_iff_flat hrm]
  refine exists_congr fun L ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [flatIndicator_rmColsOfSet]
  refine ⟨fun h ↦ funext fun p ↦ ?_, fun h ↦ funext fun v ↦ ?_⟩
  · have hv := congrFun h (rmPointEquiv m p)
    simpa [Function.comp_apply] using hv
  · have hp := congrFun h ((rmPointEquiv m).symm v)
    simpa [Function.comp_apply] using hp

/-- **Generation by $(m - r)$-flats**: for `r ≤ m`, `reedMullerCode (ZMod 2) (r : ℤ) m` equals
the `ZMod 2`-span of incidence vectors of nonempty `(m - r)`-flats in `Fin m → ZMod 2`. -/
theorem reedMullerCode_eq_span_minWeight_flats {r m : ℕ} (hrm : r ≤ m) :
    reedMullerCode (ZMod 2) (r : ℤ) m =
      Submodule.span (ZMod 2)
        {c : (Fin m → ZMod 2) → ZMod 2 |
          ∃ L : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
            (L : Set (Fin m → ZMod 2)).Nonempty ∧
              Module.finrank (ZMod 2) L.direction = m - r ∧
              c = flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2))} :=
  reedMullerCode_eq_span_flatIndicator hrm

/-- **Generation by $(m - r)$-flats (reindexed `Fin (2 ^ m)` form)**: for `r ≤ m`,
`reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m)` is spanned over `ZMod 2` by
`flatIndicator (ZMod 2) (rmColsOfSet (L : Set _) : Set (Fin (2 ^ m)))` for nonempty `(m - r)`-flats
`L`. -/
theorem reindex_reedMullerCode_eq_span_minWeight_flats {r m : ℕ} (hrm : r ≤ m) :
    reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m) =
      Submodule.span (ZMod 2)
        {c : Fin (2 ^ m) → ZMod 2 |
          ∃ L : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
            (L : Set (Fin m → ZMod 2)).Nonempty ∧
              Module.finrank (ZMod 2) L.direction = m - r ∧
              c = flatIndicator (ZMod 2)
                (rmColsOfSet (L : Set (Fin m → ZMod 2)) : Set (Fin (2 ^ m)))} := by
  let φ := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (rmPointEquiv m)
  have hfun (L : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) :
      φ (flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2))) =
        flatIndicator (ZMod 2) (rmColsOfSet (L : Set (Fin m → ZMod 2)) : Set (Fin (2 ^ m))) := by
    rw [flatIndicator_rmColsOfSet]
    rfl
  have himage :
      φ.toLinearMap ''
          {c : (Fin m → ZMod 2) → ZMod 2 |
            ∃ L : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
              (L : Set (Fin m → ZMod 2)).Nonempty ∧
                Module.finrank (ZMod 2) L.direction = m - r ∧
                c = flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2))} =
        {c : Fin (2 ^ m) → ZMod 2 |
          ∃ L : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
            (L : Set (Fin m → ZMod 2)).Nonempty ∧
              Module.finrank (ZMod 2) L.direction = m - r ∧
              c = flatIndicator (ZMod 2)
                (rmColsOfSet (L : Set (Fin m → ZMod 2)) : Set (Fin (2 ^ m)))} := by
    ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨L, hL, hdim, rfl⟩, rfl⟩
      exact ⟨L, hL, hdim, hfun L⟩
    · rintro ⟨L, hL, hdim, rfl⟩
      exact ⟨flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2)), ⟨L, hL, hdim, rfl⟩, hfun L⟩
  rw [reindex_def, reedMullerCode_eq_span_minWeight_flats hrm, Submodule.map_span, himage]

end ParametersAndFlats

/-! ### 2. Flat intersection incidence identities -/

section FlatIntersections

/-- **Flat intersection product**: the Hadamard product of the incidence vector of an affine
subspace `H` and the incidence vector of any subset `N` equals the incidence vector of `N ∩ H`. -/
theorem flatIndicator_affineSubspace_mul_eq_inter {m : ℕ}
    (H : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) (N : Set (Fin m → ZMod 2)) :
    flatIndicator (ZMod 2) (H : Set (Fin m → ZMod 2)) * flatIndicator (ZMod 2) N =
      flatIndicator (ZMod 2) (N ∩ (H : Set (Fin m → ZMod 2))) := by
  rw [flatIndicator_inter, Set.inter_comm]

/-- The Hadamard product of the incidence vectors of two affine subspaces `H₁` and `H₂` is the
incidence vector of their affine intersection `H₁ ⊓ H₂`. -/
theorem flatIndicator_affineSubspace_inter {m : ℕ}
    (H₁ H₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) :
    flatIndicator (ZMod 2) (H₁ : Set (Fin m → ZMod 2)) *
        flatIndicator (ZMod 2) (H₂ : Set (Fin m → ZMod 2)) =
      flatIndicator (ZMod 2)
        ((H₁ ⊓ H₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) : Set (Fin m → ZMod 2)) := by
  rw [flatIndicator_inter, AffineSubspace.coe_inf]

/-- Reindexed `Fin (2 ^ m)` form of `flatIndicator_affineSubspace_mul_eq_inter`. -/
theorem flatIndicator_rmColsOfSet_affineSubspace_mul_eq_inter {m : ℕ}
    (H : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) (N : Set (Fin m → ZMod 2)) :
    flatIndicator (ZMod 2) (rmColsOfSet (H : Set (Fin m → ZMod 2)) : Set (Fin (2 ^ m))) *
        flatIndicator (ZMod 2) (rmColsOfSet N : Set (Fin (2 ^ m))) =
      flatIndicator (ZMod 2)
        (rmColsOfSet (N ∩ (H : Set (Fin m → ZMod 2))) : Set (Fin (2 ^ m))) := by
  rw [flatIndicator_inter, ← Finset.coe_inter, ← rmColsOfSet_inter, Set.inter_comm]

/-- Reindexed `Fin (2 ^ m)` form of `flatIndicator_affineSubspace_inter`. -/
theorem flatIndicator_rmColsOfSet_affineSubspace_inter {m : ℕ}
    (H₁ H₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) :
    flatIndicator (ZMod 2) (rmColsOfSet (H₁ : Set (Fin m → ZMod 2)) : Set (Fin (2 ^ m))) *
        flatIndicator (ZMod 2) (rmColsOfSet (H₂ : Set (Fin m → ZMod 2)) : Set (Fin (2 ^ m))) =
      flatIndicator (ZMod 2)
        (rmColsOfSet ((H₁ ⊓ H₂ : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) :
          Set (Fin m → ZMod 2)) : Set (Fin (2 ^ m))) := by
  rw [flatIndicator_inter, ← Finset.coe_inter, ← rmColsOfSet_inter, AffineSubspace.coe_inf]

end FlatIntersections

/-! ### 3. Concrete RM(2, 4) generator matrix, flat witnesses, and Reed decoding sets -/

section ConcreteRMTwoFour

private def rmTwoFourRowSubsetList : Fin 11 → Finset (Fin 4)
  | 0 => ∅
  | 1 => {3}
  | 2 => {2}
  | 3 => {1}
  | 4 => {0}
  | 5 => {2, 3}
  | 6 => {1, 3}
  | 7 => {0, 3}
  | 8 => {1, 2}
  | 9 => {0, 2}
  | 10 => {0, 1}

private lemma rmTwoFourRowSubsetList_card_le (i : Fin 11) :
    #(rmTwoFourRowSubsetList i) ≤ 2 := by
  fin_cases i <;> decide

private lemma fin_strictMono_eq_id {n : ℕ} {g : Fin n → Fin n} (hg : StrictMono g) :
    g = id := by
  ext i
  have hlo : ∀ j : Fin n, j ≤ g j := fun j ↦ hg.id_le j
  let gRev : Fin n → Fin n := fun j ↦ Fin.rev (g (Fin.rev j))
  have hgRev : StrictMono gRev := fun a b hab ↦
    Fin.rev_lt_rev.mpr (hg (Fin.rev_lt_rev.mpr hab))
  have hhi : g i ≤ i := by
    have h := hgRev.id_le (Fin.rev i)
    dsimp [gRev] at h
    rw [Fin.rev_le_rev] at h
    simpa [Fin.rev_rev] using h
  exact le_antisymm hhi (hlo i)

private lemma rmRowSubset_two_four_eq (i : Fin 11) :
    (rmRowSubset 2 4 (Fin.cast rmDim_two_four.symm i)).1 = rmTwoFourRowSubsetList i := by
  let f : Fin 11 → Fin (rmDim 2 4) := fun k ↦
    (rmRowSubset 2 4).symm ⟨rmTwoFourRowSubsetList k, rmTwoFourRowSubsetList_card_le k⟩
  have hf_strict : StrictMono f := by
    intro a b hab
    rw [rmRowSubset_lt_iff]
    have hfa : (rmRowSubset 2 4 (f a)).1 = rmTwoFourRowSubsetList a := by
      simp [f]
    have hfb : (rmRowSubset 2 4 (f b)).1 = rmTwoFourRowSubsetList b := by
      simp [f]
    rw [hfa, hfb, Prod.Lex.toLex_lt_toLex', OrderDual.toDual_lt_toDual]
    simp only [finsetBitmask_def]
    have hall : ∀ x y : Fin 11, x < y →
        #(rmTwoFourRowSubsetList x) ≤ #(rmTwoFourRowSubsetList y) ∧
          (#(rmTwoFourRowSubsetList x) = #(rmTwoFourRowSubsetList y) →
            ∑ k ∈ rmTwoFourRowSubsetList y, 2 ^ k.1 <
              ∑ k ∈ rmTwoFourRowSubsetList x, 2 ^ k.1) := by
      decide
    exact hall a b hab
  let g : Fin 11 → Fin 11 := fun k ↦ Fin.cast rmDim_two_four (f k)
  have hg_strict : StrictMono g := fun a b hab ↦ by
    change (f a).1 < (f b).1
    exact hf_strict hab
  have hgid : g i = i := congrFun (fin_strictMono_eq_id hg_strict) i
  have hfi : Fin.cast rmDim_two_four.symm i = f i := by
    ext
    exact (congrArg Fin.val hgid).symm
  rw [hfi]
  simp [f]

private def rmTwoFourTable : Fin 11 → Fin 16 → ZMod 2
  | 0 => ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 1 => ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]
  | 2 => ![0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1]
  | 3 => ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1]
  | 4 => ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]
  | 5 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]
  | 6 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1]
  | 7 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1]
  | 8 => ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1]
  | 9 => ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1]
  | 10 => ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]

/-- Concrete $11 \times 16$ generator matrix of $\mathrm{RM}(2, 4)$ matching
`\eqref{eq:RM_generator}` in `RM-TIT.tex`. -/
theorem rmGenMatrix_two_four :
    (rmGenMatrix 2 4).submatrix (Fin.cast rmDim_two_four.symm) id =
      Matrix.of fun (i : Fin 11) (p : Fin (2 ^ 4)) ↦
        (![
          ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
          ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
          ![0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1],
          ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
          ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
          ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
          ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
          ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1],
          ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1],
          ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1],
          ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
        ] : Fin 11 → Fin 16 → ZMod 2) i p := by
  ext i p
  rw [Matrix.submatrix_apply, id_eq, Matrix.of_apply, rmGenMatrix_apply_prod,
    rmRowSubset_two_four_eq]
  simp only [rmPointEquiv_apply]
  have htab :
      (![
        ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
        ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
        ![0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1],
        ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
        ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1],
        ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1],
        ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1],
        ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
      ] : Fin 11 → Fin 16 → ZMod 2) i p = rmTwoFourTable i p := by
    fin_cases i <;> rfl
  rw [htab]
  have hall : ∀ p' : Fin 16,
      ∏ k ∈ rmTwoFourRowSubsetList i, (((p'.1 / 2 ^ k.1) % 2 : ℕ) : ZMod 2) =
        rmTwoFourTable i p' := by
    fin_cases i <;> decide
  exact hall p

private lemma rmGenMatrix_two_four_entry (i : Fin 11) (p : Fin (2 ^ 4)) :
    rmGenMatrix 2 4 (Fin.cast rmDim_two_four.symm i) p = rmTwoFourTable i p := by
  have h := congrFun (congrFun rmGenMatrix_two_four i) p
  rw [Matrix.submatrix_apply, id_eq, Matrix.of_apply] at h
  rw [h]
  fin_cases i <;> rfl

private lemma rmGenMatrix_two_four_entry_mk (k : ℕ) (hk : k < rmDim 2 4) (i : Fin 11)
    (hki : k = i.1) (p : Fin (2 ^ 4)) :
    rmGenMatrix 2 4 ⟨k, hk⟩ p = rmTwoFourTable i p := by
  have hidx : (⟨k, hk⟩ : Fin (rmDim 2 4)) = Fin.cast rmDim_two_four.symm i := Fin.ext hki
  rw [hidx, rmGenMatrix_two_four_entry]

private lemma rmColsOfSet_coordOneFlat_two :
    rmColsOfSet (coordOneFlat ({2} : Finset (Fin 4)) : Set (Fin 4 → ZMod 2)) =
      {4, 5, 6, 7, 12, 13, 14, 15} := by
  ext p
  rw [mem_rmColsOfSet_iff, SetLike.mem_coe, mem_coordOneFlat_iff]
  simp_rw [rmPointEquiv_apply]
  have hiff : ∀ p' : Fin 16,
      (∀ j ∈ ({2} : Finset (Fin 4)), (((p'.1 / 2 ^ j.1) % 2 : ℕ) : ZMod 2) = 1) ↔
        p' ∈ ({4, 5, 6, 7, 12, 13, 14, 15} : Finset (Fin 16)) := by
    decide
  exact hiff p

/-- Positive codeword witness on $\mathrm{RM}(2, 4)$: the incidence vector of
`{4, 5, 6, 7, 12, 13, 14, 15}` (`0000111100001111`) belongs to
`reindex (reedMullerCode (ZMod 2) 2 4) (rmPointEquiv 4)`. -/
theorem rmTwoFour_flat_example_codeword_mem :
    flatIndicator (ZMod 2)
        (({4, 5, 6, 7, 12, 13, 14, 15} : Finset (Fin (2 ^ 4))) : Set (Fin (2 ^ 4))) ∈
      reindex (reedMullerCode (ZMod 2) 2 4) (rmPointEquiv 4) := by
  have hmem :
      flatIndicator (ZMod 2) (coordOneFlat ({2} : Finset (Fin 4)) : Set (Fin 4 → ZMod 2)) ∈
        reedMullerCode (ZMod 2) 2 4 :=
    flatIndicator_mem_reedMullerCode_of_finrank_le
      (coordAffineSubspace_nonempty ({2} : Finset (Fin 4)) 1)
      (by rw [finrank_direction_coordOneFlat]; decide)
  rw [← rmColsOfSet_coordOneFlat_two, flatIndicator_rmColsOfSet, mem_reindex_rmPointEquiv_iff]
  have hcomp :
      (flatIndicator (ZMod 2) (coordOneFlat ({2} : Finset (Fin 4)) : Set (Fin 4 → ZMod 2)) ∘
          rmPointEquiv 4) ∘ (rmPointEquiv 4).symm =
        flatIndicator (ZMod 2) (coordOneFlat ({2} : Finset (Fin 4)) : Set (Fin 4 → ZMod 2)) := by
    ext x
    simp
  rw [hcomp]
  exact hmem

/-- Concrete 3-flat intersection witness in $\mathrm{RM}(2, 4)$: intersecting the 3-flats
`{x | x 3 = 0}` and `{x | x 2 = 0}` yields the 2-flat `coordZeroFlat ({2, 3} : Finset (Fin 4))`,
whose `rmColsOfSet` is `{0, 1, 2, 3}` and whose indicator equals the Hadamard product of
`1 - (rmGenMatrix 2 4).row ⟨1, _⟩` and `1 - (rmGenMatrix 2 4).row ⟨2, _⟩`. -/
theorem rmTwoFour_flat_intersection_example :
    (coordZeroFlat ({3} : Finset (Fin 4)) : Set (Fin 4 → ZMod 2)) = {x | x 3 = 0} ∧
      (coordZeroFlat ({2} : Finset (Fin 4)) : Set (Fin 4 → ZMod 2)) = {x | x 2 = 0} ∧
      Module.finrank (ZMod 2) (coordZeroFlat ({3} : Finset (Fin 4))).direction = 3 ∧
      Module.finrank (ZMod 2) (coordZeroFlat ({2} : Finset (Fin 4))).direction = 3 ∧
      coordZeroFlat ({3} : Finset (Fin 4)) ⊓ coordZeroFlat ({2} : Finset (Fin 4)) =
        coordZeroFlat ({2, 3} : Finset (Fin 4)) ∧
      Module.finrank (ZMod 2) (coordZeroFlat ({2, 3} : Finset (Fin 4))).direction = 2 ∧
      flatIndicator (ZMod 2) (coordZeroFlat ({3} : Finset (Fin 4)) : Set (Fin 4 → ZMod 2)) *
          flatIndicator (ZMod 2) (coordZeroFlat ({2} : Finset (Fin 4)) : Set (Fin 4 → ZMod 2)) =
        flatIndicator (ZMod 2)
          (coordZeroFlat ({2, 3} : Finset (Fin 4)) : Set (Fin 4 → ZMod 2)) ∧
      rmColsOfSet (coordZeroFlat ({2, 3} : Finset (Fin 4)) : Set (Fin 4 → ZMod 2)) =
        {0, 1, 2, 3} ∧
      flatIndicator (ZMod 2)
            (rmColsOfSet (coordZeroFlat ({3} : Finset (Fin 4)) : Set (Fin 4 → ZMod 2)) :
              Set (Fin (2 ^ 4))) *
          flatIndicator (ZMod 2)
            (rmColsOfSet (coordZeroFlat ({2} : Finset (Fin 4)) : Set (Fin 4 → ZMod 2)) :
              Set (Fin (2 ^ 4))) =
        flatIndicator (ZMod 2)
          (({0, 1, 2, 3} : Finset (Fin (2 ^ 4))) : Set (Fin (2 ^ 4))) ∧
      (1 - (rmGenMatrix 2 4).row ⟨1, by rw [rmDim_two_four]; omega⟩) *
          (1 - (rmGenMatrix 2 4).row ⟨2, by rw [rmDim_two_four]; omega⟩) =
        flatIndicator (ZMod 2)
          (({0, 1, 2, 3} : Finset (Fin (2 ^ 4))) : Set (Fin (2 ^ 4))) := by
  have hH : (coordZeroFlat ({3} : Finset (Fin 4)) : Set (Fin 4 → ZMod 2)) = {x | x 3 = 0} := by
    ext x; simp
  have hN : (coordZeroFlat ({2} : Finset (Fin 4)) : Set (Fin 4 → ZMod 2)) = {x | x 2 = 0} := by
    ext x; simp
  have hinf : coordZeroFlat ({3} : Finset (Fin 4)) ⊓ coordZeroFlat ({2} : Finset (Fin 4)) =
      coordZeroFlat ({2, 3} : Finset (Fin 4)) := by
    ext x
    simp only [AffineSubspace.mem_inf_iff, mem_coordZeroFlat_iff, Finset.mem_singleton,
      Finset.mem_insert, forall_eq_or_imp, forall_eq]
    tauto
  have hcols : rmColsOfSet (coordZeroFlat ({2, 3} : Finset (Fin 4)) : Set (Fin 4 → ZMod 2)) =
      {0, 1, 2, 3} := by
    ext p
    rw [mem_rmColsOfSet_iff, SetLike.mem_coe, mem_coordZeroFlat_iff]
    simp_rw [rmPointEquiv_apply]
    have hiff : ∀ p' : Fin 16,
        (∀ j ∈ ({2, 3} : Finset (Fin 4)), (((p'.1 / 2 ^ j.1) % 2 : ℕ) : ZMod 2) = 0) ↔
          p' ∈ ({0, 1, 2, 3} : Finset (Fin 16)) := by
      decide
    exact hiff p
  have hrow_prod :
      (1 - (rmGenMatrix 2 4).row ⟨1, by rw [rmDim_two_four]; omega⟩) *
          (1 - (rmGenMatrix 2 4).row ⟨2, by rw [rmDim_two_four]; omega⟩) =
        flatIndicator (ZMod 2) (({0, 1, 2, 3} : Finset (Fin (2 ^ 4))) : Set (Fin (2 ^ 4))) := by
    ext p
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Matrix.row_apply]
    rw [rmGenMatrix_two_four_entry_mk 1 _ 1 rfl p, rmGenMatrix_two_four_entry_mk 2 _ 2 rfl p]
    classical
    rw [flatIndicator_apply]
    have hdec : ∀ p' : Fin 16,
        (1 - rmTwoFourTable 1 p') * (1 - rmTwoFourTable 2 p') =
          if p' ∈ ({0, 1, 2, 3} : Finset (Fin 16)) then 1 else 0 := by
      decide
    simpa using hdec p
  refine ⟨hH, hN, by rw [finrank_direction_coordZeroFlat]; decide,
    by rw [finrank_direction_coordZeroFlat]; decide, hinf,
    by rw [finrank_direction_coordZeroFlat]; decide, ?_, hcols, ?_, hrow_prod⟩
  · rw [flatIndicator_affineSubspace_inter, hinf]
  · rw [flatIndicator_rmColsOfSet_affineSubspace_inter, hinf, hcols]

/-- The point $P_{16}$ (0-indexed `15`) maps to `fun _ ↦ 1`, belongs to
`coordOneFlat (Finset.univ : Finset (Fin 4))`, and is the unique `1`-entry of the Hadamard
product of the four degree-1 generator rows of $\mathrm{RM}(2, 4)$. -/
theorem rmPointEquiv_four_fifteen_mem_coordOneFlat :
    rmPointEquiv 4 15 = (fun _ ↦ 1) ∧
      rmPointEquiv 4 15 ∈ coordOneFlat (Finset.univ : Finset (Fin 4)) ∧
      (15 : Fin (2 ^ 4)) ∈
        rmColsOfSet (coordOneFlat (Finset.univ : Finset (Fin 4)) : Set (Fin 4 → ZMod 2)) ∧
      ((rmGenMatrix 2 4).row ⟨1, by rw [rmDim_two_four]; omega⟩ *
          (rmGenMatrix 2 4).row ⟨2, by rw [rmDim_two_four]; omega⟩ *
          (rmGenMatrix 2 4).row ⟨3, by rw [rmDim_two_four]; omega⟩ *
          (rmGenMatrix 2 4).row ⟨4, by rw [rmDim_two_four]; omega⟩) =
        flatIndicator (ZMod 2) ({15} : Set (Fin (2 ^ 4))) := by
  have hall : rmPointEquiv 4 15 = fun _ ↦ 1 := rmPointEquiv_allOnes 4
  have hmem : rmPointEquiv 4 15 ∈ coordOneFlat (Finset.univ : Finset (Fin 4)) := by
    rw [mem_coordOneFlat_iff, hall]
    intro _ _
    rfl
  have hcols : (15 : Fin (2 ^ 4)) ∈
      rmColsOfSet (coordOneFlat (Finset.univ : Finset (Fin 4)) : Set (Fin 4 → ZMod 2)) :=
    mem_rmColsOfSet_iff.mpr hmem
  have hprod :
      ((rmGenMatrix 2 4).row ⟨1, by rw [rmDim_two_four]; omega⟩ *
          (rmGenMatrix 2 4).row ⟨2, by rw [rmDim_two_four]; omega⟩ *
          (rmGenMatrix 2 4).row ⟨3, by rw [rmDim_two_four]; omega⟩ *
          (rmGenMatrix 2 4).row ⟨4, by rw [rmDim_two_four]; omega⟩) =
        flatIndicator (ZMod 2) ({15} : Set (Fin (2 ^ 4))) := by
    ext p
    simp only [Pi.mul_apply, Matrix.row_apply]
    rw [rmGenMatrix_two_four_entry_mk 1 _ 1 rfl p, rmGenMatrix_two_four_entry_mk 2 _ 2 rfl p,
      rmGenMatrix_two_four_entry_mk 3 _ 3 rfl p, rmGenMatrix_two_four_entry_mk 4 _ 4 rfl p]
    classical
    rw [flatIndicator_apply]
    have hdec : ∀ p' : Fin 16,
        rmTwoFourTable 1 p' * rmTwoFourTable 2 p' * rmTwoFourTable 3 p' * rmTwoFourTable 4 p' =
          if p' ∈ ({15} : Set (Fin 16)) then 1 else 0 := by
      decide
    simpa using hdec p
  exact ⟨hall, hmem, hcols, hprod⟩

private def rmTwoFourBlock (t : Fin 4) : Finset (Fin (2 ^ 4)) :=
  {⟨4 * t.1, by omega⟩, ⟨4 * t.1 + 1, by omega⟩, ⟨4 * t.1 + 2, by omega⟩, ⟨4 * t.1 + 3, by omega⟩}

private lemma rmTwoFourBlock_eq (t : Fin 4) :
    rmTwoFourBlock t =
      (![{0, 1, 2, 3}, {4, 5, 6, 7}, {8, 9, 10, 11}, {12, 13, 14, 15}] :
        Fin 4 → Finset (Fin (2 ^ 4))) t := by
  fin_cases t <;> decide

private lemma rmTwoFourBlock_card (t : Fin 4) : (rmTwoFourBlock t).card = 4 := by
  fin_cases t <;> decide

private lemma rmTwoFourBlock_sum_col (t : Fin 4) :
    ∑ p ∈ rmTwoFourBlock t, (rmGenMatrix 2 4).col p =
      Pi.single (⟨10, by rw [rmDim_two_four]; omega⟩ : Fin (rmDim 2 4)) (1 : ZMod 2) := by
  ext i
  rw [Finset.sum_apply, Pi.single_apply]
  let i' : Fin 11 := Fin.cast rmDim_two_four i
  have hi : i = Fin.cast rmDim_two_four.symm i' := by
    ext; rfl
  rw [hi]
  have hcongr :
      ∑ p ∈ rmTwoFourBlock t, (rmGenMatrix 2 4).col p (Fin.cast rmDim_two_four.symm i') =
        ∑ p ∈ rmTwoFourBlock t, rmTwoFourTable i' p :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [Matrix.col_apply, rmGenMatrix_two_four_entry]
  rw [hcongr]
  have hdec : ∀ (t' : Fin 4) (j' : Fin 11),
      ∑ p ∈ rmTwoFourBlock t', rmTwoFourTable j' p = if j' = 10 then 1 else 0 := by
    intro t' j'
    fin_cases t' <;> fin_cases j' <;> decide
  rw [hdec t i']
  have heq_if :
      ((Fin.cast rmDim_two_four.symm i' =
          (⟨10, by rw [rmDim_two_four]; omega⟩ : Fin (rmDim 2 4))) ↔ i' = 10) := by
    simp [Fin.ext_iff]
  by_cases h10 : i' = 10
  · rw [ite_eq_left h10, ite_eq_left (heq_if.mpr h10)]
  · rw [ite_eq_right h10, ite_eq_right (mt heq_if.mp h10)]

private lemma rmTwoFourBlock_isMinimalRecoverySet (t : Fin 4) :
    IsMinimalRecoverySet (rmGenMatrix 2 4)
      ⟨10, by rw [rmDim_two_four]; omega⟩ (rmTwoFourBlock t) := by
  let j₁₀ : Fin (rmDim 2 4) := ⟨10, by rw [rmDim_two_four]; omega⟩
  let j₄ : Fin (rmDim 2 4) := ⟨4, by rw [rmDim_two_four]; omega⟩
  let j₃ : Fin (rmDim 2 4) := ⟨3, by rw [rmDim_two_four]; omega⟩
  let j₀ : Fin (rmDim 2 4) := ⟨0, by rw [rmDim_two_four]; omega⟩
  refine ⟨isRecoverySet_of_sum_col_eq (rmTwoFourBlock_sum_col t), fun R' hss hR' ↦ ?_⟩
  obtain ⟨R'', hsub, hsum⟩ := isRecoverySet_iff_exists_subset_sum_col_eq_zmod_two.mp hR'
  have hss'' : R'' ⊂ rmTwoFourBlock t := hsub.trans_ssubset hss
  let q₁ : Fin (2 ^ 4) := ⟨4 * t.1 + 1, by omega⟩
  let q₂ : Fin (2 ^ 4) := ⟨4 * t.1 + 2, by omega⟩
  let q₃ : Fin (2 ^ 4) := ⟨4 * t.1 + 3, by omega⟩
  have hrow10_all : ∀ (t' : Fin 4) (p' : Fin (2 ^ 4)), p' ∈ rmTwoFourBlock t' →
      rmTwoFourTable 10 p' = if p' = ⟨4 * t'.1 + 3, by omega⟩ then 1 else 0 := by
    decide
  have hrow4_all : ∀ (t' : Fin 4) (p' : Fin (2 ^ 4)), p' ∈ rmTwoFourBlock t' →
      rmTwoFourTable 4 p' =
        if p' = ⟨4 * t'.1 + 1, by omega⟩ ∨ p' = ⟨4 * t'.1 + 3, by omega⟩ then 1 else 0 := by
    decide
  have hrow3_all : ∀ (t' : Fin 4) (p' : Fin (2 ^ 4)), p' ∈ rmTwoFourBlock t' →
      rmTwoFourTable 3 p' =
        if p' = ⟨4 * t'.1 + 2, by omega⟩ ∨ p' = ⟨4 * t'.1 + 3, by omega⟩ then 1 else 0 := by
    decide
  have hrow0_all : ∀ p' : Fin (2 ^ 4), rmTwoFourTable 0 p' = 1 := by
    decide
  have hrow10 : ∀ p ∈ rmTwoFourBlock t, rmGenMatrix 2 4 j₁₀ p = if p = q₃ then 1 else 0 :=
    fun p hp ↦ by
      rw [rmGenMatrix_two_four_entry_mk 10 _ 10 rfl p]
      exact hrow10_all t p hp
  have hrow4 : ∀ p ∈ rmTwoFourBlock t,
      rmGenMatrix 2 4 j₄ p = if p = q₁ ∨ p = q₃ then 1 else 0 := fun p hp ↦ by
    rw [rmGenMatrix_two_four_entry_mk 4 _ 4 rfl p]
    exact hrow4_all t p hp
  have hrow3 : ∀ p ∈ rmTwoFourBlock t,
      rmGenMatrix 2 4 j₃ p = if p = q₂ ∨ p = q₃ then 1 else 0 := fun p hp ↦ by
    rw [rmGenMatrix_two_four_entry_mk 3 _ 3 rfl p]
    exact hrow3_all t p hp
  have hrow0 : ∀ p : Fin (2 ^ 4), rmGenMatrix 2 4 j₀ p = 1 := fun p ↦ by
    rw [rmGenMatrix_two_four_entry_mk 0 _ 0 rfl p]
    exact hrow0_all p
  have hq₃ : q₃ ∈ R'' := by
    by_contra hnot
    have hsum10 := congrFun hsum j₁₀
    rw [Finset.sum_apply, Pi.single_eq_same] at hsum10
    have hzero : ∑ p ∈ R'', (rmGenMatrix 2 4).col p j₁₀ = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        rw [Matrix.col_apply, hrow10 p (hss''.subset hp),
          ite_eq_right (fun hpq : p = q₃ ↦ hnot (hpq ▸ hp))]
    rw [hzero] at hsum10
    exact zero_ne_one hsum10
  have hne13 : q₁ ≠ q₃ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [q₁, q₃] at this; omega
  have hne23 : q₂ ≠ q₃ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [q₂, q₃] at this; omega
  have hq₁ : q₁ ∈ R'' := by
    by_contra hnot
    have hsum4 := congrFun hsum j₄
    rw [Finset.sum_apply, Pi.single_eq_of_ne (by simp [Fin.ext_iff, j₄])] at hsum4
    have hfilt : ∑ p ∈ R'', (rmGenMatrix 2 4).col p j₄ = 1 := by
      rw [Finset.sum_eq_single q₃]
      · rw [Matrix.col_apply, hrow4 q₃ (hss''.subset hq₃)]; simp
      · intro p hp hne
        rw [Matrix.col_apply, hrow4 p (hss''.subset hp)]
        split_ifs with h
        · rcases h with rfl | rfl
          · exact False.elim (hnot hp)
          · exact False.elim (hne rfl)
        · rfl
      · intro h; exact False.elim (h hq₃)
    rw [hfilt] at hsum4
    exact one_ne_zero hsum4
  have hq₂ : q₂ ∈ R'' := by
    by_contra hnot
    have hsum3 := congrFun hsum j₃
    rw [Finset.sum_apply, Pi.single_eq_of_ne (by simp [Fin.ext_iff, j₃])] at hsum3
    have hfilt : ∑ p ∈ R'', (rmGenMatrix 2 4).col p j₃ = 1 := by
      rw [Finset.sum_eq_single q₃]
      · rw [Matrix.col_apply, hrow3 q₃ (hss''.subset hq₃)]; simp
      · intro p hp hne
        rw [Matrix.col_apply, hrow3 p (hss''.subset hp)]
        split_ifs with h
        · rcases h with rfl | rfl
          · exact False.elim (hnot hp)
          · exact False.elim (hne rfl)
        · rfl
      · intro h; exact False.elim (h hq₃)
    rw [hfilt] at hsum3
    exact one_ne_zero hsum3
  have hsum0 := congrFun hsum j₀
  rw [Finset.sum_apply, Pi.single_eq_of_ne (by simp [Fin.ext_iff, j₀])] at hsum0
  have hcard_even : Even R''.card := by
    rw [← ZMod.natCast_eq_zero_iff_even]
    have hsum0' : ∑ p ∈ R'', (rmGenMatrix 2 4).col p j₀ = (R''.card : ZMod 2) := by
      rw [Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.col_apply, hrow0 p],
        Finset.sum_const, nsmul_eq_mul, mul_one]
    exact hsum0'.symm.trans hsum0
  have hsub3 : ({q₁, q₂, q₃} : Finset (Fin (2 ^ 4))) ⊆ R'' := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hne12 : q₁ ≠ q₂ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [q₁, q₂] at this; omega
  have hcard3 : ({q₁, q₂, q₃} : Finset (Fin (2 ^ 4))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
  have hlt4 : R''.card < 4 := by
    simpa [rmTwoFourBlock_card t] using Finset.card_lt_card hss''
  have hge3 : 3 ≤ R''.card := hcard3 ▸ Finset.card_le_card hsub3
  have hcard3' : R''.card = 3 := by omega
  rw [hcard3'] at hcard_even
  exact absurd hcard_even (by decide)

/-- **Four disjoint minimal recovery sets for $a_{12}$ (`j₁₀`) in $\mathrm{RM}(2, 4)$**:
`{0, 1, 2, 3}`, `{4, 5, 6, 7}`, `{8, 9, 10, 11}`, and `{12, 13, 14, 15}` are pairwise disjoint
minimal recovery sets of cardinality `4`, each with column sum `Pi.single j₁₀ 1`. -/
theorem rmTwoFour_recoverySets_a12 :
    let j₁₀ : Fin (rmDim 2 4) := ⟨10, by rw [rmDim_two_four]; omega⟩
    let R : Fin 4 → Finset (Fin (2 ^ 4)) :=
      ![{0, 1, 2, 3}, {4, 5, 6, 7}, {8, 9, 10, 11}, {12, 13, 14, 15}]
    (∀ t : Fin 4,
      IsMinimalRecoverySet (rmGenMatrix 2 4) j₁₀ (R t) ∧
        (R t).card = 4 ∧
        ∑ p ∈ R t, (rmGenMatrix 2 4).col p = Pi.single j₁₀ (1 : ZMod 2)) ∧
      Pairwise (fun s t ↦ Disjoint (R s) (R t)) := by
  refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
  · rw [← rmTwoFourBlock_eq t]
    exact ⟨rmTwoFourBlock_isMinimalRecoverySet t, rmTwoFourBlock_card t,
      rmTwoFourBlock_sum_col t⟩
  · fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | decide

/-- Non-minimality witness on $\mathrm{RM}(2, 4)$: the 12-column set `{p | p.1 < 12}` has column
sum `Pi.single j₁₀ 1` (hence is a recovery set for $a_{12}$), yet is not minimal because it
strictly contains `{0, 1, 2, 3}`. -/
theorem rmTwoFour_firstTwelve_isRecoverySet_not_minimal :
    let j₁₀ : Fin (rmDim 2 4) := ⟨10, by rw [rmDim_two_four]; omega⟩
    let R₁₂ : Finset (Fin (2 ^ 4)) := Finset.univ.filter fun p : Fin (2 ^ 4) ↦ p.1 < 12
    ∑ p ∈ R₁₂, (rmGenMatrix 2 4).col p = Pi.single j₁₀ (1 : ZMod 2) ∧
      IsRecoverySet (rmGenMatrix 2 4) j₁₀ R₁₂ ∧
      ¬ IsMinimalRecoverySet (rmGenMatrix 2 4) j₁₀ R₁₂ := by
  let j₁₀ : Fin (rmDim 2 4) := ⟨10, by rw [rmDim_two_four]; omega⟩
  let R₁₂ : Finset (Fin (2 ^ 4)) := Finset.univ.filter fun p : Fin (2 ^ 4) ↦ p.1 < 12
  have hpart : R₁₂ = rmTwoFourBlock 0 ∪ (rmTwoFourBlock 1 ∪ rmTwoFourBlock 2) := by
    ext p
    simp only [R₁₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [rmTwoFourBlock_eq 0, rmTwoFourBlock_eq 1, rmTwoFourBlock_eq 2]
    have hdec : ∀ p' : Fin 16, p'.1 < 12 ↔
        p' ∈ ({0, 1, 2, 3} : Finset (Fin 16)) ∨
          p' ∈ ({4, 5, 6, 7} : Finset (Fin 16)) ∨
          p' ∈ ({8, 9, 10, 11} : Finset (Fin 16)) := by
      decide
    exact hdec p
  have hdisj012 : Disjoint (rmTwoFourBlock 0) (rmTwoFourBlock 1 ∪ rmTwoFourBlock 2) := by
    rw [rmTwoFourBlock_eq 0, rmTwoFourBlock_eq 1, rmTwoFourBlock_eq 2]; decide
  have hdisj12 : Disjoint (rmTwoFourBlock 1) (rmTwoFourBlock 2) := by
    rw [rmTwoFourBlock_eq 1, rmTwoFourBlock_eq 2]; decide
  have hsum12 : ∑ p ∈ R₁₂, (rmGenMatrix 2 4).col p = Pi.single j₁₀ (1 : ZMod 2) := by
    rw [hpart, Finset.sum_union hdisj012, Finset.sum_union hdisj12,
      rmTwoFourBlock_sum_col 0, rmTwoFourBlock_sum_col 1, rmTwoFourBlock_sum_col 2]
    ext i
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs
    · exact (by decide : (1 + (1 + 1) : ZMod 2) = 1)
    · exact (by decide : (0 + (0 + 0) : ZMod 2) = 0)
  have hrec : IsRecoverySet (rmGenMatrix 2 4) j₁₀ R₁₂ :=
    isRecoverySet_of_sum_col_eq hsum12
  have hss : rmTwoFourBlock 0 ⊂ R₁₂ := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨4, ?_, ?_⟩
      · simp [R₁₂]
      · rw [rmTwoFourBlock_eq 0]; decide
    · intro p hp
      rw [rmTwoFourBlock_eq 0] at hp
      simp only [R₁₂, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdec : ∀ p' : Fin 16, p' ∈ ({0, 1, 2, 3} : Finset (Fin 16)) → p'.1 < 12 := by
        decide
      exact hdec p hp
  have hnot : ¬ IsMinimalRecoverySet (rmGenMatrix 2 4) j₁₀ R₁₂ := fun hmin ↦
    hmin.not_isRecoverySet_ssubset hss (rmTwoFourBlock_isMinimalRecoverySet 0).isRecoverySet
  exact ⟨hsum12, hrec, hnot⟩

end ConcreteRMTwoFour

end Papers.arxiv_2501_13105
