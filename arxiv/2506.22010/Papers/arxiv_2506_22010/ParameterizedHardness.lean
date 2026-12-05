module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Petr A.
   Golovach, Laure Morelle, "Fault-Tolerant Matroid Bases", arXiv:2506.22010,
   https://arxiv.org/abs/2506.22010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22010.BinaryRankReduction
public import Papers.arxiv_2506_22010.FPTAlgorithm

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Parameterized & Classical Hardness of Deciding Fault-Tolerant Basis Existence

This module formalizes Proposition 1 (`prop:hardtodecide`) and the accompanying `coNP`-hardness
and `XP` oracle-algorithm remarks in Section 3 (`main.tex` L457–474) of Matthias Bentert, Fedor V.
Fomin, Petr A. Golovach, and Laure Morelle, *Fault-Tolerant Matroid Bases* (`arXiv:2506.22010`).

Combining `BinaryRankReduction` (Step 1) with deterministic linear matroid truncation over
`𝔽_{2^{2·3^t}}` (`LinearTruncation.truncateBinaryCols`) and exact binary rank computation
(`BinaryRREF.binaryColsRank`), we construct a deterministic polynomial-time FPT reduction from
`BinaryRankReduction` to `LinearMatroidHasFTBᶜ`: given a binary matrix `A` of exact rank `r` and
thresholds `(h, k)`, truncating `M[A]` to rank `s = r - h + 1` produces a represented linear
matroid over `𝔽_{2^{2·3^t}}` that fails to have a `k`-fault-tolerant basis if and only if some
`k`-subset drops the rank of `M[A]` by at least `h`.

Finally, we formalize the `XP` independence-oracle decision algorithm `hasFTBXPAlg` (`main.tex`
L474), deciding `HasFaultTolerantBasis M k` using at most `n + (k + 1) * (n + 1)^k * n` oracle
queries.

## Main definitions

- `BinExtMatroidInstance`, `encBinExtMatroidInstance`, `binExtVecOfMod`, `LinearMatroidHasFTB`:
  existence of a `k`-fault-tolerant basis in a linear matroid represented over an explicit binary
  extension field `𝔽₂[X] / (f)`.
- `binaryRankRedToBinExtFTB`: deterministic polynomial-time FPT reduction from
  `BinaryRankReduction` to `LinearMatroidHasFTBᶜ`.
- `hasFTBXPAlg`: `XP` independence-oracle decision algorithm for `HasFaultTolerantBasis M k`.

## Main results

- `linearMatroidHasFTB_compl_wHard` (`prop:hardtodecide`): `W[1]`-hardness of
  `LinearMatroidHasFTBᶜ` parameterized by `k` (i.e., `coW[1]`-hardness of `LinearMatroidHasFTB`).
- `linearMatroidHasFTB_mem_FPT_imp_W1_eq_FPT` (`prop:hardtodecide`): deciding
  `LinearMatroidHasFTB` in `FPT` time parameterized by `k` collapses `W[1] = FPT`.
- `linearMatroidHasFTB_coNPHard` (`main.tex` L473): `coNP`-hardness of `LinearMatroidHasFTB`.
- `hasFTBXPAlg_spec`, `countQueries_hasFTBXPAlg_le` (`main.tex` L474): correctness and
  `O(n^{k+2})` oracle query bound for `hasFTBXPAlg`.
-/

public section

open Set Finset Polynomial Cslib Cslib.Query Cslib.Complexity Cslib.BinaryField Cslib.BitString
open Cslib.Algorithms.Lean.Matroid Turing.MultiTapeTM
open scoped Matroid

namespace Papers.arxiv_2506_22010

section ParameterizedHardness

/-! ### Decision Problem: `LinearMatroidHasFTB` -/

/-- Instance `((modBits, s), (cols, k))` of `Fault-Tolerant Basis` existence on linear matroids
represented over an explicit binary extension field `𝔽₂[X] / (polyOfBits modBits)`:
`modBits` is the coefficient list of the modulus polynomial, `s` is the number of rows (unary),
`cols` lists column vectors whose entries are bit-coordinate lists in the power basis, and `k` is
the fault-tolerance parameter. -/
abbrev BinExtMatroidInstance := (List Bool × ℕ) × (List (List (List Bool)) × ℕ)

/-- Encoding of `BinExtMatroidInstance`. -/
abbrev encBinExtMatroidInstance : BinExtMatroidInstance ↪ List Bool :=
  encPair (encPair encBits encUnary) (encPair (encList (encList encBits)) encNat)

/-- Vector column interpretation of `cols` in `Fin s → AdjoinRoot (polyOfBits modBits)` with
respect to the canonical power basis of `AdjoinRoot (polyOfBits modBits)`. -/
@[expose] noncomputable def binExtVecOfMod (modBits : List Bool) (s : ℕ)
    (cols : List (List (List Bool))) [h : Fact (Irreducible (Cslib.polyOfBits modBits))] :
    Fin cols.length → (Fin s → AdjoinRoot (Cslib.polyOfBits modBits)) :=
  fun e i ↦ fieldOfBits (AdjoinRoot.powerBasis h.out.ne_zero).basis ((cols[e.1]'e.2).getD i.1 [])

/-- Decision problem `LinearMatroidHasFTB`: decide whether an instance `((modBits, s), (cols, k))`
defines a valid irreducible binary extension field `K = 𝔽₂[X] / (polyOfBits modBits)` whose
represented linear matroid admits a `k`-fault-tolerant basis. -/
@[expose] def LinearMatroidHasFTB : Set BinExtMatroidInstance :=
  {I | ∃ h : Fact (Irreducible (Cslib.polyOfBits I.1.1)),
    HasFaultTolerantBasis
      (Matroid.vectorMatroid (AdjoinRoot (Cslib.polyOfBits I.1.1))
        (@binExtVecOfMod I.1.1 I.1.2 I.2.1 h) Set.univ) I.2.2}

theorem mem_linearMatroidHasFTB_iff (I : BinExtMatroidInstance) :
    I ∈ LinearMatroidHasFTB ↔
      ∃ h : Fact (Irreducible (Cslib.polyOfBits I.1.1)),
        HasFaultTolerantBasis
          (Matroid.vectorMatroid (AdjoinRoot (Cslib.polyOfBits I.1.1))
            (@binExtVecOfMod I.1.1 I.1.2 I.2.1 h) Set.univ) I.2.2 :=
  Iff.rfl

/-! ### Reduction `BinaryRankReduction → LinearMatroidHasFTBᶜ` (`prop:hardtodecide`) -/

/-- Fixed YES-instance of `LinearMatroidHasFTB`: rank-`1` matroid over `𝔽₄` (`X^2 + X + 1`) with
one nonzero vector `[1]` and `k = 0`. -/
@[expose] def yesBinExtFTB : BinExtMatroidInstance :=
  ((cyclotomicModBits 1, 1), ([[[true]]], 0))

/-- Fixed NO-instance of `LinearMatroidHasFTB`: rank-`1` matroid over `𝔽₄` (`X^2 + X + 1`) with
one nonzero vector `[1]` and `k = 1` (deleting the sole vector drops rank from `1` to `0`). -/
@[expose] def noBinExtFTB : BinExtMatroidInstance :=
  ((cyclotomicModBits 1, 1), ([[[true]]], 1))

/-- Deterministic polynomial-time FPT reduction from `BinaryRankReduction` to
`LinearMatroidHasFTBᶜ` (`prop:hardtodecide`). -/
@[expose] def binaryRankRedToBinExtFTB (I : BinaryRankRedInstance) : BinExtMatroidInstance :=
  let d := I.1.1
  let cols := I.1.2
  let h := I.2.1
  let k := I.2.2
  let r := binaryColsRank d cols
  if h == 0 then noBinExtFTB
  else if decide (r < h) then yesBinExtFTB
  else
    let s := r - min r h + 1
    ((cyclotomicModBits (truncHalf d), s), (truncateBinaryCols d s cols, k))

/-- Helper: `binExtVecOfMod` with modulus `cyclotomicModBits (3 ^ t)` yields the exact same
vector matroid as `binExtColVec t` over `BinaryExtField t`. -/
private theorem binExtMatroid_eq_cyclotomic {f : Polynomial (ZMod 2)}
    [hf : Fact (Irreducible f)] {t s : ℕ} (hfeq : f = cyclotomicTrinomial t)
    (extCols : List (List (List Bool))) :
    Matroid.vectorMatroid (AdjoinRoot f)
      (fun e : Fin extCols.length ↦ fun i : Fin s ↦
        fieldOfBits (AdjoinRoot.powerBasis hf.out.ne_zero).basis ((extCols[e.1]'e.2).getD i.1 []))
      Set.univ =
    Matroid.vectorMatroid (BinaryExtField t) (binExtColVec t s extCols) Set.univ := by
  subst hfeq
  have hsub : hf = instFactIrreducibleCyclotomicTrinomial t := Subsingleton.elim _ _
  subst hsub
  congr 1
  funext e i
  rw [binExtColVec_apply]
  dsimp only [fieldOfBits, Cslib.BinaryField.ofBits]
  refine Fintype.sum_equiv
    (finCongr (by rw [AdjoinRoot.powerBasis_dim, natDegree_cyclotomicTrinomial])) _ _ fun j ↦ ?_
  simp [binaryExtBasis_apply]

private theorem yesBinExtFTB_mem : yesBinExtFTB ∈ LinearMatroidHasFTB := by
  rw [mem_linearMatroidHasFTB_iff]
  have hpoly : Cslib.polyOfBits (cyclotomicModBits 1) = cyclotomicTrinomial 0 :=
    polyOfBits_cyclotomicModBits 0
  have hf : Fact (Irreducible (Cslib.polyOfBits (cyclotomicModBits 1))) :=
    ⟨hpoly ▸ irreducible_cyclotomicTrinomial 0⟩
  refine ⟨hf, ?_⟩
  change HasFaultTolerantBasis
    (Matroid.vectorMatroid (AdjoinRoot (Cslib.polyOfBits (cyclotomicModBits 1)))
      (@binExtVecOfMod (cyclotomicModBits 1) 1 [[[true]]] hf) Set.univ) 0
  rw [hasFaultTolerantBasis_iff_ground, isFaultTolerantSpanning_iff]
  refine ⟨Subset.rfl, fun F _ hF ↦ ?_⟩
  have hF0 : F = ∅ := Set.encard_eq_zero.mp (le_antisymm hF bot_le)
  subst hF0
  simp

private theorem noBinExtFTB_not_mem_aux (modBits : List Bool)
    (hpoly : Cslib.polyOfBits modBits = cyclotomicTrinomial 0)
    [hf : Fact (Irreducible (Cslib.polyOfBits modBits))] :
    ¬ HasFaultTolerantBasis
      (Matroid.vectorMatroid (AdjoinRoot (Cslib.polyOfBits modBits))
        (@binExtVecOfMod modBits 1 [[[true]]] hf) Set.univ) 1 := by
  intro hftb
  have hMeq :
      Matroid.vectorMatroid (AdjoinRoot (Cslib.polyOfBits modBits))
        (@binExtVecOfMod modBits 1 [[[true]]] hf) Set.univ =
      Matroid.vectorMatroid (BinaryExtField 0) (binExtColVec 0 1 [[[true]]]) Set.univ :=
    binExtMatroid_eq_cyclotomic hpoly [[[true]]]
  rw [hMeq] at hftb
  set M0 := Matroid.vectorMatroid (BinaryExtField 0) (binExtColVec 0 1 [[[true]]]) Set.univ
  have hsp := (isFaultTolerantSpanning_iff.mp (hasFaultTolerantBasis_iff_ground.mp hftb)).2
    Set.univ Set.Subset.rfl (by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]; simp)
  rw [Matroid.vectorMatroid_ground, sdiff_self, M0.eRk_empty] at hsp
  have hne0 : binExtColVec 0 1 [[[true]]] ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := by
    rw [binExtColVec_apply]
    simp only [fieldOfBits, Cslib.BinaryField.ofBits, List.getElem_cons_zero,
      List.getD_cons_zero]
    rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin (2 * 3 ^ 0))]
    · rw [binaryExtBasis_apply]
      simp
    · intro j _ hj
      have hne : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      have hget : ([true])[j.1]?.getD false = false := by
        cases h : j.1 with
        | zero => exact absurd h hne
        | succ _ => rfl
      simp [hget]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hind : M0.Indep ({⟨0, by decide⟩} : Set (Fin 1)) := by
    rw [Matroid.vectorMatroid_indep_iff]
    refine ⟨subset_univ _, ?_⟩
    change LinearIndepOn (BinaryExtField 0) (binExtColVec 0 1 [[[true]]]) {⟨0, by decide⟩}
    rw [linearIndepOn_singleton_iff]
    intro hzero
    have := congrFun hzero ⟨0, by decide⟩
    rw [hne0, Pi.zero_apply] at this
    exact one_ne_zero this
  have hge1 : (1 : ℕ∞) ≤ M0.eRank := by
    have h1 := hind.eRk_eq_encard
    rw [Set.encard_singleton] at h1
    exact h1.symm.le.trans (M0.eRk_le_eRank _)
  rw [← hsp] at hge1
  exact absurd hge1 (by decide)

private theorem noBinExtFTB_not_mem : noBinExtFTB ∉ LinearMatroidHasFTB := by
  rw [mem_linearMatroidHasFTB_iff]
  rintro ⟨hf, hftb⟩
  exact @noBinExtFTB_not_mem_aux (cyclotomicModBits 1) (polyOfBits_cyclotomicModBits 0) hf hftb

private theorem binExtVecOfMod_hasFTB_iff_trunc {d s t k : ℕ} (cols : List (List Bool))
    (ht_eq : truncHalf d = 3 ^ t) (hd_le : d ≤ 2 * 3 ^ t) :
    (∃ hf : Fact (Irreducible (Cslib.polyOfBits (cyclotomicModBits (truncHalf d)))),
      HasFaultTolerantBasis
        (Matroid.vectorMatroid (AdjoinRoot (Cslib.polyOfBits (cyclotomicModBits (truncHalf d))))
          (@binExtVecOfMod (cyclotomicModBits (truncHalf d)) s
            (truncateBinaryCols d s cols) hf) Set.univ) k) ↔
    HasFaultTolerantBasis
      (truncateMatroid (Matroid.vectorMatroid (ZMod 2) (binaryColVec d cols) Set.univ) s) k := by
  set extCols := truncateBinaryCols d s cols
  have hpoly : Cslib.polyOfBits (cyclotomicModBits (truncHalf d)) = cyclotomicTrinomial t := by
    rw [ht_eq]; exact polyOfBits_cyclotomicModBits t
  have hf_irr : Fact (Irreducible (Cslib.polyOfBits (cyclotomicModBits (truncHalf d)))) :=
    ⟨hpoly ▸ irreducible_cyclotomicTrinomial t⟩
  have hlen_ext : extCols.length = cols.length := length_truncateBinaryCols d s cols
  have htrunc := vectorMatroid_truncateBinaryCols d s cols t ht_eq hd_le
  let eCast : Fin cols.length ≃ Fin extCols.length := finCongr hlen_ext.symm
  have hfin_set : ∀ (S : Set (Fin cols.length)),
      (Matroid.vectorMatroid (BinaryExtField t)
        (fun e : Fin cols.length ↦ binExtColVec t s (truncateBinaryCols d s cols)
          (Fin.cast hlen_ext.symm e)) Set.univ).eRk S =
      (Matroid.vectorMatroid (BinaryExtField t) (binExtColVec t s extCols) Set.univ).eRk
        (eCast '' S) := by
    intro S
    have hrk1 : (Matroid.vectorMatroid (BinaryExtField t)
        (fun e : Fin cols.length ↦ binExtColVec t s (truncateBinaryCols d s cols)
          (Fin.cast hlen_ext.symm e)) Set.univ).rk S =
      (Matroid.vectorMatroid (BinaryExtField t) (binExtColVec t s extCols) Set.univ).rk
        (eCast '' S) := by
      rw [Matroid.vectorMatroid_rk_eq_finrank (BinaryExtField t) _ Set.univ S,
        Matroid.vectorMatroid_rk_eq_finrank (BinaryExtField t) _ Set.univ (eCast '' S),
        Set.inter_univ, Set.inter_univ, Set.image_image]
      rfl
    rw [← Matroid.cast_rk_eq (Matroid.isRkFinite_of_finite _ (Set.toFinite S)),
      ← Matroid.cast_rk_eq (Matroid.isRkFinite_of_finite _ (Set.toFinite (eCast '' S))),
      hrk1]
  have huniv_img : eCast '' (Set.univ : Set (Fin cols.length)) = Set.univ :=
    Set.image_univ_of_surjective eCast.surjective
  constructor
  · rintro ⟨hf, hftb⟩
    have hMeq := binExtMatroid_eq_cyclotomic (hf := hf) (s := s) hpoly extCols
    unfold binExtVecOfMod at hftb
    rw [hMeq] at hftb
    rw [← htrunc, hasFaultTolerantBasis_iff_ground, isFaultTolerantSpanning_iff]
    have hsp := (isFaultTolerantSpanning_iff.mp (hasFaultTolerantBasis_iff_ground.mp hftb)).2
    refine ⟨Set.Subset.rfl, fun F _ hFcard ↦ ?_⟩
    let F' : Set (Fin extCols.length) := eCast '' F
    have hF'_card : F'.encard ≤ k := by rw [eCast.injective.encard_image]; exact hFcard
    have hsp' := hsp F' (subset_univ _) hF'_card
    have hdiff_img : eCast '' (Set.univ \ F) = Set.univ \ F' := by
      ext y
      simp only [F', Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and]
      exact ⟨fun ⟨a, ha, hya⟩ ↦ fun ⟨b, hb, hyb⟩ ↦ ha (eCast.injective (hya.trans hyb.symm) ▸ hb),
        fun hy ↦ ⟨eCast.symm y, fun h ↦ hy ⟨eCast.symm y, h, eCast.apply_symm_apply y⟩,
          eCast.apply_symm_apply y⟩⟩
    rw [Matroid.vectorMatroid_ground] at hsp' ⊢
    rw [hfin_set (Set.univ \ F), hdiff_img, hsp', Matroid.eRank_def, Matroid.eRank_def,
      Matroid.vectorMatroid_ground, Matroid.vectorMatroid_ground, hfin_set Set.univ, huniv_img]
  · intro hftb
    refine ⟨hf_irr, ?_⟩
    have hMeq := binExtMatroid_eq_cyclotomic (hf := hf_irr) (s := s) hpoly extCols
    unfold binExtVecOfMod
    rw [hMeq, hasFaultTolerantBasis_iff_ground, isFaultTolerantSpanning_iff]
    rw [← htrunc, hasFaultTolerantBasis_iff_ground, isFaultTolerantSpanning_iff] at hftb
    refine ⟨Set.Subset.rfl, fun F' _ hF'card ↦ ?_⟩
    let F : Set (Fin cols.length) := eCast.symm '' F'
    have hF_card : F.encard ≤ k := by rw [eCast.symm.injective.encard_image]; exact hF'card
    have hsp := hftb.2 F (subset_univ _) hF_card
    have hdiff_img : eCast '' (Set.univ \ F) = Set.univ \ F' := by
      ext y
      simp only [F, Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and]
      exact ⟨fun ⟨a, ha, hya⟩ ↦ fun hy ↦ ha ⟨y, hy, by rw [← hya, eCast.symm_apply_apply]⟩,
        fun hy ↦ ⟨eCast.symm y, fun ⟨z, hz, hzy⟩ ↦ hy (eCast.symm.injective hzy ▸ hz),
          eCast.apply_symm_apply y⟩⟩
    rw [Matroid.vectorMatroid_ground] at hsp ⊢
    rw [hfin_set (Set.univ \ F), hdiff_img, Matroid.eRank_def, Matroid.vectorMatroid_ground,
      hfin_set Set.univ, huniv_img] at hsp
    rw [Matroid.eRank_def, Matroid.vectorMatroid_ground]
    exact hsp

/-- Soundness and completeness of `binaryRankRedToBinExtFTB` (`prop:hardtodecide`). -/
theorem binaryRankRedToBinExtFTB_mem_iff (I : BinaryRankRedInstance) :
    I ∈ BinaryRankReduction ↔ binaryRankRedToBinExtFTB I ∈ LinearMatroidHasFTBᶜ := by
  rcases I with ⟨⟨d, cols⟩, ⟨h, k⟩⟩
  set M := Matroid.vectorMatroid (ZMod 2) (binaryColVec d cols) Set.univ
  have hr_eq : binaryColsRank d cols = M.rank := binaryColsRank_eq_rank d cols
  unfold binaryRankRedToBinExtFTB
  dsimp only
  by_cases hh0 : h == 0
  · simp only [hh0, ↓reduceIte, Set.mem_compl_iff]
    have hh0' : h = 0 := by simpa using hh0
    subst hh0'
    exact iff_of_true ⟨∅, Nat.zero_le _, Nat.zero_le _⟩ noBinExtFTB_not_mem
  simp only [hh0, Bool.false_eq_true, ↓reduceIte]
  have hh_ne : h ≠ 0 := by simpa using hh0
  have hh_pos : 1 ≤ h := by omega
  by_cases hlt : decide (binaryColsRank d cols < h) = true
  · simp only [hlt, ↓reduceIte, Set.mem_compl_iff]
    have hlt' : M.rank < h := by rw [← hr_eq]; exact decide_eq_true_eq.mp hlt
    refine iff_of_false ?_ (not_not.mpr yesBinExtFTB_mem)
    rintro ⟨X, _, hdrop⟩
    change h ≤ M.rank - M.rk (Set.univ \ (X : Set (Fin cols.length))) at hdrop
    omega
  simp only [hlt, Bool.false_eq_true, ↓reduceIte]
  have hle_r : h ≤ binaryColsRank d cols :=
    Nat.le_of_not_lt (by simpa [decide_eq_true_eq] using hlt)
  rw [min_eq_right hle_r]
  set s := binaryColsRank d cols - h + 1
  have hs_le_r : s ≤ M.rank := by omega
  obtain ⟨t, ht_eq, hd_le, _⟩ := truncHalf_spec d
  rw [Set.mem_compl_iff, mem_linearMatroidHasFTB_iff, mem_binaryRankReduction_iff]
  dsimp only
  rw [binExtVecOfMod_hasFTB_iff_trunc cols ht_eq hd_le,
    hasFaultTolerantBasis_iff_ground, isFaultTolerantSpanning_iff]
  have hTr_eRank : (truncateMatroid M s).eRank = (s : ℕ∞) := by
    rw [truncateMatroid_eRank_eq, ← M.cast_rank_eq]
    exact min_eq_right (Nat.cast_le.mpr hs_le_r)
  have hTr_E : (truncateMatroid M s).E = Set.univ := by
    rw [truncateMatroid_ground]
    rfl
  dsimp only [M] at hTr_eRank hTr_E
  simp only [hTr_E, Set.subset_univ, true_and, hTr_eRank, not_forall]
  constructor
  · rintro ⟨X, hXcard, hdrop⟩
    change h ≤ M.rank - M.rk (Set.univ \ (X : Set (Fin cols.length))) at hdrop
    refine ⟨(X : Set (Fin cols.length)), trivial, ?_, ?_⟩
    · rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.mpr hXcard
    · rw [truncateMatroid_eRk_eq, ← M.cast_rk_eq (M.isRkFinite_of_finite (Set.toFinite _))]
      intro heq
      have hle : (s : ℕ∞) ≤ (M.rk (Set.univ \ (X : Set (Fin cols.length))) : ℕ∞) :=
        heq ▸ min_le_left _ _
      have hnat : s ≤ M.rk (Set.univ \ (X : Set (Fin cols.length))) := Nat.cast_le.mp hle
      omega
  · rintro ⟨F, _, hFcard, hne⟩
    have hFfin : F.Finite := Set.toFinite F
    refine ⟨hFfin.toFinset, ?_, ?_⟩
    · rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard, hFfin.coe_toFinset]
      exact hFcard
    · rw [truncateMatroid_eRk_eq, ← M.cast_rk_eq (M.isRkFinite_of_finite (Set.toFinite _))] at hne
      have hlt_s : M.rk (Set.univ \ F) < s := by
        by_contra hge
        push Not at hge
        exact hne (min_eq_right (Nat.cast_le.mpr hge))
      change h ≤ M.rank - M.rk (Set.univ \ (hFfin.toFinset : Set (Fin cols.length)))
      rw [hFfin.coe_toFinset]
      omega

section PolyTimeBinExtRed

attribute [local irreducible] ComputableInPolyTime binaryColsRank truncHalf cyclotomicModBits
  truncateBinaryCols

/-- Polynomial-time computability of `binaryRankRedToBinExtFTB`. -/
theorem computableInPolyTime_binaryRankRedToBinExtFTB :
    ComputableInPolyTime binaryRankRedToBinExtFTB
      encBinaryRankRedInstance encBinExtMatroidInstance := by
  have hd : ComputableInPolyTime (fun I : BinaryRankRedInstance ↦ I.1.1)
      encBinaryRankRedInstance encUnary :=
    (ComputableInPolyTime.fst encUnary (encList encBits)).comp
      (ComputableInPolyTime.fst _ (encPair encNat encNat))
  have hcols : ComputableInPolyTime (fun I : BinaryRankRedInstance ↦ I.1.2)
      encBinaryRankRedInstance (encList encBits) :=
    (ComputableInPolyTime.snd encUnary (encList encBits)).comp
      (ComputableInPolyTime.fst _ (encPair encNat encNat))
  have hh : ComputableInPolyTime (fun I : BinaryRankRedInstance ↦ I.2.1)
      encBinaryRankRedInstance encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp
      (ComputableInPolyTime.snd (encPair encUnary (encList encBits)) _)
  have hk : ComputableInPolyTime (fun I : BinaryRankRedInstance ↦ I.2.2)
      encBinaryRankRedInstance encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.snd (encPair encUnary (encList encBits)) _)
  have hr : ComputableInPolyTime (fun I : BinaryRankRedInstance ↦ binaryColsRank I.1.1 I.1.2)
      encBinaryRankRedInstance encUnary :=
    computableInPolyTime_binaryColsRank.comp (hd.prod hcols)
  have hmin : ComputableInPolyTime
      (fun I : BinaryRankRedInstance ↦ min (binaryColsRank I.1.1 I.1.2) I.2.1)
      encBinaryRankRedInstance encUnary :=
    ComputableInPolyTime.binary_min_unary' hr hh
  have hs : ComputableInPolyTime
      (fun I : BinaryRankRedInstance ↦
        binaryColsRank I.1.1 I.1.2 - min (binaryColsRank I.1.1 I.1.2) I.2.1 + 1)
      encBinaryRankRedInstance encUnary := by fun_prop
  have hmod : ComputableInPolyTime
      (fun I : BinaryRankRedInstance ↦ cyclotomicModBits (truncHalf I.1.1))
      encBinaryRankRedInstance encBits :=
    computableInPolyTime_cyclotomicModBits.comp (computableInPolyTime_truncHalf.comp hd)
  have hext : ComputableInPolyTime
      (fun I : BinaryRankRedInstance ↦
        truncateBinaryCols I.1.1
          (binaryColsRank I.1.1 I.1.2 - min (binaryColsRank I.1.1 I.1.2) I.2.1 + 1) I.1.2)
      encBinaryRankRedInstance (encList (encList encBits)) :=
    computableInPolyTime_truncateBinaryCols.comp ((hd.prod hs).prod hcols)
  have hmain : ComputableInPolyTime
      (fun I : BinaryRankRedInstance ↦
        ((cyclotomicModBits (truncHalf I.1.1),
          binaryColsRank I.1.1 I.1.2 - min (binaryColsRank I.1.1 I.1.2) I.2.1 + 1),
         (truncateBinaryCols I.1.1
            (binaryColsRank I.1.1 I.1.2 - min (binaryColsRank I.1.1 I.1.2) I.2.1 + 1) I.1.2,
          I.2.2)))
      encBinaryRankRedInstance encBinExtMatroidInstance :=
    (hmod.prod hs).prod (hext.prod hk)
  have hh0 : ComputableInPolyTime (fun I : BinaryRankRedInstance ↦ I.2.1 == 0)
      encBinaryRankRedInstance encBool := by fun_prop
  have hlt : ComputableInPolyTime
      (fun I : BinaryRankRedInstance ↦ decide (binaryColsRank I.1.1 I.1.2 < I.2.1))
      encBinaryRankRedInstance encBool := by
    have hr_bin : ComputableInPolyTime (fun I : BinaryRankRedInstance ↦ binaryColsRank I.1.1 I.1.2)
        encBinaryRankRedInstance encNat := ComputableInPolyTime.unary_to_binary.comp hr
    fun_prop
  have hyes : ComputableInPolyTime (fun _ : BinaryRankRedInstance ↦ yesBinExtFTB)
      encBinaryRankRedInstance encBinExtMatroidInstance := ComputableInPolyTime.const _
  have hno : ComputableInPolyTime (fun _ : BinaryRankRedInstance ↦ noBinExtFTB)
      encBinaryRankRedInstance encBinExtMatroidInstance := ComputableInPolyTime.const _
  exact ComputableInPolyTime.ite' hh0 hno (ComputableInPolyTime.ite' hlt hyes hmain)

end PolyTimeBinExtRed

/-- Parameter bound of `binaryRankRedToBinExtFTB`: output `k' ≤ I.2.2 + 1`. -/
private theorem binaryRankRedToBinExtFTB_param_le (I : BinaryRankRedInstance) :
    (binaryRankRedToBinExtFTB I).2.2 ≤ I.2.2 + 1 := by
  unfold binaryRankRedToBinExtFTB
  dsimp only
  split_ifs
  · exact Nat.le_add_left 1 _
  · exact Nat.zero_le _
  · exact Nat.le_succ _

/-- **Proposition 1 (`prop:hardtodecide`, `coW[1]`-hardness)**:
Deciding whether a linear matroid represented over a binary extension field has a
`k`-fault-tolerant basis has a `W[1]`-hard complement when parameterized by `k`. -/
theorem linearMatroidHasFTB_compl_wHard :
    WHard 1 encBinExtMatroidInstance (·.2.2) LinearMatroidHasFTBᶜ :=
  binaryRankReduction_wHard.trans <|
    FPTReducible.of_computableInPolyTime computableInPolyTime_binaryRankRedToBinExtFTB
      (h := fun k ↦ k + 1) binaryRankRedToBinExtFTB_param_le binaryRankRedToBinExtFTB_mem_iff

/-- **Proposition 1 (`prop:hardtodecide`, FPT collapse consequence)**:
If `LinearMatroidHasFTB` is in `FPT` parameterized by `k`, then `W[1] = FPT`. -/
theorem linearMatroidHasFTB_mem_FPT_imp_W1_eq_FPT
    (h : LinearMatroidHasFTB ∈ FPT encBinExtMatroidInstance (·.2.2)) :
    ∀ ⦃α : Type⦄ (enc : α ↪ List Bool) (κ : α → ℕ), W 1 enc κ = FPT enc κ := by
  have hcompl : LinearMatroidHasFTBᶜ ∈ FPT encBinExtMatroidInstance (·.2.2) := compl_mem_FPT h
  have hclique : Clique ∈ FPT encCliqueInstance (·.m) :=
    (linearMatroidHasFTB_compl_wHard encCliqueInstance (·.m) Clique Clique_mem_W).mem_FPT hcompl
  exact W_one_eq_FPT_iff.mpr hclique

/-- **Proposition 1 (`main.tex` L473, `coNP`-hardness)**:
Deciding whether a linear matroid represented over a binary extension field admits a
`k`-fault-tolerant basis is `coNP`-hard. -/
theorem linearMatroidHasFTB_coNPHard :
    coNPHard encBinExtMatroidInstance LinearMatroidHasFTB := by
  have hnp : NPHard encBinExtMatroidInstance LinearMatroidHasFTBᶜ :=
    binaryRankReduction_npHard.trans
      ⟨binaryRankRedToBinExtFTB, computableInPolyTime_binaryRankRedToBinExtFTB,
        binaryRankRedToBinExtFTB_mem_iff⟩
  simpa [compl_compl] using hnp.compl

/-! ### `XP` Independence-Oracle Decision Algorithm (`main.tex` L474) -/

/-- `XP` independence-oracle algorithm deciding `HasFaultTolerantBasis M k` (`main.tex` L474):
compute the rank `r` via a greedy basis on `es`, then test whether deleting any `≤ k` elements
from `es` preserves rank `r` via `isFTBCandidateAlg`. -/
def hasFTBXPAlg {α : Type} [DecidableEq α] (es : List α) (k : ℕ) : FreeM (IndepQuery α) Bool := do
  let G ← matroidGreedySelect es
  isFTBCandidateAlg G.card k es

/-- Correctness of `hasFTBXPAlg` (`main.tex` L474): returns `true` iff `M` admits a
`k`-fault-tolerant basis. -/
theorem hasFTBXPAlg_spec {α : Type} [DecidableEq α] {M : Matroid α} [M.Finite]
    {oracle : {ι : Type} → IndepQuery α ι → ι} (horacle : IndepQuery.ImplementsMatroid oracle M)
    {es : List α} (hnd : es.Nodup) (hE : es.toFinset = M.E) (k : ℕ) :
    (hasFTBXPAlg es k).eval oracle = true ↔ HasFaultTolerantBasis M k := by
  simp only [hasFTBXPAlg, FreeM.eval_bind]
  have hset : {x | x ∈ es} = M.E := by rw [← hE]; ext x; simp
  have hbase' := eval_matroidGreedySelect_isBasis' horacle es
  rw [hset] at hbase'
  have hbase : M.IsBase (((matroidGreedySelect es).eval oracle : Finset α) : Set α) := by
    rwa [Matroid.isBasis'_iff_isBasis Subset.rfl, Matroid.isBasis_ground_iff] at hbase'
  have hcard : ((matroidGreedySelect es).eval oracle).card = M.rank := by
    rw [← Set.ncard_coe_finset]
    exact hbase.ncard_eq_rank
  rw [hcard, eval_isFTBCandidateAlg_iff horacle hnd (by rw [hE]) k, hE,
    hasFaultTolerantBasis_iff_ground]

/-- Query-complexity bound of `hasFTBXPAlg` (`main.tex` L474): at most
`es.length + (k + 1) * (es.length + 1) ^ k * es.length` (i.e., `n^{O(k)}`) oracle queries. -/
theorem countQueries_hasFTBXPAlg_le {α : Type} [DecidableEq α]
    (oracle : {ι : Type} → IndepQuery α ι → ι) (es : List α) (k : ℕ) :
    (hasFTBXPAlg es k).countQueries oracle ≤
      es.length + (k + 1) * (es.length + 1) ^ k * es.length := by
  simp only [hasFTBXPAlg, FreeM.countQueries_bind, countQueries_matroidGreedySelect]
  exact Nat.add_le_add_left (countQueries_isFTBCandidateAlg_le oracle _ k es) _

end ParameterizedHardness

end Papers.arxiv_2506_22010
