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

public import Papers.arxiv_2506_22010.Defs
public import Papers.arxiv_2506_22010.BasicObservations
public import Papers.arxiv_2506_22010.RankTwoMatroid
public import Papers.arxiv_2506_22010.GPSSHardness
public import PaperLib.Combinatorics.Matroid.Representable

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity Dichotomy for Parameterization by Rank (`thm:hard-r`)

This module formalizes Section 6 and Theorem 2 (`thm:hard-r`) of Matthias Bentert, Fedor V. Fomin,
Petr A. Golovach, and Laure Morelle, *Fault-Tolerant Matroid Bases* (`arXiv:2506.22010`):

- For matroids of rank at most `2` given by an independence oracle, `Weighted Fault-Tolerant
  Matroid Basis` is solvable in `O(n^2)` time and independence-oracle queries (proved in
  `RankTwoMatroid.lean`, `cor:poly-rank`).
- For every fixed integer `r ≥ 3`, `Fault-Tolerant Matroid Basis` is `NP`-hard on rational linear
  matroids of rank `r`, proved by polynomial-time reduction from `GPSS` (`GPSSHardness.lean`),
  invoking Proposition 3 (`prop:bounds`) and Observation 2 (`obs:minbase`).

## Main definitions

- `RatLinearFTBInstance`, `encRatLinearFTBInstance`: rational column-matrix instances `(cols, k, b)`
  and their binary encoding.
- `ratColsMatroid`: the linear matroid `Matroid.vectorMatroid ℚ` represented by column vectors in
  `Fin r → ℚ`.
- `RatLinearMatroidFTB r`: the decision problem for rational linear matroids of exact rank `r`.
- `gpssToRatLinearFTB r`: polynomial-time reduction from `GPSS` to `RatLinearMatroidFTB r`.

## Main results

- `gpssToRatLinearFTB_mem_iff`: soundness and completeness of `gpssToRatLinearFTB r` for `r ≥ 3`.
- `computableInPolyTime_gpssToRatLinearFTB`: polynomial-time computability of
  `gpssToRatLinearFTB r`.
- `ratLinearMatroidFTB_npHard` (`thm:hard-r`, lower bound):
  `∀ r ≥ 3, NPHard encRatLinearFTBInstance (RatLinearMatroidFTB r)`.
- `rank_dichotomy` (`thm:hard-r`, full dichotomy): combines the `O(n^2)` algorithm for `r ≤ 2`
  with `NP`-hardness on rational linear matroids of rank `r` for all `r ≥ 3`.
-/

public section

open Set Function Submodule Matroid Cslib Cslib.Query Cslib.Algorithms.Lean Cslib.Complexity
open Turing.MultiTapeTM
open scoped Matroid

namespace Papers.arxiv_2506_22010

section LinearRankHardness

/-- An instance `(cols, (k, b))` of `Fault-Tolerant Matroid Basis` on rational linear matroids:
`cols` lists column vectors over `ℚ`, `k` is the fault-tolerance parameter, and `b` is the target
size budget. -/
abbrev RatLinearFTBInstance := List (List ℚ) × (ℕ × ℕ)

/-- Binary encoding of `RatLinearFTBInstance`. -/
abbrev encRatLinearFTBInstance : RatLinearFTBInstance ↪ List Bool :=
  encPair (encList (encList encRat)) (encPair encNat encNat)

/-- The rational linear matroid in `ℚ^r` whose ground set is `Fin cols.length`, with element `i`
represented by the column vector `fun d : Fin r ↦ (cols[i]).getD d.1 0`. -/
@[expose] def ratColsMatroid (r : ℕ) (cols : List (List ℚ)) : Matroid (Fin cols.length) :=
  Matroid.vectorMatroid ℚ
    (fun i : Fin cols.length ↦ fun d : Fin r ↦ (cols[i.1]).getD d.1 0) Set.univ

/-- The decision problem `Fault-Tolerant Matroid Basis` restricted to rational linear matroids of
rank `r`: decide whether `(cols, (k, b))` represents a matroid of rank `r` admitting a
`k`-fault-tolerant basis of size at most `b`. -/
@[expose] def RatLinearMatroidFTB (r : ℕ) : Set RatLinearFTBInstance :=
  {I | (ratColsMatroid r I.1).eRank = (r : ℕ∞) ∧
    ∃ B : Set (Fin I.1.length),
      IsFaultTolerantBasis (ratColsMatroid r I.1) I.2.1 B ∧ B.encard ≤ I.2.2}

theorem mem_ratLinearMatroidFTB_iff (r : ℕ) (I : RatLinearFTBInstance) :
    I ∈ RatLinearMatroidFTB r ↔ (ratColsMatroid r I.1).eRank = (r : ℕ∞) ∧
      ∃ B : Set (Fin I.1.length),
        IsFaultTolerantBasis (ratColsMatroid r I.1) I.2.1 B ∧ B.encard ≤ I.2.2 := Iff.rfl

/-- Standard unit vector `e_d ∈ ℚ^r` represented as a length-`r` list of rationals. -/
@[expose] def unitVecRat (r d : ℕ) : List ℚ :=
  (List.range r).map fun j ↦ if j == d then (1 : ℚ) else 0

/-- Homogeneous vector `(q.1, q.2, 1, 0, ..., 0) ∈ ℚ^r` for a planar point `q : ℚ × ℚ`. -/
@[expose] def homogVecRat (r : ℕ) (q : ℚ × ℚ) : List ℚ :=
  [q.1, q.2, 1] ++ List.replicate (r - 3) 0

/-- Boolean collinearity test on rational planar points. -/
@[expose] def collinearRatBool (a b c : ℚ × ℚ) : Bool :=
  (b.1 - a.1) * (c.2 - a.2) == (b.2 - a.2) * (c.1 - a.1)

/-- Whether a list of planar points contains three non-collinear points. -/
@[expose] def hasNonCollinearTriple (P : List (ℚ × ℚ)) : Bool :=
  P.any fun a ↦ P.any fun b ↦ P.any fun c ↦ !collinearRatBool a b c

/-- Fixed YES-instance of `RatLinearMatroidFTB r`: the `r` standard basis vectors with `k = 0`
and budget `b = r`. -/
@[expose] def yesRatLinearFTB (r : ℕ) : RatLinearFTBInstance :=
  ((List.range r).map (unitVecRat r), (0, r))

/-- Fixed NO-instance of `RatLinearMatroidFTB r`: the `r` standard basis vectors with `k = 1`
and budget `b = r` (deleting any vector drops the rank below `r`). -/
@[expose] def noRatLinearFTB (r : ℕ) : RatLinearFTBInstance :=
  ((List.range r).map (unitVecRat r), (1, r))

/-- Polynomial-time reduction from `GPSS` to `RatLinearMatroidFTB r` (`r ≥ 3`), implementing the
homogeneous lifting `(x, y) ↦ (x, y, 1, 0, ..., 0)` plus `k + 1` copies of each basis vector
`e_d` (`3 ≤ d < r`) from the proof of Theorem 2 (`thm:hard-r`). -/
@[expose] def gpssToRatLinearFTB (r : ℕ) (I : List (ℚ × ℚ) × ℕ) : RatLinearFTBInstance :=
  let P := I.1; let p := I.2
  if p == 0 then noRatLinearFTB r
  else if decide (P.length < p) then noRatLinearFTB r
  else if p == 1 then yesRatLinearFTB r
  else if p == 2 then
    if P.any fun a ↦ P.any fun b ↦ a != b then yesRatLinearFTB r else noRatLinearFTB r
  else if !hasNonCollinearTriple P then noRatLinearFTB r
  else
    let k := p - 3
    let cols := P.map (homogVecRat r) ++
      (List.range (r - 3)).flatMap fun t ↦ List.replicate (k + 1) (unitVecRat r (3 + t))
    (cols, (k, p + (r - 3) * (k + 1)))

/-- Helper: entry lookup in `unitVecRat r d`. -/
private theorem getD_unitVecRat {r d j : ℕ} (hj : j < r) :
    (unitVecRat r d).getD j 0 = if j = d then (1 : ℚ) else 0 := by
  unfold unitVecRat
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
  simp

/-- Helper: entry lookup in `homogVecRat r q`. -/
private theorem getD_homogVecRat {r : ℕ} (hr : 3 ≤ r) (q : ℚ × ℚ) (d : Fin r) :
    (homogVecRat r q).getD d.1 0 =
      match d.1 with
      | 0 => q.1
      | 1 => q.2
      | 2 => 1
      | _ => 0 := by
  unfold homogVecRat
  have hlen : ([q.1, q.2, 1] ++ List.replicate (r - 3) (0 : ℚ)).length = r := by
    simp; omega
  rw [List.getD_eq_getElem _ _ (by omega)]
  rcases d with ⟨d, hd⟩
  match d with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | m + 3 =>
    rw [List.getElem_append_right (by simp)]
    simp

/-- Helper: three planar points are non-collinear iff their homogeneous lifts in `ℚ^3` are
linearly independent over `ℚ`. -/
private theorem linearIndependent_homog3_iff (a b c : ℚ × ℚ) :
    LinearIndependent ℚ ![((![a.1, a.2, 1]) : Fin 3 → ℚ), ![b.1, b.2, 1], ![c.1, c.2, 1]] ↔
      ¬ CollinearRat a b c := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli hcol
    rw [collinearRat_iff] at hcol
    by_cases h1 : a = b
    · subst h1
      have hzero := hli ![1, -1, 0] (by
        ext i; fin_cases i <;> simp [Fin.sum_univ_three])
      have := hzero 0
      simp at this
    · by_cases hbx : b.1 - a.1 ≠ 0
      · let lam : Fin 3 → ℚ := ![c.1 - b.1, a.1 - c.1, b.1 - a.1]
        have hsum : ∑ i : Fin 3, lam i • (![![a.1, a.2, 1], ![b.1, b.2, 1], ![c.1, c.2, 1]] :
            Fin 3 → Fin 3 → ℚ) i = 0 := by
          ext j
          fin_cases j
          · simp [lam, Fin.sum_univ_three]; ring
          · simp [lam, Fin.sum_univ_three]; linear_combination hcol
          · simp [lam, Fin.sum_univ_three]
        have := hli lam hsum 2
        exact hbx this
      · push Not at hbx
        have hby : b.2 - a.2 ≠ 0 := fun h ↦ h1 (Prod.ext (by linarith) (by linarith))
        let lam : Fin 3 → ℚ := ![c.2 - b.2, a.2 - c.2, b.2 - a.2]
        have hsum : ∑ i : Fin 3, lam i • (![![a.1, a.2, 1], ![b.1, b.2, 1], ![c.1, c.2, 1]] :
            Fin 3 → Fin 3 → ℚ) i = 0 := by
          ext j
          fin_cases j
          · simp [lam, Fin.sum_univ_three]; linear_combination -hcol
          · simp [lam, Fin.sum_univ_three]; ring
          · simp [lam, Fin.sum_univ_three]
        have := hli lam hsum 2
        exact hby this
  · intro hncol g hg i
    have h0 : g 0 * a.1 + g 1 * b.1 + g 2 * c.1 = 0 := by
      have := congrFun hg 0; simpa [Fin.sum_univ_three] using this
    have h1 : g 0 * a.2 + g 1 * b.2 + g 2 * c.2 = 0 := by
      have := congrFun hg 1; simpa [Fin.sum_univ_three] using this
    have h2 : g 0 + g 1 + g 2 = 0 := by
      have := congrFun hg 2; simpa [Fin.sum_univ_three] using this
    have hdet : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0 :=
      sub_ne_zero.mpr hncol
    have hg1 : g 1 * (b.1 - a.1) + g 2 * (c.1 - a.1) = 0 := by linear_combination h0 - a.1 * h2
    have hg2 : g 1 * (b.2 - a.2) + g 2 * (c.2 - a.2) = 0 := by linear_combination h1 - a.2 * h2
    have h2z : g 2 = 0 := by
      have hm : g 2 * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) = 0 := by
        calc g 2 * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1))
            = (b.1 - a.1) * (g 1 * (b.2 - a.2) + g 2 * (c.2 - a.2)) -
              (b.2 - a.2) * (g 1 * (b.1 - a.1) + g 2 * (c.1 - a.1)) := by ring
          _ = 0 := by rw [hg2, hg1]; ring
      exact (mul_eq_zero.mp hm).resolve_right hdet
    have h1z : g 1 = 0 := by
      have hm : g 1 * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) = 0 := by
        calc g 1 * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1))
            = (c.2 - a.2) * (g 1 * (b.1 - a.1) + g 2 * (c.1 - a.1)) -
              (c.1 - a.1) * (g 1 * (b.2 - a.2) + g 2 * (c.2 - a.2)) := by ring
          _ = 0 := by rw [hg1, hg2]; ring
      exact (mul_eq_zero.mp hm).resolve_right hdet
    have h0z : g 0 = 0 := by linarith
    fin_cases i <;> assumption

/-- Helper: rank of `ratColsMatroid r ((List.range r).map (unitVecRat r))` is `r`. -/
private theorem eRank_unitVecCols (r : ℕ) :
    (ratColsMatroid r ((List.range r).map (unitVecRat r))).eRank = (r : ℕ∞) := by
  let cols := (List.range r).map (unitVecRat r)
  have hlen : cols.length = r := by simp [cols]
  let v : Fin cols.length → (Fin r → ℚ) := fun i d ↦ (cols[i.1]).getD d.1 0
  have hv_eq : ∀ (i : Fin cols.length) (d : Fin r), v i d = if d.1 = i.1 then 1 else 0 := by
    intro i d
    dsimp only [v, cols]
    rw [List.getElem_map, List.getElem_range, getD_unitVecRat d.2]
  have hspan : Submodule.span ℚ (v '' Set.univ) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w = ∑ i : Fin cols.length, w ⟨i.1, by omega⟩ • v i := by
      ext d
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv_eq]
      rw [Finset.sum_eq_single ⟨d.1, by omega⟩]
      · simp
      · intro b _ hne
        have hne' : d.1 ≠ b.1 := fun h ↦ hne (Fin.ext h.symm)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hw]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, trivial, rfl⟩)
  have hfin : Module.finrank ℚ (Submodule.span ℚ (v '' Set.univ)) = r := by
    rw [hspan, finrank_top, Module.finrank_pi_fintype]
    simp
  have hrk : (ratColsMatroid r cols).rank = r := by
    change (Matroid.vectorMatroid ℚ v Set.univ).rank = r
    rw [Matroid.vectorMatroid_rank_eq_finrank]
    exact hfin
  rw [← (ratColsMatroid r cols).cast_rank_eq, hrk]

/-- `yesRatLinearFTB r ∈ RatLinearMatroidFTB r`. -/
theorem yesRatLinearFTB_mem (r : ℕ) : yesRatLinearFTB r ∈ RatLinearMatroidFTB r := by
  rw [mem_ratLinearMatroidFTB_iff]
  dsimp only [yesRatLinearFTB]
  refine ⟨eRank_unitVecCols r, Set.univ, ?_, ?_⟩
  · rw [isFaultTolerantBasis_iff, isFaultTolerantSpanning_iff]
    refine ⟨⟨Subset.rfl, ?_⟩, fun B' hB' ↦ ?_⟩
    · intro F _ hF
      have hFemp : F = ∅ := Set.encard_eq_zero.mp (le_antisymm hF bot_le)
      subst hFemp
      simp
    · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      simp only [List.length_map, List.length_range]
      have hle : (r : ℕ∞) ≤ B'.encard := by
        have h0 := (isFaultTolerantSpanning_iff.mp hB').2 ∅ (empty_subset _) (by simp)
        rw [sdiff_empty, eRank_unitVecCols] at h0
        exact h0.symm.le.trans ((ratColsMatroid r _).eRk_le_encard B')
      exact hle
  · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    simp

/-- `noRatLinearFTB r ∉ RatLinearMatroidFTB r` whenever `1 ≤ r`. -/
theorem noRatLinearFTB_not_mem (r : ℕ) (hr : 1 ≤ r) : noRatLinearFTB r ∉ RatLinearMatroidFTB r := by
  rw [mem_ratLinearMatroidFTB_iff]
  dsimp only [noRatLinearFTB]
  rintro ⟨_, B, hB, _⟩
  let cols := (List.range r).map (unitVecRat r)
  have hlen : cols.length = r := by simp [cols]
  let e0 : Fin cols.length := ⟨0, by omega⟩
  have hdel : (ratColsMatroid r cols).eRk (B \ {e0}) = (r : ℕ∞) := by
    have hsp := (isFaultTolerantSpanning_iff.mp hB.spanning).2 (B ∩ {e0}) inter_subset_left (by
      calc (B ∩ {e0}).encard ≤ ({e0} : Set _).encard := Set.encard_le_encard inter_subset_right
        _ = 1 := Set.encard_singleton e0)
    have hdiff : B \ (B ∩ {e0}) = B \ {e0} := by ext x; simp
    rw [hdiff, eRank_unitVecCols] at hsp
    exact hsp
  let v : Fin cols.length → (Fin r → ℚ) := fun i d ↦ (cols[i.1]).getD d.1 0
  have hv_eq : ∀ (i : Fin cols.length) (d : Fin r), v i d = if d.1 = i.1 then 1 else 0 := by
    intro i d
    dsimp only [v, cols]
    rw [List.getElem_map, List.getElem_range, getD_unitVecRat d.2]
  have hsub : Submodule.span ℚ (v '' (B \ {e0})) ≤
      LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin r ↦ ℚ) ⟨0, hr⟩) := by
    rw [Submodule.span_le]
    rintro w ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply, hv_eq]
    have hne : i.1 ≠ 0 := fun h ↦ hi.2 (Fin.ext h)
    simp [Ne.symm hne]
  have hfin_lt : Module.finrank ℚ (Submodule.span ℚ (v '' (B \ {e0}))) < r := by
    have hle := Submodule.finrank_mono hsub
    have hker : Module.finrank ℚ
        (LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin r ↦ ℚ) ⟨0, hr⟩)) + 1 = r := by
      have hrm := LinearMap.finrank_range_add_finrank_ker
        (LinearMap.proj (R := ℚ) (φ := fun _ : Fin r ↦ ℚ) ⟨0, hr⟩)
      have hsurj : LinearMap.range
          (LinearMap.proj (R := ℚ) (φ := fun _ : Fin r ↦ ℚ) ⟨0, hr⟩) = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro c
        exact ⟨fun _ ↦ c, rfl⟩
      rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrm
      omega
    omega
  have hrk_eq : (ratColsMatroid r cols).rk (B \ {e0}) =
      Module.finrank ℚ (Submodule.span ℚ (v '' (B \ {e0}))) := by
    change (Matroid.vectorMatroid ℚ v Set.univ).rk (B \ {e0}) = _
    rw [Matroid.vectorMatroid_rk_eq_finrank ℚ v Set.univ (B \ {e0}), Set.inter_univ]
  have hcast : ((ratColsMatroid r cols).rk (B \ {e0}) : ℕ∞) = (r : ℕ∞) := by
    rw [(ratColsMatroid r cols).cast_rk_eq
      ((ratColsMatroid r cols).isRkFinite_of_finite (Set.toFinite _)), hdel]
  have hnat : (ratColsMatroid r cols).rk (B \ {e0}) = r := by exact_mod_cast hcast
  omega

/-- Helper: `collinearRatBool a b c = true ↔ CollinearRat a b c`. -/
private theorem collinearRatBool_eq_true (a b c : ℚ × ℚ) :
    collinearRatBool a b c = true ↔ CollinearRat a b c := by
  rw [collinearRat_iff]
  simp [collinearRatBool]

/-- Helper: `hasNonCollinearTriple P = true` iff `P` contains three non-collinear points. -/
private theorem hasNonCollinearTriple_eq_true (P : List (ℚ × ℚ)) :
    hasNonCollinearTriple P = true ↔
      ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ¬ CollinearRat a b c := by
  simp [hasNonCollinearTriple, ← Bool.not_eq_true, collinearRatBool_eq_true]

/-- Helper: if `S` contains three indices `< P.length` whose points are non-collinear, the
homogeneous lifts of `S` in `ℚ^3` span `⊤`. -/
private theorem span_homog3_eq_top {m : ℕ} (P : List (ℚ × ℚ)) (S : Set (Fin m))
    {i₁ i₂ i₃ : Fin m} (hi₁S : i₁ ∈ S) (hi₂S : i₂ ∈ S) (hi₃S : i₃ ∈ S)
    (h1 : i₁.1 < P.length) (h2 : i₂.1 < P.length) (h3 : i₃.1 < P.length)
    (hncol : ¬ CollinearRat (P[i₁.1]'h1) (P[i₂.1]'h2) (P[i₃.1]'h3)) :
    Submodule.span ℚ
      ((fun i : Fin m ↦ fun j : Fin 3 ↦
        if hi : i.1 < P.length then (homogVecRat 3 (P[i.1]'hi)).getD j.1 0 else 0) '' S) = ⊤ := by
  let w3 : Fin 3 → (Fin 3 → ℚ) :=
    ![![(P[i₁.1]'h1).1, (P[i₁.1]'h1).2, 1],
      ![(P[i₂.1]'h2).1, (P[i₂.1]'h2).2, 1],
      ![(P[i₃.1]'h3).1, (P[i₃.1]'h3).2, 1]]
  have hli3 : LinearIndependent ℚ w3 :=
    (linearIndependent_homog3_iff (P[i₁.1]'h1) (P[i₂.1]'h2) (P[i₃.1]'h3)).mpr hncol
  have hsp3 : Submodule.span ℚ (Set.range w3) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli3, Fintype.card_fin, Module.finrank_fin_fun]
  have hpt : ∀ (i : Fin m) (hi : i.1 < P.length),
      (fun j : Fin 3 ↦
        if h : i.1 < P.length then (homogVecRat 3 (P[i.1]'h)).getD j.1 0 else 0) =
      ![(P[i.1]'hi).1, (P[i.1]'hi).2, 1] := fun i hi ↦ by
    funext j
    simp only [hi, ↓reduceDIte, getD_homogVecRat le_rfl]
    fin_cases j <;> rfl
  rw [eq_top_iff, ← hsp3, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  fin_cases j
  · exact Submodule.subset_span ⟨i₁, hi₁S, hpt i₁ h1⟩
  · exact Submodule.subset_span ⟨i₂, hi₂S, hpt i₂ h2⟩
  · exact Submodule.subset_span ⟨i₃, hi₃S, hpt i₃ h3⟩

/-- Soundness (`←`) of `gpssToRatLinearFTB r` in the main branch `p ≥ 3`, `hasNonCollinearTriple P`.
Uses Proposition 3 (`prop:bounds`) and Observation 2 (`obs:minbase`) on the rank-`3` projection. -/
private theorem gpssToRatLinearFTB_sound_ge3 {r p m : ℕ} (P : List (ℚ × ℚ)) (hp3 : 3 ≤ p)
    (hnc : hasNonCollinearTriple P = true) (hm : P.length ≤ m)
    {M : Matroid (Fin m)} {v : Fin m → Fin r → ℚ}
    (hM_eRank : M.eRank = (r : ℕ∞))
    (heRk_eq_r_iff : ∀ S : Set (Fin m), M.eRk S = (r : ℕ∞) ↔ Submodule.span ℚ (v '' S) = ⊤)
    (hspan_top_to_triple : ∀ S : Set (Fin m), Submodule.span ℚ (v '' S) = ⊤ →
      ∃ i₁ ∈ S, ∃ i₂ ∈ S, ∃ i₃ ∈ S,
        ∃ (h1 : i₁.1 < P.length) (h2 : i₂.1 < P.length) (h3 : i₃.1 < P.length),
          ¬ CollinearRat (P[i₁.1]'h1) (P[i₂.1]'h2) (P[i₃.1]'h3))
    (hE_extra_card : ({i : Fin m | P.length ≤ i.1} : Set (Fin m)).encard =
      ((r - 3) * (p - 3 + 1) : ℕ))
    (hmust_extra : ∀ B : Set (Fin m), IsFaultTolerantSpanning M (p - 3) B →
      {i : Fin m | P.length ≤ i.1} ⊆ B)
    (B : Set (Fin m)) (hB : IsFaultTolerantBasis M (p - 3) B)
    (hBcard : B.encard ≤ ((p + (r - 3) * (p - 3 + 1) : ℕ) : ℕ∞)) :
    ∃ Q : Finset (ℚ × ℚ), (∀ q ∈ Q, q ∈ P) ∧ p ≤ Q.card ∧ InGeneralPosition (Q : Set (ℚ × ℚ)) := by
  classical
  let k := p - 3
  let E_extra : Set (Fin m) := {i | P.length ≤ i.1}
  have hextra_B : E_extra ⊆ B := hmust_extra B hB.spanning
  let B_P := B \ E_extra
  have hB_split : B = B_P ∪ E_extra := (Set.sdiff_union_of_subset hextra_B).symm
  have hB_card_eq : B.encard = B_P.encard + E_extra.encard := by
    rw [hB_split, Set.encard_union_eq disjoint_sdiff_self_left]
  have hBP_le_ncard : B_P.ncard ≤ p := by
    rw [hB_card_eq, hE_extra_card, ← (Set.toFinite B_P).cast_ncard_eq] at hBcard
    norm_cast at hBcard
    omega
  let v3 : Fin m → Fin 3 → ℚ := fun i j ↦
    if hi : i.1 < P.length then (homogVecRat 3 (P[i.1]'hi)).getD j.1 0 else 0
  let M3 : Matroid (Fin m) := Matroid.vectorMatroid ℚ v3 {i : Fin m | i.1 < P.length}
  have hM3_rank : M3.rank = 3 := by
    obtain ⟨a, ha, b, hb, c, hc, hncol⟩ := (hasNonCollinearTriple_eq_true P).mp hnc
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨i₃, hi₃, rfl⟩ := List.mem_iff_getElem.mp hc
    have htop3 : Submodule.span ℚ (v3 '' {i : Fin m | i.1 < P.length}) = ⊤ :=
      span_homog3_eq_top P {i : Fin m | i.1 < P.length}
        (i₁ := ⟨i₁, by omega⟩) (i₂ := ⟨i₂, by omega⟩) (i₃ := ⟨i₃, by omega⟩)
        hi₁ hi₂ hi₃ hi₁ hi₂ hi₃ hncol
    rw [Matroid.vectorMatroid_rank_eq_finrank, htop3, finrank_top, Module.finrank_fin_fun]
  have hM3_fin : M3.Finite := ⟨Set.toFinite _⟩
  have hM3_eRank : M3.eRank = 3 := by
    rw [← M3.cast_rank_eq, hM3_rank]; rfl
  have hBP_sub_E3 : B_P ⊆ M3.E := fun i hi ↦ by
    simp only [B_P, E_extra, Set.mem_sdiff, Set.mem_ofPred_eq, not_le] at hi
    exact hi.2
  have hBP_ft3 : IsFaultTolerantSpanning M3 k B_P := by
    rw [isFaultTolerantSpanning_iff]
    refine ⟨hBP_sub_E3, fun F hFB hFcard ↦ ?_⟩
    have hdel := (isFaultTolerantSpanning_iff.mp hB.spanning).2 F (hFB.trans sdiff_subset) hFcard
    rw [hM_eRank, heRk_eq_r_iff] at hdel
    obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h1, h2, h3, hncol⟩ := hspan_top_to_triple (B \ F) hdel
    have htop3 : Submodule.span ℚ (v3 '' (B_P \ F)) = ⊤ :=
      span_homog3_eq_top P (B_P \ F)
        ⟨⟨hi₁.1, by simp [E_extra]; omega⟩, hi₁.2⟩
        ⟨⟨hi₂.1, by simp [E_extra]; omega⟩, hi₂.2⟩
        ⟨⟨hi₃.1, by simp [E_extra]; omega⟩, hi₃.2⟩
        h1 h2 h3 hncol
    have hrk3 : M3.rk (B_P \ F) = 3 := by
      have hsub_set : B_P \ F ⊆ {i : Fin m | i.1 < P.length} := sdiff_subset.trans hBP_sub_E3
      rw [Matroid.vectorMatroid_rk_eq_finrank ℚ v3 _ (B_P \ F),
        Set.inter_eq_left.mpr hsub_set, htop3, finrank_top, Module.finrank_fin_fun]
    rw [← M3.cast_rk_eq (M3.isRkFinite_of_finite (Set.toFinite _)), hrk3, hM3_eRank]; rfl
  have hBP_ge_ncard : 3 + k ≤ B_P.ncard := by
    have hlo := faultTolerantSpanning_card_lower (M := M3) (k := k) (by omega) hBP_ft3
    omega
  have hBP_ncard : B_P.ncard = p := by omega
  have hBP_eq : B_P.encard = (p : ℕ∞) := by
    rw [← (Set.toFinite B_P).cast_ncard_eq, hBP_ncard]
  have hBP_ftb : IsFaultTolerantBasis M3 k B_P := by
    rw [isFaultTolerantBasis_iff]
    refine ⟨hBP_ft3, fun B' hB' ↦ ?_⟩
    have hlo := faultTolerantSpanning_card_lower (M := M3) (k := k) (by omega) hB'
    rw [← (Set.toFinite B_P).cast_ncard_eq, ← (Set.toFinite B').cast_ncard_eq, Nat.cast_le]
    omega
  have hBP_unif : IsUniformSet M3 3 B_P := by
    have h := (isFaultTolerantBasis_iff_isUniformSet_of_card_eq (M := M3) (k := k)
      (by omega) hBP_sub_E3 (by omega)).mp hBP_ftb
    rwa [hM3_rank] at h
  have htriple_ncol : ∀ (i₁ : Fin m) (hi₁ : i₁ ∈ B_P) (i₂ : Fin m) (hi₂ : i₂ ∈ B_P)
      (i₃ : Fin m) (hi₃ : i₃ ∈ B_P), i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      ¬ CollinearRat (P[i₁.1]'(hBP_sub_E3 hi₁))
        (P[i₂.1]'(hBP_sub_E3 hi₂)) (P[i₃.1]'(hBP_sub_E3 hi₃)) := by
    intro i₁ hi₁ i₂ hi₂ i₃ hi₃ h12 h13 h23
    let T3 : Set (Fin m) := {i₁, i₂, i₃}
    have hT3sub : T3 ⊆ B_P := by
      intro x hx
      simp only [T3, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hT3card : T3.encard = 3 := by
      simp only [T3]
      rw [Set.encard_insert_of_notMem (by simp [h12, h13]),
        Set.encard_insert_of_notMem (by simp [h23]), Set.encard_singleton]
      rfl
    have hT3rk : M3.eRk T3 = 3 := (isUniformSet_iff.mp hBP_unif).2.2.2 T3 hT3sub hT3card
    have hT3indep : M3.Indep T3 := by
      have hT3E : T3 ⊆ M3.E := hT3sub.trans hBP_sub_E3
      have hT3fin : T3.Finite := Set.toFinite _
      exact (M3.indep_iff_eRk_eq_encard).mpr (hT3rk.trans hT3card.symm)
    have hli_on : LinearIndepOn ℚ v3 T3 := (Matroid.vectorMatroid_indep_iff.mp hT3indep).2
    rw [← linearIndependent_homog3_iff]
    have hpt : ∀ (i : Fin m) (hi : i.1 < P.length),
        v3 i = ![(P[i.1]'hi).1, (P[i.1]'hi).2, 1] := fun i hi ↦ by
      funext d; dsimp only [v3]; simp only [hi, ↓reduceDIte, getD_homogVecRat le_rfl]
      fin_cases d <;> rfl
    have hcomp : (![![(P[i₁.1]'(hBP_sub_E3 hi₁)).1, (P[i₁.1]'(hBP_sub_E3 hi₁)).2, 1],
          ![(P[i₂.1]'(hBP_sub_E3 hi₂)).1, (P[i₂.1]'(hBP_sub_E3 hi₂)).2, 1],
          ![(P[i₃.1]'(hBP_sub_E3 hi₃)).1, (P[i₃.1]'(hBP_sub_E3 hi₃)).2, 1]] :
          Fin 3 → Fin 3 → ℚ) =
        (fun x : T3 ↦ v3 x.1) ∘ ![⟨i₁, by simp [T3]⟩, ⟨i₂, by simp [T3]⟩, ⟨i₃, by simp [T3]⟩] := by
      funext j
      fin_cases j
      · exact (hpt i₁ (hBP_sub_E3 hi₁)).symm
      · exact (hpt i₂ (hBP_sub_E3 hi₂)).symm
      · exact (hpt i₃ (hBP_sub_E3 hi₃)).symm
    rw [hcomp]
    refine hli_on.comp _ ?_
    intro a b hab
    have hv := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hv h12 | exact absurd hv.symm h12 |
        exact absurd hv h13 | exact absurd hv.symm h13 |
        exact absurd hv h23 | exact absurd hv.symm h23
  let ptOf (i : Fin m) : ℚ × ℚ := P.getD i.1 (0, 0)
  have hptOf_eq : ∀ (i : Fin m) (hi : i ∈ B_P), ptOf i = P[i.1]'(hBP_sub_E3 hi) := fun i hi ↦
    List.getD_eq_getElem _ _ (hBP_sub_E3 hi)
  have hBP_inj : Set.InjOn ptOf B_P := by
    intro i₁ hi₁ i₂ hi₂ heq
    by_contra h12
    have hne_rem : (B_P \ {i₁, i₂}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : B_P ⊆ {i₁, i₂} := fun x hx ↦
        by_contra fun hx2 ↦ (Set.eq_empty_iff_forall_notMem.mp hemp x) ⟨hx, hx2⟩
      have hle : B_P.ncard ≤ ({i₁, i₂} : Set _).ncard := Set.ncard_le_ncard hsub
      have h2 : ({i₁, i₂} : Set _).ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
      omega
    obtain ⟨i₃, hi₃, h3not⟩ := hne_rem
    have h13 : i₁ ≠ i₃ := fun h ↦ h3not (by simp [h])
    have h23 : i₂ ≠ i₃ := fun h ↦ h3not (by simp [h])
    have hcol := htriple_ncol i₁ hi₁ i₂ hi₂ i₃ hi₃ h12 h13 h23
    have hpeq : P[i₁.1]'(hBP_sub_E3 hi₁) = P[i₂.1]'(hBP_sub_E3 hi₂) := by
      rw [← hptOf_eq i₁ hi₁, ← hptOf_eq i₂ hi₂, heq]
    exact hcol (by rw [hpeq, collinearRat_iff]; ring)
  let BP_fin : Finset (Fin m) := (Set.toFinite B_P).toFinset
  let Q : Finset (ℚ × ℚ) := BP_fin.image ptOf
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    have hi' : i ∈ B_P := (Set.Finite.mem_toFinset _).mp hi
    rw [hptOf_eq i hi']
    exact List.getElem_mem _
  · have hQcard : Q.card = BP_fin.card :=
      Finset.card_image_of_injOn fun a ha b hb h ↦
        hBP_inj ((Set.Finite.mem_toFinset _).mp ha) ((Set.Finite.mem_toFinset _).mp hb) h
    have hBP_fin_card : BP_fin.card = p := by
      rw [← Nat.cast_inj (R := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
      have hcoe : (BP_fin : Set (Fin m)) = B_P := (Set.toFinite B_P).coe_toFinset
      rw [hcoe, hBP_eq]
    omega
  · intro a ha b hb c hc hab hac hbc
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    obtain ⟨i₃, hi₃, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    have hi₁' : i₁ ∈ B_P := (Set.Finite.mem_toFinset _).mp hi₁
    have hi₂' : i₂ ∈ B_P := (Set.Finite.mem_toFinset _).mp hi₂
    have hi₃' : i₃ ∈ B_P := (Set.Finite.mem_toFinset _).mp hi₃
    rw [hptOf_eq i₁ hi₁', hptOf_eq i₂ hi₂', hptOf_eq i₃ hi₃']
    exact htriple_ncol i₁ hi₁' i₂ hi₂' i₃ hi₃'
      (fun h ↦ hab (congrArg ptOf h)) (fun h ↦ hac (congrArg ptOf h))
      (fun h ↦ hbc (congrArg ptOf h))

/-- Completeness (`→`) of `gpssToRatLinearFTB r` in the main branch `p ≥ 3`. -/
private theorem gpssToRatLinearFTB_compl_ge3 {r p m : ℕ} (P : List (ℚ × ℚ)) (hp3 : 3 ≤ p)
    (hm : m = P.length + (r - 3) * (p - 3 + 1))
    {M : Matroid (Fin m)} {v : Fin m → Fin r → ℚ}
    (hME : M.E = Set.univ) (hM_eRank : M.eRank = (r : ℕ∞))
    (heRk_eq_r_iff : ∀ S : Set (Fin m), M.eRk S = (r : ℕ∞) ↔ Submodule.span ℚ (v '' S) = ⊤)
    (hspan_top_of_triple : ∀ (S : Set (Fin m)),
      (∃ i₁ ∈ S, ∃ i₂ ∈ S, ∃ i₃ ∈ S,
        ∃ (h1 : i₁.1 < P.length) (h2 : i₂.1 < P.length) (h3 : i₃.1 < P.length),
          ¬ CollinearRat (P[i₁.1]'h1) (P[i₂.1]'h2) (P[i₃.1]'h3)) →
      (∀ t (ht : t < r - 3), ∃ c, ∃ hc : c < p - 3 + 1,
        (⟨P.length + t * (p - 3 + 1) + c, by
          have hmul : (t + 1) * (p - 3 + 1) ≤ (r - 3) * (p - 3 + 1) :=
            Nat.mul_le_mul_right _ ht
          nlinarith⟩ : Fin m) ∈ S) →
      Submodule.span ℚ (v '' S) = ⊤)
    (hspan_top_to_triple : ∀ S : Set (Fin m), Submodule.span ℚ (v '' S) = ⊤ →
      ∃ i₁ ∈ S, ∃ i₂ ∈ S, ∃ i₃ ∈ S,
        ∃ (h1 : i₁.1 < P.length) (h2 : i₂.1 < P.length) (h3 : i₃.1 < P.length),
          ¬ CollinearRat (P[i₁.1]'h1) (P[i₂.1]'h2) (P[i₃.1]'h3))
    (hE_extra_card : ({i : Fin m | P.length ≤ i.1} : Set (Fin m)).encard =
      ((r - 3) * (p - 3 + 1) : ℕ))
    (hmust_extra : ∀ B : Set (Fin m), IsFaultTolerantSpanning M (p - 3) B →
      {i : Fin m | P.length ≤ i.1} ⊆ B)
    (Q : Finset (ℚ × ℚ)) (hQsub : ∀ q ∈ Q, q ∈ P) (hQcard : p ≤ Q.card)
    (hQgp : InGeneralPosition (Q : Set (ℚ × ℚ))) :
    M.eRank = (r : ℕ∞) ∧
      ∃ B : Set (Fin m), IsFaultTolerantBasis M (p - 3) B ∧
        B.encard ≤ ((p + (r - 3) * (p - 3 + 1) : ℕ) : ℕ∞) := by
  classical
  let k := p - 3
  let E_extra : Set (Fin m) := {i | P.length ≤ i.1}
  obtain ⟨Q', hQ'sub, hQ'card⟩ := Finset.exists_subset_card_eq hQcard
  have hidx_ex : ∀ q ∈ Q', ∃ i : Fin m, i.1 < P.length ∧ P[i.1]? = some q := by
    intro q hq
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (hQsub q (hQ'sub hq))
    exact ⟨⟨idx, by omega⟩, hidx, List.getElem?_eq_getElem hidx⟩
  let pickIdx (q : Q') : Fin m := Classical.choose (hidx_ex q.1 q.2)
  have hpick_spec : ∀ q : Q', (pickIdx q).1 < P.length ∧ P[(pickIdx q).1]? = some q.1 :=
    fun q ↦ Classical.choose_spec (hidx_ex q.1 q.2)
  have hpick_inj : Function.Injective pickIdx := fun a b h ↦ by
    have ha := (hpick_spec a).2
    have hb := (hpick_spec b).2
    rw [h] at ha
    exact Subtype.ext (Option.some.inj (ha.symm.trans hb))
  let B_P : Set (Fin m) := Set.range pickIdx
  let B : Set (Fin m) := B_P ∪ E_extra
  have hBP_card : B_P.encard = (p : ℕ) := by
    rw [hpick_inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_coe, hQ'card]
  have hdisj : Disjoint B_P E_extra := Set.disjoint_left.mpr fun i h1 h2 ↦ by
    obtain ⟨q, rfl⟩ := h1
    have := (hpick_spec q).1
    simp only [E_extra, Set.mem_ofPred_eq] at h2
    omega
  have hB_card : B.encard = ((p + (r - 3) * (k + 1) : ℕ) : ℕ∞) := by
    rw [Set.encard_union_eq hdisj, hBP_card, hE_extra_card]
    push_cast; rfl
  have hB_span : IsFaultTolerantSpanning M k B := by
    rw [isFaultTolerantSpanning_iff]
    refine ⟨hME ▸ subset_univ B, fun F hFB hFcard ↦ ?_⟩
    rw [hM_eRank, heRk_eq_r_iff]
    have hrem_P_ncard : 3 ≤ (B_P \ F).ncard := by
      have h1 := Set.encard_sdiff_add_encard_inter B_P F
      have h2 : (B_P ∩ F).encard ≤ k := (Set.encard_le_encard inter_subset_right).trans hFcard
      rw [hBP_card, ← (Set.toFinite (B_P \ F)).cast_ncard_eq,
        ← (Set.toFinite (B_P ∩ F)).cast_ncard_eq] at h1
      rw [← (Set.toFinite (B_P ∩ F)).cast_ncard_eq] at h2
      norm_cast at h1 h2
      omega
    obtain ⟨T3, hT3sub, hT3card⟩ := Set.exists_subset_card_eq hrem_P_ncard
    obtain ⟨i₁, i₂, i₃, h12, h13, h23, rfl⟩ := Set.ncard_eq_three.mp hT3card
    have hi₁_mem : i₁ ∈ B_P \ F := hT3sub (by simp)
    have hi₂_mem : i₂ ∈ B_P \ F := hT3sub (by simp)
    have hi₃_mem : i₃ ∈ B_P \ F := hT3sub (by simp)
    obtain ⟨q₁, hq₁⟩ := hi₁_mem.1
    obtain ⟨q₂, hq₂⟩ := hi₂_mem.1
    obtain ⟨q₃, hq₃⟩ := hi₃_mem.1
    have hlt1 : i₁.1 < P.length := hq₁ ▸ (hpick_spec q₁).1
    have hlt2 : i₂.1 < P.length := hq₂ ▸ (hpick_spec q₂).1
    have hlt3 : i₃.1 < P.length := hq₃ ▸ (hpick_spec q₃).1
    have hp1 : P[i₁.1]'hlt1 = q₁.1 := Option.some.inj
      ((List.getElem?_eq_getElem hlt1).symm.trans (hq₁ ▸ (hpick_spec q₁).2))
    have hp2 : P[i₂.1]'hlt2 = q₂.1 := Option.some.inj
      ((List.getElem?_eq_getElem hlt2).symm.trans (hq₂ ▸ (hpick_spec q₂).2))
    have hp3 : P[i₃.1]'hlt3 = q₃.1 := Option.some.inj
      ((List.getElem?_eq_getElem hlt3).symm.trans (hq₃ ▸ (hpick_spec q₃).2))
    have hq12 : q₁.1 ≠ q₂.1 := fun h ↦
      h12 (hq₁.symm.trans ((congrArg pickIdx (Subtype.ext h)).trans hq₂))
    have hq13 : q₁.1 ≠ q₃.1 := fun h ↦
      h13 (hq₁.symm.trans ((congrArg pickIdx (Subtype.ext h)).trans hq₃))
    have hq23 : q₂.1 ≠ q₃.1 := fun h ↦
      h23 (hq₂.symm.trans ((congrArg pickIdx (Subtype.ext h)).trans hq₃))
    refine hspan_top_of_triple (B \ F)
      ⟨i₁, ⟨Or.inl hi₁_mem.1, hi₁_mem.2⟩, i₂, ⟨Or.inl hi₂_mem.1, hi₂_mem.2⟩,
        i₃, ⟨Or.inl hi₃_mem.1, hi₃_mem.2⟩, hlt1, hlt2, hlt3, ?_⟩
      (fun t ht ↦ ?_)
    · rw [hp1, hp2, hp3]
      exact hQgp q₁.1 (hQ'sub q₁.2) q₂.1 (hQ'sub q₂.2) q₃.1 (hQ'sub q₃.2) hq12 hq13 hq23
    · by_contra hall
      push Not at hall
      let sl : Set (Fin m) :=
        Set.range fun c : Fin (k + 1) ↦ (⟨P.length + t * (k + 1) + c.1, by
          have hmul : (t + 1) * (k + 1) ≤ (r - 3) * (k + 1) := Nat.mul_le_mul_right _ ht
          have hc : c.1 < k + 1 := c.2
          nlinarith⟩ : Fin m)
      have hsl_sub : sl ⊆ F := by
        rintro j ⟨c, rfl⟩
        by_contra hjF
        exact hall c.1 c.2 ⟨Or.inr (by simp only [E_extra, Set.mem_ofPred_eq]; omega), hjF⟩
      have hsl_card : sl.encard = (k + 1 : ℕ) := by
        have hinj : Function.Injective (fun c : Fin (k + 1) ↦
            (⟨P.length + t * (k + 1) + c.1, by
              have hmul : (t + 1) * (k + 1) ≤ (r - 3) * (k + 1) := Nat.mul_le_mul_right _ ht
              have hc : c.1 < k + 1 := c.2
              nlinarith⟩ : Fin m)) :=
          fun a b h ↦ Fin.ext (by have h' := congrArg Fin.val h; dsimp only at h'; omega)
        rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      have hle := (Set.encard_le_encard hsl_sub).trans hFcard
      rw [hsl_card] at hle
      have : k + 1 ≤ k := by exact_mod_cast hle
      omega
  have hB_min : ∀ B' : Set (Fin m), IsFaultTolerantSpanning M k B' → B.encard ≤ B'.encard := by
    intro B' hB'
    have hextra_B' : E_extra ⊆ B' := hmust_extra B' hB'
    let B'_P := B' \ E_extra
    have hB'_split : B' = B'_P ∪ E_extra := (Set.sdiff_union_of_subset hextra_B').symm
    have hB'_card_eq : B'.encard = B'_P.encard + E_extra.encard := by
      rw [hB'_split, Set.encard_union_eq disjoint_sdiff_self_left]
    have hB'_P_ge : (p : ℕ∞) ≤ B'_P.encard := by
      by_contra hlt
      push Not at hlt
      have hB'P_lt : B'_P.encard ≤ (p - 1 : ℕ) := by
        have hfin : B'_P.Finite := Set.toFinite _
        rw [← hfin.cast_ncard_eq] at hlt ⊢
        have : B'_P.ncard < p := by exact_mod_cast hlt
        exact_mod_cast (by omega : B'_P.ncard ≤ p - 1)
      have hexF : ∃ F ⊆ B'_P, F.encard ≤ k ∧ (B'_P \ F).encard ≤ 2 := by
        have hfin : B'_P.Finite := Set.toFinite _
        by_cases hle2 : B'_P.ncard ≤ 2
        · refine ⟨∅, empty_subset _, by simp, ?_⟩
          rw [sdiff_empty, ← hfin.cast_ncard_eq]; exact_mod_cast hle2
        · have hsub_k : B'_P.ncard - 2 ≤ k := by
            have : B'_P.ncard ≤ p - 1 := by
              rw [← hfin.cast_ncard_eq] at hB'P_lt; exact_mod_cast hB'P_lt
            omega
          obtain ⟨F, hFsub, hFcard⟩ :=
            Set.exists_subset_card_eq (by omega : B'_P.ncard - 2 ≤ B'_P.ncard)
          refine ⟨F, hFsub, ?_, ?_⟩
          · rw [← (hfin.subset hFsub).cast_ncard_eq, hFcard]; exact_mod_cast hsub_k
          · have hdiff := Set.ncard_sdiff hFsub (hfin.subset hFsub)
            rw [hFcard] at hdiff
            rw [← (hfin.subset sdiff_subset).cast_ncard_eq, hdiff]
            exact_mod_cast (by omega : B'_P.ncard - (B'_P.ncard - 2) ≤ 2)
      obtain ⟨F, hFsub, hFcard, hrem_le2⟩ := hexF
      have hFsub' : F ⊆ B' := hFsub.trans sdiff_subset
      have hdel := (isFaultTolerantSpanning_iff.mp hB').2 F hFsub' hFcard
      rw [hM_eRank, heRk_eq_r_iff] at hdel
      obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h1, h2, h3, hncol⟩ := hspan_top_to_triple (B' \ F) hdel
      have hne12 : i₁ ≠ i₂ := fun h ↦ hncol (by subst h; rw [collinearRat_iff]; ring)
      have hne13 : i₁ ≠ i₃ := fun h ↦ hncol (by subst h; rw [collinearRat_iff]; ring)
      have hne23 : i₂ ≠ i₃ := fun h ↦ hncol (by subst h; rw [collinearRat_iff]; ring)
      have h3sub : ({i₁, i₂, i₃} : Set (Fin m)) ⊆ B'_P \ F := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨⟨hi₁.1, by simp [E_extra]; omega⟩, hi₁.2⟩
        · exact ⟨⟨hi₂.1, by simp [E_extra]; omega⟩, hi₂.2⟩
        · exact ⟨⟨hi₃.1, by simp [E_extra]; omega⟩, hi₃.2⟩
      have h3card : ({i₁, i₂, i₃} : Set (Fin m)).encard = 3 := by
        rw [Set.encard_insert_of_notMem (by simp [hne12, hne13]),
          Set.encard_insert_of_notMem (by simp [hne23]), Set.encard_singleton]
        rfl
      have hle := (Set.encard_le_encard h3sub).trans hrem_le2
      rw [h3card] at hle
      exact absurd (show (3 : ℕ) ≤ 2 by exact_mod_cast hle) (by omega)
    rw [hB_card, hB'_card_eq, hE_extra_card]
    have hcast : ((p + (r - 3) * (k + 1) : ℕ) : ℕ∞) = (p : ℕ∞) + ((r - 3) * (k + 1) : ℕ) := by
      push_cast; rfl
    rw [hcast]
    gcongr
  exact ⟨hM_eRank, B, isFaultTolerantBasis_iff.mpr ⟨hB_span, hB_min⟩, hB_card.le⟩

/-- Correctness of `gpssToRatLinearFTB r` for every `r ≥ 3`. -/
theorem gpssToRatLinearFTB_mem_iff (r : ℕ) (hr : 3 ≤ r) (I : List (ℚ × ℚ) × ℕ) :
    I ∈ GPSS ↔ gpssToRatLinearFTB r I ∈ RatLinearMatroidFTB r := by
  classical
  rcases I with ⟨P, p⟩
  unfold gpssToRatLinearFTB
  dsimp only
  by_cases hp0 : p == 0
  · simp only [hp0, ↓reduceIte]
    have hpz : p = 0 := by simpa using hp0
    subst hpz
    exact ⟨fun h ↦ by simp [mem_GPSS_iff] at h,
      fun h ↦ absurd h (noRatLinearFTB_not_mem r (by omega))⟩
  simp only [hp0, Bool.false_eq_true, ↓reduceIte]
  have hp_pos : 1 ≤ p := by simp at hp0; omega
  by_cases hlen_lt : decide (P.length < p) = true
  · simp only [hlen_lt, ↓reduceIte]
    have hlt : P.length < p := decide_eq_true_eq.mp hlen_lt
    refine ⟨fun h ↦ ?_, fun h ↦ absurd h (noRatLinearFTB_not_mem r (by omega))⟩
    obtain ⟨_, Q, hQsub, hQcard, _⟩ := (mem_GPSS_iff _).mp h
    have hle : Q.card ≤ P.toFinset.card :=
      Finset.card_le_card fun q hq ↦ List.mem_toFinset.mpr (hQsub q hq)
    have hle2 : P.toFinset.card ≤ P.length := List.toFinset_card_le P
    omega
  simp only [hlen_lt, Bool.false_eq_true, ↓reduceIte]
  have hp_le_len : p ≤ P.length := Nat.le_of_not_lt (by simpa [decide_eq_true_eq] using hlen_lt)
  by_cases hp1 : p == 1
  · simp only [hp1, ↓reduceIte]
    have hp1' : p = 1 := by simpa using hp1
    subst hp1'
    refine ⟨fun _ ↦ yesRatLinearFTB_mem r, fun _ ↦ ?_⟩
    rw [mem_GPSS_iff]
    obtain ⟨a, tl, hP⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (show 0 < P.length by omega))
    refine ⟨le_rfl, {a}, fun q hq ↦ ?_, by simp, ?_⟩
    · rw [Finset.mem_singleton.mp hq, hP]; exact List.mem_cons_self
    · intro x hx y hy z _ hxy
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hxy
  simp only [hp1, Bool.false_eq_true, ↓reduceIte]
  by_cases hp2 : p == 2
  · simp only [hp2, ↓reduceIte]
    have hp2' : p = 2 := by simpa using hp2
    subst hp2'
    by_cases h2 : (P.any fun a ↦ P.any fun b ↦ a != b) = true
    · simp only [h2, ↓reduceIte]
      refine ⟨fun _ ↦ yesRatLinearFTB_mem r, fun _ ↦ ?_⟩
      obtain ⟨a, ha, h2'⟩ := List.any_eq_true.mp h2
      obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp h2'
      have hab' : a ≠ b := by simpa using hab
      rw [mem_GPSS_iff]
      refine ⟨by omega, {a, b}, fun q hq ↦ ?_, by rw [Finset.card_pair hab'], ?_⟩
      · rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact ha
        · rw [Finset.mem_singleton.mp hq']; exact hb
      · intro x hx y hy z hz hxy hxz hyz
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy hz
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
          tauto
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h ↦ ?_, fun h ↦ absurd h (noRatLinearFTB_not_mem r (by omega))⟩
      obtain ⟨_, Q, hQsub, hQcard, _⟩ := (mem_GPSS_iff _).mp h
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Q.card)
      exact absurd (List.any_eq_true.mpr ⟨a, hQsub a ha,
        List.any_eq_true.mpr ⟨b, hQsub b hb, by simpa using hab⟩⟩) h2
  simp only [hp2, Bool.false_eq_true, ↓reduceIte]
  have hp3 : 3 ≤ p := by simp at hp0 hp1 hp2; omega
  by_cases hnc : hasNonCollinearTriple P = true
  · simp only [hnc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let k := p - 3
    let extraCols :=
      (List.range (r - 3)).flatMap fun t ↦ List.replicate (k + 1) (unitVecRat r (3 + t))
    let cols := P.map (homogVecRat r) ++ extraCols
    let M := ratColsMatroid r cols
    let v : Fin cols.length → (Fin r → ℚ) := fun i d ↦ (cols[i.1]).getD d.1 0
    have hextra_len : extraCols.length = (r - 3) * (k + 1) := by
      dsimp only [extraCols]
      have hlen_f : ∀ l : List ℕ, (l.flatMap fun t ↦
          List.replicate (k + 1) (unitVecRat r (3 + t))).length = l.length * (k + 1) := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih => simp [List.flatMap_cons, ih]; ring
      rw [hlen_f, List.length_range]
    have hcols_len : cols.length = P.length + (r - 3) * (k + 1) := by
      simp [cols, hextra_len]
    have hv_pt : ∀ (i : Fin cols.length) (hi : i.1 < P.length) (d : Fin r),
        v i d = match d.1 with
          | 0 => (P[i.1]'hi).1
          | 1 => (P[i.1]'hi).2
          | 2 => 1
          | _ => 0 := by
      intro i hi d
      dsimp only [v, cols]
      rw [List.getElem_append_left (by simp [hi]), List.getElem_map, getD_homogVecRat hr]
    have hv_extra : ∀ (t : ℕ) (ht : t < r - 3) (c : ℕ) (hc : c < k + 1),
        let idx : Fin cols.length := ⟨P.length + t * (k + 1) + c, by
          have : t * (k + 1) + c < (r - 3) * (k + 1) := by nlinarith
          omega⟩
        ∀ d : Fin r, v idx d = if d.1 = 3 + t then 1 else 0 := by
      intro t ht c hc idx d
      dsimp only [v, idx, cols]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, show P.length + t * (k + 1) + c - P.length =
        t * (k + 1) + c by omega]
      have hget_rep : ∀ (m : ℕ) (t₀ : ℕ) (ht₀ : t₀ < m) (c₀ : ℕ) (hc₀ : c₀ < k + 1),
          ((List.range m).flatMap fun s ↦ List.replicate (k + 1) (unitVecRat r (3 + s)))[
            t₀ * (k + 1) + c₀]'(by
              have hlen_f : ∀ l : List ℕ, (l.flatMap fun s ↦
                  List.replicate (k + 1) (unitVecRat r (3 + s))).length = l.length * (k + 1) := by
                intro l; induction l with
                | nil => simp
                | cons a tl ih => simp [List.flatMap_cons, ih]; ring
              rw [hlen_f, List.length_range]; nlinarith) = unitVecRat r (3 + t₀) := by
        intro m
        induction m with
        | zero => intro _ h; omega
        | succ m ih =>
          intro t₀ ht₀ c₀ hc₀
          have hflat : (List.range (m + 1)).flatMap
              (fun s ↦ List.replicate (k + 1) (unitVecRat r (3 + s))) =
              (List.range m).flatMap (fun s ↦ List.replicate (k + 1) (unitVecRat r (3 + s))) ++
              List.replicate (k + 1) (unitVecRat r (3 + m)) := by
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          have hlen_m : ((List.range m).flatMap
              fun s ↦ List.replicate (k + 1) (unitVecRat r (3 + s))).length = m * (k + 1) := by
            have hlen_f : ∀ l : List ℕ, (l.flatMap fun s ↦
                List.replicate (k + 1) (unitVecRat r (3 + s))).length = l.length * (k + 1) := by
              intro l; induction l with
              | nil => simp
              | cons a tl ih => simp [List.flatMap_cons, ih]; ring
            rw [hlen_f, List.length_range]
          simp only [hflat]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht₀) with hlt | rfl
          · rw [List.getElem_append_left (by rw [hlen_m]; nlinarith)]
            exact ih t₀ hlt c₀ hc₀
          · rw [List.getElem_append_right (by rw [hlen_m]; omega)]
            simp [hlen_m]
      rw [hget_rep (r - 3) t ht c hc, getD_unitVecRat d.2]
    have hv_extra_gen : ∀ (i : Fin cols.length) (hi : P.length ≤ i.1),
        let rel := i.1 - P.length
        let t := rel / (k + 1)
        t < r - 3 ∧ ∀ d : Fin r, v i d = if d.1 = 3 + t then 1 else 0 := by
      intro i hi
      let rel := i.1 - P.length
      let t := rel / (k + 1)
      let c := rel % (k + 1)
      have hc : c < k + 1 := Nat.mod_lt rel (by omega)
      have ht : t < r - 3 := Nat.div_lt_of_lt_mul (by
        have : rel < (r - 3) * (k + 1) := by omega
        linarith)
      have hi_eq : i = ⟨P.length + t * (k + 1) + c, by
          have : t * (k + 1) + c < (r - 3) * (k + 1) := by nlinarith
          omega⟩ := by
        apply Fin.ext
        have hdm := Nat.div_add_mod rel (k + 1)
        have hmc := Nat.mul_comm t (k + 1)
        dsimp only [t, c, rel] at hdm hmc ⊢
        omega
      refine ⟨ht, fun d ↦ ?_⟩
      have hvd : v i d = v ⟨P.length + t * (k + 1) + c, by
          have : t * (k + 1) + c < (r - 3) * (k + 1) := by nlinarith
          omega⟩ d := by rw [← hi_eq]
      rw [hvd]
      exact hv_extra t ht c hc d
    have hspan_top_of_triple : ∀ (S : Set (Fin cols.length)),
        (∃ i₁ ∈ S, ∃ i₂ ∈ S, ∃ i₃ ∈ S,
          ∃ (h1 : i₁.1 < P.length) (h2 : i₂.1 < P.length) (h3 : i₃.1 < P.length),
            ¬ CollinearRat (P[i₁.1]'h1) (P[i₂.1]'h2) (P[i₃.1]'h3)) →
        (∀ t (ht : t < r - 3), ∃ c, ∃ hc : c < k + 1,
          (⟨P.length + t * (k + 1) + c, by
            have : t * (k + 1) + c < (r - 3) * (k + 1) := by nlinarith
            omega⟩ : Fin cols.length) ∈ S) →
        Submodule.span ℚ (v '' S) = ⊤ := by
      intro S ⟨i₁, hi₁S, i₂, hi₂S, i₃, hi₃S, h1, h2, h3, hncol⟩ hextraS
      have hstd : ∀ t (ht : t < r - 3),
          (fun d : Fin r ↦ if d.1 = 3 + t then (1 : ℚ) else 0) ∈ Submodule.span ℚ (v '' S) := by
        intro t ht
        obtain ⟨c, hc, hmem⟩ := hextraS t ht
        have heq : v ⟨P.length + t * (k + 1) + c, by
            have : t * (k + 1) + c < (r - 3) * (k + 1) := by nlinarith
            omega⟩ = fun d : Fin r ↦ if d.1 = 3 + t then (1 : ℚ) else 0 := by
          ext d; exact hv_extra t ht c hc d
        rw [← heq]
        exact Submodule.subset_span ⟨_, hmem, rfl⟩
      let w3 : Fin 3 → (Fin 3 → ℚ) :=
        ![![(P[i₁.1]'h1).1, (P[i₁.1]'h1).2, 1],
          ![(P[i₂.1]'h2).1, (P[i₂.1]'h2).2, 1],
          ![(P[i₃.1]'h3).1, (P[i₃.1]'h3).2, 1]]
      have hli3 : LinearIndependent ℚ w3 :=
        (linearIndependent_homog3_iff (P[i₁.1]'h1) (P[i₂.1]'h2) (P[i₃.1]'h3)).mpr hncol
      have hsp3 : Submodule.span ℚ (Set.range w3) = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [finrank_span_eq_card hli3, Fintype.card_fin, Module.finrank_pi_fintype]
        simp
      rw [eq_top_iff]
      intro u _
      let u3 : Fin 3 → ℚ := fun j ↦ u ⟨j.1, by omega⟩
      have hu3_mem : u3 ∈ Submodule.span ℚ (Set.range w3) := hsp3 ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hu3_mem
      obtain ⟨c, hc⟩ := hu3_mem
      have hu_eq : u =
          c 0 • v i₁ + c 1 • v i₂ + c 2 • v i₃ +
          ∑ t : Fin (r - 3), u ⟨3 + t.1, by omega⟩ •
            (fun d : Fin r ↦ if d.1 = 3 + t.1 then (1 : ℚ) else 0) := by
        ext ⟨d, hd⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          hv_pt i₁ h1 ⟨d, hd⟩, hv_pt i₂ h2 ⟨d, hd⟩, hv_pt i₃ h3 ⟨d, hd⟩]
        match d with
        | 0 =>
          have h0 := congrFun hc 0
          simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w3, u3,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
          have hsz' : ∑ x : Fin (r - 3),
              u ⟨3 + x.1, by omega⟩ * (if (0 : ℕ) = 3 + x.1 then (1 : ℚ) else 0) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by simp [show (0 : ℕ) ≠ 3 + x.1 by omega]
          rw [hsz', add_zero]
          exact h0.symm
        | 1 =>
          have h0 := congrFun hc 1
          simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w3, u3,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
          have hsz' : ∑ x : Fin (r - 3),
              u ⟨3 + x.1, by omega⟩ * (if (1 : ℕ) = 3 + x.1 then (1 : ℚ) else 0) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by simp [show (1 : ℕ) ≠ 3 + x.1 by omega]
          rw [hsz', add_zero]
          exact h0.symm
        | 2 =>
          have h0 := congrFun hc 2
          simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w3, u3,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
          have hsz' : ∑ x : Fin (r - 3),
              u ⟨3 + x.1, by omega⟩ * (if (2 : ℕ) = 3 + x.1 then (1 : ℚ) else 0) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by simp [show (2 : ℕ) ≠ 3 + x.1 by omega]
          rw [hsz', add_zero]
          exact h0.symm
        | m + 3 =>
          have hm : m < r - 3 := by omega
          simp only [mul_zero, add_zero, zero_add]
          rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp only [show m + 3 = 3 + m by omega, ↓reduceIte, mul_one]
          · intro b _ hne
            have hbm : b.1 ≠ m := fun h ↦ hne (Fin.ext h)
            have hne' : m + 3 ≠ 3 + b.1 := by omega
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hu_eq]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i₁, hi₁S, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i₂, hi₂S, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i₃, hi₃S, rfl⟩)
      · exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (hstd t.1 t.2)
    have hM_eRank : M.eRank = (r : ℕ∞) := by
      obtain ⟨a, ha, b, hb, c, hc, hncol⟩ := (hasNonCollinearTriple_eq_true P).mp hnc
      obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hb
      obtain ⟨i₃, hi₃, rfl⟩ := List.mem_iff_getElem.mp hc
      have htop : Submodule.span ℚ (v '' Set.univ) = ⊤ :=
        hspan_top_of_triple Set.univ
          ⟨⟨i₁, by omega⟩, trivial, ⟨i₂, by omega⟩, trivial, ⟨i₃, by omega⟩, trivial,
            hi₁, hi₂, hi₃, hncol⟩
          (fun t ht ↦ ⟨0, by omega, trivial⟩)
      have hrk : M.rank = r := by
        change (Matroid.vectorMatroid ℚ v Set.univ).rank = r
        rw [Matroid.vectorMatroid_rank_eq_finrank, htop, finrank_top, Module.finrank_pi_fintype]
        simp
      rw [← M.cast_rank_eq, hrk]
    have heRk_eq_r_iff : ∀ S : Set (Fin cols.length),
        M.eRk S = (r : ℕ∞) ↔ Submodule.span ℚ (v '' S) = ⊤ := by
      intro S
      have hfin_top : Module.finrank ℚ (Fin r → ℚ) = r := by
        rw [Module.finrank_pi_fintype]; simp
      have hrkS : M.rk S = Module.finrank ℚ (Submodule.span ℚ (v '' S)) := by
        change (Matroid.vectorMatroid ℚ v Set.univ).rk S = _
        rw [Matroid.vectorMatroid_rk_eq_finrank ℚ v Set.univ S, Set.inter_univ]
      rw [← M.cast_rk_eq (M.isRkFinite_of_finite (Set.toFinite S)), hrkS, Nat.cast_inj]
      exact ⟨fun h ↦ Submodule.eq_top_of_finrank_eq (h.trans hfin_top.symm),
        fun h ↦ by rw [h, finrank_top, hfin_top]⟩
    have hspan_top_to_triple : ∀ S : Set (Fin cols.length),
        Submodule.span ℚ (v '' S) = ⊤ →
        ∃ i₁ ∈ S, ∃ i₂ ∈ S, ∃ i₃ ∈ S,
          ∃ (h1 : i₁.1 < P.length) (h2 : i₂.1 < P.length) (h3 : i₃.1 < P.length),
            ¬ CollinearRat (P[i₁.1]'h1) (P[i₂.1]'h2) (P[i₃.1]'h3) := by
      intro S htop
      let proj3 : (Fin r → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
        { toFun := fun u j ↦ u ⟨j.1, by omega⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let Spt : Set (Fin cols.length) := {i ∈ S | i.1 < P.length}
      have hproj_span : Submodule.span ℚ ((proj3 ∘ v) '' Spt) = ⊤ := by
        rw [eq_top_iff]
        intro w _
        let wExt : Fin r → ℚ := fun d ↦ if hd : d.1 < 3 then w ⟨d.1, hd⟩ else 0
        have hwExt : wExt ∈ Submodule.span ℚ (v '' S) := htop ▸ Submodule.mem_top
        have hmap : proj3 wExt ∈ Submodule.map proj3 (Submodule.span ℚ (v '' S)) :=
          Submodule.mem_map_of_mem hwExt
        have hw_eq : proj3 wExt = w := by ext ⟨j, hj⟩; simp [proj3, wExt, hj]
        rw [hw_eq, LinearMap.map_span, ← Set.image_comp] at hmap
        refine Submodule.span_le.mpr ?_ hmap
        rintro y ⟨i, hiS, rfl⟩
        by_cases hi : i.1 < P.length
        · exact Submodule.subset_span ⟨i, ⟨hiS, hi⟩, rfl⟩
        · have hzero : proj3 (v i) = 0 := by
            ext ⟨j, hj⟩
            obtain ⟨_, hv_i⟩ := hv_extra_gen i (by omega)
            simp only [proj3, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hv_i ⟨j, by omega⟩]
            have hge3 : 3 ≤ 3 + (i.1 - P.length) / (k + 1) := Nat.le_add_right 3 _
            simp [show j ≠ 3 + (i.1 - P.length) / (k + 1) by omega]
          change proj3 (v i) ∈ _
          rw [hzero]
          exact Submodule.zero_mem _
      obtain ⟨T, hTsub, hTspan, hTli⟩ := exists_linearIndependent ℚ ((proj3 ∘ v) '' Spt)
      rw [hproj_span] at hTspan
      have hTcard : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by
        rw [Module.finrank_pi_fintype]; simp
      have hTfin : T.Finite := ((Set.toFinite Spt).image _).subset hTsub
      have hTncard : T.ncard = 3 := by
        have hfr : Module.finrank ℚ (Submodule.span ℚ T) = 3 := by
          rw [hTspan, finrank_top, hTcard]
        let _ : Fintype T := hTfin.fintype
        have hcard_eq : Module.finrank ℚ (Submodule.span ℚ T) = Fintype.card T := by
          have h := finrank_span_eq_card hTli
          rwa [Subtype.range_coe] at h
        have hTenc : T.encard = Fintype.card T := ENat.card_eq_coe_fintype_card (α := T)
        rw [Set.ncard_def, hTenc, ← hcard_eq, hfr]
        rfl
      obtain ⟨y₁, y₂, y₃, hy12, hy13, hy23, rfl⟩ := Set.ncard_eq_three.mp hTncard
      obtain ⟨i₁, ⟨hi₁S, hi₁lt⟩, hy₁⟩ := hTsub (by simp : y₁ ∈ ({y₁, y₂, y₃} : Set _))
      obtain ⟨i₂, ⟨hi₂S, hi₂lt⟩, hy₂⟩ := hTsub (by simp : y₂ ∈ ({y₁, y₂, y₃} : Set _))
      obtain ⟨i₃, ⟨hi₃S, hi₃lt⟩, hy₃⟩ := hTsub (by simp : y₃ ∈ ({y₁, y₂, y₃} : Set _))
      refine ⟨i₁, hi₁S, i₂, hi₂S, i₃, hi₃S, hi₁lt, hi₂lt, hi₃lt, ?_⟩
      rw [← linearIndependent_homog3_iff]
      have hvec : ∀ (i : Fin cols.length) (hi : i.1 < P.length),
          proj3 (v i) = ![(P[i.1]'hi).1, (P[i.1]'hi).2, 1] := by
        intro i hi
        ext j; fin_cases j <;> simp [proj3, hv_pt i hi]
      rw [← hvec i₁ hi₁lt, ← hvec i₂ hi₂lt, ← hvec i₃ hi₃lt]
      have hcomp : (![proj3 (v i₁), proj3 (v i₂), proj3 (v i₃)] : Fin 3 → Fin 3 → ℚ) =
          (fun x : ({y₁, y₂, y₃} : Set _) ↦ (x : Fin 3 → ℚ)) ∘
          ![⟨y₁, by simp⟩, ⟨y₂, by simp⟩, ⟨y₃, by simp⟩] := by
        funext j
        fin_cases j
        · exact hy₁
        · exact hy₂
        · exact hy₃
      rw [hcomp]
      refine hTli.comp _ ?_
      intro a b hab
      have hv := congrArg Subtype.val hab
      fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd hv hy12 | exact absurd hv.symm hy12 |
          exact absurd hv hy13 | exact absurd hv.symm hy13 |
          exact absurd hv hy23 | exact absurd hv.symm hy23
    let E_extra : Set (Fin cols.length) := {i | P.length ≤ i.1}
    have hE_extra_card : E_extra.encard = ((r - 3) * (k + 1) : ℕ) := by
      let f : Fin ((r - 3) * (k + 1)) → Fin cols.length := fun j ↦ ⟨P.length + j.1, by omega⟩
      have hinj : Function.Injective f := fun a b h ↦ Fin.ext (by
        have h' := congrArg Fin.val h; dsimp only [f] at h'; omega)
      have hrange : Set.range f = E_extra := by
        ext i
        simp only [Set.mem_range, E_extra, Set.mem_ofPred_eq, f]
        exact ⟨fun ⟨j, hj⟩ ↦ by rw [← hj]; dsimp only; omega,
          fun hi ↦ ⟨⟨i.1 - P.length, by omega⟩, Fin.ext (by dsimp only; omega)⟩⟩
      rw [← hrange, hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have hmust_extra : ∀ B : Set (Fin cols.length),
        IsFaultTolerantSpanning M k B → E_extra ⊆ B := by
      intro B hB i hi
      by_contra hiB
      obtain ⟨ht, _⟩ := hv_extra_gen i hi
      let t := (i.1 - P.length) / (k + 1)
      let slice : Set (Fin cols.length) :=
        {j : Fin cols.length | P.length ≤ j.1 ∧ (j.1 - P.length) / (k + 1) = t}
      have hslice_card : slice.encard = (k + 1 : ℕ) := by
        let f : Fin (k + 1) → Fin cols.length := fun c ↦
          ⟨P.length + t * (k + 1) + c.1, by
            have hmul : (t + 1) * (k + 1) ≤ (r - 3) * (k + 1) := Nat.mul_le_mul_right _ ht
            have hc : c.1 < k + 1 := c.2
            nlinarith⟩
        have hinj : Function.Injective f := fun a b h ↦ Fin.ext (by
          have h' := congrArg Fin.val h; dsimp only [f] at h'; omega)
        have hrange : Set.range f = slice := by
          ext j
          simp only [Set.mem_range, slice, Set.mem_ofPred_eq, f]
          constructor
          · rintro ⟨c, rfl⟩
            refine ⟨by dsimp only; omega, ?_⟩
            have : P.length + t * (k + 1) + c.1 - P.length = t * (k + 1) + c.1 := by omega
            rw [this, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
              Nat.div_eq_of_lt c.2, zero_add]
          · rintro ⟨hj1, hjt⟩
            refine ⟨⟨(j.1 - P.length) % (k + 1), Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
            have hdm := Nat.div_add_mod (j.1 - P.length) (k + 1)
            have hmc := Nat.mul_comm t (k + 1)
            rw [hjt] at hdm
            dsimp only
            omega
        rw [← hrange, hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      let F := B ∩ slice
      have hF_sub : F ⊆ slice \ {i} := fun j hj ↦
        ⟨hj.2, fun heq ↦ hiB (heq ▸ hj.1)⟩
      have hF_le : F.encard ≤ k := by
        have h1 := Set.encard_le_encard hF_sub
        have hi_sl : i ∈ slice := ⟨hi, rfl⟩
        have h2 := Set.encard_sdiff_singleton_add_one hi_sl
        rw [hslice_card, ← (Set.toFinite (slice \ {i})).cast_ncard_eq] at h2
        norm_cast at h2
        have h3 : (slice \ {i}).encard = (k : ℕ∞) := by
          rw [← (Set.toFinite (slice \ {i})).cast_ncard_eq]
          exact_mod_cast (by omega : (slice \ {i}).ncard = k)
        exact h1.trans h3.le
      have hdel := (isFaultTolerantSpanning_iff.mp hB).2 F inter_subset_left hF_le
      rw [hM_eRank, heRk_eq_r_iff] at hdel
      have hsub_ker : Submodule.span ℚ (v '' (B \ F)) ≤
          LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin r ↦ ℚ) ⟨3 + t, by omega⟩) := by
        rw [Submodule.span_le]
        rintro w ⟨j, ⟨hjB, hjF⟩, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
        by_cases hj : j.1 < P.length
        · simp only [hv_pt j hj ⟨3 + t, by omega⟩]
          rw [Nat.add_comm]
          rfl
        · obtain ⟨_, hvj⟩ := hv_extra_gen j (by omega)
          rw [hvj ⟨3 + t, by omega⟩]
          have hne_t : (j.1 - P.length) / (k + 1) ≠ t := fun ht' ↦ hjF ⟨hjB, by omega, ht'⟩
          simp [hne_t.symm]
      rw [hdel] at hsub_ker
      have h1 : (fun d : Fin r ↦ if d.1 = 3 + t then (1 : ℚ) else 0) ∈
          LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin r ↦ ℚ) ⟨3 + t, by omega⟩) :=
        hsub_ker Submodule.mem_top
      rw [LinearMap.mem_ker, LinearMap.proj_apply] at h1
      simp at h1
    rw [mem_GPSS_iff, mem_ratLinearMatroidFTB_iff]
    simp only [hp_pos, true_and]
    constructor
    · rintro ⟨Q, hQsub, hQcard, hQgp⟩
      exact gpssToRatLinearFTB_compl_ge3 P hp3 hcols_len rfl hM_eRank heRk_eq_r_iff
        hspan_top_of_triple hspan_top_to_triple hE_extra_card hmust_extra Q hQsub hQcard hQgp
    · rintro ⟨_, B, hB, hBcard⟩
      exact gpssToRatLinearFTB_sound_ge3 P hp3 hnc (by omega) hM_eRank heRk_eq_r_iff
        hspan_top_to_triple hE_extra_card hmust_extra B hB hBcard
  · simp only [hnc, Bool.not_false, ↓reduceIte]
    refine ⟨fun h ↦ ?_, fun h ↦ absurd h (noRatLinearFTB_not_mem r (by omega))⟩
    obtain ⟨_, Q, hQsub, hQcard, hQgp⟩ := (mem_GPSS_iff _).mp h
    obtain ⟨Q3, hQ3sub, hQ3card⟩ := Finset.exists_subset_card_eq (hp3.trans hQcard)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hQ3card
    have hncol : ¬ CollinearRat a b c :=
      hQgp a (hQ3sub (by simp)) b (hQ3sub (by simp)) c (hQ3sub (by simp)) hab hac hbc
    exact absurd ((hasNonCollinearTriple_eq_true P).mpr
      ⟨a, hQsub a (hQ3sub (by simp)), b, hQsub b (hQ3sub (by simp)),
       c, hQsub c (hQ3sub (by simp)), hncol⟩) hnc

attribute [local irreducible] ComputableInPolyTime in
/-- Polynomial-time computability of `gpssToRatLinearFTB r` for fixed `r`. -/
theorem computableInPolyTime_gpssToRatLinearFTB (r : ℕ) :
    ComputableInPolyTime (gpssToRatLinearFTB r) encGPSSInstance encRatLinearFTBInstance := by
  have hcol : ComputableInPolyTime
      (fun p : (ℚ × ℚ) × ((ℚ × ℚ) × (ℚ × ℚ)) ↦ collinearRatBool p.1 p.2.1 p.2.2)
      (encPair (encPair encRat encRat) (encPair (encPair encRat encRat) (encPair encRat encRat)))
      encBool := by
    unfold collinearRatBool
    fun_prop
  have hnc : ComputableInPolyTime hasNonCollinearTriple
      (encList (encPair encRat encRat)) encBool := by
    unfold hasNonCollinearTriple
    fun_prop
  have hhom : ComputableInPolyTime (homogVecRat r) (encPair encRat encRat) (encList encRat) := by
    unfold homogVecRat
    fun_prop
  have hPmap : ComputableInPolyTime
      (fun I : List (ℚ × ℚ) × ℕ ↦ I.1.map (homogVecRat r))
      encGPSSInstance (encList (encList encRat)) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.fst (encList (encPair encRat encRat)) encNat)
      (hhom.comp (ComputableInPolyTime.snd encGPSSInstance (encPair encRat encRat)))
  have hlen : ComputableInPolyTime (fun I : List (ℚ × ℚ) × ℕ ↦ I.1.length)
      encGPSSInstance encUnary :=
    (ComputableInPolyTime.length (encPair encRat encRat)).comp
      (ComputableInPolyTime.fst (encList (encPair encRat encRat)) encNat)
  -- On the `else` branch, `p ≤ P.length`, so clamping `p` by `P.length` lets us convert `k + 1`
  -- to unary in polynomial time!
  let extraClamped (I : List (ℚ × ℚ) × ℕ) : List (List ℚ) :=
    let cap := min I.1.length I.2
    (List.range (r - 3)).flatMap fun t ↦ List.replicate (cap - 3 + 1) (unitVecRat r (3 + t))
  have hcap_unary : ComputableInPolyTime (fun I : List (ℚ × ℚ) × ℕ ↦ min I.1.length I.2)
      encGPSSInstance encUnary :=
    ComputableInPolyTime.binary_min_unary' hlen
      (ComputableInPolyTime.snd (encList (encPair encRat encRat)) encNat)
  have hextra : ComputableInPolyTime extraClamped encGPSSInstance (encList (encList encRat)) := by
    unfold extraClamped
    dsimp only
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.const (List.range (r - 3)) :
        ComputableInPolyTime _ encGPSSInstance (encList encUnary)) ?_
    have hunit : ComputableInPolyTime
        (fun q : (List (ℚ × ℚ) × ℕ) × ℕ ↦ unitVecRat r (3 + q.2))
        (encPair encGPSSInstance encUnary) (encList encRat) := by
      unfold unitVecRat
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.const (List.range r) :
          ComputableInPolyTime _ (encPair encGPSSInstance encUnary) (encList encUnary))
        (by fun_prop)
    have hcnt : ComputableInPolyTime
        (fun q : (List (ℚ × ℚ) × ℕ) × ℕ ↦ min q.1.1.length q.1.2 - 3 + 1)
        (encPair encGPSSInstance encUnary) encUnary := by
      have hcap' := hcap_unary.comp (ComputableInPolyTime.fst encGPSSInstance encUnary)
      fun_prop
    fun_prop
  have hmain : ComputableInPolyTime
      (fun I : List (ℚ × ℚ) × ℕ ↦
        if I.2 == 0 then noRatLinearFTB r
        else if decide (I.1.length < I.2) then noRatLinearFTB r
        else if I.2 == 1 then yesRatLinearFTB r
        else if I.2 == 2 then
          if I.1.any fun a ↦ I.1.any fun b ↦ a != b then yesRatLinearFTB r else noRatLinearFTB r
        else if !hasNonCollinearTriple I.1 then noRatLinearFTB r
        else (I.1.map (homogVecRat r) ++ extraClamped I,
          (I.2 - 3, I.2 + (r - 3) * (I.2 - 3 + 1))))
      encGPSSInstance encRatLinearFTBInstance := by
    have hcols : ComputableInPolyTime
        (fun I : List (ℚ × ℚ) × ℕ ↦ I.1.map (homogVecRat r) ++ extraClamped I)
        encGPSSInstance (encList (encList encRat)) :=
      ComputableInPolyTime.listAppend' hPmap hextra
    have hbud : ComputableInPolyTime
        (fun I : List (ℚ × ℚ) × ℕ ↦ (I.2 - 3, I.2 + (r - 3) * (I.2 - 3 + 1)))
        encGPSSInstance (encPair encNat encNat) := by fun_prop
    have hpair : ComputableInPolyTime
        (fun I : List (ℚ × ℚ) × ℕ ↦
          (I.1.map (homogVecRat r) ++ extraClamped I,
            (I.2 - 3, I.2 + (r - 3) * (I.2 - 3 + 1))))
        encGPSSInstance encRatLinearFTBInstance := hcols.prod hbud
    have hlt_b : ComputableInPolyTime
        (fun I : List (ℚ × ℚ) × ℕ ↦ decide (I.1.length < I.2)) encGPSSInstance encBool := by
      fun_prop
    have hany2 : ComputableInPolyTime
        (fun I : List (ℚ × ℚ) × ℕ ↦ I.1.any fun a ↦ I.1.any fun b ↦ a != b)
        encGPSSInstance encBool := by fun_prop
    fun_prop
  have heq : gpssToRatLinearFTB r =
      (fun I : List (ℚ × ℚ) × ℕ ↦
        if I.2 == 0 then noRatLinearFTB r
        else if decide (I.1.length < I.2) then noRatLinearFTB r
        else if I.2 == 1 then yesRatLinearFTB r
        else if I.2 == 2 then
          if I.1.any fun a ↦ I.1.any fun b ↦ a != b then yesRatLinearFTB r else noRatLinearFTB r
        else if !hasNonCollinearTriple I.1 then noRatLinearFTB r
        else (I.1.map (homogVecRat r) ++ extraClamped I,
          (I.2 - 3, I.2 + (r - 3) * (I.2 - 3 + 1)))) := by
    funext ⟨P, p⟩
    unfold gpssToRatLinearFTB extraClamped
    dsimp only
    split_ifs with h0 hlt h1 h2 h2any hnc'
    all_goals try rfl
    have hle : p ≤ P.length := Nat.le_of_not_lt (by simpa [decide_eq_true_eq] using hlt)
    simp [min_eq_right hle]
  rw [heq]
  exact hmain

/-- **Theorem 2 (`thm:hard-r`, lower bound)**: For every fixed integer `r ≥ 3`, `Fault-Tolerant
Matroid Basis` is `NP`-hard on linear matroids of rank `r` represented over `ℚ`. -/
theorem ratLinearMatroidFTB_npHard (r : ℕ) (hr : 3 ≤ r) :
    NPHard encRatLinearFTBInstance (RatLinearMatroidFTB r) :=
  gpss_npHard.trans
    ⟨gpssToRatLinearFTB r, computableInPolyTime_gpssToRatLinearFTB r,
      gpssToRatLinearFTB_mem_iff r hr⟩

/-- **Theorem 2 (`thm:hard-r`, full rank complexity dichotomy)**:
1. On any finite matroid of rank at most `2` given by an independence oracle, `rankLeTwoWFTBAlg`
   solves `Weighted Fault-Tolerant Matroid Basis` using at most `n^2 + n` independence-oracle
   queries and at most `2n^2 + n` host comparison steps (`cor:poly-rank`).
2. For every fixed `r ≥ 3`, `Fault-Tolerant Matroid Basis` is `NP`-hard on rational linear matroids
   of rank `r` (`ratLinearMatroidFTB_npHard`). -/
theorem rank_dichotomy :
    (∀ {α : Type} [DecidableEq α] (M : Matroid α) [M.Finite]
        (oracle : {ι : Type} → IndepQuery α ι → ι) (_ : IndepQuery.ImplementsMatroid oracle M)
        (es : List α) (_ : es.Nodup) (_ : es.toFinset = M.E) (_ : M.rank ≤ 2)
        (w : α → ℕ) (k : ℕ),
        (match (rankLeTwoWFTBAlg w k es).eval oracle with
          | some B => IsWeightedFaultTolerantBasis M w k B
          | none => ¬ HasFaultTolerantBasis M k) ∧
        (rankLeTwoWFTBAlg w k es).countQueries oracle ≤ es.length ^ 2 + es.length ∧
        (let es' := (filterM (fun e ↦ IndepQuery.ask {e}) es).eval oracle
         let pc := (partitionCollinearAlg es').eval oracle
         (partitionMinWeightAlg pc.2 w (min pc.1.length 2) k es').time ≤
           2 * es.length ^ 2 + es.length)) ∧
    (∀ r ≥ 3, NPHard encRatLinearFTBInstance (RatLinearMatroidFTB r)) :=
  ⟨fun _ _ oracle horacle es hnd hE hr2 w k ↦
      ⟨rankLeTwoWFTBAlg_spec horacle hnd hE hr2 w k,
       countQueries_rankLeTwoWFTBAlg_le oracle w k es,
       rankLeTwoWFTBAlg_hostTime_le oracle w k es⟩,
   ratLinearMatroidFTB_npHard⟩

end LinearRankHardness

end Papers.arxiv_2506_22010
