module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arturo Merino, Bernardo Subercaseaux, "A Demigod's Number for the Rubik's Cube",
arXiv:2501.00144v1, https://arxiv.org/abs/2501.00144v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2501_00144.Cubology
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Reverse Fundamental Theorem of Cubology and Human's Number (at Most 205 Moves)

Constructive 3-stage Rubik's cube solver proving the reverse direction (and full equivalence)
of the Fundamental Theorem of Cubology (`thm:fundamental-thm`, Section 4.1 of
`arXiv:2501.00144v1`) and Lemma `lem:human` ("Human's Number": every reachable position can be
solved in at most `205` half-turn-metric moves, proved constructively with explicit upper bound
`199 ≤ 205`, giving `rubiksGraph.diam ≤ 205`).

1. **Generator Words and Fast Cubie Arithmetic**: `wordCubie` and `invGenWord`, together with a
   lightweight computational carrier `FastCubie` bridged faithfully to `CubieGroup` so kernel
   `decide` checks finite move tables without unfolding `TauCeti.WreathProduct` or `List.formPerm`.
2. **Stage 1 (`≤ 21` moves)**: Reduce edge flips to `0` by at most one quarter turn (`F` or `B`)
   when more than `8` edges are flipped (via Pigeonhole on disjoint `4`-sets), followed by at most
   `4` pairwise flip-cancelling macros of length `≤ 5`.
3. **Stage 2 (`≤ 52` moves)**: Solve D-layer corners `4..7` sequentially (`3 + 4 + 4 + 7 = 18`
   moves), permute U-layer corners (`≤ 18` moves), and orient U-layer corners (`≤ 16` moves)
   while keeping all edge flips `0`.
4. **Stage 3 (`≤ 126` moves)**: Conjugate `3`-cycles of edges (`≤ 21` moves each) to solve any
   even edge permutation in at most `6` steps (`≤ 6 * 21 = 126` moves).
5. **Main Theorems**: `exists_word_length_le_199_of_isValidCubology`,
   `validCubologySubgroup_le_rubiksCubieSubgroup`, `mem_rubiksCubieSubgroup_iff_isValidCubology`,
   `mem_rubiksGroup_iff_exists_isValidCubology`, `rubiksGraph_dist_one_le_199`,
   `rubiksGraph_dist_one_le_205`, `rubiksGraph_diam_le_199`, and `rubiksGraph_diam_le_205`.

## Main declarations

- `RubiksCube.wordCubie`, `RubiksCube.invGenWord`, `RubiksCube.wordCubie_invGenWord`.
- `RubiksCube.exists_word_length_le_199_of_isValidCubology`.
- `RubiksCube.validCubologySubgroup_le_rubiksCubieSubgroup`,
  `RubiksCube.mem_rubiksCubieSubgroup_iff_isValidCubology`,
  `RubiksCube.mem_rubiksGroup_iff_exists_isValidCubology`.
- `RubiksCube.rubiksGraph_dist_one_le_199`, `RubiksCube.rubiksGraph_dist_one_le_205`,
  `RubiksCube.rubiksGraph_diam_le_199`, `RubiksCube.rubiksGraph_diam_le_205`.

## Source correspondence

- `sections/demigod.tex` (Section 4.1, lines 45–53, `arXiv:2501.00144v1`):
  `RubiksCube.validCubologySubgroup_le_rubiksCubieSubgroup`,
  `RubiksCube.mem_rubiksCubieSubgroup_iff_isValidCubology`,
  `RubiksCube.mem_rubiksGroup_iff_exists_isValidCubology`.
- `sections/beginner.tex` (Appendix A, lines 3–5, and Section 1,
  `intro.tex` lines 58–60, `arXiv:2501.00144v1`):
  `RubiksCube.rubiksGraph_dist_one_le_199`, `RubiksCube.rubiksGraph_dist_one_le_205`,
  `RubiksCube.rubiksGraph_diam_le_199`, `RubiksCube.rubiksGraph_diam_le_205`.

## Formalization Notes

- In `sections/beginner.tex` lines 662–677, the summary table
  for the beginner's method lists step bounds `20, 60, 80, 18, 21, 24, 42` whose sum is `265`
  rather than `205`; Lemma `lem:human` (`205` moves) nevertheless holds unconditionally and is
  proved constructively here with bound `199 ≤ 205`.
-/

@[expose] public section

namespace RubiksCube

/-! ### 1. Generator Words and Inversion -/

/-- The `CubieGroup` element realized by a list of Singmaster generators. -/
def wordCubie (w : List RubiksGen) : CubieGroup := (w.map genCubie).prod

/-- Definitional unfolding of `RubiksCube.wordCubie`. -/
theorem wordCubie_def (w : List RubiksGen) : wordCubie w = (w.map genCubie).prod := rfl

@[simp, grind =] theorem wordCubie_nil : wordCubie [] = 1 := rfl

@[simp, grind =]
theorem wordCubie_cons (m : RubiksGen) (ms : List RubiksGen) :
    wordCubie (m :: ms) = genCubie m * wordCubie ms := rfl

@[simp, grind =]
theorem wordCubie_append (w₁ w₂ : List RubiksGen) :
    wordCubie (w₁ ++ w₂) = wordCubie w₁ * wordCubie w₂ := by simp [wordCubie_def]

/-- Every generator word evaluates inside `RubiksCubieSubgroup`. -/
theorem wordCubie_mem_rubiksCubieSubgroup (w : List RubiksGen) :
    wordCubie w ∈ RubiksCubieSubgroup := by
  rw [wordCubie_def]
  exact Subgroup.list_prod_mem _ fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
    exact genCubie_mem_rubiksCubieSubgroup m

/-- Realizing `wordCubie w` on the 54 stickers matches `(w.map genPerm).prod`. -/
@[simp]
theorem cubieToPerm54_wordCubie (w : List RubiksGen) :
    cubieToPerm54 (wordCubie w) = (w.map genPerm).prod := by
  induction w with
  | nil => simp
  | cons m ms ih => simp [ih]

/-- Formal inverse of a generator word obtained by reversing and inverting each move. -/
def invGenWord (w : List RubiksGen) : List RubiksGen := w.reverse.map genInv

/-- Definitional unfolding of `RubiksCube.invGenWord`. -/
theorem invGenWord_def (w : List RubiksGen) : invGenWord w = w.reverse.map genInv := rfl

@[simp, grind =]
theorem invGenWord_length (w : List RubiksGen) : (invGenWord w).length = w.length := by
  simp [invGenWord_def]

private lemma faceMoveCubie_pow_four (f : Face) : faceMoveCubie f ^ 4 = 1 :=
  cubieToPerm54_injective (by simp)

@[simp, grind =]
theorem genCubie_genInv (m : RubiksGen) : genCubie (genInv m) = (genCubie m)⁻¹ := by
  rcases m with ⟨f, t⟩
  cases t
  · simp
  · refine (inv_eq_of_mul_eq_one_left ?_).symm
    simpa [← pow_add] using faceMoveCubie_pow_four f
  · simp

/-- Evaluating the inverted word `invGenWord w` gives the group inverse of `wordCubie w`. -/
theorem wordCubie_invGenWord (w : List RubiksGen) :
    wordCubie (invGenWord w) = (wordCubie w)⁻¹ := by
  induction w with
  | nil => simp [invGenWord_def]
  | cons m ms ih =>
    rw [invGenWord_def, List.reverse_cons, List.map_append, List.map_singleton,
      wordCubie_append, ← invGenWord_def, ih, wordCubie_cons, wordCubie_nil, mul_one,
      genCubie_genInv, wordCubie_cons, mul_inv_rev]

private lemma isValidCubology_wordCubie_mul {u : List RubiksGen} {c : CubieGroup}
    (hc : IsValidCubology c) : IsValidCubology (wordCubie u * c) :=
  mem_validCubologySubgroup_iff.mp <| Subgroup.mul_mem _
    (rubiksCubieSubgroup_le_valid (wordCubie_mem_rubiksCubieSubgroup u))
    (mem_validCubologySubgroup_iff.mpr hc)

private abbrev mR : RubiksGen := (.R, .cw)
private abbrev mR2 : RubiksGen := (.R, .half)
private abbrev mRp : RubiksGen := (.R, .ccw)
private abbrev mL : RubiksGen := (.L, .cw)
private abbrev mL2 : RubiksGen := (.L, .half)
private abbrev mLp : RubiksGen := (.L, .ccw)
private abbrev mU : RubiksGen := (.U, .cw)
private abbrev mU2 : RubiksGen := (.U, .half)
private abbrev mUp : RubiksGen := (.U, .ccw)
private abbrev mD : RubiksGen := (.D, .cw)
private abbrev mD2 : RubiksGen := (.D, .half)
private abbrev mDp : RubiksGen := (.D, .ccw)
private abbrev mF : RubiksGen := (.F, .cw)
private abbrev mF2 : RubiksGen := (.F, .half)
private abbrev mFp : RubiksGen := (.F, .ccw)
private abbrev mB : RubiksGen := (.B, .cw)
private abbrev mB2 : RubiksGen := (.B, .half)
private abbrev mBp : RubiksGen := (.B, .ccw)

/-! ### 2. Lightweight Computational Cubie Model for Kernel `decide` -/

private structure FastCubie where
  ct : Fin 8 → ZMod 3
  cp : Fin 8 → Fin 8
  cpInv : Fin 8 → Fin 8
  ef : Fin 12 → ZMod 2
  ep : Fin 12 → Fin 12
  epInv : Fin 12 → Fin 12

private def FastCubie.IsWF (x : FastCubie) : Prop :=
  (∀ i, x.cpInv (x.cp i) = i) ∧ (∀ i, x.cp (x.cpInv i) = i) ∧
  (∀ j, x.epInv (x.ep j) = j) ∧ (∀ j, x.ep (x.epInv j) = j)

private def fastId : FastCubie where
  ct _ := 0
  cp i := i
  cpInv i := i
  ef _ := 0
  ep j := j
  epInv j := j

private lemma fastId_isWF : fastId.IsWF :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def fastMul (x y : FastCubie) : FastCubie where
  ct i := x.ct i + y.ct (x.cpInv i)
  cp i := x.cp (y.cp i)
  cpInv i := y.cpInv (x.cpInv i)
  ef j := x.ef j + y.ef (x.epInv j)
  ep j := x.ep (y.ep j)
  epInv j := y.epInv (x.epInv j)

private lemma fastMul_isWF {x y : FastCubie} (hx : x.IsWF) (hy : y.IsWF) :
    (fastMul x y).IsWF := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · change y.cpInv (x.cpInv (x.cp (y.cp i))) = i; rw [hx.1, hy.1]
  · change x.cp (y.cp (y.cpInv (x.cpInv i))) = i; rw [hy.2.1, hx.2.1]
  · change y.epInv (x.epInv (x.ep (y.ep j))) = j; rw [hx.2.2.1, hy.2.2.1]
  · change x.ep (y.ep (y.epInv (x.epInv j))) = j; rw [hy.2.2.2, hx.2.2.2]

private def fastInv (x : FastCubie) : FastCubie where
  ct i := -x.ct (x.cp i)
  cp := x.cpInv
  cpInv := x.cp
  ef j := -x.ef (x.ep j)
  ep := x.epInv
  epInv := x.ep

private lemma fastInv_isWF {x : FastCubie} (hx : x.IsWF) : (fastInv x).IsWF :=
  ⟨hx.2.1, hx.1, hx.2.2.2, hx.2.2.1⟩

private def fastFace : Face → FastCubie
  | .R =>
      { ct := fun i ↦ match i.1 with | 0 => 2 | 1 => 1 | 4 => 1 | 7 => 2 | _ => 0
        cp := fun i ↦ match i.1 with | 0 => 1 | 1 => 7 | 7 => 4 | 4 => 0 | _ => i
        cpInv := fun i ↦ match i.1 with | 1 => 0 | 7 => 1 | 4 => 7 | 0 => 4 | _ => i
        ef := fun _ ↦ 0
        ep := fun j ↦ match j.1 with | 1 => 6 | 6 => 9 | 9 => 4 | 4 => 1 | _ => j
        epInv := fun j ↦ match j.1 with | 6 => 1 | 9 => 6 | 4 => 9 | 1 => 4 | _ => j }
  | .L =>
      { ct := fun i ↦ match i.1 with | 2 => 2 | 3 => 1 | 5 => 2 | 6 => 1 | _ => 0
        cp := fun i ↦ match i.1 with | 2 => 3 | 3 => 5 | 5 => 6 | 6 => 2 | _ => i
        cpInv := fun i ↦ match i.1 with | 3 => 2 | 5 => 3 | 6 => 5 | 2 => 6 | _ => i
        ef := fun _ ↦ 0
        ep := fun j ↦ match j.1 with | 3 => 5 | 5 => 11 | 11 => 7 | 7 => 3 | _ => j
        epInv := fun j ↦ match j.1 with | 5 => 3 | 11 => 5 | 7 => 11 | 3 => 7 | _ => j }
  | .U =>
      { ct := fun _ ↦ 0
        cp := fun i ↦ match i.1 with | 0 => 3 | 3 => 2 | 2 => 1 | 1 => 0 | _ => i
        cpInv := fun i ↦ match i.1 with | 3 => 0 | 2 => 3 | 1 => 2 | 0 => 1 | _ => i
        ef := fun _ ↦ 0
        ep := fun j ↦ match j.1 with | 0 => 3 | 3 => 2 | 2 => 1 | 1 => 0 | _ => j
        epInv := fun j ↦ match j.1 with | 3 => 0 | 2 => 3 | 1 => 2 | 0 => 1 | _ => j }
  | .D =>
      { ct := fun _ ↦ 0
        cp := fun i ↦ match i.1 with | 4 => 7 | 7 => 6 | 6 => 5 | 5 => 4 | _ => i
        cpInv := fun i ↦ match i.1 with | 7 => 4 | 6 => 7 | 5 => 6 | 4 => 5 | _ => i
        ef := fun _ ↦ 0
        ep := fun j ↦ match j.1 with | 8 => 9 | 9 => 10 | 10 => 11 | 11 => 8 | _ => j
        epInv := fun j ↦ match j.1 with | 9 => 8 | 10 => 9 | 11 => 10 | 8 => 11 | _ => j }
  | .F =>
      { ct := fun i ↦ match i.1 with | 0 => 1 | 3 => 2 | 4 => 2 | 5 => 1 | _ => 0
        cp := fun i ↦ match i.1 with | 0 => 4 | 4 => 5 | 5 => 3 | 3 => 0 | _ => i
        cpInv := fun i ↦ match i.1 with | 4 => 0 | 5 => 4 | 3 => 5 | 0 => 3 | _ => i
        ef := fun j ↦ match j.1 with | 0 => 1 | 4 => 1 | 5 => 1 | 8 => 1 | _ => 0
        ep := fun j ↦ match j.1 with | 0 => 4 | 4 => 8 | 8 => 5 | 5 => 0 | _ => j
        epInv := fun j ↦ match j.1 with | 4 => 0 | 8 => 4 | 5 => 8 | 0 => 5 | _ => j }
  | .B =>
      { ct := fun i ↦ match i.1 with | 1 => 2 | 2 => 1 | 6 => 2 | 7 => 1 | _ => 0
        cp := fun i ↦ match i.1 with | 1 => 2 | 2 => 6 | 6 => 7 | 7 => 1 | _ => i
        cpInv := fun i ↦ match i.1 with | 2 => 1 | 6 => 2 | 7 => 6 | 1 => 7 | _ => i
        ef := fun j ↦ match j.1 with | 2 => 1 | 6 => 1 | 7 => 1 | 10 => 1 | _ => 0
        ep := fun j ↦ match j.1 with | 2 => 7 | 7 => 10 | 10 => 6 | 6 => 2 | _ => j
        epInv := fun j ↦ match j.1 with | 7 => 2 | 10 => 7 | 6 => 10 | 2 => 6 | _ => j }

private lemma fastFace_isWF (f : Face) : (fastFace f).IsWF := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;> revert f i <;> decide

private def fastGen : RubiksGen → FastCubie
  | (f, .cw) => fastFace f
  | (f, .half) => fastMul (fastFace f) (fastFace f)
  | (f, .ccw) => fastInv (fastFace f)

private lemma fastGen_isWF (m : RubiksGen) : (fastGen m).IsWF := by
  rcases m with ⟨f, t⟩
  cases t
  · exact fastFace_isWF f
  · exact fastMul_isWF (fastFace_isWF f) (fastFace_isWF f)
  · exact fastInv_isWF (fastFace_isWF f)

private def fastWord : List RubiksGen → FastCubie
  | [] => fastId
  | m :: ms => fastMul (fastGen m) (fastWord ms)

private lemma fastWord_isWF (w : List RubiksGen) : (fastWord w).IsWF := by
  induction w with
  | nil => exact fastId_isWF
  | cons m ms ih => exact fastMul_isWF (fastGen_isWF m) ih

private def toCubie (x : FastCubie) (hx : x.IsWF) : CubieGroup :=
  ( ⟨fun i ↦ Multiplicative.ofAdd (x.ct i), ⟨x.cp, x.cpInv, hx.1, hx.2.1⟩⟩,
    ⟨fun j ↦ Multiplicative.ofAdd (x.ef j), ⟨x.ep, x.epInv, hx.2.2.1, hx.2.2.2⟩⟩ )

private lemma toCubie_fastId : toCubie fastId fastId_isWF = 1 := by
  apply Prod.ext <;> apply SemidirectProduct.ext <;> ext <;> rfl

private lemma toCubie_fastMul {x y : FastCubie} (hx : x.IsWF) (hy : y.IsWF) :
    toCubie (fastMul x y) (fastMul_isWF hx hy) = toCubie x hx * toCubie y hy := by
  refine Prod.ext (SemidirectProduct.ext ?_ ?_) (SemidirectProduct.ext ?_ ?_)
  · funext i; simp [toCubie, fastMul, TauCeti.PermutationWreathProduct.mul_left,
      Equiv.Perm.smul_def, ofAdd_add]
  · ext i; rfl
  · funext j; simp [toCubie, fastMul, TauCeti.PermutationWreathProduct.mul_left,
      Equiv.Perm.smul_def, ofAdd_add]
  · ext j; rfl

private lemma toCubie_fastInv {x : FastCubie} (hx : x.IsWF) :
    toCubie (fastInv x) (fastInv_isWF hx) = (toCubie x hx)⁻¹ := by
  refine Prod.ext (SemidirectProduct.ext ?_ ?_) (SemidirectProduct.ext ?_ ?_)
  · funext i; simp only [toCubie, fastInv, Prod.fst_inv,
      TauCeti.PermutationWreathProduct.inv_left, ofAdd_neg]; rfl
  · ext i; rfl
  · funext j; simp only [toCubie, fastInv, Prod.snd_inv,
      TauCeti.PermutationWreathProduct.inv_left, ofAdd_neg]; rfl
  · ext j; rfl

private lemma toCubie_fastFace (f : Face) :
    toCubie (fastFace f) (fastFace_isWF f) = faceMoveCubie f := by
  apply cubieToPerm54_injective
  rw [cubieToPerm54_faceMoveCubie]
  apply Equiv.Perm.ext
  intro s
  suffices h : ∀ u,
      cubieToPerm54 (toCubie (fastFace f) (fastFace_isWF f)) (cubieStickerEquiv u) =
        faceMove f (cubieStickerEquiv u) by
    simpa only [Equiv.apply_symm_apply] using h (cubieStickerEquiv.symm s)
  intro u
  rcases u with ⟨i, x⟩ | ⟨⟨j, y⟩ | k⟩
  · rw [cubieToPerm54_corner]
    change cubieStickerEquiv (.inl ((fastFace f).cp i,
      Multiplicative.ofAdd ((fastFace f).ct ((fastFace f).cp i)) • x)) = _
    revert f i x; decide
  · rw [cubieToPerm54_edge]
    change cubieStickerEquiv (.inr (.inl ((fastFace f).ep j,
      Multiplicative.ofAdd ((fastFace f).ef ((fastFace f).ep j)) • y))) = _
    revert f j y; decide
  · rw [cubieToPerm54_center]
    revert f k; decide

private lemma toCubie_fastGen (m : RubiksGen) :
    toCubie (fastGen m) (fastGen_isWF m) = genCubie m := by
  rcases m with ⟨f, t⟩
  cases t
  · simpa [fastGen] using toCubie_fastFace f
  · simpa [fastGen, sq, toCubie_fastFace] using toCubie_fastMul (fastFace_isWF f) (fastFace_isWF f)
  · simpa [fastGen, toCubie_fastFace] using toCubie_fastInv (fastFace_isWF f)

private lemma toCubie_fastWord (w : List RubiksGen) :
    toCubie (fastWord w) (fastWord_isWF w) = wordCubie w := by
  induction w with
  | nil => exact toCubie_fastId
  | cons m ms ih =>
    rw [wordCubie_cons, ← ih, ← toCubie_fastGen m]
    exact toCubie_fastMul (fastGen_isWF m) (fastWord_isWF ms)

/-! ### 3. Stage 1: Edge Orientation (`≤ 21` Moves) -/

private def eoPairWord (a b : Fin 12) : List RubiksGen :=
  match a.1, b.1 with
  | 0, 1 => [mF, mRp, mFp, mF2] | 0, 2 => [mF, mRp, mFp, mU, mF2] | 0, 3 => [mF, mL, mFp]
  | 0, 4 => [mF, mU, mFp, mUp] | 0, 5 => [mF, mL, mFp, mLp] | 0, 6 => [mF, mR2, mFp, mF2]
  | 0, 7 => [mF, mL2, mFp] | 0, 8 => [mF, mRp, mFp, mUp] | 0, 9 => [mF, mR, mFp, mF2]
  | 0, 10 => [mF, mLp, mFp, mD] | 0, 11 => [mF, mLp, mFp] | 1, 2 => [mB, mR, mBp]
  | 1, 3 => [mF, mUp, mFp, mRp] | 1, 4 => [mF, mU, mFp] | 1, 5 => [mF, mU, mFp, mF2]
  | 1, 6 => [mF, mU, mFp, mRp] | 1, 7 => [mB, mUp, mBp] | 1, 8 => [mF, mRp, mFp]
  | 1, 9 => [mF, mRp, mFp, mDp] | 1, 10 => [mF, mRp, mFp, mD2] | 1, 11 => [mF, mRp, mFp, mD]
  | 2, 3 => [mF, mL, mFp, mUp] | 2, 4 => [mF, mU2, mFp] | 2, 5 => [mF, mU2, mFp, mF2]
  | 2, 6 => [mF, mU2, mFp, mR2] | 2, 7 => [mF, mL2, mFp, mU2] | 2, 8 => [mF, mRp, mFp, mU]
  | 2, 9 => [mB, mRp, mBp] | 2, 10 => [mB, mRp, mBp, mDp] | 2, 11 => [mF, mLp, mFp, mU2]
  | 3, 4 => [mF, mUp, mFp] | 3, 5 => [mF, mUp, mFp, mF2] | 3, 6 => [mF, mUp, mFp, mR2]
  | 3, 7 => [mB, mU, mBp] | 3, 8 => [mF, mRp, mFp, mU2] | 3, 9 => [mF, mUp, mFp, mR]
  | 3, 10 => [mB, mLp, mBp] | 3, 11 => [mF, mLp, mFp, mUp] | 4, 5 => [mF, mUp, mFp, mLp]
  | 4, 6 => [mF, mRp, mFp, mDp, mR] | 4, 7 => [mF, mUp, mFp, mL] | 4, 8 => [mF, mR, mFp, mRp]
  | 4, 9 => [mF, mU, mFp, mR] | 4, 10 => [mF, mU2, mFp, mB2] | 4, 11 => [mF, mUp, mFp, mL2]
  | 5, 6 => [mF, mDp, mFp, mR] | 5, 7 => [mF, mLp, mFp, mUp, mL] | 5, 8 => [mF, mD, mFp, mDp]
  | 5, 9 => [mF, mDp, mFp] | 5, 10 => [mF, mD2, mFp] | 5, 11 => [mF, mD, mFp]
  | 6, 7 => [mB, mUp, mBp, mRp] | 6, 8 => [mF, mR2, mFp] | 6, 9 => [mB, mD, mBp]
  | 6, 10 => [mF, mR2, mFp, mD2] | 6, 11 => [mB, mDp, mBp] | 7, 8 => [mF, mR2, mFp, mB2]
  | 7, 9 => [mF, mDp, mFp, mL2] | 7, 10 => [mF, mD2, mFp, mL2] | 7, 11 => [mF, mD, mFp, mLp]
  | 8, 9 => [mF, mR, mFp] | 8, 10 => [mF, mRp, mFp, mU, mB2] | 8, 11 => [mF, mR, mFp, mD]
  | 9, 10 => [mF, mR, mFp, mDp] | 9, 11 => [mF, mDp, mFp, mLp] | 10, 11 => [mB, mL, mBp]
  | _, _ => []

private lemma eoPairWord_spec (a b : Fin 12) (hab : a < b) :
    (eoPairWord a b).length ≤ 5 ∧
      ∀ j : Fin 12, (fastWord (eoPairWord a b)).ef j = 1 ↔
        ((fastWord (eoPairWord a b)).epInv j = a ∨
          (fastWord (eoPairWord a b)).epInv j = b) := by
  revert a b hab; decide

private def edgeFlippedSet (c : CubieGroup) : Finset (Fin 12) :=
  Finset.univ.filter fun j ↦ c.2.left j = Multiplicative.ofAdd 1

private def edgeFlipCount (c : CubieGroup) : ℕ := (edgeFlippedSet c).card

private lemma edgeFlipCount_le_twelve (c : CubieGroup) : edgeFlipCount c ≤ 12 := by
  simpa [edgeFlipCount, edgeFlippedSet] using
    Finset.card_filter_le (Finset.univ : Finset (Fin 12)) _

private lemma edgeFlipCount_even_of_isValidCubology {c : CubieGroup} (hc : IsValidCubology c) :
    Even (edgeFlipCount c) := by
  rw [isValidCubology_def] at hc; exact (edgeFlipSum_eq_zero_iff c).mp hc.2.2

private lemma edge_left_eq_one_of_edgeFlipCount_eq_zero {c : CubieGroup}
    (h0 : edgeFlipCount c = 0) : c.2.left = 1 := by
  have hempty : edgeFlippedSet c = ∅ := Finset.card_eq_zero.mp h0
  funext j
  have hne : c.2.left j ≠ Multiplicative.ofAdd (1 : ZMod 2) := fun hj ↦ by
    have hmem : j ∈ edgeFlippedSet c := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    simp [hempty] at hmem
  have hz2 : ∀ x : ZMod 2, Multiplicative.ofAdd x ≠ Multiplicative.ofAdd 1 → x = 0 := by decide
  have hz : Multiplicative.toAdd (c.2.left j) = 0 := hz2 _ (by simpa using hne)
  change c.2.left j = 1
  rw [← ofAdd_toAdd (c.2.left j), hz, ofAdd_zero]

private def frontFlipEdges : Finset (Fin 12) := {0, 4, 5, 8}
private def backFlipEdges : Finset (Fin 12) := {2, 6, 7, 10}

private lemma faceMoveCubie_flip_spec :
    ((∀ j : Fin 12, (faceMoveCubie .F).2.left j = Multiplicative.ofAdd 1 ↔ j ∈ frontFlipEdges) ∧
     (∀ j : Fin 12, (faceMoveCubie .F).2.right⁻¹ j ∈ frontFlipEdges ↔ j ∈ frontFlipEdges)) ∧
    ((∀ j : Fin 12, (faceMoveCubie .B).2.left j = Multiplicative.ofAdd 1 ↔ j ∈ backFlipEdges) ∧
     (∀ j : Fin 12, (faceMoveCubie .B).2.right⁻¹ j ∈ backFlipEdges ↔ j ∈ backFlipEdges)) := by
  rw [← toCubie_fastFace .F, ← toCubie_fastFace .B]
  refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · change Multiplicative.ofAdd ((fastFace .F).ef j) = Multiplicative.ofAdd 1 ↔ j ∈ frontFlipEdges
    rw [EmbeddingLike.apply_eq_iff_eq]; revert j; decide
  · change (fastFace .F).epInv j ∈ frontFlipEdges ↔ j ∈ frontFlipEdges; revert j; decide
  · change Multiplicative.ofAdd ((fastFace .B).ef j) = Multiplicative.ofAdd 1 ↔ j ∈ backFlipEdges
    rw [EmbeddingLike.apply_eq_iff_eq]; revert j; decide
  · change (fastFace .B).epInv j ∈ backFlipEdges ↔ j ∈ backFlipEdges; revert j; decide

private lemma mul_zmod2_eq_one_iff (x y : Multiplicative (ZMod 2)) :
    x * y = Multiplicative.ofAdd 1 ↔
      ((x = Multiplicative.ofAdd 1 ∧ y ≠ Multiplicative.ofAdd 1) ∨
       (x ≠ Multiplicative.ofAdd 1 ∧ y = Multiplicative.ofAdd 1)) := by
  induction x using Multiplicative.rec with
  | ofAdd a => induction y using Multiplicative.rec with | ofAdd b => revert a b; decide

private lemma edgeFlipCount_mul_flipSet {g c : CubieGroup} {S : Finset (Fin 12)}
    (hgL : ∀ j : Fin 12, g.2.left j = Multiplicative.ofAdd 1 ↔ j ∈ S)
    (hgR : ∀ j : Fin 12, g.2.right⁻¹ j ∈ S ↔ j ∈ S) :
    edgeFlipCount (g * c) = S.card + edgeFlipCount c - 2 * (S ∩ edgeFlippedSet c).card := by
  have hset : edgeFlippedSet (g * c) =
      ((S \ edgeFlippedSet c) ∪ (edgeFlippedSet c \ S)).image g.2.right := by
    ext j
    simp only [edgeFlippedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_union, Finset.mem_sdiff, Prod.snd_mul,
      TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.smul_def, mul_zmod2_eq_one_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨g.2.right⁻¹ j, Or.inl ⟨(hgR j).mpr ((hgL j).mp h1), h2⟩, by simp⟩
      · refine ⟨g.2.right⁻¹ j, Or.inr ⟨h2, fun hk ↦ h1 ((hgL j).mpr ((hgR j).mp hk))⟩, by simp⟩
    · rintro ⟨k, hk, rfl⟩
      have hself : g.2.right⁻¹ (g.2.right k) = k := by simp
      rcases hk with ⟨hkS, hkC⟩ | ⟨hkC, hkS⟩
      · exact Or.inl ⟨(hgL _).mpr ((hgR _).mp (hself.symm ▸ hkS)), hself.symm ▸ hkC⟩
      · exact Or.inr ⟨fun h ↦ hkS (hself ▸ (hgR _).mpr ((hgL _).mp h)), hself.symm ▸ hkC⟩
  have hdisj : Disjoint (S \ edgeFlippedSet c) (edgeFlippedSet c \ S) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [edgeFlipCount, hset, Finset.card_image_of_injective _ g.2.right.injective,
    Finset.card_union_of_disjoint hdisj]
  have h1 := Finset.card_sdiff_add_card_inter S (edgeFlippedSet c)
  have h2 := Finset.card_sdiff_add_card_inter (edgeFlippedSet c) S
  rw [Finset.inter_comm] at h2; change _ = edgeFlipCount c at h2; omega

private lemma stage1_reduce_le_eight {c : CubieGroup} (hc : IsValidCubology c)
    (hgt : 8 < edgeFlipCount c) :
    ∃ m : RubiksGen, edgeFlipCount (genCubie m * c) ≤ 8 := by
  have hev := edgeFlipCount_even_of_isValidCubology hc
  have hle := edgeFlipCount_le_twelve c
  have hcases : edgeFlipCount c = 10 ∨ edgeFlipCount c = 12 := by rcases hev with ⟨k, hk⟩; omega
  have hcompl : (Finset.univ \ edgeFlippedSet c).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    change 12 - edgeFlipCount c ≤ 2; omega
  have hdisjFB : Disjoint frontFlipEdges backFlipEdges := by decide
  have hdisj : Disjoint (frontFlipEdges \ edgeFlippedSet c) (backFlipEdges \ edgeFlippedSet c) :=
    hdisjFB.mono Finset.sdiff_subset Finset.sdiff_subset
  have hsum : (frontFlipEdges \ edgeFlippedSet c).card +
      (backFlipEdges \ edgeFlippedSet c).card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.union_subset
      (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl)
      (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl))).trans hcompl
  have hFc : frontFlipEdges.card = 4 := by decide
  have hBc : backFlipEdges.card = 4 := by decide
  have hF_add := Finset.card_sdiff_add_card_inter frontFlipEdges (edgeFlippedSet c)
  have hB_add := Finset.card_sdiff_add_card_inter backFlipEdges (edgeFlippedSet c)
  rw [hFc] at hF_add; rw [hBc] at hB_add
  by_cases hF3 : 3 ≤ (frontFlipEdges ∩ edgeFlippedSet c).card
  · refine ⟨mF, ?_⟩
    rw [genCubie_cw, edgeFlipCount_mul_flipSet faceMoveCubie_flip_spec.1.1
      faceMoveCubie_flip_spec.1.2, hFc]
    rcases hcases with h10 | h12
    · omega
    · have h12eq : edgeFlippedSet c = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [edgeFlipCount] using h12)
      rw [h12eq, Finset.inter_univ, hFc]; omega
  · refine ⟨mB, ?_⟩
    rw [genCubie_cw, edgeFlipCount_mul_flipSet faceMoveCubie_flip_spec.2.1
      faceMoveCubie_flip_spec.2.2, hBc]
    rcases hcases with h10 | h12
    · omega
    · have h12eq : edgeFlippedSet c = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [edgeFlipCount] using h12)
      rw [h12eq, Finset.inter_univ, hBc]; omega

private lemma stage1_pair_step {c : CubieGroup} {a b : Fin 12} (hab : a < b)
    (ha : a ∈ edgeFlippedSet c) (hb : b ∈ edgeFlippedSet c) :
    (eoPairWord a b).length ≤ 5 ∧
      edgeFlipCount (wordCubie (eoPairWord a b) * c) = edgeFlipCount c - 2 := by
  obtain ⟨hlen, hspec⟩ := eoPairWord_spec a b hab
  refine ⟨hlen, ?_⟩
  let w := wordCubie (eoPairWord a b)
  have hbridge := toCubie_fastWord (eoPairWord a b)
  have hwL : ∀ j : Fin 12, w.2.left j = Multiplicative.ofAdd 1 ↔
      (w.2.right⁻¹ j = a ∨ w.2.right⁻¹ j = b) := fun j ↦ by
    have h1 : w.2.left j = Multiplicative.ofAdd ((fastWord (eoPairWord a b)).ef j) := by
      dsimp only [w]; rw [← hbridge]; rfl
    have h2 : w.2.right⁻¹ j = (fastWord (eoPairWord a b)).epInv j := by
      dsimp only [w]; rw [← hbridge]; rfl
    rw [h1, h2, EmbeddingLike.apply_eq_iff_eq]; exact hspec j
  have hset : edgeFlippedSet (w * c) = (edgeFlippedSet c \ {a, b}).image w.2.right := by
    ext j
    simp only [edgeFlippedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Prod.snd_mul,
      TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.smul_def, mul_zmod2_eq_one_iff]
    simp only [edgeFlippedSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases (hwL j).mp h1 with hka | hkb
        · exact absurd (hka ▸ ha) h2
        · exact absurd (hkb ▸ hb) h2
      · refine ⟨w.2.right⁻¹ j, ⟨h2, fun hmem ↦ h1 ((hwL j).mpr hmem)⟩, by simp⟩
    · rintro ⟨k, ⟨hkC, hkn⟩, rfl⟩
      have hself : w.2.right⁻¹ (w.2.right k) = k := by simp
      exact Or.inr ⟨fun h ↦ hkn (hself ▸ (hwL _).mp h), hself.symm ▸ hkC⟩
  have hab_sub : {a, b} ⊆ edgeFlippedSet c := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [edgeFlipCount, hset, Finset.card_image_of_injective _ w.2.right.injective,
    Finset.card_sdiff_of_subset hab_sub, Finset.card_pair hab.ne]
  rfl

private lemma stage1_pairs (k : ℕ) :
    ∀ c : CubieGroup, IsValidCubology c → edgeFlipCount c ≤ 2 * k →
      ∃ w : List RubiksGen, w.length ≤ 5 * k ∧
        IsValidCubology (wordCubie w * c) ∧ (wordCubie w * c).2.left = 1 := by
  induction k with
  | zero =>
    intro c hc hle
    exact ⟨[], by simp, by simpa using hc,
      by simpa using edge_left_eq_one_of_edgeFlipCount_eq_zero (by omega)⟩
  | succ k ih =>
    intro c hc hle
    by_cases h0 : edgeFlipCount c = 0
    · exact ⟨[], by simp, by simpa using hc,
        by simpa using edge_left_eq_one_of_edgeFlipCount_eq_zero h0⟩
    · have hev := edgeFlipCount_even_of_isValidCubology hc
      have hge2 : 2 ≤ edgeFlipCount c := by rcases hev with ⟨m, hm⟩; omega
      have hne1 : (edgeFlippedSet c).Nonempty :=
        Finset.card_pos.mp (by change 0 < edgeFlipCount c; omega)
      let a := (edgeFlippedSet c).min' hne1
      have ha : a ∈ edgeFlippedSet c := Finset.min'_mem _ hne1
      have hne2 : ((edgeFlippedSet c).erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha]
        change 0 < edgeFlipCount c - 1; omega
      let b := ((edgeFlippedSet c).erase a).min' hne2
      have hb_er : b ∈ (edgeFlippedSet c).erase a := Finset.min'_mem _ hne2
      have hb : b ∈ edgeFlippedSet c := (Finset.mem_erase.mp hb_er).2
      have hab : a < b := lt_of_le_of_ne (Finset.min'_le _ b hb) (Finset.mem_erase.mp hb_er).1.symm
      obtain ⟨hlen1, hcnt⟩ := stage1_pair_step hab ha hb
      let w₁ := eoPairWord a b
      let c₁ := wordCubie w₁ * c
      have hle₁ : edgeFlipCount c₁ ≤ 2 * k := by
        change edgeFlipCount (wordCubie w₁ * c) ≤ 2 * k; rw [hcnt]; omega
      obtain ⟨w₂, hlen2, hc₂, he₂⟩ := ih c₁ (isValidCubology_wordCubie_mul hc) hle₁
      refine ⟨w₂ ++ w₁, ?_, ?_, ?_⟩
      · rw [List.length_append]
        change w₂.length + (eoPairWord a b).length ≤ 5 * (k + 1); omega
      · simpa [c₁, mul_assoc] using hc₂
      · simpa [c₁, mul_assoc] using he₂

private lemma stage1 (c : CubieGroup) (hc : IsValidCubology c) :
    ∃ w : List RubiksGen, w.length ≤ 21 ∧
      IsValidCubology (wordCubie w * c) ∧ (wordCubie w * c).2.left = 1 := by
  by_cases hgt : 8 < edgeFlipCount c
  · obtain ⟨m, hm⟩ := stage1_reduce_le_eight hc hgt
    let c₁ := genCubie m * c
    have hc₁ : IsValidCubology c₁ := by
      simpa [c₁, wordCubie_cons, wordCubie_nil] using isValidCubology_wordCubie_mul (u := [m]) hc
    obtain ⟨w₂, hlen2, hc₂, he₂⟩ := stage1_pairs 4 c₁ hc₁ (by simpa [c₁] using hm)
    refine ⟨w₂ ++ [m], ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton]; omega
    · simpa [c₁, mul_assoc, wordCubie_def] using hc₂
    · simpa [c₁, mul_assoc, wordCubie_def] using he₂
  · obtain ⟨w, hlen, hcv, hev⟩ := stage1_pairs 4 c hc (by omega)
    exact ⟨w, by omega, hcv, hev⟩

/-! ### 4. Stage 2: Solving All Corners (`≤ 52` Moves) -/

private def dCorner4Word (slot : Fin 8) (tw : ZMod 3) : List RubiksGen :=
  match slot.1, tw.val with
  | 0, 0 => [mR2, mUp] | 0, 1 => [mRp, mU, mR] | 0, 2 => [mRp] | 1, 0 => [mR2] | 1, 1 => [mDp, mR]
  | 1, 2 => [mRp, mU] | 2, 0 => [mR2, mU] | 2, 1 => [mRp, mUp, mL] | 2, 2 => [mRp, mU2]
  | 3, 0 => [mF2] | 3, 1 => [mD, mL] | 3, 2 => [mRp, mUp] | 4, 0 => [] | 4, 1 => [mDp, mRp]
  | 4, 2 => [mR, mD] | 5, 0 => [mD] | 5, 1 => [mRp, mUp, mLp] | 5, 2 => [mRp, mF2] | 6, 0 => [mD2]
  | 6, 1 => [mD, mLp] | 6, 2 => [mR, mDp] | 7, 0 => [mDp] | 7, 1 => [mRp, mU, mRp] | 7, 2 => [mR]
  | _, _ => []

private def dCorner5Word (slot : Fin 8) (tw : ZMod 3) : List RubiksGen :=
  match slot.1, tw.val with
  | 0, 0 => [mL2, mU2] | 0, 1 => [mL, mU] | 0, 2 => [mRp, mD, mB2, mR] | 1, 0 => [mL2, mUp]
  | 1, 1 => [mLp, mB2] | 1, 2 => [mRp, mLp, mD, mR] | 2, 0 => [mL2] | 2, 1 => [mL, mUp]
  | 2, 2 => [mL2, mU, mL] | 3, 0 => [mL2, mU] | 3, 1 => [mL] | 3, 2 => [mL, mUp, mLp] | 5, 0 => []
  | 5, 1 => [mL, mUp, mL2] | 5, 2 => [mL2, mU, mLp] | 6, 0 => [mRp, mD, mR] | 6, 1 => [mLp]
  | 6, 2 => [mL, mUp, mL] | 7, 0 => [mL2, mB2] | 7, 1 => [mL, mUp, mB2] | 7, 2 => [mRp, mDp, mR]
  | _, _ => []

private def dCorner6Word (slot : Fin 8) (tw : ZMod 3) : List RubiksGen :=
  match slot.1, tw.val with
  | 0, 0 => [mB2, mUp] | 0, 1 => [mLp, mU, mL, mU2] | 0, 2 => [mRp, mB2, mR] | 1, 0 => [mB2]
  | 1, 1 => [mD, mR, mDp] | 1, 2 => [mLp, mUp, mL] | 2, 0 => [mB2, mU] | 2, 1 => [mLp, mU, mL]
  | 2, 2 => [mRp, mB2, mR, mU2] | 3, 0 => [mB2, mU2] | 3, 1 => [mDp, mL, mD]
  | 3, 2 => [mRp, mB2, mR, mUp] | 6, 0 => [] | 6, 1 => [mD, mR, mDp, mB2]
  | 6, 2 => [mLp, mUp, mL, mB2] | 7, 0 => [mF2, mD, mF2] | 7, 1 => [mDp, mLp, mD]
  | 7, 2 => [mRp, mU2, mB2, mRp]
  | _, _ => []

private def dCorner7Word (slot : Fin 8) (tw : ZMod 3) : List RubiksGen :=
  match slot.1, tw.val with
  | 0, 0 => [mRp, mU2, mRp, mU2, mR, mU2] | 0, 1 => [mR, mU2, mRp, mU] | 0, 2 => [mR, mUp, mRp, mUp]
  | 1, 0 => [mR2, mU, mR2, mUp, mR2] | 1, 1 => [mR, mU2, mRp, mU2] | 1, 2 => [mR, mUp, mRp]
  | 2, 0 => [mRp, mU2, mRp, mU2, mR] | 2, 1 => [mR, mU, mRp] | 2, 2 => [mR, mUp, mRp, mU]
  | 3, 0 => [mRp, mU2, mRp, mU2, mR, mU] | 3, 1 => [mR, mU2, mRp] | 3, 2 => [mR, mUp, mRp, mU2]
  | 7, 0 => [] | 7, 1 => [mRp, mUp, mR2, mUp, mR, mU2, mR]
  | 7, 2 => [mRp, mUp, mR, mU, mR2, mU, mRp]
  | _, _ => []

private def uPermWord (p₀ p₁ p₂ p₃ : Fin 4) : List RubiksGen :=
  match p₀.1, p₁.1, p₂.1, p₃.1 with
  | 0, 1, 2, 3 => [] | 0, 1, 3, 2 => [mUp, mUp, mLp, mU, mR, mUp, mL, mU, mRp]
  | 0, 2, 1, 3 => [mU, mR, mUp, mLp, mU, mRp, mUp, mL, mU]
  | 0, 2, 3, 1 => [mUp, mR, mUp, mLp, mU, mRp, mUp, mL, mU, mUp]
  | 0, 3, 1, 2 => [mU2, mR, mUp, mLp, mU, mRp, mUp, mL, mU, mU2]
  | 0, 3, 2, 1 => [mUp, mR, mUp, mLp, mU, mRp, mUp, mL, mU, mU2, mUp, mLp, mU, mR, mUp, mL, mU, mRp]
  | 1, 0, 2, 3 => [mU2, mR, mUp, mLp, mU, mRp, mUp, mL, mU, mUp]
  | 1, 0, 3, 2 => [mUp, mLp, mU, mR, mUp, mL, mU, mRp, mU2, mR, mUp, mLp, mU, mRp, mUp, mL, mU]
  | 1, 2, 0, 3 => [mR, mUp, mLp, mU, mRp, mUp, mL, mU, mU2] | 1, 2, 3, 0 => [mU]
  | 1, 3, 0, 2 => [mUp, mR, mUp, mLp, mU, mRp, mUp, mL, mU]
  | 1, 3, 2, 0 => [mUp, mLp, mU, mR, mUp, mL, mU, mRp]
  | 2, 0, 1, 3 => [mU2, mUp, mLp, mU, mR, mUp, mL, mU, mRp]
  | 2, 0, 3, 1 => [mUp, mLp, mU, mR, mUp, mL, mU, mRp, mU]
  | 2, 1, 0, 3 => [mUp, mLp, mU, mR, mUp, mL, mU, mRp, mU, mUp, mLp, mU, mR, mUp, mL, mU, mRp]
  | 2, 1, 3, 0 => [mU2, mR, mUp, mLp, mU, mRp, mUp, mL, mU] | 2, 3, 0, 1 => [mU2]
  | 2, 3, 1, 0 => [mR, mUp, mLp, mU, mRp, mUp, mL, mU, mUp] | 3, 0, 1, 2 => [mUp]
  | 3, 0, 2, 1 => [mR, mUp, mLp, mU, mRp, mUp, mL, mU]
  | 3, 1, 0, 2 => [mUp, mLp, mU, mR, mUp, mL, mU, mRp, mU2]
  | 3, 1, 2, 0 => [mUp, mR, mUp, mLp, mU, mRp, mUp, mL, mU, mU2]
  | 3, 2, 0, 1 => [mU, mUp, mLp, mU, mR, mUp, mL, mU, mRp]
  | 3, 2, 1, 0 => [mR, mUp, mLp, mU, mRp, mUp, mL, mU, mU2, mUp, mLp, mU, mR, mUp, mL, mU, mRp]
  | _, _, _, _ => []

private def uTwistWord (t₀ t₁ t₂ : ZMod 3) : List RubiksGen :=
  match t₀.val, t₁.val, t₂.val with
  | 0, 0, 0 => [] | 0, 0, 1 => [mR, mU, mRp, mU, mR, mU2, mRp, mLp, mUp, mL, mUp, mLp, mU2, mL]
  | 0, 0, 2 => [mLp, mU2, mL, mU, mLp, mU, mL, mR, mU2, mRp, mUp, mR, mUp, mRp]
  | 0, 1, 0 => [mRp, mUp, mR, mUp, mRp, mU2, mR, mLp, mU2, mL, mU, mLp, mU, mL]
  | 0, 1, 1 => [mU, mRp, mU2, mR, mU, mRp, mU, mR, mUp, mR, mU, mRp, mU, mR, mU2, mRp]
  | 0, 1, 2 => [mRp, mU2, mR, mU, mRp, mU, mR, mR, mU2, mRp, mUp, mR, mUp, mRp]
  | 0, 2, 0 => [mLp, mUp, mL, mUp, mLp, mU2, mL, mRp, mU2, mR, mU, mRp, mU, mR]
  | 0, 2, 1 => [mR, mU, mRp, mU, mR, mU2, mRp, mRp, mUp, mR, mUp, mRp, mU2, mR]
  | 0, 2, 2 => [mR, mU2, mRp, mUp, mR, mUp, mRp, mU, mRp, mUp, mR, mUp, mRp, mU2, mR, mUp]
  | 1, 0, 0 => [mRp, mUp, mR, mUp, mRp, mU2, mR, mR, mU, mRp, mU, mR, mU2, mRp]
  | 1, 0, 1 => [mRp, mU2, mR, mU, mRp, mU, mR, mLp, mU2, mL, mU, mLp, mU, mL]
  | 1, 0, 2 => [mU, mRp, mU2, mR, mU, mRp, mU, mR, mUp, mR, mU2, mRp, mUp, mR, mUp, mRp]
  | 1, 1, 0 => [mR, mU, mRp, mU, mR, mU2, mRp, mU, mRp, mU2, mR, mU, mRp, mU, mR, mUp]
  | 1, 1, 1 => [mLp, mU2, mL, mU, mLp, mU, mL, mRp, mU2, mR, mU, mRp, mU, mR]
  | 1, 1, 2 => [mR, mU, mRp, mU, mR, mU2, mR2, mU2, mR, mU, mRp, mU, mR]
  | 1, 2, 0 => [mLp, mUp, mL, mUp, mLp, mU2, mL, mR, mU, mRp, mU, mR, mU2, mRp]
  | 1, 2, 1 => [mR, mU2, mRp, mUp, mR, mUp, mRp, mR, mU2, mRp, mUp, mR, mUp, mRp]
  | 1, 2, 2 => [mR, mU, mRp, mU, mR, mU2, mRp, mLp, mU2, mL, mU, mLp, mU, mL]
  | 2, 0, 0 => [mR, mU2, mRp, mUp, mR, mUp, mRp, mRp, mU2, mR, mU, mRp, mU, mR]
  | 2, 0, 1 => [mR, mU, mRp, mU, mR, mU2, mRp, mU, mRp, mUp, mR, mUp, mRp, mU2, mR, mUp]
  | 2, 0, 2 => [mLp, mUp, mL, mUp, mLp, mU2, mL, mRp, mUp, mR, mUp, mRp, mU2, mR]
  | 2, 1, 0 => [mR, mU2, mRp, mUp, mR, mUp, mRp, mLp, mU2, mL, mU, mLp, mU, mL]
  | 2, 1, 1 => [mLp, mUp, mL, mUp, mLp, mU2, mL, mR, mU2, mRp, mUp, mR, mUp, mRp]
  | 2, 1, 2 => [mR, mU, mRp, mU, mR, mU2, mRp, mR, mU, mRp, mU, mR, mU2, mRp]
  | 2, 2, 0 => [mU, mRp, mUp, mR, mUp, mRp, mU2, mR, mUp, mR, mU2, mRp, mUp, mR, mUp, mRp]
  | 2, 2, 1 => [mRp, mUp, mR, mUp, mRp, mU2, mR2, mU2, mRp, mUp, mR, mUp, mRp]
  | 2, 2, 2 => [mRp, mUp, mR, mUp, mRp, mU2, mR, mLp, mUp, mL, mUp, mLp, mU2, mL]
  | _, _, _ => []

private lemma dCorner4Word_spec (slot : Fin 8) (tw : ZMod 3) :
    (dCorner4Word slot tw).length ≤ 3 ∧ (fastWord (dCorner4Word slot tw)).ef = (fun _ ↦ 0) ∧
      (fastWord (dCorner4Word slot tw)).cp slot = 4 ∧
      (fastWord (dCorner4Word slot tw)).ct 4 = -tw := by
  revert slot tw; decide

private lemma dCorner5Word_spec (slot : Fin 8) (tw : ZMod 3) (h4 : slot ≠ 4) :
    (dCorner5Word slot tw).length ≤ 4 ∧ (fastWord (dCorner5Word slot tw)).ef = (fun _ ↦ 0) ∧
      (fastWord (dCorner5Word slot tw)).cp 4 = 4 ∧ (fastWord (dCorner5Word slot tw)).ct 4 = 0 ∧
      (fastWord (dCorner5Word slot tw)).cp slot = 5 ∧
      (fastWord (dCorner5Word slot tw)).ct 5 = -tw := by
  revert slot tw h4; decide

private lemma dCorner6Word_spec (slot : Fin 8) (tw : ZMod 3) (h4 : slot ≠ 4) (h5 : slot ≠ 5) :
    (dCorner6Word slot tw).length ≤ 4 ∧ (fastWord (dCorner6Word slot tw)).ef = (fun _ ↦ 0) ∧
      (fastWord (dCorner6Word slot tw)).cp 4 = 4 ∧ (fastWord (dCorner6Word slot tw)).ct 4 = 0 ∧
      (fastWord (dCorner6Word slot tw)).cp 5 = 5 ∧ (fastWord (dCorner6Word slot tw)).ct 5 = 0 ∧
      (fastWord (dCorner6Word slot tw)).cp slot = 6 ∧
      (fastWord (dCorner6Word slot tw)).ct 6 = -tw := by
  revert slot tw h4 h5; decide

private lemma dCorner7Word_spec (slot : Fin 8) (tw : ZMod 3)
    (h4 : slot ≠ 4) (h5 : slot ≠ 5) (h6 : slot ≠ 6) :
    (dCorner7Word slot tw).length ≤ 7 ∧ (fastWord (dCorner7Word slot tw)).ef = (fun _ ↦ 0) ∧
      (fastWord (dCorner7Word slot tw)).cp 4 = 4 ∧ (fastWord (dCorner7Word slot tw)).ct 4 = 0 ∧
      (fastWord (dCorner7Word slot tw)).cp 5 = 5 ∧ (fastWord (dCorner7Word slot tw)).ct 5 = 0 ∧
      (fastWord (dCorner7Word slot tw)).cp 6 = 6 ∧ (fastWord (dCorner7Word slot tw)).ct 6 = 0 ∧
      (fastWord (dCorner7Word slot tw)).cp slot = 7 ∧
      (fastWord (dCorner7Word slot tw)).ct 7 = -tw := by
  revert slot tw h4 h5 h6; decide

private lemma uPermWord_spec (p₀ p₁ p₂ p₃ : Fin 4)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    (uPermWord p₀ p₁ p₂ p₃).length ≤ 18 ∧ (fastWord (uPermWord p₀ p₁ p₂ p₃)).ef = (fun _ ↦ 0) ∧
      (∀ i : Fin 8, 4 ≤ i.1 → (fastWord (uPermWord p₀ p₁ p₂ p₃)).cp i = i ∧
        (fastWord (uPermWord p₀ p₁ p₂ p₃)).ct i = 0) ∧
      (fastWord (uPermWord p₀ p₁ p₂ p₃)).cp ⟨p₀.1, by omega⟩ = 0 ∧
      (fastWord (uPermWord p₀ p₁ p₂ p₃)).cp ⟨p₁.1, by omega⟩ = 1 ∧
      (fastWord (uPermWord p₀ p₁ p₂ p₃)).cp ⟨p₂.1, by omega⟩ = 2 ∧
      (fastWord (uPermWord p₀ p₁ p₂ p₃)).cp ⟨p₃.1, by omega⟩ = 3 := by
  revert h01 h02 h03 h12 h13 h23 p₁ p₂ p₃; fin_cases p₀ <;> decide

private lemma uTwistWord_spec (t₀ t₁ t₂ : ZMod 3) :
    (uTwistWord t₀ t₁ t₂).length ≤ 16 ∧ (fastWord (uTwistWord t₀ t₁ t₂)).ef = (fun _ ↦ 0) ∧
      (∀ i : Fin 8, (fastWord (uTwistWord t₀ t₁ t₂)).cp i = i) ∧
      (fastWord (uTwistWord t₀ t₁ t₂)).ct 0 = -t₀ ∧ (fastWord (uTwistWord t₀ t₁ t₂)).ct 1 = -t₁ ∧
      (fastWord (uTwistWord t₀ t₁ t₂)).ct 2 = -t₂ ∧
      (fastWord (uTwistWord t₀ t₁ t₂)).ct 3 = t₀ + t₁ + t₂ ∧
      (∀ i : Fin 8, 4 ≤ i.1 → (fastWord (uTwistWord t₀ t₁ t₂)).ct i = 0) := by
  revert t₀ t₁ t₂; decide

private lemma mul_preserve_edge_left {w c : CubieGroup} (hw : w.2.left = 1) (hc : c.2.left = 1) :
    (w * c).2.left = 1 := by
  funext j; simp [TauCeti.PermutationWreathProduct.mul_left, hw, hc]

private lemma mul_preserve_corner {w c : CubieGroup} {i : Fin 8}
    (hw : w.1.right i = i ∧ w.1.left i = 1) (hc : c.1.right i = i ∧ c.1.left i = 1) :
    (w * c).1.right i = i ∧ (w * c).1.left i = 1 := by
  refine ⟨by simp [hc.1, hw.1], ?_⟩
  have hinv : w.1.right⁻¹ i = i := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hw.1.symm
  simp [TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.smul_def, hinv, hw.2, hc.2]

private lemma mul_solve_corner {w c : CubieGroup} {k : Fin 8}
    (hperm : w.1.right (c.1.right k) = k)
    (htw : Multiplicative.toAdd (w.1.left k) = -Multiplicative.toAdd (c.1.left (c.1.right k))) :
    (w * c).1.right k = k ∧ (w * c).1.left k = 1 := by
  refine ⟨by simp [hperm], ?_⟩
  have hinv : w.1.right⁻¹ k = c.1.right k := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hperm.symm
  simp only [Prod.fst_mul, TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.smul_def, hinv]
  rw [← ofAdd_toAdd (w.1.left k), ← ofAdd_toAdd (c.1.left (c.1.right k)), htw, ← ofAdd_add,
    neg_add_cancel, ofAdd_zero]

private lemma fastWord_ef_zero_iff {u : List RubiksGen} :
    (fastWord u).ef = (fun _ ↦ 0) → (wordCubie u).2.left = 1 := by
  intro hef; rw [← toCubie_fastWord u]; funext j
  change Multiplicative.ofAdd ((fastWord u).ef j) = 1; rw [hef]; rfl

private lemma fastWord_corner_fix {u : List RubiksGen} {i : Fin 8}
    (hcp : (fastWord u).cp i = i) (hct : (fastWord u).ct i = 0) :
    (wordCubie u).1.right i = i ∧ (wordCubie u).1.left i = 1 := by
  rw [← toCubie_fastWord u]; refine ⟨hcp, ?_⟩
  change Multiplicative.ofAdd ((fastWord u).ct i) = 1; rw [hct]; rfl

private lemma dCorner_step {c : CubieGroup} (hc : IsValidCubology c) (he : c.2.left = 1)
    {k : Fin 8} (hfix : ∀ j : Fin 8, 4 ≤ j.1 → j.1 < k.1 → c.1.right j = j ∧ c.1.left j = 1)
    {u : List RubiksGen} (hef : (fastWord u).ef = (fun _ ↦ 0))
    (hprev : ∀ j : Fin 8, 4 ≤ j.1 → j.1 < k.1 →
      (fastWord u).cp j = j ∧ (fastWord u).ct j = 0)
    (hcp : (fastWord u).cp (c.1.right k) = k)
    (hct : (fastWord u).ct k = -Multiplicative.toAdd (c.1.left (c.1.right k))) :
    IsValidCubology (wordCubie u * c) ∧ (wordCubie u * c).2.left = 1 ∧
      (∀ j : Fin 8, 4 ≤ j.1 → j.1 ≤ k.1 →
        (wordCubie u * c).1.right j = j ∧ (wordCubie u * c).1.left j = 1) := by
  have hk' : (wordCubie u * c).1.right k = k ∧ (wordCubie u * c).1.left k = 1 := by
    refine mul_solve_corner ?_ ?_ <;> rw [← toCubie_fastWord u] <;> assumption
  refine ⟨isValidCubology_wordCubie_mul hc,
    mul_preserve_edge_left (fastWord_ef_zero_iff hef) he, fun j hj4 hjk ↦ ?_⟩
  rcases eq_or_lt_of_le hjk with hjeq | hjlt
  · have : j = k := Fin.ext hjeq; subst this; exact hk'
  · exact mul_preserve_corner
      (fastWord_corner_fix (hprev j hj4 hjlt).1 (hprev j hj4 hjlt).2) (hfix j hj4 hjlt)

private lemma stage2_dCorner4 (c : CubieGroup) (hc : IsValidCubology c) (he : c.2.left = 1) :
    ∃ w : List RubiksGen, w.length ≤ 3 ∧ IsValidCubology (wordCubie w * c) ∧
      (wordCubie w * c).2.left = 1 ∧
      (∀ j : Fin 8, 4 ≤ j.1 → j.1 ≤ 4 →
        (wordCubie w * c).1.right j = j ∧ (wordCubie w * c).1.left j = 1) := by
  let u4 := dCorner4Word (c.1.right 4) (Multiplicative.toAdd (c.1.left (c.1.right 4)))
  obtain ⟨hl4, hef4, hcp4, hct4⟩ := dCorner4Word_spec (c.1.right 4) _
  obtain ⟨hv4, he4, hf4⟩ := dCorner_step hc he (k := 4) (fun j hj4 hjlt ↦ by omega)
    hef4 (fun j hj4 hjlt ↦ by omega) hcp4 hct4
  exact ⟨u4, hl4, hv4, he4, hf4⟩

private lemma stage2_dCorner5 (c : CubieGroup) (hc : IsValidCubology c) (he : c.2.left = 1)
    (hfix : ∀ j : Fin 8, 4 ≤ j.1 → j.1 ≤ 4 → c.1.right j = j ∧ c.1.left j = 1) :
    ∃ w : List RubiksGen, w.length ≤ 4 ∧ IsValidCubology (wordCubie w * c) ∧
      (wordCubie w * c).2.left = 1 ∧
      (∀ j : Fin 8, 4 ≤ j.1 → j.1 ≤ 5 →
        (wordCubie w * c).1.right j = j ∧ (wordCubie w * c).1.left j = 1) := by
  have hs5 : c.1.right 5 ≠ 4 := fun h ↦ by
    have : (5 : Fin 8) = 4 := c.1.right.injective (h.trans (hfix 4 (by omega) (by omega)).1.symm)
    contradiction
  let u5 := dCorner5Word (c.1.right 5) (Multiplicative.toAdd (c.1.left (c.1.right 5)))
  obtain ⟨hl5, hef5, h5_4p, h5_4t, hcp5, hct5⟩ := dCorner5Word_spec (c.1.right 5) _ hs5
  obtain ⟨hv5, he5, hf5⟩ := dCorner_step hc he (k := 5)
    (fun j hj4 hjlt ↦ hfix j hj4 (by omega)) hef5
    (fun j hj4 hjlt ↦ by
      have hj : j = 4 := Fin.ext (by omega)
      subst hj; exact ⟨h5_4p, h5_4t⟩) hcp5 hct5
  exact ⟨u5, hl5, hv5, he5, hf5⟩

private lemma stage2_dCorner6 (c : CubieGroup) (hc : IsValidCubology c) (he : c.2.left = 1)
    (hfix : ∀ j : Fin 8, 4 ≤ j.1 → j.1 ≤ 5 → c.1.right j = j ∧ c.1.left j = 1) :
    ∃ w : List RubiksGen, w.length ≤ 4 ∧ IsValidCubology (wordCubie w * c) ∧
      (wordCubie w * c).2.left = 1 ∧
      (∀ j : Fin 8, 4 ≤ j.1 → j.1 ≤ 6 →
        (wordCubie w * c).1.right j = j ∧ (wordCubie w * c).1.left j = 1) := by
  have hs6_4 : c.1.right 6 ≠ 4 := fun h ↦ by
    have : (6 : Fin 8) = 4 := c.1.right.injective (h.trans (hfix 4 (by omega) (by omega)).1.symm)
    contradiction
  have hs6_5 : c.1.right 6 ≠ 5 := fun h ↦ by
    have : (6 : Fin 8) = 5 := c.1.right.injective (h.trans (hfix 5 (by omega) (by omega)).1.symm)
    contradiction
  let u6 := dCorner6Word (c.1.right 6) (Multiplicative.toAdd (c.1.left (c.1.right 6)))
  obtain ⟨hl6, hef6, h6_4p, h6_4t, h6_5p, h6_5t, hcp6, hct6⟩ :=
    dCorner6Word_spec (c.1.right 6) _ hs6_4 hs6_5
  obtain ⟨hv6, he6, hf6⟩ := dCorner_step hc he (k := 6)
    (fun j hj4 hjlt ↦ hfix j hj4 (by omega)) hef6
    (fun j hj4 hjlt ↦ by
      have hj : j = 4 ∨ j = 5 := by simp only [Fin.ext_iff]; omega
      rcases hj with rfl | rfl
      · exact ⟨h6_4p, h6_4t⟩
      · exact ⟨h6_5p, h6_5t⟩) hcp6 hct6
  exact ⟨u6, hl6, hv6, he6, hf6⟩

private lemma stage2_dCorner7 (c : CubieGroup) (hc : IsValidCubology c) (he : c.2.left = 1)
    (hfix : ∀ j : Fin 8, 4 ≤ j.1 → j.1 ≤ 6 → c.1.right j = j ∧ c.1.left j = 1) :
    ∃ w : List RubiksGen, w.length ≤ 7 ∧ IsValidCubology (wordCubie w * c) ∧
      (wordCubie w * c).2.left = 1 ∧
      (∀ j : Fin 8, 4 ≤ j.1 → j.1 ≤ 7 →
        (wordCubie w * c).1.right j = j ∧ (wordCubie w * c).1.left j = 1) := by
  have hs7_4 : c.1.right 7 ≠ 4 := fun h ↦ by
    have : (7 : Fin 8) = 4 := c.1.right.injective (h.trans (hfix 4 (by omega) (by omega)).1.symm)
    contradiction
  have hs7_5 : c.1.right 7 ≠ 5 := fun h ↦ by
    have : (7 : Fin 8) = 5 := c.1.right.injective (h.trans (hfix 5 (by omega) (by omega)).1.symm)
    contradiction
  have hs7_6 : c.1.right 7 ≠ 6 := fun h ↦ by
    have : (7 : Fin 8) = 6 := c.1.right.injective (h.trans (hfix 6 (by omega) (by omega)).1.symm)
    contradiction
  let u7 := dCorner7Word (c.1.right 7) (Multiplicative.toAdd (c.1.left (c.1.right 7)))
  obtain ⟨hl7, hef7, h7_4p, h7_4t, h7_5p, h7_5t, h7_6p, h7_6t, hcp7, hct7⟩ :=
    dCorner7Word_spec (c.1.right 7) _ hs7_4 hs7_5 hs7_6
  obtain ⟨hv7, he7, hf7⟩ := dCorner_step hc he (k := 7)
    (fun j hj4 hjlt ↦ hfix j hj4 (by omega)) hef7
    (fun j hj4 hjlt ↦ by
      have hj : j = 4 ∨ j = 5 ∨ j = 6 := by simp only [Fin.ext_iff]; omega
      rcases hj with rfl | rfl | rfl
      · exact ⟨h7_4p, h7_4t⟩
      · exact ⟨h7_5p, h7_5t⟩
      · exact ⟨h7_6p, h7_6t⟩)
    hcp7 hct7
  exact ⟨u7, hl7, hv7, he7, hf7⟩

private lemma stage2_dCorners (c : CubieGroup) (hc : IsValidCubology c) (he : c.2.left = 1) :
    ∃ w : List RubiksGen, w.length ≤ 18 ∧ IsValidCubology (wordCubie w * c) ∧
      (wordCubie w * c).2.left = 1 ∧
      (∀ i : Fin 8, 4 ≤ i.1 →
        (wordCubie w * c).1.right i = i ∧ (wordCubie w * c).1.left i = 1) := by
  obtain ⟨u4, hl4, hv4, he4, hf4⟩ := stage2_dCorner4 c hc he
  obtain ⟨u5, hl5, hv5, he5, hf5⟩ := stage2_dCorner5 (wordCubie u4 * c) hv4 he4 hf4
  obtain ⟨u6, hl6, hv6, he6, hf6⟩ :=
    stage2_dCorner6 (wordCubie u5 * (wordCubie u4 * c)) hv5 he5 hf5
  obtain ⟨u7, hl7, hv7, he7, hf7⟩ :=
    stage2_dCorner7 (wordCubie u6 * (wordCubie u5 * (wordCubie u4 * c))) hv6 he6 hf6
  have hmul : wordCubie (u7 ++ u6 ++ u5 ++ u4) * c =
      wordCubie u7 * (wordCubie u6 * (wordCubie u5 * (wordCubie u4 * c))) := by
    rw [wordCubie_append, wordCubie_append, wordCubie_append, mul_assoc, mul_assoc, mul_assoc]
  refine ⟨u7 ++ u6 ++ u5 ++ u4, ?_, by rwa [hmul], by rwa [hmul], fun i hi ↦ ?_⟩
  · simp only [List.length_append]; omega
  · rw [hmul]; exact hf7 i hi (by omega)

private lemma stage2 (c : CubieGroup) (hc : IsValidCubology c) (he : c.2.left = 1) :
    ∃ w : List RubiksGen, w.length ≤ 52 ∧ IsValidCubology (wordCubie w * c) ∧
      (wordCubie w * c).1 = 1 ∧ (wordCubie w * c).2.left = 1 := by
  obtain ⟨wd, hwd_len, hcd_v, hcd_e, hcd_fix⟩ := stage2_dCorners c hc he
  let cd := wordCubie wd * c
  have hlt4 : ∀ j : Fin 4, (cd.1.right ⟨j.1, by omega⟩).1 < 4 := by
    intro j; by_contra hge; push Not at hge
    have hinj := cd.1.right.injective (hcd_fix _ hge).1.symm
    have hval := congrArg Fin.val hinj; dsimp at hval; omega
  let p₀ : Fin 4 := ⟨(cd.1.right 0).1, hlt4 0⟩; let p₁ : Fin 4 := ⟨(cd.1.right 1).1, hlt4 1⟩
  let p₂ : Fin 4 := ⟨(cd.1.right 2).1, hlt4 2⟩; let p₃ : Fin 4 := ⟨(cd.1.right 3).1, hlt4 3⟩
  have hne : ∀ a b : Fin 4, a ≠ b →
      (⟨(cd.1.right ⟨a.1, by omega⟩).1, hlt4 a⟩ : Fin 4) ≠
        ⟨(cd.1.right ⟨b.1, by omega⟩).1, hlt4 b⟩ := fun a b hab h ↦ hab <| Fin.ext <| by
    have hv : cd.1.right ⟨a.1, by omega⟩ = cd.1.right ⟨b.1, by omega⟩ :=
      Fin.ext (by simpa using congrArg Fin.val h)
    simpa using congrArg Fin.val (cd.1.right.injective hv)
  let up := uPermWord p₀ p₁ p₂ p₃
  obtain ⟨hlp, hefp, hfixp, hp0, hp1, hp2, hp3⟩ := uPermWord_spec p₀ p₁ p₂ p₃
    (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide))
    (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))
  let cp := wordCubie up * cd
  have hcp_e : cp.2.left = 1 := mul_preserve_edge_left (fastWord_ef_zero_iff hefp) hcd_e
  have hcp_d : ∀ i : Fin 8, 4 ≤ i.1 → cp.1.right i = i ∧ cp.1.left i = 1 := fun i hi ↦
    mul_preserve_corner (fastWord_corner_fix (hfixp i hi).1 (hfixp i hi).2) (hcd_fix i hi)
  have hcp_perm : cp.1.right = 1 := by
    ext i; have hbridge := toCubie_fastWord up
    fin_cases i
    · change ((wordCubie up).1.right (cd.1.right 0)).1 = 0
      rw [show cd.1.right 0 = ⟨p₀.1, by omega⟩ from Fin.ext rfl, ← hbridge]
      exact congrArg Fin.val hp0
    · change ((wordCubie up).1.right (cd.1.right 1)).1 = 1
      rw [show cd.1.right 1 = ⟨p₁.1, by omega⟩ from Fin.ext rfl, ← hbridge]
      exact congrArg Fin.val hp1
    · change ((wordCubie up).1.right (cd.1.right 2)).1 = 2
      rw [show cd.1.right 2 = ⟨p₂.1, by omega⟩ from Fin.ext rfl, ← hbridge]
      exact congrArg Fin.val hp2
    · change ((wordCubie up).1.right (cd.1.right 3)).1 = 3
      rw [show cd.1.right 3 = ⟨p₃.1, by omega⟩ from Fin.ext rfl, ← hbridge]
      exact congrArg Fin.val hp3
    · exact congrArg Fin.val (hcp_d 4 (by omega)).1
    · exact congrArg Fin.val (hcp_d 5 (by omega)).1
    · exact congrArg Fin.val (hcp_d 6 (by omega)).1
    · exact congrArg Fin.val (hcp_d 7 (by omega)).1
  let t₀ := Multiplicative.toAdd (cp.1.left 0); let t₁ := Multiplicative.toAdd (cp.1.left 1)
  let t₂ := Multiplicative.toAdd (cp.1.left 2); let t₃ := Multiplicative.toAdd (cp.1.left 3)
  have ht3 : t₃ = -(t₀ + t₁ + t₂) := by
    have hsum := ((isValidCubology_def cp).mp (isValidCubology_wordCubie_mul hcd_v)).2.1
    rw [cornerTwistSum_def, Fin.sum_univ_eight] at hsum
    have h47 : ∀ i : Fin 8, 4 ≤ i.1 → Multiplicative.toAdd (cp.1.left i) = 0 := fun i hi ↦ by
      rw [(hcp_d i hi).2]; rfl
    rw [h47 4 (by omega), h47 5 (by omega), h47 6 (by omega), h47 7 (by omega)] at hsum
    change t₀ + t₁ + t₂ + t₃ + 0 + 0 + 0 + 0 = 0 at hsum
    simp only [add_zero] at hsum; exact eq_neg_of_add_eq_zero_right hsum
  let ut := uTwistWord t₀ t₁ t₂
  obtain ⟨hlt, heft, hcpt, ht0, ht1, ht2, ht3w, ht47⟩ := uTwistWord_spec t₀ t₁ t₂
  have hwt_p : (wordCubie ut).1.right = 1 := by
    ext i; rw [← toCubie_fastWord ut]; exact congrArg Fin.val (hcpt i)
  let ct := wordCubie ut * cp
  have hct_1 : ct.1 = 1 := by
    apply SemidirectProduct.ext
    · funext i
      have hinv : (wordCubie ut).1.right⁻¹ i = i := by rw [hwt_p, inv_one, Equiv.Perm.one_apply]
      simp only [ct, Prod.fst_mul, TauCeti.PermutationWreathProduct.mul_left,
        Equiv.Perm.smul_def, hinv, SemidirectProduct.one_left, Pi.one_apply]
      rw [← ofAdd_toAdd ((wordCubie ut).1.left i), ← ofAdd_toAdd (cp.1.left i), ← ofAdd_add]
      have htwi : Multiplicative.toAdd ((wordCubie ut).1.left i) +
          Multiplicative.toAdd (cp.1.left i) = 0 := by
        have hwt_ct : Multiplicative.toAdd ((wordCubie ut).1.left i) = (fastWord ut).ct i := by
          rw [← toCubie_fastWord ut]; rfl
        rw [hwt_ct]
        fin_cases i
        · dsimp; rw [ht0]; change -t₀ + t₀ = 0; ring
        · dsimp; rw [ht1]; change -t₁ + t₁ = 0; ring
        · dsimp; rw [ht2]; change -t₂ + t₂ = 0; ring
        · dsimp; rw [ht3w]; change (t₀ + t₁ + t₂) + t₃ = 0; rw [ht3]; ring
        · dsimp; rw [ht47 4 (by omega), (hcp_d 4 (by omega)).2]; rfl
        · dsimp; rw [ht47 5 (by omega), (hcp_d 5 (by omega)).2]; rfl
        · dsimp; rw [ht47 6 (by omega), (hcp_d 6 (by omega)).2]; rfl
        · dsimp; rw [ht47 7 (by omega), (hcp_d 7 (by omega)).2]; rfl
      rw [htwi, ofAdd_zero]
    · simp [ct, hwt_p, hcp_perm]
  have hmul : wordCubie (ut ++ up ++ wd) * c = ct := by
    rw [wordCubie_append, wordCubie_append, mul_assoc, mul_assoc]
  refine ⟨ut ++ up ++ wd, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    change (uTwistWord t₀ t₁ t₂).length + (uPermWord p₀ p₁ p₂ p₃).length + wd.length ≤ 52; omega
  · rw [hmul]; exact isValidCubology_wordCubie_mul (isValidCubology_wordCubie_mul hcd_v)
  · rw [hmul]; exact hct_1
  · rw [hmul]; exact mul_preserve_edge_left (fastWord_ef_zero_iff heft) hcp_e

/-! ### 5. Stage 3: Edge 3-Cycles and Even Edge Permutations (`≤ 126` Moves) -/

private def edgeStep1Word (a : Fin 12) : List RubiksGen :=
  match a.1 with
  | 0 => [] | 1 => [mU] | 2 => [mU2] | 3 => [mUp] | 4 => [mU, mR] | 5 => [mUp, mLp] | 6 => [mU, mRp]
  | 7 => [mUp, mL] | 8 => [mF2] | 9 => [mU, mR2] | 10 => [mU2, mB2] | 11 => [mUp, mL2]
  | _ => []

private def edgeStep2Word (b : Fin 12) : List RubiksGen :=
  match b.1 with
  | 1 => [mDp, mR2] | 2 => [mD2, mB2] | 3 => [mD, mL2] | 4 => [mDp, mRp] | 5 => [mD, mL]
  | 6 => [mDp, mR] | 7 => [mD, mLp] | 8 => [] | 9 => [mDp] | 10 => [mD2] | 11 => [mD]
  | _ => []

private def edgeStep3Word (c : Fin 12) : Fin 3 × List RubiksGen :=
  match c.1 with
  | 1 => (0, []) | 2 => (2, []) | 3 => (1, []) | 4 => (0, [mR]) | 5 => (1, [mLp]) | 6 => (0, [mRp])
  | 7 => (1, [mL]) | 9 => (0, [mR2]) | 10 => (2, [mB2]) | 11 => (1, [mL2])
  | _ => (0, [])

private def edgeBase3Word (slot : Fin 3) : List RubiksGen :=
  match slot.1 with
  | 0 => [mD, mR2, mDp, mRp, mL, mF2, mR, mLp, mDp, mR2, mDp]
  | 1 => [mDp, mL2, mD, mRp, mL, mF2, mR, mLp, mD, mL2, mD]
  | 2 => [mU, mB2, mU, mR, mLp, mF2, mRp, mL, mU, mB2, mUp]
  | _ => []

private def edgeTargetSlot : Fin 3 → Fin 12
  | 0 => 1 | 1 => 3 | _ => 2

private lemma edgeStep1Word_spec (a : Fin 12) :
    (edgeStep1Word a).length ≤ 2 ∧ (fastWord (edgeStep1Word a)).ef = (fun _ ↦ 0) ∧
      (fastWord (edgeStep1Word a)).ep a = 0 := by revert a; decide

private lemma edgeStep2Word_spec (b : Fin 12) (hb : b ≠ 0) :
    (edgeStep2Word b).length ≤ 2 ∧ (fastWord (edgeStep2Word b)).ef = (fun _ ↦ 0) ∧
      (fastWord (edgeStep2Word b)).ep 0 = 0 ∧ (fastWord (edgeStep2Word b)).ep b = 8 := by
  revert b hb; decide

private lemma edgeStep3Word_spec (c : Fin 12) (hc0 : c ≠ 0) (hc8 : c ≠ 8) :
    (edgeStep3Word c).2.length ≤ 1 ∧ (fastWord (edgeStep3Word c).2).ef = (fun _ ↦ 0) ∧
      (fastWord (edgeStep3Word c).2).ep 0 = 0 ∧ (fastWord (edgeStep3Word c).2).ep 8 = 8 ∧
      (fastWord (edgeStep3Word c).2).ep c = edgeTargetSlot (edgeStep3Word c).1 := by
  revert c hc0 hc8; decide

private lemma edgeBase3Word_spec (slot : Fin 3) :
    (edgeBase3Word slot).length ≤ 11 ∧ (fastWord (edgeBase3Word slot)).ct = (fun _ ↦ 0) ∧
      (∀ i : Fin 8, (fastWord (edgeBase3Word slot)).cp i = i) ∧
      (fastWord (edgeBase3Word slot)).ef = (fun _ ↦ 0) ∧
      (fastWord (edgeBase3Word slot)).ep 0 = 8 ∧
      (fastWord (edgeBase3Word slot)).ep 8 = edgeTargetSlot slot ∧
      (fastWord (edgeBase3Word slot)).ep (edgeTargetSlot slot) = 0 ∧
      (∀ x : Fin 12, x ≠ 0 → x ≠ 8 → x ≠ edgeTargetSlot slot →
        (fastWord (edgeBase3Word slot)).ep x = x) := by
  revert slot; decide

private def edgeThreeCycleSetup (a b c : Fin 12) : Fin 3 × List RubiksGen :=
  let w1 := edgeStep1Word a
  let w2 := edgeStep2Word ((fastWord w1).ep b)
  let p3 := edgeStep3Word ((fastWord w2).ep ((fastWord w1).ep c))
  (p3.1, p3.2 ++ w2 ++ w1)

private def edgeThreeCycleWord (a b c : Fin 12) : List RubiksGen :=
  let (slot, setup) := edgeThreeCycleSetup a b c
  invGenWord setup ++ edgeBase3Word slot ++ setup

private lemma formPerm_three_apply {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (List.formPerm [a, b, c] a = b) ∧ (List.formPerm [a, b, c] b = c) ∧
    (List.formPerm [a, b, c] c = a) ∧
    (∀ x, x ≠ a → x ≠ b → x ≠ c → List.formPerm [a, b, c] x = x) := by
  have hfp : (List.formPerm [a, b, c] : Equiv.Perm α) = Equiv.swap a b * Equiv.swap b c := by
    simp [List.formPerm_cons_cons, List.formPerm_singleton]
  rw [hfp]
  refine ⟨?_, ?_, ?_, fun x hxa hxb hxc ↦ ?_⟩
  · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac]
  · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · simp [Equiv.Perm.mul_apply]
  · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxb hxc,
      Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma wordCubie_edgeThreeCycleWord {a b c : Fin 12}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (edgeThreeCycleWord a b c).length ≤ 21 ∧
      wordCubie (edgeThreeCycleWord a b c) =
        (1, SemidirectProduct.inr (List.formPerm [a, b, c])) := by
  let w1 := edgeStep1Word a; let b1 := (fastWord w1).ep b
  let w2 := edgeStep2Word b1; let c2 := (fastWord w2).ep ((fastWord w1).ep c)
  let slot := (edgeStep3Word c2).1; let w3 := (edgeStep3Word c2).2
  let setup := w3 ++ w2 ++ w1
  obtain ⟨hl1, hef1, hp1a⟩ := edgeStep1Word_spec a
  have hp1_inj : Function.Injective (fastWord w1).ep :=
    (toCubie (fastWord w1) (fastWord_isWF w1)).2.right.injective
  have hb1_ne0 : b1 ≠ 0 := fun h ↦ hab (hp1_inj (by dsimp only [b1] at h; rw [hp1a, h]))
  obtain ⟨hl2, hef2, hp20, hp2b⟩ := edgeStep2Word_spec b1 hb1_ne0
  have hp2_inj : Function.Injective (fastWord w2).ep :=
    (toCubie (fastWord w2) (fastWord_isWF w2)).2.right.injective
  have hc2_ne0 : c2 ≠ 0 := fun h ↦
    hac (hp1_inj ((hp2_inj (h.trans hp20.symm)).trans hp1a.symm)).symm
  have hc2_ne8 : c2 ≠ 8 := fun h ↦
    hbc (hp1_inj ((hp2_inj (h.trans hp2b.symm)))).symm
  obtain ⟨hl3, hef3, hp30, hp38, hp3c⟩ := edgeStep3Word_spec c2 hc2_ne0 hc2_ne8
  obtain ⟨hlb, hctb, hcpb, hefb, hb0, hb8, hbs, hbfix⟩ := edgeBase3Word_spec slot
  have hsetup_def : edgeThreeCycleSetup a b c = (slot, setup) := rfl
  refine ⟨?_, ?_⟩
  · simp only [edgeThreeCycleWord, hsetup_def, List.length_append, invGenWord_length]
    have hsetup_len : setup.length ≤ 5 := by
      dsimp only [setup, w3, w2, w1]; simp only [List.length_append]; omega
    change setup.length + (edgeBase3Word slot).length + setup.length ≤ 21; omega
  have hgs_e : (wordCubie setup).2.left = 1 := by
    simp only [setup, wordCubie_append]
    exact mul_preserve_edge_left
      (mul_preserve_edge_left (fastWord_ef_zero_iff hef3) (fastWord_ef_zero_iff hef2))
      (fastWord_ef_zero_iff hef1)
  have hgb_1 : (wordCubie (edgeBase3Word slot)).1 = 1 := by
    apply SemidirectProduct.ext
    · funext i; rw [← toCubie_fastWord (edgeBase3Word slot)]
      change Multiplicative.ofAdd ((fastWord (edgeBase3Word slot)).ct i) = 1; rw [hctb]; rfl
    · ext i; rw [← toCubie_fastWord (edgeBase3Word slot)]; exact congrArg Fin.val (hcpb i)
  have hgb_e : (wordCubie (edgeBase3Word slot)).2.left = 1 := fastWord_ef_zero_iff hefb
  rw [show wordCubie (edgeThreeCycleWord a b c) =
      (wordCubie setup)⁻¹ * wordCubie (edgeBase3Word slot) * wordCubie setup by
    simp [edgeThreeCycleWord, hsetup_def, wordCubie_invGenWord, mul_assoc]]
  have hpi_a : (wordCubie setup).2.right a = 0 := by
    have ha1 : (wordCubie w1).2.right a = 0 := by
      dsimp only [w1]; rw [← toCubie_fastWord _]; exact hp1a
    have ha2 : (wordCubie w2).2.right 0 = 0 := by
      dsimp only [w2]; rw [← toCubie_fastWord _]; exact hp20
    have ha3 : (wordCubie w3).2.right 0 = 0 := by
      dsimp only [w3]; rw [← toCubie_fastWord _]; exact hp30
    simp [setup, ha1, ha2, ha3]
  have hpi_b : (wordCubie setup).2.right b = 8 := by
    have hb1' : (wordCubie w1).2.right b = b1 := by
      dsimp only [w1, b1]; rw [← toCubie_fastWord _]; rfl
    have hb2' : (wordCubie w2).2.right b1 = 8 := by
      dsimp only [w2]; rw [← toCubie_fastWord _]; exact hp2b
    have hb3' : (wordCubie w3).2.right 8 = 8 := by
      dsimp only [w3]; rw [← toCubie_fastWord _]; exact hp38
    simp [setup, hb1', hb2', hb3']
  have hpi_c : (wordCubie setup).2.right c = edgeTargetSlot slot := by
    have hc1' : (wordCubie w2).2.right ((wordCubie w1).2.right c) = c2 := by
      dsimp only [w2, w1, c2]; rw [← toCubie_fastWord _, ← toCubie_fastWord _]; rfl
    have hc3' : (wordCubie w3).2.right c2 = edgeTargetSlot slot := by
      dsimp only [w3]; rw [← toCubie_fastWord _]; exact hp3c
    simp [setup, hc1', hc3']
  have hτ0 : (wordCubie (edgeBase3Word slot)).2.right 0 = 8 := by
    rw [← toCubie_fastWord (edgeBase3Word slot)]; exact hb0
  have hτ8 : (wordCubie (edgeBase3Word slot)).2.right 8 = edgeTargetSlot slot := by
    rw [← toCubie_fastWord (edgeBase3Word slot)]; exact hb8
  have hτs : (wordCubie (edgeBase3Word slot)).2.right (edgeTargetSlot slot) = 0 := by
    rw [← toCubie_fastWord (edgeBase3Word slot)]; exact hbs
  have hτfix : ∀ y : Fin 12, y ≠ 0 → y ≠ 8 → y ≠ edgeTargetSlot slot →
      (wordCubie (edgeBase3Word slot)).2.right y = y := fun y hy0 hy8 hys ↦ by
    rw [← toCubie_fastWord (edgeBase3Word slot)]; exact hbfix y hy0 hy8 hys
  apply Prod.ext
  · simp [hgb_1]
  · apply SemidirectProduct.ext
    · funext j
      have hinv_e : (wordCubie setup)⁻¹.2.left = 1 := by
        funext k; simp [TauCeti.PermutationWreathProduct.inv_left, hgs_e]
      have hfull := mul_preserve_edge_left hinv_e (mul_preserve_edge_left hgb_e hgs_e)
      simpa [mul_assoc] using congrFun hfull j
    · simp only [Prod.snd_mul, SemidirectProduct.mul_right, Prod.snd_inv,
        SemidirectProduct.inv_right, SemidirectProduct.right_inr]
      apply Equiv.Perm.ext; intro x
      have hfp := formPerm_three_apply hab hac hbc
      simp only [Equiv.Perm.mul_apply]
      by_cases hxa : x = a
      · subst hxa; rw [hpi_a, hτ0, hfp.1, Equiv.Perm.inv_eq_iff_eq]; exact hpi_b.symm
      · by_cases hxb : x = b
        · subst hxb; rw [hpi_b, hτ8, hfp.2.1, Equiv.Perm.inv_eq_iff_eq]; exact hpi_c.symm
        · by_cases hxc : x = c
          · subst hxc; rw [hpi_c, hτs, hfp.2.2.1, Equiv.Perm.inv_eq_iff_eq]; exact hpi_a.symm
          · rw [hfp.2.2.2 x hxa hxb hxc]
            have hinv_self := hτfix ((wordCubie setup).2.right x)
              (fun h ↦ hxa ((wordCubie setup).2.right.injective (h.trans hpi_a.symm)))
              (fun h ↦ hxb ((wordCubie setup).2.right.injective (h.trans hpi_b.symm)))
              (fun h ↦ hxc ((wordCubie setup).2.right.injective (h.trans hpi_c.symm)))
            rw [hinv_self, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

private def permErrCount (σ : Equiv.Perm (Fin 12)) : ℕ :=
  (Finset.univ.filter fun x : Fin 12 ↦ σ x ≠ x).card

private lemma permErrCount_le_twelve (σ : Equiv.Perm (Fin 12)) : permErrCount σ ≤ 12 := by
  simpa [permErrCount] using Finset.card_filter_le (Finset.univ : Finset (Fin 12)) _

private lemma mem_alternatingGroup_formPerm_three {α : Type*} [Fintype α] [DecidableEq α]
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) : List.formPerm [a, b, c] ∈ alternatingGroup α := by
  rw [Equiv.Perm.mem_alternatingGroup, List.formPerm_cons_cons, List.formPerm_cons_cons,
    List.formPerm_singleton, mul_one, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc]
  decide

private lemma stage3_step_noninv {σ : Equiv.Perm (Fin 12)} (hσ : σ ∈ alternatingGroup (Fin 12))
    {a : Fin 12} (ha : σ (σ a) ≠ a) :
    ∃ w : List RubiksGen, ∃ σ' ∈ alternatingGroup (Fin 12),
      w.length ≤ 21 ∧ 2 ≤ permErrCount σ ∧ permErrCount σ' ≤ permErrCount σ - 2 ∧
      wordCubie w = (1, SemidirectProduct.inr (σ' * σ⁻¹)) := by
  let b := σ a; let c := σ b
  have hab : a ≠ b := fun h ↦ ha (by simp [b, ← h])
  have hbc : b ≠ c := fun h ↦ hab (σ.injective (by simpa [b, c] using h))
  have hac : a ≠ c := ha.symm
  obtain ⟨hl1, hw1⟩ := wordCubie_edgeThreeCycleWord hbc.symm hac.symm hab.symm
  let γ := (List.formPerm [c, b, a] : Equiv.Perm (Fin 12))
  let σ' := γ * σ
  have hγ := formPerm_three_apply hbc.symm hac.symm hab.symm
  have hσ'alt : σ' ∈ alternatingGroup (Fin 12) :=
    Subgroup.mul_mem _ (mem_alternatingGroup_formPerm_three hbc.symm hab.symm) hσ
  have hfix_a : σ' a = a := by dsimp only [σ', γ, b]; rw [Equiv.Perm.mul_apply, hγ.2.1]
  have hfix_b : σ' b = b := by dsimp only [σ', γ, c]; rw [Equiv.Perm.mul_apply, hγ.1]
  have hsub : Finset.univ.filter (fun x : Fin 12 ↦ σ' x ≠ x) ⊆
      (Finset.univ.filter (fun x : Fin 12 ↦ σ x ≠ x)) \ {a, b} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    refine ⟨fun hxx ↦ hx ?_, ?_⟩
    · have hxa : x ≠ a := fun h ↦ hab (by simpa [b, h] using hxx.symm)
      have hxb : x ≠ b := fun h ↦ hbc (by simpa [c, h] using hxx.symm)
      have hxc : x ≠ c := fun h ↦ by
        have h1 : σ c = c := h ▸ hxx
        exact hbc (σ.injective h1).symm
      dsimp only [σ', γ]; rw [Equiv.Perm.mul_apply, hxx, hγ.2.2.2 x hxc hxb hxa]
    · rintro (rfl | rfl) <;> [exact hx hfix_a; exact hx hfix_b]
  have hab_sub : {a, b} ⊆ Finset.univ.filter (fun x : Fin 12 ↦ σ x ≠ x) := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx ⊢
    rcases hx with rfl | rfl <;> [exact hab.symm; exact hbc.symm]
  have hcnt' : permErrCount σ' ≤ permErrCount σ - 2 := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_sdiff_of_subset hab_sub, Finset.card_pair hab] at this
  exact ⟨edgeThreeCycleWord c b a, σ', hσ'alt, hl1,
    (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hab_sub), hcnt',
    by rw [hw1]; simp [σ', γ, mul_assoc]⟩

private lemma stage3_step_inv {σ : Equiv.Perm (Fin 12)} (hσ : σ ∈ alternatingGroup (Fin 12))
    (h0 : permErrCount σ ≠ 0) (hinv : ∀ a : Fin 12, σ (σ a) = a) :
    ∃ w : List RubiksGen, ∃ σ'' ∈ alternatingGroup (Fin 12),
      w.length ≤ 42 ∧ 4 ≤ permErrCount σ ∧ permErrCount σ'' ≤ permErrCount σ - 4 ∧
      wordCubie w = (1, SemidirectProduct.inr (σ'' * σ⁻¹)) := by
  have hne : (Finset.univ.filter fun x : Fin 12 ↦ σ x ≠ x).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero (by simpa [permErrCount] using h0))
  obtain ⟨a, ha_mem⟩ := hne
  have ha : σ a ≠ a := (Finset.mem_filter.mp ha_mem).2
  let b := σ a; have hab : a ≠ b := ha.symm; have hσb : σ b = a := hinv a
  have hex_c : ∃ c : Fin 12, c ≠ a ∧ c ≠ b ∧ σ c ≠ c := by
    by_contra hc_none; push Not at hc_none
    have hswap : σ = Equiv.swap a b := by
      ext x
      by_cases hxa : x = a
      · subst hxa; simp [b]
      · by_cases hxb : x = b
        · subst hxb; simp [hσb]
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, hc_none x hxa hxb]
    have hsign := Equiv.Perm.mem_alternatingGroup.mp hσ
    rw [hswap, Equiv.Perm.sign_swap hab] at hsign; contradiction
  obtain ⟨c, hca, hcb, hcc⟩ := hex_c
  let d := σ c; have hdc : d ≠ c := hcc
  have hda : d ≠ a := fun h ↦ hcb (σ.injective (by simpa [d, hσb] using h))
  have hdb : d ≠ b := fun h ↦ hca (σ.injective (by simpa [d, b] using h))
  have hσd : σ d = c := hinv c
  obtain ⟨hl1, hw1⟩ := wordCubie_edgeThreeCycleWord hca.symm hab hcb
  obtain ⟨hl2, hw2⟩ := wordCubie_edgeThreeCycleWord hdc hdb hcb
  let γ₁ := (List.formPerm [a, c, b] : Equiv.Perm (Fin 12))
  let γ₂ := (List.formPerm [d, c, b] : Equiv.Perm (Fin 12))
  let σ'' := γ₂ * γ₁ * σ
  have hγ₁ := formPerm_three_apply hca.symm hab hcb
  have hγ₂ := formPerm_three_apply hdc hdb hcb
  have hσ''alt : σ'' ∈ alternatingGroup (Fin 12) :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _
      (mem_alternatingGroup_formPerm_three hdc hcb)
      (mem_alternatingGroup_formPerm_three hca.symm hcb)) hσ
  have hfix_a : σ'' a = a := by
    dsimp only [σ'', γ₂, γ₁]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      show σ a = b from rfl, hγ₁.2.2.1, hγ₂.2.2.2 a hda.symm hca.symm hab]
  have hfix_b : σ'' b = b := by
    dsimp only [σ'', γ₂, γ₁]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσb, hγ₁.1, hγ₂.2.1]
  have hfix_c : σ'' c = c := by
    dsimp only [σ'', γ₂, γ₁]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      show σ c = d from rfl, hγ₁.2.2.2 d hda hdc hdb, hγ₂.1]
  have hfix_d : σ'' d = d := by
    dsimp only [σ'', γ₂, γ₁]
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσd, hγ₁.2.1, hγ₂.2.2.1]
  have hsub : Finset.univ.filter (fun x : Fin 12 ↦ σ'' x ≠ x) ⊆
      (Finset.univ.filter (fun x : Fin 12 ↦ σ x ≠ x)) \ {a, b, c, d} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    refine ⟨fun hxx ↦ hx ?_, ?_⟩
    · have hxa : x ≠ a := fun h ↦ ha (by rw [← h, hxx])
      have hxb : x ≠ b := fun h ↦ hab (by rw [← hσb, ← h, hxx, h])
      have hxc : x ≠ c := fun h ↦ hcc (by rw [← h, hxx])
      have hxd : x ≠ d := fun h ↦ hdc (by rw [← hσd, ← h, hxx, h])
      dsimp only [σ'', γ₂, γ₁]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hxx,
        hγ₁.2.2.2 x hxa hxc hxb, hγ₂.2.2.2 x hxd hxc hxb]
    · rintro (rfl | rfl | rfl | rfl) <;>
        [exact hx hfix_a; exact hx hfix_b; exact hx hfix_c; exact hx hfix_d]
  have h4_sub : {a, b, c, d} ⊆ Finset.univ.filter (fun x : Fin 12 ↦ σ x ≠ x) := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;>
      [exact ha; exact fun h ↦ hab (hσb.symm.trans h); exact hcc;
       exact fun h ↦ hdc (hσd.symm.trans h).symm]
  have h4_card : ({a, b, c, d} : Finset (Fin 12)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hdc.symm]
    · simp [hcb.symm, hdb.symm]
    · simp [hab, hca.symm, hda.symm]
  have hcnt'' : permErrCount σ'' ≤ permErrCount σ - 4 := by
    have := Finset.card_le_card hsub; rwa [Finset.card_sdiff_of_subset h4_sub, h4_card] at this
  refine ⟨edgeThreeCycleWord d c b ++ edgeThreeCycleWord a c b, σ'', hσ''alt,
    by simp only [List.length_append]; omega, h4_card.symm.trans_le (Finset.card_le_card h4_sub),
    hcnt'', ?_⟩
  rw [wordCubie_append, hw2, hw1]
  apply Prod.ext
  · simp
  · change SemidirectProduct.inr γ₂ * SemidirectProduct.inr γ₁ =
      SemidirectProduct.inr (σ'' * σ⁻¹)
    have hperm : γ₂ * γ₁ = σ'' * σ⁻¹ := by
      dsimp only [σ'']
      simp only [mul_assoc, mul_inv_cancel, mul_one]
    rw [← map_mul, hperm]

private lemma stage3_aux (n : ℕ) :
    ∀ σ : Equiv.Perm (Fin 12), σ ∈ alternatingGroup (Fin 12) → permErrCount σ ≤ n →
      ∃ w : List RubiksGen, w.length ≤ 21 * (permErrCount σ / 2) ∧
        wordCubie w = (1, SemidirectProduct.inr σ⁻¹) := by
  induction n with
  | zero =>
    intro σ _ hle
    have hσ : σ = 1 := by
      apply Equiv.Perm.ext; intro x; by_contra hx; rw [Equiv.Perm.one_apply] at hx
      have hpos : 0 < permErrCount σ :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      omega
    subst hσ; exact ⟨[], by simp, by ext <;> simp⟩
  | succ n ih =>
    intro σ hσ hle
    by_cases h0 : permErrCount σ = 0
    · exact ih σ hσ (by omega)
    · by_cases h3 : ∃ a : Fin 12, σ (σ a) ≠ a
      · obtain ⟨_, ha⟩ := h3
        obtain ⟨w₁, σ', hσ'alt, hl1, hge2, hcnt', hw1⟩ := stage3_step_noninv hσ ha
        obtain ⟨w₂, hl2, hw2⟩ := ih σ' hσ'alt (by omega)
        refine ⟨w₂ ++ w₁, ?_, ?_⟩
        · rw [List.length_append]
          have hdiv : permErrCount σ' / 2 + 1 ≤ permErrCount σ / 2 := by omega
          nlinarith
        · rw [wordCubie_append, hw2, hw1]; apply Prod.ext
          · simp
          · change SemidirectProduct.inr σ'⁻¹ * SemidirectProduct.inr (σ' * σ⁻¹) = _
            rw [← map_mul]; congr 1; simp
      · push Not at h3
        obtain ⟨w₁, σ'', hσ''alt, hl1, hge4, hcnt'', hw1⟩ := stage3_step_inv hσ h0 h3
        obtain ⟨w₂, hl2, hw2⟩ := ih σ'' hσ''alt (by omega)
        refine ⟨w₂ ++ w₁, ?_, ?_⟩
        · rw [List.length_append]
          have hdiv : permErrCount σ'' / 2 + 2 ≤ permErrCount σ / 2 := by omega
          nlinarith
        · rw [wordCubie_append, hw2, hw1]; apply Prod.ext
          · simp
          · change SemidirectProduct.inr σ''⁻¹ * SemidirectProduct.inr (σ'' * σ⁻¹) = _
            rw [← map_mul]; congr 1; simp

private lemma stage3 (c : CubieGroup) (hc : IsValidCubology c) (hc1 : c.1 = 1)
    (he : c.2.left = 1) :
    ∃ w : List RubiksGen, w.length ≤ 126 ∧ wordCubie w * c = 1 := by
  have hpar : edgeParity c = 1 := by
    have hcp : cornerParity c = 1 := by simp [cornerParity_def, hc1]
    exact ((isValidCubology_def c).mp hc).1.symm.trans hcp
  have halt : c.2.right ∈ alternatingGroup (Fin 12) := by
    rw [Equiv.Perm.mem_alternatingGroup, ← edgeParity_def]; exact hpar
  obtain ⟨w, hlen, hw⟩ := stage3_aux 12 c.2.right halt (permErrCount_le_twelve _)
  have hle126 : w.length ≤ 126 := by have := permErrCount_le_twelve c.2.right; omega
  refine ⟨w, hle126, ?_⟩
  rw [hw]
  have hc_eq : c = (1, SemidirectProduct.inr c.2.right) :=
    Prod.ext hc1 (SemidirectProduct.ext he rfl)
  nth_rw 2 [hc_eq]
  simp

/-! ### 6. Main Theorems: Fundamental Theorem of Cubology & Human's Number -/

/-- Every valid cubie rearrangement `c : CubieGroup` (`IsValidCubology c`) is realized by a
half-turn-metric generator word of length at most `199` (combining Stages 1–3: `21 + 52 + 126`). -/
theorem exists_word_length_le_199_of_isValidCubology {c : CubieGroup} (hc : IsValidCubology c) :
    ∃ w : List RubiksGen, w.length ≤ 199 ∧ wordCubie w = c := by
  obtain ⟨w₁, hl1, hc1, he1⟩ := stage1 c hc
  obtain ⟨w₂, hl2, hc2, h2c1, h2e⟩ := stage2 (wordCubie w₁ * c) hc1 he1
  obtain ⟨w₃, hl3, h3⟩ := stage3 (wordCubie w₂ * (wordCubie w₁ * c)) hc2 h2c1 h2e
  let s := w₃ ++ w₂ ++ w₁
  have hslen : s.length ≤ 199 := by simp only [s, List.length_append]; omega
  have hsprod : wordCubie s * c = 1 := by simpa [s, wordCubie_append, mul_assoc] using h3
  refine ⟨invGenWord s, ?_, ?_⟩
  · simpa [invGenWord_length] using hslen
  · rw [wordCubie_invGenWord]; exact inv_eq_of_mul_eq_one_right hsprod

/-- Reverse direction of the Fundamental Theorem of Cubology (`thm:fundamental-thm`): every
element of `validCubologySubgroup` lies in `RubiksCubieSubgroup`. -/
theorem validCubologySubgroup_le_rubiksCubieSubgroup :
    validCubologySubgroup ≤ RubiksCubieSubgroup := by
  intro c hc
  rw [mem_validCubologySubgroup_iff] at hc
  obtain ⟨w, _, rfl⟩ := exists_word_length_le_199_of_isValidCubology hc
  exact wordCubie_mem_rubiksCubieSubgroup w

/-- Full equivalence of the Fundamental Theorem of Cubology (`thm:fundamental-thm`) in
`CubieGroup`: `c ∈ RubiksCubieSubgroup ↔ IsValidCubology c`. -/
theorem mem_rubiksCubieSubgroup_iff_isValidCubology {c : CubieGroup} :
    c ∈ RubiksCubieSubgroup ↔ IsValidCubology c := by
  constructor
  · intro hc; exact mem_validCubologySubgroup_iff.mp (rubiksCubieSubgroup_le_valid hc)
  · intro hc
    exact validCubologySubgroup_le_rubiksCubieSubgroup (mem_validCubologySubgroup_iff.mpr hc)

/-- Complete equivalence of the Fundamental Theorem of Cubology (`thm:fundamental-thm`) on
`Equiv.Perm (Fin 54)`: a sticker permutation lies in `RubiksGroup` if and only if it is realized
by a valid cubie configuration. -/
theorem mem_rubiksGroup_iff_exists_isValidCubology {g : Equiv.Perm (Fin 54)} :
    g ∈ RubiksGroup ↔ ∃ c : CubieGroup, cubieToPerm54 c = g ∧ IsValidCubology c := by
  constructor
  · exact isValidCubology_of_mem_rubiksGroup
  · rintro ⟨c, rfl, hc⟩
    rw [← map_cubieToPerm54_rubiksCubieSubgroup]
    exact ⟨c, mem_rubiksCubieSubgroup_iff_isValidCubology.mpr hc, rfl⟩

/-- Constructive `199`-move bound from the solved state `1 : RubiksGroup` to every cube position
`g : RubiksGroup`. -/
theorem rubiksGraph_dist_one_le_199 (g : RubiksGroup) : rubiksGraph.dist 1 g ≤ 199 := by
  let c := (rubiksCubieEquiv.symm g).1
  have hc_valid : IsValidCubology c :=
    mem_validCubologySubgroup_iff.mp (rubiksCubieSubgroup_le_valid (rubiksCubieEquiv.symm g).2)
  obtain ⟨w, hlen, hwc⟩ := exists_word_length_le_199_of_isValidCubology hc_valid
  have hg_prod : g.1 = (w.map genPerm).prod := by
    rw [← cubieToPerm54_wordCubie, hwc]
    exact (rubiksCubieEquiv_symm_apply_coe g).symm
  exact (dist_one_le_length_of_eq_prod w g hg_prod).trans hlen

/-- Lemma `lem:human` ("Human's Number"): every position `g : RubiksGroup` lies at graph distance
at most `205` from the solved state `1`. -/
theorem rubiksGraph_dist_one_le_205 (g : RubiksGroup) : rubiksGraph.dist 1 g ≤ 205 :=
  (rubiksGraph_dist_one_le_199 g).trans (by omega)

/-- Constructive upper bound `rubiksGraph.diam ≤ 199` obtained from `rubiksGraph_dist_one_le_199`
and vertex transitivity (`rubiksGraph_isVertexTransitive`). -/
theorem rubiksGraph_diam_le_199 : rubiksGraph.diam ≤ 199 := by
  have hed : ∀ u v : RubiksGroup, rubiksGraph.edist u v ≤ (199 : ℕ∞) := by
    intro u v
    obtain ⟨φ, hφ⟩ := rubiksGraph_isVertexTransitive u 1
    have hed_eq : rubiksGraph.edist u v = rubiksGraph.edist 1 (φ v) := by
      rw [← φ.edist_eq u v, hφ]
    rw [hed_eq, ← (rubiksGraph_connected 1 (φ v)).coe_dist_eq_edist]
    exact_mod_cast rubiksGraph_dist_one_le_199 (φ v)
  have hediam : rubiksGraph.ediam ≤ (199 : ℕ∞) := SimpleGraph.ediam_le_of_edist_le hed
  simpa [SimpleGraph.diam] using ENat.toNat_le_toNat hediam (by simp)

/-- Lemma `lem:human` ("Human's Number") as a graph diameter bound: `rubiksGraph.diam ≤ 205`. -/
theorem rubiksGraph_diam_le_205 : rubiksGraph.diam ≤ 205 :=
  rubiksGraph_diam_le_199.trans (by omega)

end RubiksCube
