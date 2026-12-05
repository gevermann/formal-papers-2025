module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Beck, Emily Clader, "Musical
   Chords by the Numbers", arXiv:2505.13411 (v1), https://arxiv.org/abs/2505.13411v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Papers.arxiv_2505_13411.Equivalence
public import Papers.arxiv_2505_13411.Scales

/-!
# 4-Chords (Tetrads) and Symmetric Harmonicity (`arXiv:2505.13411v1`)

Formalizes Section 7 (*Coda: 4-Chords*) of Matthias Beck and Emily Clader, *"Musical Chords by
the Numbers"* (`arXiv:2505.13411v1`), including the normalized 4-chord space `T_0^{(4)}`,
invariance of symmetric harmonicity under translation, inversion, and reflection, the agreement of
Scales A, C, and D on tritone-free 4-chords, the complete classification of all seven equivalence
classes of 4-chords with symmetric harmonicity below `10^8` (Table 8), and the evaluations on
minor seventh, major sixth, major seventh, and dominant seventh chords.

## Main declarations

- `card_normalizedTetrad`: `|T_0^{(4)}| = \binom{11}{3} = 165`.
- `normalizedTetradPitchSet`, `chordSymmetricHarmonicity_normalizedTetradPitchSet`: bridge
  between `tetradSymmetricHarmonicity` and general `chordSymmetricHarmonicity` on
  `Finset (ZMod 12)`.
- `reflectTetrad`, `TetradEquiv`, `tetradSymmetricHarmonicity_of_tetradEquiv`: `D_{12}` equivalence
  of normalized 4-chords under translations, cyclic inversions, and reflections, and invariance of
  `tetradSymmetricHarmonicity`.
- `tableTetradReps`, `scales_ACD_tableTetrad_harmonicities`,
  `scales_ACD_tableTetrad_harmonicities_millions`, `scales_ACD_tetrad_lt_100M_iff`: exact values
  and complete classification of all seven 4-chord equivalence classes below `10^8` in Scales A, C,
  and D (Table 8).
- `minorSeventh_majorSixth_tetradEquiv`, `majorSeventh_tetradEquiv`,
  `dominantSeventh_tetradEquiv_and_harmonicity`: evaluations on minor 7th, major 6th, major 7th,
  and dominant 7th (`(3, 5, 9)`, `396,576,000 ≈ 397` million in Scales C/D).

## Source correspondence

- `chords.tex:700–707`, Table 8: `T_0^{(4)}`, tritone-free agreement of Scales A, C, and D, and
  all seven equivalence classes with symmetric harmonicity `< 10^8`.
- `chords.tex:722–729`, Figure `4chordwinners.png`: minor 7th and major 6th in `(2, 5, 9)`, and
  major 7th in `(1, 5, 8)`.
- `chords.tex:732`: dominant 7th `(3, 5, 9)` (`396,576,000 ≈ 397` million in Scales C/D).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2505_13411

public section

private lemma fin12_natCast_injective_tetrad :
    Function.Injective (fun x : Fin 12 ↦ (x.val : ZMod 12)) := by
  intro x y hxy
  have hval : (x.val : ZMod 12).val = (y.val : ZMod 12).val := congrArg ZMod.val hxy
  rw [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt] at hval
  exact Fin.ext hval

private lemma zmod12_twelve_tetrad : ((12 : ℕ) : ZMod 12) = 0 := by
  decide

/-- The translation-normalized 4-chord space
`T_0^{(4)} = {(x_1, x_2, x_3) | 0 < x_1 < x_2 < x_3} ⊆ ℤ_{12}^3` has cardinality
`\binom{11}{3} = 165`. -/
theorem card_normalizedTetrad : Fintype.card NormalizedTetrad = 165 := by
  let e : NormalizedTetrad ≃
      Σ x₁ : Fin 12, { p : Fin 12 × Fin 12 // 0 < x₁ ∧ x₁ < p.1 ∧ p.1 < p.2 } :=
    { toFun := fun q ↦ ⟨q.1.1, ⟨(q.1.2.1, q.1.2.2), q.2.1, q.2.2.1, q.2.2.2⟩⟩
      invFun := fun s ↦ ⟨(s.1, s.2.1.1, s.2.1.2), s.2.2.1, s.2.2.2.1, s.2.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  decide

/-- Pitch-class set `{0, x_1, x_2, x_3} ⊆ ℤ_{12}` of a normalized 4-chord `(x_1, x_2, x_3)`. -/
def normalizedTetradPitchSet (q : NormalizedTetrad) : Finset (ZMod 12) :=
  {0, (q.1.1.val : ZMod 12), (q.1.2.1.val : ZMod 12), (q.1.2.2.val : ZMod 12)}

theorem normalizedTetradPitchSet_def (q : NormalizedTetrad) :
    normalizedTetradPitchSet q =
      {0, (q.1.1.val : ZMod 12), (q.1.2.1.val : ZMod 12), (q.1.2.2.val : ZMod 12)} := by
  dsimp [normalizedTetradPitchSet]

theorem normalizedTetradPitchSet_card (q : NormalizedTetrad) :
    (normalizedTetradPitchSet q).card = 4 := by
  rcases q with ⟨⟨x₁, x₂, x₃⟩, h01, h12, h23⟩
  have h01' : (0 : ZMod 12) ≠ (x₁.val : ZMod 12) := fin12_natCast_injective_tetrad.ne h01.ne
  have h02' : (0 : ZMod 12) ≠ (x₂.val : ZMod 12) :=
    fin12_natCast_injective_tetrad.ne (h01.trans h12).ne
  have h03' : (0 : ZMod 12) ≠ (x₃.val : ZMod 12) :=
    fin12_natCast_injective_tetrad.ne ((h01.trans h12).trans h23).ne
  have h12' : (x₁.val : ZMod 12) ≠ (x₂.val : ZMod 12) := fin12_natCast_injective_tetrad.ne h12.ne
  have h13' : (x₁.val : ZMod 12) ≠ (x₃.val : ZMod 12) :=
    fin12_natCast_injective_tetrad.ne (h12.trans h23).ne
  have h23' : (x₂.val : ZMod 12) ≠ (x₃.val : ZMod 12) := fin12_natCast_injective_tetrad.ne h23.ne
  simp [normalizedTetradPitchSet_def, h01', h02', h03', h12', h13', h23']

private lemma mem_sym2_filter_not_isDiag_tetrad {α : Type*} [DecidableEq α]
    (C : Finset α) (u v : α) :
    s(u, v) ∈ C.sym2.filter (fun w ↦ ¬ w.IsDiag) ↔ u ∈ C ∧ v ∈ C ∧ u ≠ v := by
  simp only [Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mk_isDiag_iff]
  constructor
  · rintro ⟨hmem, huv⟩
    exact ⟨hmem u (Sym2.mem_mk_left u v), hmem v (Sym2.mem_mk_right u v), huv⟩
  · rintro ⟨hu, hv, huv⟩
    refine ⟨fun a ha ↦ ?_, huv⟩
    rcases Sym2.mem_iff.mp ha with rfl | rfl
    · exact hu
    · exact hv

private lemma chordSymmetricHarmonicity_triple_tetrad (S : JustScale 12) {x y z : ZMod 12}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    chordSymmetricHarmonicity S ({x, y, z} : Finset (ZMod 12)) =
      symmIntervalHarmonicity S (y - x) *
        symmIntervalHarmonicity S (z - x) *
        symmIntervalHarmonicity S (z - y) := by
  classical
  have hfilt :
      ({x, y, z} : Finset (ZMod 12)).sym2.filter (fun w ↦ ¬ w.IsDiag) =
        {s(x, y), s(x, z), s(y, z)} := by
    ext w
    induction w using Sym2.ind with
    | _ u v =>
      rw [mem_sym2_filter_not_isDiag_tetrad]
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      grind
  have hd1 : s(x, y) ∉ ({s(x, z), s(y, z)} : Finset (Sym2 (ZMod 12))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    grind
  have hd2 : s(x, z) ∉ ({s(y, z)} : Finset (Sym2 (ZMod 12))) := by
    simp only [Finset.mem_singleton, Sym2.eq_iff]
    grind
  rw [chordSymmetricHarmonicity_def, hfilt, Finset.prod_insert hd1, Finset.prod_insert hd2,
    Finset.prod_singleton, symmPairHarmonicity_mk, symmPairHarmonicity_mk,
    symmPairHarmonicity_mk, symmIntervalHarmonicity_sub_comm S x y,
    symmIntervalHarmonicity_sub_comm S x z, symmIntervalHarmonicity_sub_comm S y z,
    Nat.mul_assoc]

/-- Symmetric harmonicity of `normalizedTetradPitchSet q` agrees with
`tetradSymmetricHarmonicity S q`. -/
theorem chordSymmetricHarmonicity_normalizedTetradPitchSet (S : JustScale 12)
    (q : NormalizedTetrad) :
    chordSymmetricHarmonicity S (normalizedTetradPitchSet q) = tetradSymmetricHarmonicity S q := by
  classical
  rcases q with ⟨⟨x₁, x₂, x₃⟩, h01, h12, h23⟩
  have h01' : (0 : ZMod 12) ≠ (x₁.val : ZMod 12) := fin12_natCast_injective_tetrad.ne h01.ne
  have h02' : (0 : ZMod 12) ≠ (x₂.val : ZMod 12) :=
    fin12_natCast_injective_tetrad.ne (h01.trans h12).ne
  have h03' : (0 : ZMod 12) ≠ (x₃.val : ZMod 12) :=
    fin12_natCast_injective_tetrad.ne ((h01.trans h12).trans h23).ne
  have h12' : (x₁.val : ZMod 12) ≠ (x₂.val : ZMod 12) := fin12_natCast_injective_tetrad.ne h12.ne
  have h13' : (x₁.val : ZMod 12) ≠ (x₃.val : ZMod 12) :=
    fin12_natCast_injective_tetrad.ne (h12.trans h23).ne
  have h23' : (x₂.val : ZMod 12) ≠ (x₃.val : ZMod 12) := fin12_natCast_injective_tetrad.ne h23.ne
  let T3 : Finset (ZMod 12) := {(x₁.val : ZMod 12), (x₂.val : ZMod 12), (x₃.val : ZMod 12)}
  have hinsert :
      ({(0 : ZMod 12), (x₁.val : ZMod 12), (x₂.val : ZMod 12), (x₃.val : ZMod 12)} :
        Finset (ZMod 12)).sym2.filter (fun w ↦ ¬ w.IsDiag) =
      insert s((0 : ZMod 12), (x₁.val : ZMod 12))
        (insert s((0 : ZMod 12), (x₂.val : ZMod 12))
          (insert s((0 : ZMod 12), (x₃.val : ZMod 12))
            (T3.sym2.filter (fun w ↦ ¬ w.IsDiag)))) := by
    ext w
    induction w using Sym2.ind with
    | _ u v =>
      simp only [T3, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff,
        mem_sym2_filter_not_isDiag_tetrad]
      grind
  have hm1 : s((0 : ZMod 12), (x₁.val : ZMod 12)) ∉
      insert s((0 : ZMod 12), (x₂.val : ZMod 12))
        (insert s((0 : ZMod 12), (x₃.val : ZMod 12))
          (T3.sym2.filter (fun w ↦ ¬ w.IsDiag))) := by
    simp only [T3, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff,
      mem_sym2_filter_not_isDiag_tetrad]
    grind
  have hm2 : s((0 : ZMod 12), (x₂.val : ZMod 12)) ∉
      insert s((0 : ZMod 12), (x₃.val : ZMod 12))
        (T3.sym2.filter (fun w ↦ ¬ w.IsDiag)) := by
    simp only [T3, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff,
      mem_sym2_filter_not_isDiag_tetrad]
    grind
  have hm3 : s((0 : ZMod 12), (x₃.val : ZMod 12)) ∉
      T3.sym2.filter (fun w ↦ ¬ w.IsDiag) := by
    simp only [T3, Finset.mem_insert, Finset.mem_singleton, mem_sym2_filter_not_isDiag_tetrad]
    grind
  rw [normalizedTetradPitchSet_def, chordSymmetricHarmonicity_def, hinsert,
    Finset.prod_insert hm1, Finset.prod_insert hm2, Finset.prod_insert hm3,
    ← chordSymmetricHarmonicity_def,
    show T3 = {(x₁.val : ZMod 12), (x₂.val : ZMod 12), (x₃.val : ZMod 12)} from rfl,
    chordSymmetricHarmonicity_triple_tetrad S h12' h13' h23']
  simp only [symmPairHarmonicity_mk, zero_sub, symmIntervalHarmonicity_neg,
    tetradSymmetricHarmonicity_def]
  ac_rfl

/-- Reflection on `T_0^{(4)}`, sending `(a, b, c)` to `(12 - c, 12 - b, 12 - a)`. -/
def reflectTetrad (q : NormalizedTetrad) : NormalizedTetrad :=
  let ha : 0 < q.1.1.val := q.2.1
  let hab : q.1.1.val < q.1.2.1.val := q.2.2.1
  let hbc : q.1.2.1.val < q.1.2.2.val := q.2.2.2
  let hc : q.1.2.2.val < 12 := q.1.2.2.isLt
  let a' : Fin 12 := ⟨12 - q.1.2.2.val, by omega⟩
  let b' : Fin 12 := ⟨12 - q.1.2.1.val, by omega⟩
  let c' : Fin 12 := ⟨12 - q.1.1.val, by omega⟩
  ⟨(a', b', c'),
    ⟨Nat.sub_pos_of_lt hc, Nat.sub_lt_sub_left (by omega) hbc, Nat.sub_lt_sub_left (by omega) hab⟩⟩

theorem normalizedTetradPitchSet_reflectTetrad (q : NormalizedTetrad) :
    normalizedTetradPitchSet (reflectTetrad q) = reflectChord (normalizedTetradPitchSet q) := by
  have h12a : (((12 - q.1.1.val : ℕ) : ZMod 12)) = -(q.1.1.val : ZMod 12) := by
    rw [Nat.cast_sub (Nat.le_of_lt q.1.1.isLt), zmod12_twelve_tetrad, zero_sub]
  have h12b : (((12 - q.1.2.1.val : ℕ) : ZMod 12)) = -(q.1.2.1.val : ZMod 12) := by
    rw [Nat.cast_sub (Nat.le_of_lt q.1.2.1.isLt), zmod12_twelve_tetrad, zero_sub]
  have h12c : (((12 - q.1.2.2.val : ℕ) : ZMod 12)) = -(q.1.2.2.val : ZMod 12) := by
    rw [Nat.cast_sub (Nat.le_of_lt q.1.2.2.isLt), zmod12_twelve_tetrad, zero_sub]
  simp only [normalizedTetradPitchSet_def, reflectTetrad, reflectChord_def, Finset.image_insert,
    Finset.image_singleton, neg_zero, h12a, h12b, h12c]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  grind

/-- Reflecting a normalized 4-chord preserves its symmetric harmonicity in every just scale `S`. -/
theorem tetradSymmetricHarmonicity_reflectTetrad (S : JustScale 12) (q : NormalizedTetrad) :
    tetradSymmetricHarmonicity S (reflectTetrad q) = tetradSymmetricHarmonicity S q := by
  rw [← chordSymmetricHarmonicity_normalizedTetradPitchSet,
    ← chordSymmetricHarmonicity_normalizedTetradPitchSet,
    normalizedTetradPitchSet_reflectTetrad, chordSymmetricHarmonicity_reflect]

/-- Equivalence relation on `T_0^{(4)}` induced by the dihedral group `D_{12}` (translations,
cyclic inversions, and reflections) acting on 4-note pitch-class sets (`chords.tex:701–707`). -/
def TetradEquiv (q₁ q₂ : NormalizedTetrad) : Prop :=
  ∃ (t : ZMod 12) (b : Bool),
    normalizedTetradPitchSet q₂ =
      if b then reflectChord (translateChord t (normalizedTetradPitchSet q₁))
      else translateChord t (normalizedTetradPitchSet q₁)

instance instDecidableRelTetradEquiv : DecidableRel TetradEquiv := fun q₁ q₂ ↦
  inferInstanceAs
    (Decidable (∃ (t : ZMod 12) (b : Bool),
      normalizedTetradPitchSet q₂ =
        if b then reflectChord (translateChord t (normalizedTetradPitchSet q₁))
        else translateChord t (normalizedTetradPitchSet q₁)))

/-- Equivalent normalized 4-chords have identical symmetric harmonicity in every just scale `S`. -/
theorem tetradSymmetricHarmonicity_of_tetradEquiv {q₁ q₂ : NormalizedTetrad} (h : TetradEquiv q₁ q₂)
    (S : JustScale 12) :
    tetradSymmetricHarmonicity S q₁ = tetradSymmetricHarmonicity S q₂ := by
  rcases h with ⟨t, b, hb⟩
  rw [← chordSymmetricHarmonicity_normalizedTetradPitchSet S q₁,
    ← chordSymmetricHarmonicity_normalizedTetradPitchSet S q₂, hb]
  cases b
  · simp [chordSymmetricHarmonicity_translate]
  · simp [chordSymmetricHarmonicity_reflect, chordSymmetricHarmonicity_translate]

/-! ### Table 8: 4-Chords with Symmetric Harmonicity Below `10^8` -/

/-- A normalized 4-chord `(a, b, c) ∈ T_0^{(4)}` avoids the tritone (`6` scale steps) among all
six of its pairwise intervals (`chords.tex:705–707`). -/
def IsTritoneFreeTetrad (q : NormalizedTetrad) : Prop :=
  (q.1.1.val : ZMod 12) ≠ 6 ∧
  (q.1.2.1.val : ZMod 12) ≠ 6 ∧
  (q.1.2.2.val : ZMod 12) ≠ 6 ∧
  (q.1.2.1.val : ZMod 12) - (q.1.1.val : ZMod 12) ≠ 6 ∧
  (q.1.2.2.val : ZMod 12) - (q.1.1.val : ZMod 12) ≠ 6 ∧
  (q.1.2.2.val : ZMod 12) - (q.1.2.1.val : ZMod 12) ≠ 6

private lemma scales_ACD_interval_eq_of_ne_six {n : ZMod 12} (hn : n ≠ 6) :
    symmIntervalHarmonicity keplerScale n =
      symmIntervalHarmonicity continuedFractionScale n ∧
    symmIntervalHarmonicity continuedFractionScale n =
      symmIntervalHarmonicity stolzenburgScale n := by
  refine ⟨?_, symmIntervalHarmonicity_continuedFraction_eq_stolzenburg n⟩
  rw [symmIntervalHarmonicity_keplerScale, symmIntervalHarmonicity_continuedFractionScale,
    keplerPairs_def, continuedFractionPairs_def]
  fin_cases n
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd rfl hn
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Scales A, C, and D assign identical symmetric harmonicity to every tritone-free 4-chord
(`chords.tex:705–707`). -/
theorem scales_ACD_tetrad_eq_of_no_tritone {q : NormalizedTetrad} (hq : IsTritoneFreeTetrad q) :
    tetradSymmetricHarmonicity keplerScale q =
      tetradSymmetricHarmonicity continuedFractionScale q ∧
    tetradSymmetricHarmonicity continuedFractionScale q =
      tetradSymmetricHarmonicity stolzenburgScale q := by
  rcases hq with ⟨h1, h2, h3, h4, h5, h6⟩
  have e1 := scales_ACD_interval_eq_of_ne_six h1
  have e2 := scales_ACD_interval_eq_of_ne_six h2
  have e3 := scales_ACD_interval_eq_of_ne_six h3
  have e4 := scales_ACD_interval_eq_of_ne_six h4
  have e5 := scales_ACD_interval_eq_of_ne_six h5
  have e6 := scales_ACD_interval_eq_of_ne_six h6
  rw [tetradSymmetricHarmonicity_def, tetradSymmetricHarmonicity_def,
    tetradSymmetricHarmonicity_def]
  exact ⟨by rw [e1.1, e2.1, e3.1, e4.1, e5.1, e6.1],
    by rw [e1.2, e2.2, e3.2, e4.2, e5.2, e6.2]⟩

/-- Helper constructor for normalized 4-chords `(a, b, c) ∈ T_0^{(4)}`. -/
def mkNormTetrad (a b c : Fin 12) (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    NormalizedTetrad :=
  ⟨(a, b, c), ha, hab, hbc⟩

/-- The seven equivalence-class representatives in Table 8 (`chords.tex:713`):
`(2, 5, 9)`, `(2, 5, 7)`, `(1, 5, 8)`, `(2, 4, 7)`, `(1, 4, 9)`, `(1, 4, 8)`, and `(1, 3, 8)`. -/
def tableTetradReps : List NormalizedTetrad :=
  [ mkNormTetrad 2 5 9 (by decide) (by decide) (by decide),
    mkNormTetrad 2 5 7 (by decide) (by decide) (by decide),
    mkNormTetrad 1 5 8 (by decide) (by decide) (by decide),
    mkNormTetrad 2 4 7 (by decide) (by decide) (by decide),
    mkNormTetrad 1 4 9 (by decide) (by decide) (by decide),
    mkNormTetrad 1 4 8 (by decide) (by decide) (by decide),
    mkNormTetrad 1 3 8 (by decide) (by decide) (by decide) ]

/-- **Table 8**: Exact symmetric harmonicities of the seven winning 4-chord equivalence classes
across Scales A, C, and D (`chords.tex:704–716`). -/
theorem scales_ACD_tableTetrad_harmonicities :
    ∀ S ∈ [keplerScale, continuedFractionScale, stolzenburgScale],
      tableTetradReps.map (tetradSymmetricHarmonicity S) =
        [11664000, 16796160, 25920000, 55987200, 64800000, 86400000, 93312000] := by
  intro S hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl <;>
    · simp only [List.map, tetradSymmetricHarmonicity_def, tableTetradReps, mkNormTetrad,
        symmIntervalHarmonicity_keplerScale, symmIntervalHarmonicity_continuedFractionScale,
        symmIntervalHarmonicity_stolzenburgScale,
        keplerPairs_def, continuedFractionPairs_def, stolzenburgPairs_def]
      decide

/-- **Table 8 (in millions)**: Exact rational symmetric harmonicities divided by `10^6` across
Scales A, C, and D, rounding to `[11.7, 16.8, 25.9, 56.0, 64.8, 86.4, 93.3]` (`chords.tex:715`).
-/
theorem scales_ACD_tableTetrad_harmonicities_millions :
    ∀ S ∈ [keplerScale, continuedFractionScale, stolzenburgScale],
      tableTetradReps.map (fun q ↦ (tetradSymmetricHarmonicity S q : ℚ) / 1000000) =
        [11.664, 16.79616, 25.92, 55.9872, 64.8, 86.4, 93.312] := by
  intro S hS
  have h := scales_ACD_tableTetrad_harmonicities S hS
  dsimp [tableTetradReps] at h ⊢
  simp only [List.map] at h ⊢
  injection h with h1 t1
  injection t1 with h2 t2
  injection t2 with h3 t3
  injection t3 with h4 t4
  injection t4 with h5 t5
  injection t5 with h6 t7
  injection t7 with h7 _
  rw [h1, h2, h3, h4, h5, h6, h7]
  norm_num

private def shiftedTetradVals (a b c k : ℕ) (refl : Bool) : List ℕ :=
  let raw := [k % 12, (a + k) % 12, (b + k) % 12, (c + k) % 12]
  if refl then raw.map (fun x ↦ (12 - x) % 12) else raw

private def sameTetradOrbitNat (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) : Bool :=
  let target := [0, a₂, b₂, c₂]
  (List.range 12).any fun k ↦
    [false, true].any fun refl ↦
      let vals := shiftedTetradVals a₁ b₁ c₁ k refl
      vals.all (fun x ↦ target.contains x) && target.all (fun x ↦ vals.contains x)

private lemma zmod12_neg_val (x : ZMod 12) : (-x).val = (12 - x.val) % 12 := by
  fin_cases x <;> decide

private lemma mem_shiftedTetradVals_iff (q : NormalizedTetrad) (k : ℕ) (refl : Bool)
    (z : ZMod 12) :
    z.val ∈ shiftedTetradVals q.1.1.val q.1.2.1.val q.1.2.2.val k refl ↔
      z ∈ (if refl then reflectChord (translateChord (k : ZMod 12) (normalizedTetradPitchSet q))
           else translateChord (k : ZMod 12) (normalizedTetradPitchSet q)) := by
  have hmem_trans : ∀ w : ZMod 12,
      w ∈ translateChord (k : ZMod 12) (normalizedTetradPitchSet q) ↔
        w = (k : ZMod 12) ∨
        w = ((q.1.1.val + k : ℕ) : ZMod 12) ∨
        w = ((q.1.2.1.val + k : ℕ) : ZMod 12) ∨
        w = ((q.1.2.2.val + k : ℕ) : ZMod 12) := by
    intro w
    simp only [translateChord_def, normalizedTetradPitchSet_def, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton, Nat.cast_add]
    constructor
    · rintro ⟨u, rfl | rfl | rfl | rfl, rfl⟩
      · left; ring
      · right; left; ring
      · right; right; left; ring
      · right; right; right; ring
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, by ring⟩
      · exact ⟨(q.1.1.val : ZMod 12), Or.inr (Or.inl rfl), by ring⟩
      · exact ⟨(q.1.2.1.val : ZMod 12), Or.inr (Or.inr (Or.inl rfl)), by ring⟩
      · exact ⟨(q.1.2.2.val : ZMod 12), Or.inr (Or.inr (Or.inr rfl)), by ring⟩
  cases refl
  · simp only [shiftedTetradVals, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false, hmem_trans]
    constructor
    · rintro (h | h | h | h)
      · left; exact ZMod.val_injective 12 (h.trans (ZMod.val_natCast 12 k).symm)
      · right; left; exact ZMod.val_injective 12 (h.trans (ZMod.val_natCast 12 _).symm)
      · right; right; left; exact ZMod.val_injective 12 (h.trans (ZMod.val_natCast 12 _).symm)
      · right; right; right; exact ZMod.val_injective 12 (h.trans (ZMod.val_natCast 12 _).symm)
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl (ZMod.val_natCast 12 k)
      · exact Or.inr (Or.inl (ZMod.val_natCast 12 _))
      · exact Or.inr (Or.inr (Or.inl (ZMod.val_natCast 12 _)))
      · exact Or.inr (Or.inr (Or.inr (ZMod.val_natCast 12 _)))
  · simp only [shiftedTetradVals, ↓reduceIte, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false, reflectChord_def, Finset.mem_image, hmem_trans]
    constructor
    · rintro ⟨_, rfl | rfl | rfl | rfl, hv⟩
      · refine ⟨(k : ZMod 12), Or.inl rfl, ZMod.val_injective 12 ?_⟩
        rw [← hv, zmod12_neg_val, ZMod.val_natCast 12]
      · refine ⟨((q.1.1.val + k : ℕ) : ZMod 12), Or.inr (Or.inl rfl), ZMod.val_injective 12 ?_⟩
        rw [← hv, zmod12_neg_val, ZMod.val_natCast 12]
      · refine ⟨((q.1.2.1.val + k : ℕ) : ZMod 12), Or.inr (Or.inr (Or.inl rfl)),
          ZMod.val_injective 12 ?_⟩
        rw [← hv, zmod12_neg_val, ZMod.val_natCast 12]
      · refine ⟨((q.1.2.2.val + k : ℕ) : ZMod 12), Or.inr (Or.inr (Or.inr rfl)),
          ZMod.val_injective 12 ?_⟩
        rw [← hv, zmod12_neg_val, ZMod.val_natCast 12]
    · rintro ⟨w, rfl | rfl | rfl | rfl, rfl⟩
      · exact ⟨k % 12, Or.inl rfl, by rw [zmod12_neg_val, ZMod.val_natCast 12]⟩
      · exact ⟨(q.1.1.val + k) % 12, Or.inr (Or.inl rfl),
          by rw [zmod12_neg_val, ZMod.val_natCast 12]⟩
      · exact ⟨(q.1.2.1.val + k) % 12, Or.inr (Or.inr (Or.inl rfl)),
          by rw [zmod12_neg_val, ZMod.val_natCast 12]⟩
      · exact ⟨(q.1.2.2.val + k) % 12, Or.inr (Or.inr (Or.inr rfl)),
          by rw [zmod12_neg_val, ZMod.val_natCast 12]⟩

private lemma mem_target_vals_iff (q : NormalizedTetrad) (z : ZMod 12) :
    z.val ∈ ([0, q.1.1.val, q.1.2.1.val, q.1.2.2.val] : List ℕ) ↔
      z ∈ normalizedTetradPitchSet q := by
  simp only [normalizedTetradPitchSet_def, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h | h)
    · left; exact ZMod.val_injective 12 (h.trans ZMod.val_zero.symm)
    · right; left
      exact ZMod.val_injective 12 (h.trans (ZMod.val_natCast_of_lt q.1.1.isLt).symm)
    · right; right; left
      exact ZMod.val_injective 12 (h.trans (ZMod.val_natCast_of_lt q.1.2.1.isLt).symm)
    · right; right; right
      exact ZMod.val_injective 12 (h.trans (ZMod.val_natCast_of_lt q.1.2.2.isLt).symm)
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl ZMod.val_zero
    · exact Or.inr (Or.inl (ZMod.val_natCast_of_lt q.1.1.isLt))
    · exact Or.inr (Or.inr (Or.inl (ZMod.val_natCast_of_lt q.1.2.1.isLt)))
    · exact Or.inr (Or.inr (Or.inr (ZMod.val_natCast_of_lt q.1.2.2.isLt)))

private lemma shiftedTetradVals_lt_twelve (q : NormalizedTetrad) (k : ℕ) (refl : Bool) :
    ∀ x ∈ shiftedTetradVals q.1.1.val q.1.2.1.val q.1.2.2.val k refl, x < 12 := by
  cases refl <;>
    simp only [shiftedTetradVals, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false]
  · rintro x (rfl | rfl | rfl | rfl) <;> exact Nat.mod_lt _ (by decide)
  · rintro x ⟨_, rfl | rfl | rfl | rfl, rfl⟩ <;> exact Nat.mod_lt _ (by decide)

private lemma target_vals_lt_twelve (q : NormalizedTetrad) :
    ∀ x ∈ ([0, q.1.1.val, q.1.2.1.val, q.1.2.2.val] : List ℕ), x < 12 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl)
  · decide
  · exact q.1.1.isLt
  · exact q.1.2.1.isLt
  · exact q.1.2.2.isLt

private lemma sameTetradOrbitNat_iff (q₁ q₂ : NormalizedTetrad) :
    sameTetradOrbitNat q₁.1.1.val q₁.1.2.1.val q₁.1.2.2.val
      q₂.1.1.val q₂.1.2.1.val q₂.1.2.2.val = true ↔ TetradEquiv q₁ q₂ := by
  simp only [sameTetradOrbitNat, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    List.all_eq_true, List.contains_iff_mem, TetradEquiv]
  constructor
  · rintro ⟨k, _, refl, hrefl, hsub, hsup⟩
    refine ⟨(k : ZMod 12), refl, ?_⟩
    ext z
    constructor
    · intro hz
      have hmem := hsup z.val ((mem_target_vals_iff q₂ z).mpr hz)
      exact (mem_shiftedTetradVals_iff q₁ k refl z).mp hmem
    · intro hz
      have hmem := hsub z.val ((mem_shiftedTetradVals_iff q₁ k refl z).mpr hz)
      exact (mem_target_vals_iff q₂ z).mp hmem
  · rintro ⟨t, refl, hset⟩
    refine ⟨t.val, ZMod.val_lt t, refl, by cases refl <;> simp, ?_, ?_⟩
    · intro x hx
      have hxlt : x < 12 := shiftedTetradVals_lt_twelve q₁ t.val refl x hx
      let z : ZMod 12 := (x : ZMod 12)
      have hzval : z.val = x := ZMod.val_natCast_of_lt hxlt
      have hz1 : z ∈ (if refl then reflectChord (translateChord t (normalizedTetradPitchSet q₁))
          else translateChord t (normalizedTetradPitchSet q₁)) := by
        have ht : ((t.val : ℕ) : ZMod 12) = t := ZMod.natCast_zmod_val t
        rw [← ht]
        exact (mem_shiftedTetradVals_iff q₁ t.val refl z).mp (hzval.symm ▸ hx)
      rw [← hset] at hz1
      exact hzval ▸ (mem_target_vals_iff q₂ z).mpr hz1
    · intro x hx
      have hxlt : x < 12 := target_vals_lt_twelve q₂ x hx
      let z : ZMod 12 := (x : ZMod 12)
      have hzval : z.val = x := ZMod.val_natCast_of_lt hxlt
      have hz2 : z ∈ normalizedTetradPitchSet q₂ :=
        (mem_target_vals_iff q₂ z).mp (hzval.symm ▸ hx)
      rw [hset] at hz2
      have ht : ((t.val : ℕ) : ZMod 12) = t := ZMod.natCast_zmod_val t
      rw [← ht] at hz2
      exact hzval ▸ (mem_shiftedTetradVals_iff q₁ t.val refl z).mpr hz2

private lemma keplerScale_tetrad_lt_100M_iff (q : NormalizedTetrad) :
    tetradSymmetricHarmonicity keplerScale q < 10 ^ 8 ↔
      ∃ r ∈ tableTetradReps, TetradEquiv q r := by
  simp only [tetradSymmetricHarmonicity_def, symmIntervalHarmonicity_keplerScale, keplerPairs_def,
    ← sameTetradOrbitNat_iff, tableTetradReps, mkNormTetrad, List.mem_cons, List.not_mem_nil,
    or_false, exists_eq_or_imp, exists_eq_left]
  rcases q with ⟨⟨x₁, x₂, x₃⟩, h01, h12, h23⟩
  fin_cases x₁ <;> (revert x₂ x₃ h01 h12 h23; decide)

private lemma continuedFractionScale_tetrad_lt_100M_iff (q : NormalizedTetrad) :
    tetradSymmetricHarmonicity continuedFractionScale q < 10 ^ 8 ↔
      ∃ r ∈ tableTetradReps, TetradEquiv q r := by
  simp only [tetradSymmetricHarmonicity_def, symmIntervalHarmonicity_continuedFractionScale,
    continuedFractionPairs_def, ← sameTetradOrbitNat_iff, tableTetradReps, mkNormTetrad,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  rcases q with ⟨⟨x₁, x₂, x₃⟩, h01, h12, h23⟩
  fin_cases x₁ <;> (revert x₂ x₃ h01 h12 h23; decide)

private lemma stolzenburgScale_tetrad_lt_100M_iff (q : NormalizedTetrad) :
    tetradSymmetricHarmonicity stolzenburgScale q < 10 ^ 8 ↔
      ∃ r ∈ tableTetradReps, TetradEquiv q r := by
  simp only [tetradSymmetricHarmonicity_def, symmIntervalHarmonicity_stolzenburgScale,
    stolzenburgPairs_def, ← sameTetradOrbitNat_iff, tableTetradReps, mkNormTetrad,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  rcases q with ⟨⟨x₁, x₂, x₃⟩, h01, h12, h23⟩
  fin_cases x₁ <;> (revert x₂ x₃ h01 h12 h23; decide)

/-- Complete classification of Table 8 (`chords.tex:704–707`): in Scales A, C, and D, a normalized
4-chord `q ∈ T_0^{(4)}` has symmetric harmonicity strictly below `10^8` if and only if it belongs
to one of the seven equivalence classes in `tableTetradReps`. -/
theorem scales_ACD_tetrad_lt_100M_iff :
    ∀ S ∈ [keplerScale, continuedFractionScale, stolzenburgScale],
      ∀ q : NormalizedTetrad,
        tetradSymmetricHarmonicity S q < 10 ^ 8 ↔
          ∃ r ∈ tableTetradReps, TetradEquiv q r := by
  intro S hS q
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl
  · exact keplerScale_tetrad_lt_100M_iff q
  · exact continuedFractionScale_tetrad_lt_100M_iff q
  · exact stolzenburgScale_tetrad_lt_100M_iff q

/-! ### Notable Musical 4-Chords (`chords.tex:722–732`, Figure `4chordwinners.png`) -/

/-- Minor seventh chord `(3, 7, 10) ∈ T_0^{(4)}` (C-E♭-G-B♭). -/
def minorSeventhTetrad : NormalizedTetrad :=
  mkNormTetrad 3 7 10 (by decide) (by decide) (by decide)

/-- Major sixth chord `(4, 7, 9) ∈ T_0^{(4)}` (C-E-G-A). -/
def majorSixthTetrad : NormalizedTetrad :=
  mkNormTetrad 4 7 9 (by decide) (by decide) (by decide)

/-- Major seventh chord `(4, 7, 11) ∈ T_0^{(4)}` (C-E-G-B). -/
def majorSeventhTetrad : NormalizedTetrad :=
  mkNormTetrad 4 7 11 (by decide) (by decide) (by decide)

/-- Dominant seventh chord `(4, 7, 10) ∈ T_0^{(4)}` (C-E-G-B♭). -/
def dominantSeventhTetrad : NormalizedTetrad :=
  mkNormTetrad 4 7 10 (by decide) (by decide) (by decide)

/-- Canonical representative `(3, 5, 9) ∈ T_0^{(4)}` of the dominant seventh equivalence class
(`chords.tex:732`). -/
def dominantSeventhRep : NormalizedTetrad :=
  mkNormTetrad 3 5 9 (by decide) (by decide) (by decide)

/-- Both the minor seventh chord `(3, 7, 10)` and the major sixth chord `(4, 7, 9)` lie in the
winning equivalence class `(2, 5, 9)` with symmetric harmonicity `11,664,000` in Scales A, C, and
D (`chords.tex:722`, Figure `4chordwinners.png`). -/
theorem minorSeventh_majorSixth_tetradEquiv :
    let rep259 := mkNormTetrad 2 5 9 (by decide) (by decide) (by decide)
    TetradEquiv minorSeventhTetrad rep259 ∧
    TetradEquiv majorSixthTetrad rep259 ∧
    ∀ S ∈ [keplerScale, continuedFractionScale, stolzenburgScale],
      tetradSymmetricHarmonicity S minorSeventhTetrad = 11664000 ∧
      tetradSymmetricHarmonicity S majorSixthTetrad = 11664000 := by
  dsimp only
  have heq1 : TetradEquiv minorSeventhTetrad
      (mkNormTetrad 2 5 9 (by decide) (by decide) (by decide)) := by
    simp only [TetradEquiv, normalizedTetradPitchSet_def, reflectChord_def, translateChord_def]
    decide
  have heq2 : TetradEquiv majorSixthTetrad
      (mkNormTetrad 2 5 9 (by decide) (by decide) (by decide)) := by
    simp only [TetradEquiv, normalizedTetradPitchSet_def, reflectChord_def, translateChord_def]
    decide
  refine ⟨heq1, heq2, fun S hS ↦ ?_⟩
  have hrep :
      tetradSymmetricHarmonicity S (mkNormTetrad 2 5 9 (by decide) (by decide) (by decide)) =
        11664000 := by
    have h := congrArg List.head? (scales_ACD_tableTetrad_harmonicities S hS)
    simpa [tableTetradReps] using h
  refine ⟨?_, ?_⟩
  · rw [tetradSymmetricHarmonicity_of_tetradEquiv heq1 S, hrep]
  · rw [tetradSymmetricHarmonicity_of_tetradEquiv heq2 S, hrep]

/-- The major seventh chord `(4, 7, 11)` lies in the third equivalence class `(1, 5, 8)` with
symmetric harmonicity `25,920,000` in Scales A, C, and D (`chords.tex:722–723`,
Figure `4chordwinners.png`). -/
theorem majorSeventh_tetradEquiv :
    let rep158 := mkNormTetrad 1 5 8 (by decide) (by decide) (by decide)
    TetradEquiv majorSeventhTetrad rep158 ∧
    ∀ S ∈ [keplerScale, continuedFractionScale, stolzenburgScale],
      tetradSymmetricHarmonicity S majorSeventhTetrad = 25920000 := by
  dsimp only
  have heq : TetradEquiv majorSeventhTetrad
      (mkNormTetrad 1 5 8 (by decide) (by decide) (by decide)) := by
    simp only [TetradEquiv, normalizedTetradPitchSet_def, reflectChord_def, translateChord_def]
    decide
  refine ⟨heq, fun S hS ↦ ?_⟩
  have hrep :
      tetradSymmetricHarmonicity S (mkNormTetrad 1 5 8 (by decide) (by decide) (by decide)) =
        25920000 := by
    have h := congrArg (fun l ↦ l[2]!) (scales_ACD_tableTetrad_harmonicities S hS)
    simpa [tableTetradReps] using h
  rw [tetradSymmetricHarmonicity_of_tetradEquiv heq S, hrep]

/-- The dominant seventh chord `(4, 7, 10)` is equivalent to `(3, 5, 9)`, which has symmetric
harmonicity `396,576,000` (`≈ 397` million) in Scales C and D and `2,799,360,000` in Scale A
(`chords.tex:732`). -/
theorem dominantSeventh_tetradEquiv_and_harmonicity :
    TetradEquiv dominantSeventhTetrad dominantSeventhRep ∧
    tetradSymmetricHarmonicity continuedFractionScale dominantSeventhRep = 396576000 ∧
    tetradSymmetricHarmonicity stolzenburgScale dominantSeventhRep = 396576000 ∧
    tetradSymmetricHarmonicity keplerScale dominantSeventhRep = 2799360000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [TetradEquiv, normalizedTetradPitchSet_def, reflectChord_def, translateChord_def]
    decide
  · simp only [tetradSymmetricHarmonicity_def, dominantSeventhRep, mkNormTetrad,
      symmIntervalHarmonicity_continuedFractionScale, continuedFractionPairs_def]
    decide
  · simp only [tetradSymmetricHarmonicity_def, dominantSeventhRep, mkNormTetrad,
      symmIntervalHarmonicity_stolzenburgScale, stolzenburgPairs_def]
    decide
  · simp only [tetradSymmetricHarmonicity_def, dominantSeventhRep, mkNormTetrad,
      symmIntervalHarmonicity_keplerScale, keplerPairs_def]
    decide

end

end Papers.arxiv_2505_13411
